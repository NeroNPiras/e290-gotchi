#include <Arduino.h>
#include <WiFi.h>
#include <WebServer.h>
#include <LittleFS.h>
#include <esp_wifi.h>
#include "heltec-eink-modules.h"

// Vision Master E290 display & hardware buttons
EInkDisplay_VisionMasterE290 display;
static const uint8_t BTN_WEB_MODE = 21; // User button
static const uint8_t BTN_REFRESH  = 0;  // BOOT button

// WebUI AP settings (toggled with GPIO 21)
static const char* AP_SSID = "E290-Gotchi";
static const char* AP_PASS = "gotchi1234";
static const char* PCAP_PATH = "/captures.pcap";
WebServer server(80);

// Thread-safe packet queue (Wi-Fi ISR -> loop() LittleFS writer)
struct RawPkt {
  uint16_t len;
  uint8_t data[512];
};

static const int PKT_QUEUE_SIZE = 12;
static RawPkt pktQueue[PKT_QUEUE_SIZE];
static volatile int qHead = 0;
static volatile int qTail = 0;
static portMUX_TYPE mux = portMUX_INITIALIZER_UNLOCKED;

// Discovered AP table (fixed size = zero heap churn inside ISR)
struct ApInfo {
  uint8_t bssid[6];
  char ssid[33];
  int8_t rssi;
  uint8_t ch;
};

static const int MAX_APS = 64;
static ApInfo apList[MAX_APS];
static volatile int apCount = 0;
static volatile uint32_t eapolCount = 0;
static volatile uint32_t friendCount = 0;
static volatile uint32_t totalFrames = 0;
static char lastEvent[36] = "Sniffing 2.4GHz air...";

// State & timers
static bool webMode = false;
static uint8_t currentChannel = 1;
static unsigned long lastHopMs = 0;
static unsigned long lastDrawMs = 0;
static unsigned long lastBtnMs = 0;
static uint16_t fastRefreshCounter = 0;
static uint32_t lastEapolSeen = 0;
static int lastApSeen = 0;

// Classic Pwngrid destination MAC: de:ad:be:ef:de:ad
static const uint8_t PWNGRID_MAC[6] = {0xDE, 0xAD, 0xBE, 0xEF, 0xDE, 0xAD};

static void enqueuePacketISR(const uint8_t* data, uint16_t len) {
  if (len == 0) return;
  if (len > sizeof(pktQueue[0].data)) len = sizeof(pktQueue[0].data);

  portENTER_CRITICAL_ISR(&mux);
  int next = (qHead + 1) % PKT_QUEUE_SIZE;
  if (next != qTail) {
    pktQueue[qHead].len = len;
    memcpy(pktQueue[qHead].data, data, len);
    qHead = next;
  }
  portEXIT_CRITICAL_ISR(&mux);
}

static bool apAlreadySeen(const uint8_t* bssid) {
  for (int i = 0; i < apCount; i++) {
    if (memcmp(apList[i].bssid, bssid, 6) == 0) return true;
  }
  return false;
}

void IRAM_ATTR snifferCallback(void* buf, wifi_promiscuous_pkt_type_t type) {
  if (!buf || webMode) return;

  const wifi_promiscuous_pkt_t* pkt = (const wifi_promiscuous_pkt_t*)buf;
  uint16_t len = pkt->rx_ctrl.sig_len;
  if (len < 28) return;
  len -= 4; // Strip trailing 4-byte FCS added by ESP32-S3 RX hardware

  const uint8_t* p = pkt->payload;
  totalFrames++;

  uint8_t frameType    = (p[0] & 0x0C) >> 2;
  uint8_t frameSubType = (p[0] & 0xF0) >> 4;

  // Management -> Beacon (type 0, subtype 8)
  if (frameType == 0 && frameSubType == 8 && len > 38) {
    // Check for Pwngrid peer beacon
    if (memcmp(p + 4, PWNGRID_MAC, 6) == 0 || memcmp(p + 16, PWNGRID_MAC, 6) == 0) {
      friendCount++;
      snprintf(lastEvent, sizeof(lastEvent), "Pwngrid peer spotted!");
      return;
    }

    const uint8_t* bssid = p + 16;
    if (!apAlreadySeen(bssid) && apCount < MAX_APS) {
      ApInfo& a = apList[apCount];
      memcpy(a.bssid, bssid, 6);
      a.rssi = pkt->rx_ctrl.rssi;
      a.ch   = pkt->rx_ctrl.channel;

      memset(a.ssid, 0, sizeof(a.ssid));
      if (p[36] == 0) { // Tag 0 = SSID
        uint8_t sLen = p[37];
        if (sLen > 32) sLen = 32;
        if (sLen > 0 && (38 + sLen) <= len) {
          memcpy(a.ssid, p + 38, sLen);
        } else {
          strncpy(a.ssid, "<hidden>", sizeof(a.ssid) - 1);
        }
      }
      apCount++;
      snprintf(lastEvent, sizeof(lastEvent), "AP: %.26s", a.ssid);
      // Save one beacon per AP so Wireshark/hcxpcapngtool maps BSSID -> SSID
      enqueuePacketISR(p, len);
    }
    return;
  }

  // Data frame -> check LLC/SNAP for EAPOL (0x888E)
  if (frameType == 2) {
    uint16_t hdrLen = 24;
    if ((p[1] & 0x03) == 0x03) hdrLen += 6; // 4-address WDS frame
    if (frameSubType & 0x08)   hdrLen += 2; // QoS Data

    if (len >= hdrLen + 8 &&
        p[hdrLen + 0] == 0xAA && p[hdrLen + 1] == 0xAA &&
        p[hdrLen + 2] == 0x03 && p[hdrLen + 3] == 0x00 &&
        p[hdrLen + 4] == 0x00 && p[hdrLen + 5] == 0x00 &&
        p[hdrLen + 6] == 0x88 && p[hdrLen + 7] == 0x8E) {
      eapolCount++;
      snprintf(lastEvent, sizeof(lastEvent), "EAPOL #%lu on CH%u!", (unsigned long)eapolCount, pkt->rx_ctrl.channel);
      enqueuePacketISR(p, len);
    }
  }
}

// ==================== LittleFS PCAP Helpers ====================
static void initPcapFile() {
  if (LittleFS.exists(PCAP_PATH)) return;
  File f = LittleFS.open(PCAP_PATH, FILE_WRITE);
  if (!f) return;

  // Standard libpcap global header (LINKTYPE_IEEE802_11 = 105)
  struct __attribute__((packed)) PcapGlobalHdr {
    uint32_t magic   = 0xa1b2c3d4;
    uint16_t vMajor  = 2;
    uint16_t vMinor  = 4;
    int32_t  thiszone = 0;
    uint32_t sigfigs = 0;
    uint32_t snaplen = 65535;
    uint32_t network = 105;
  } ghdr;

  f.write((uint8_t*)&ghdr, sizeof(ghdr));
  f.close();
}

static void drainQueueToPcap() {
  if (qHead == qTail) return;

  File f = LittleFS.open(PCAP_PATH, FILE_APPEND);
  if (!f) return;

  while (qHead != qTail) {
    RawPkt item;
    portENTER_CRITICAL(&mux);
    item = pktQueue[qTail];
    qTail = (qTail + 1) % PKT_QUEUE_SIZE;
    portEXIT_CRITICAL(&mux);

    struct __attribute__((packed)) PcapRecHdr {
      uint32_t tsSec;
      uint32_t tsUsec;
      uint32_t inclLen;
      uint32_t origLen;
    } rhdr;

    uint32_t ms = millis();
    rhdr.tsSec   = ms / 1000;
    rhdr.tsUsec  = (ms % 1000) * 1000;
    rhdr.inclLen = item.len;
    rhdr.origLen = item.len;

    f.write((uint8_t*)&rhdr, sizeof(rhdr));
    f.write(item.data, item.len);
  }
  f.close();
}

// ==================== E-Ink Pwnagotchi Renderer ====================
static const char* pickFace() {
  if (webMode) return "(#_#)";
  if (eapolCount > lastEapolSeen) return "(*_*)";
  if (friendCount > 0) return "(^o^)";
  if (apCount > lastApSeen) return "(^_^)";
  if (apCount == 0) return "(-_-)";
  return (currentChannel % 2 == 0) ? "(o_o)" : "(>_>)";
}

static void drawUI(bool forceFullRefresh) {
  if (forceFullRefresh || fastRefreshCounter >= 15) {
    display.fastmodeOff();
    fastRefreshCounter = 0;
  } else {
    display.fastmodeOn();
    fastRefreshCounter++;
  }

  display.clearMemory();
  display.setTextColor(BLACK);

  // Top bar (296px wide)
  uint32_t secs = millis() / 1000;
  char topBuf[48];
  snprintf(topBuf, sizeof(topBuf), "CH:%02u  AP:%02d  HS:%lu  %02lu:%02lu",
           currentChannel, apCount, (unsigned long)eapolCount,
           (unsigned long)(secs / 60), (unsigned long)(secs % 60));
  display.setTextSize(1);
  display.setCursor(4, 4);
  display.print(topBuf);

  display.setCursor(252, 4);
  display.print(webMode ? "WEB" : "AUTO");
  display.drawLine(0, 16, 296, 16, BLACK);

  // Center face + identity
  display.setTextSize(3);
  display.setCursor(10, 34);
  display.print(pickFace());

  display.setTextSize(1);
  display.setCursor(132, 34);
  display.print("e290-gotchi");

  display.setCursor(132, 50);
  if (webMode) {
    display.print("AP: E290-Gotchi");
    display.setCursor(132, 64);
    display.print("IP: 192.168.4.1");
  } else {
    char statBuf[32];
    snprintf(statBuf, sizeof(statBuf), "PKTS: %lu", (unsigned long)totalFrames);
    display.print(statBuf);
    display.setCursor(132, 64);
    snprintf(statBuf, sizeof(statBuf), "PEERS: %lu", (unsigned long)friendCount);
    display.print(statBuf);
  }

  // Bottom status bar
  display.drawLine(0, 96, 296, 96, BLACK);
  display.setCursor(4, 106);
  if (webMode) {
    display.print("Open http://192.168.4.1 to pull PCAP");
  } else {
    display.print(lastEvent);
  }

  display.update();
  lastEapolSeen = eapolCount;
  lastApSeen = apCount;
}

// ==================== Mode Switching & WebUI ====================
static void startHuntMode() {
  webMode = false;
  server.stop();
  WiFi.softAPdisconnect(true);
  WiFi.mode(WIFI_STA);
  WiFi.disconnect();
  delay(50);

  wifi_promiscuous_filter_t filter = {
    .filter_mask = WIFI_PROMIS_FILTER_MASK_MGMT | WIFI_PROMIS_FILTER_MASK_DATA
  };
  esp_wifi_set_promiscuous_filter(&filter);
  esp_wifi_set_promiscuous_rx_cb(&snifferCallback);
  esp_wifi_set_promiscuous(true);
  esp_wifi_set_channel(currentChannel, WIFI_SECOND_CHAN_NONE);

  snprintf(lastEvent, sizeof(lastEvent), "Hunting channels 1-13...");
  drawUI(true);
}

static void handleRoot() {
  File f = LittleFS.open(PCAP_PATH, FILE_READ);
  size_t pcapSize = f ? f.size() : 0;
  if (f) f.close();

  String html = "<!doctype html><html><head><meta name='viewport' content='width=device-width,initial-scale=1'>"
                "<style>body{font-family:monospace;background:#111;color:#eee;padding:16px}"
                "a.btn{display:inline-block;padding:10px 14px;background:#2a9d8f;color:#fff;text-decoration:none;margin:6px 6px 6px 0;border-radius:4px}"
                "a.del{background:#e76f51}table{border-collapse:collapse;width:100%;margin-top:12px}"
                "td,th{border:1px solid #333;padding:6px;text-align:left}</style></head><body>";
  html += "<h2>E290-Gotchi</h2>";
  html += "<p>APs: " + String(apCount) + " | EAPOL: " + String(eapolCount) +
          " | PCAP: " + String(pcapSize) + " bytes</p>";
  html += "<a class='btn' href='/download'>Download captures.pcap</a>";
  html += "<a class='btn del' href='/clear'>Clear PCAP</a>";
  html += "<table><tr><th>CH</th><th>RSSI</th><th>SSID</th><th>BSSID</th></tr>";

  for (int i = 0; i < apCount; i++) {
    char mac[18];
    snprintf(mac, sizeof(mac), "%02X:%02X:%02X:%02X:%02X:%02X",
             apList[i].bssid[0], apList[i].bssid[1], apList[i].bssid[2],
             apList[i].bssid[3], apList[i].bssid[4], apList[i].bssid[5]);
    html += "<tr><td>" + String(apList[i].ch) + "</td><td>" + String(apList[i].rssi) +
            "</td><td>" + String(apList[i].ssid) + "</td><td>" + String(mac) + "</td></tr>";
  }
  html += "</table></body></html>";
  server.send(200, "text/html", html);
}

static void handleDownload() {
  File f = LittleFS.open(PCAP_PATH, FILE_READ);
  if (!f) {
    server.send(404, "text/plain", "No PCAP yet");
    return;
  }
  server.sendHeader("Content-Disposition", "attachment; filename=\"captures.pcap\"");
  server.streamFile(f, "application/vnd.tcpdump.pcap");
  f.close();
}

static void handleClear() {
  LittleFS.remove(PCAP_PATH);
  initPcapFile();
  eapolCount = 0;
  apCount = 0;
  server.sendHeader("Location", "/");
  server.send(302, "text/plain", "Cleared");
}

static void startWebMode() {
  webMode = true;
  esp_wifi_set_promiscuous(false);
  drainQueueToPcap();

  WiFi.mode(WIFI_AP);
  WiFi.softAP(AP_SSID, AP_PASS);
  delay(100);

  server.on("/", handleRoot);
  server.on("/download", handleDownload);
  server.on("/clear", handleClear);
  server.begin();

  drawUI(true);
}

void setup() {
  Serial.begin(115200);
  pinMode(BTN_WEB_MODE, INPUT_PULLUP);
  pinMode(BTN_REFRESH, INPUT_PULLUP);

  LittleFS.begin(true);
  initPcapFile();

  display.landscape();
  startHuntMode();
}

void loop() {
  unsigned long now = millis();

  // Button 1 (GPIO 21): toggle Hunt <-> WebUI export mode
  if (digitalRead(BTN_WEB_MODE) == LOW && (now - lastBtnMs) > 500) {
    lastBtnMs = now;
    if (webMode) startHuntMode();
    else startWebMode();
  }

  // Button 2 (GPIO 0 / BOOT): force clean full E-Ink refresh
  if (digitalRead(BTN_REFRESH) == LOW && (now - lastBtnMs) > 500) {
    lastBtnMs = now;
    drawUI(true);
  }

  if (webMode) {
    server.handleClient();
    return;
  }

  // Write any queued EAPOL/beacon frames safely to flash
  drainQueueToPcap();

  // Hop 2.4 GHz channels every 700ms
  if ((now - lastHopMs) >= 700) {
    lastHopMs = now;
    currentChannel = (currentChannel % 13) + 1;
    esp_wifi_set_channel(currentChannel, WIFI_SECOND_CHAN_NONE);
  }

  // Refresh E-Ink every 4 seconds (or immediately on new EAPOL)
  if ((now - lastDrawMs) >= 4000 || eapolCount > lastEapolSeen) {
    lastDrawMs = now;
    drawUI(false);
  }
}
