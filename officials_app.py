#!/usr/bin/env python3
"""
IRB finish timing - officials' app (version: APP_VERSION below)

Runs on the Raspberry Pi 5 in the timing kit, as the irb-timing service (pi_install.sh sets it up).
- Talks to the timing box (a Pico running main.py) over USB and finds it by itself.
- Serves the officials' app to phones, tablets and TVs on the kit's Wi-Fi:
    on the Pi:          http://localhost:8080
    tablet / phone:     http://timing.local:8080 or the Pi's address (printed at start)
- Loads heats and crews from LiveHeats, keeps every result and change in timing_data/,
  backs up to a USB stick, emails results and reports, and updates itself from GitHub.

Needs: Python 3 and pyserial (sudo apt install python3-serial)
Start: python3 officials_app.py
"""
import json, os, re, sys, threading, time, socket, csv, io, urllib.request, urllib.parse, secrets, shutil, glob, hashlib, base64, zipfile, platform, subprocess
from collections import deque
import smtplib
from email.message import EmailMessage
from datetime import datetime, timedelta
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler

try:
    import serial
    import serial.tools.list_ports
except ImportError:
    print("pyserial is not installed. Run:  sudo apt install python3-serial   then start this again.")
    sys.exit(1)

APP_VERSION = "1.41.2"
HTTP_PORT = 8080
PICO_PORT = None          # None = find the timing box automatically. Or e.g. "/dev/ttyACM0"
PICO_VID = 0x2E8A         # Raspberry Pi USB vendor ID

BASE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(BASE, "timing_data")
os.makedirs(DATA, exist_ok=True)
HIST_FILE = os.path.join(DATA, "history.jsonl")
SETTINGS_FILE = os.path.join(DATA, "settings.json")
OUTBOX = os.path.join(DATA, "outbox")                     # problem reports waiting for internet
REPORT = {"to": "", "from": "", "pw": "", "last": "", "recent": {}, "web": "", "key": "", "kit": "", "cap": 50}
report_lock = threading.Lock()
DRAW_FILE = os.path.join(DATA, "liveheats_draw.json")
FLAGS_FILE = os.path.join(DATA, "race_flags.json")
ROLES_FILE = os.path.join(DATA, "crew_roles.json")     # roles team managers set where LiveHeats had none
PROGRAM_FILE = os.path.join(DATA, "program.json")       # the running order of heats for the day
TEMPLATES_FILE = os.path.join(DATA, "templates.json")   # saved programs to reuse
LIVEHEATS_API = "https://liveheats.com/api/graphql"
# where updates come from (the club's GitHub repository). Only the Master can install one.
UPDATE_URL = os.environ.get("IRB_UPDATE_URL", "https://raw.githubusercontent.com/Lifesavingequipment/Official-App/main/")
# with a key (a read-only GitHub token) updates come through the GitHub API instead, which also works for a private repository
UPDATE_API = os.environ.get("IRB_UPDATE_API", "https://api.github.com/repos/Lifesavingequipment/Official-App/contents/")
UPD_KEY = {"v": ""}
OLD_DIR = os.path.join(BASE, "Old")

# IRB events and their usual number of legs (SLSA Surf Sports Manual, 38th ed.)
EVENTS = [
    {"id": "", "name": "Not set", "legs": 0},
    {"id": "tube", "name": "Rescue Tube", "legs": 1},
    {"id": "rescue", "name": "Rescue", "legs": 1},
    {"id": "mass", "name": "Mass Rescue", "legs": 2},
    {"id": "teams", "name": "Teams Rescue", "legs": 2},
    {"id": "relay", "name": "Relay", "legs": 4},
]

DEFAULT_EVENTS = [dict(e) for e in EVENTS]
LOGO_FILE = os.path.join(DATA, "logo.png")
# Inter (SIL Open Font License 1.1, rsms.me/inter) – latin subset, variable weight
BRAND = {"club": "", "event": ""}            # shown on the screens, join card and guides
OWNER = {"pin": "", "open_until": 0.0}      # owner lock for hire kits: updates, app address, hire kit list
SETUP = {"done": True}                       # False = show the Get started steps (fresh install, new event)
MODE = {"v": "full"}                         # "basic" = finish-line display only, "full" = everything, None = ask first
DEFAULT_KIT = ("Timing Pi and its 5 V power supply\nTiming box with USB cable\nLane buttons and cables\nStarter SET and GO buttons\n"
               "FINISH button and cable\nBattery and charger\nWi-Fi router and power\nTV or screen cable (optional)\n"
               "Printed join cards and role guides\nUSB stick with an IRB_backup folder")
KIT = {"text": DEFAULT_KIT}

lock = threading.Lock()
S = {
    "connected": False, "port": None, "fw": None, "lanes": [], "lanes_max": 0, "lanes_cmd": False, "min_leg_s": 15, "minleg_cmd": False,
    "state": "UNKNOWN", "race": 0, "faults": [], "go_at": None,
    "live": {}, "results": None, "at_prompt": False,
    "event": "", "race_event": None, "app_start": False,
    "heat": None, "race_heat": None,      # chosen LiveHeats heat; race_heat is fixed at GO
    "ties": False, "has_test": False,     # Pico v2.7 features
    "test": False, "test_seen": [], "last_test": None, "faults_racing": False,
    "test_count": {}, "test_last": None, "test_clash": [],             # every press during the button test
    "beat": False, "batt": None, "batt_at": None,   # Pico v2.8 features
    "batt_cmd": False, "batt_on": False,             # Pico v3.9: battery reading switched on from the app
    "box_temp": None, "box_temp_at": None, "box_max": None, "box_max_at": "",   # Pico v3.10: inside-box temperature
    "race_go_wall": None,                            # computer clock time of GO (for video)
    "practice": False, "backup": None, "co": False, "co_cmd": False, "order": None, "order_cmd": False, "learn": None,
    "estop": False, "estop_fitted": False, "estop_cmd": False, "estop_req": False,    # emergency stop (timing box v3.7)
    "estop_at": None, "estop_stopped": None,
}
last_rx = 0.0             # when the Pico last sent anything
# timing box link watchdog: the box sends a beat every 3 s. Quiet for 10 s -> ask it to report in; 20 s -> reopen the
# USB link; 35 s -> restart its program (never during a race); 60 s -> tell people to replug it. Every step is logged.
BOXDOG = {"hello": False, "asked": 0.0, "tries": 0, "rx": 0.0, "step": 0, "cycle": 0.0, "told": False}
DOG_ASK, DOG_REOPEN, DOG_RESET, DOG_STUCK = [float(x) for x in (os.environ.get("IRB_BOXDOG") or "10,20,35,60").split(",")]
# Access levels. The Pi's own screen is always Master. An official's phone asks for access
# with their name, shows a 3-digit code, and the Master approves it with a level. Everything ends
# when the Master closes the event (or overnight). Team Manager and Results screen need nothing.
ROLES = ("master", "admin", "starter", "marshal")
ROLE_NAME = {"master": "Timing desk", "admin": "Admin", "starter": "Starter", "marshal": "Marshal", "viewer": "Viewer"}
PINS = {"master": ""}     # optional PIN for a backup Master phone ("" = off)
officials = {}            # device token -> {"name", "role", "since", "seen"}
requests_ = {}            # device token -> {"name", "code", "at"} waiting for the Master
regulars = {}             # lower-case name -> {"name", "role"}: officials the Master remembers
PIN_TRIES = []                               # times of recent wrong timing desk PINs
LANES = {"use": 0}                           # lanes in use (0 = whatever the timing box has); the rest are ignored
CLUB_CODES = {}                              # club name -> 4-digit code a team manager unlocks changes with (this event)
COACHES = {}                                 # device token -> {"club", "since", "seen"}: team managers who used the code
CODE_TRIES = {}                              # device address -> times of recent wrong club codes
ROLE_LOG = []                                # crew role changes: who changed what, when
NET = {"ssid": "", "pass": "", "addr": ""}   # Wi-Fi for the join card; addr overrides the app address
access_day = [""]         # the day the approvals belong to
REQUEST_MINS = 10
flags = {}                # "race" -> {"confirmed": time, "entered": time}
raced = {}                # LiveHeats heat id -> race number it was run as
practice_raced = set()    # heats run in practice mode (kept in raced only until practice is turned off)
clash_skip = [None, 0.0]  # button whose next press belongs to a together-press
draw = None               # LiveHeats draw (compact), kept on disk for use without internet
last_go_sent = 0.0        # guards against a double-tap on GO turning into a recall
messages = deque(maxlen=40)
history = []              # list of result dicts (every version), oldest first
ser = None


# ---------------- chosen event (remembered between restarts) ----------------
def find_event(event_id):
    for e in EVENTS:
        if e["id"] == event_id:
            return e
    return None


def apply_events(lst):
    out = [dict(DEFAULT_EVENTS[0])]
    for e in lst or []:
        if isinstance(e, dict) and re.match(r"^[\w]{1,12}$", str(e.get("id", ""))) and str(e.get("name", "")).strip():
            out.append({"id": str(e["id"]), "name": str(e["name"]).strip()[:30], "legs": max(1, min(8, int(e.get("legs") or 1)))})
    if len(out) > 1:
        EVENTS[:] = out


def load_settings():
    global draw
    SETUP["done"] = os.path.exists(SETTINGS_FILE)       # a fresh install starts with the Get started steps
    MODE["v"] = "full" if SETUP["done"] else None        # kits already in use stay Full; a brand-new kit asks
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as fh:
            s = json.load(fh)
        SETUP["done"] = bool(s.get("setup_done", True))
        MODE["v"] = s["mode"] if s.get("mode") in ("basic", "full", None) and "mode" in s else "full"
        for k in BRAND:
            BRAND[k] = str((s.get("brand") or {}).get(k, ""))[:40]
        if re.match(r"^\d{4,8}$", str(s.get("owner_pin", ""))):
            OWNER["pin"] = str(s["owner_pin"])
        if isinstance(s.get("events"), list):
            apply_events(s["events"])
        if isinstance(s.get("upd_key"), str):
            UPD_KEY["v"] = s["upd_key"][:300]
        if isinstance(s.get("report"), dict):
            for k in ("to", "from", "pw", "last", "route", "err", "web", "key", "kit"):
                REPORT[k] = str(s["report"].get(k, ""))[:300]
            try:
                REPORT["cap"] = int(s["report"].get("cap") or 50)
            except (TypeError, ValueError):
                REPORT["cap"] = 50
        if isinstance(s.get("remote_name"), str) and s["remote_name"].strip():
            REMOTE["name"] = remote_name_ok(s["remote_name"])
        if isinstance(s.get("kit"), str) and s["kit"].strip():
            KIT["text"] = s["kit"][:2000]
        if find_event(s.get("event", "")):
            S["event"] = s.get("event", "")
        if isinstance(s.get("heat"), dict):
            S["heat"] = s["heat"]
        mp = str(s.get("master_pin", ""))
        if re.match(r"^\d{4,8}$", mp):
            PINS["master"] = mp
        if s.get("access_day") == today():             # approvals don't carry over to another day
            access_day[0] = s["access_day"]
            officials.update({k: v for k, v in (s.get("officials") or {}).items()
                              if isinstance(v, dict) and v.get("role") in ROLES})
            COACHES.update({k: v for k, v in (s.get("coaches") or {}).items() if isinstance(v, dict) and v.get("club")})
        elif PINS["master"] or re.match(r"^\d{4,8}$", str(s.get("owner_pin", ""))):
            # a new day (the Pi was off overnight): timing desk phones that used the PIN stay logged in
            officials.update({k: v for k, v in (s.get("officials") or {}).items()
                              if isinstance(v, dict) and v.get("role") == "master"})
        CLUB_CODES.update({str(k)[:80]: str(v) for k, v in (s.get("club_codes") or {}).items() if re.match(r"^\d{4}$", str(v))})
        regulars.update({k: v for k, v in (s.get("regulars") or {}).items() if isinstance(v, dict) and v.get("role") in ROLES})
        for k in NET:
            NET[k] = str((s.get("net") or {}).get(k, ""))[:64]
        PICO_UPD["prev"] = str(s.get("pico_prev") or "")[:12]
        try:
            LANES["use"] = max(0, min(10, int(s.get("lanes_use") or 0)))
        except (TypeError, ValueError):
            pass
        if isinstance(s.get("last_test"), dict):
            S["last_test"] = s["last_test"]
    except (OSError, ValueError, AttributeError):
        pass
    try:
        with open(FLAGS_FILE, encoding="utf-8") as fh:
            flags.update(json.load(fh))
    except (OSError, ValueError):
        pass
    try:
        with open(DRAW_FILE, encoding="utf-8") as fh:
            draw = json.load(fh)
    except (OSError, ValueError):
        draw = None


def save_settings():
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as fh:
            json.dump({"event": S["event"], "heat": S["heat"], "master_pin": PINS["master"], "officials": officials,
                       "access_day": access_day[0], "regulars": regulars, "net": NET, "last_test": S["last_test"],
                       "setup_done": SETUP["done"], "brand": BRAND, "owner_pin": OWNER["pin"], "events": EVENTS[1:],
                       "kit": KIT["text"], "remote_name": REMOTE["name"], "upd_key": UPD_KEY["v"], "pico_prev": PICO_UPD["prev"],
                       "club_codes": CLUB_CODES, "coaches": COACHES, "lanes_use": LANES["use"], "mode": MODE["v"],
                       "report": {k: REPORT[k] for k in ("to", "from", "pw", "last", "route", "err", "web", "key", "kit", "cap") if k in REPORT}}, fh)
    except OSError:
        pass                    # still used for this session


def today():
    return datetime.now().strftime("%Y-%m-%d")


def can_claim():
    # a Pi in its box with no timing desk PIN yet: the first phone sets one
    return not PINS["master"] and IS_LINUX


def pin_reset_from_box():
    # FINISH + GO held 15 s on the timing box: forget the timing desk PIN and log those phones out
    with lock:
        PINS["master"] = ""
        for k in [k for k, o in officials.items() if o.get("role") == "master"]:
            del officials[k]
        PIN_TRIES.clear()
        save_settings()
    note("Timing desk PIN cleared at the timing box - the next phone to open the app sets a new one")


def clear_officials(keep=None, pin_phones=False):
    # end approvals; keep the timing desk phone doing it (and, overnight, every phone that used the PIN)
    for k in list(officials):
        o = officials[k]
        if k == keep and o.get("role") == "master":
            continue
        if pin_phones and o.get("role") == "master" and (PINS["master"] or OWNER["pin"]):
            continue
        del officials[k]
    requests_.clear()
    COACHES.clear()                          # team managers unlock again with the club code


def access_check():
    # overnight, approvals end (in case nobody pressed Close event) - but timing desk phones that used the
    # PIN stay, so a sealed-up Pi never needs opening just because the date changed
    if access_day[0] != today():
        if officials or requests_:
            clear_officials(pin_phones=True)
            save_settings()
        access_day[0] = today()
    for k in [k for k, v in requests_.items() if time.time() - v["at"] > REQUEST_MINS * 60]:
        del requests_[k]


def app_url():
    a = ("" if WIFI["mode"] == "hotspot" else NET["addr"].strip()) or lan_ip() or "127.0.0.1"
    if not a.startswith("http"):
        a = "http://" + a
    if not re.search(r":\d+$", a.split("//", 1)[1].split("/")[0]) and HTTP_PORT != 80:
        a += ":%d" % HTTP_PORT
    return a.rstrip("/") + "/"


def tid(tok):
    return tok[:10]


def find_tok(i, pool):
    return next((k for k in pool if tid(k) == str(i)), None)


def ask_access(tok, name):
    name = re.sub(r"\s+", " ", str(name or "")).strip()[:30]
    if len(name) < 2:
        return "Type your name"
    if tok in officials:
        return "ok"
    if tok not in requests_ and len(requests_) >= 30:
        return "Too many people waiting - ask the timing desk"
    used = {v["code"] for k, v in requests_.items() if k != tok}
    code = (requests_.get(tok) or {}).get("code")
    while not code or code in used:
        code = "%03d" % secrets.randbelow(1000)
    requests_[tok] = {"name": name, "code": code, "at": time.time()}
    return "ok"


def officials_action(d):
    # Master only: approve / decline requests, change or remove officials, close the event, settings
    if "approve" in d or "decline" in d:
        k = find_tok(d.get("approve", d.get("decline")), requests_)
        if not k:
            return "That request has gone (it was cancelled or timed out)"
        rq = requests_.pop(k)
        if "approve" in d:
            role = str(d.get("role", ""))
            if role not in ("admin", "starter", "marshal"):
                return "Choose Admin, Starter or Marshal"
            officials[k] = {"name": rq["name"], "role": role, "since": time.time(), "seen": time.time()}
            access_day[0] = today()
            if d.get("remember"):
                regulars[rq["name"].lower()] = {"name": rq["name"], "role": role}
    elif "set_role" in d:
        k = find_tok(d["set_role"], officials)
        role = str(d.get("role", ""))
        if not k or role not in ("admin", "starter", "marshal"):
            return "not allowed"
        officials[k]["role"] = role
        if officials[k]["name"].lower() in regulars:
            regulars[officials[k]["name"].lower()]["role"] = role
    elif "remove" in d:
        if not officials.pop(find_tok(d["remove"], officials) or "", None):
            return "Already removed"
    elif "remember" in d:
        k = find_tok(d["remember"], officials)
        if not k:
            return "not allowed"
        o = officials[k]
        if d.get("on"):
            regulars[o["name"].lower()] = {"name": o["name"], "role": o["role"]}
        else:
            regulars.pop(o["name"].lower(), None)
    elif "forget" in d:
        regulars.pop(str(d["forget"]).lower(), None)
    elif d.get("close"):
        clear_officials(keep=d.get("_tok"))
    elif "net" in d:
        n = d["net"] or {}
        ssid, pw, addr = (str(n.get(k, "")).strip()[:64] for k in ("ssid", "pass", "addr"))
        if addr != NET["addr"] and not owner_ok():
            return OWNER_MSG
        if pw and len(pw) < 8:
            return "Wi-Fi passwords are at least 8 characters"
        if addr and not re.match(r"^(https?://)?[\w.\-]+(:\d+)?/?$", addr):
            return "Address like 192.168.1.20"
        NET.update(ssid=ssid, **{"pass": pw, "addr": addr})
    elif "master_pin" in d:                   # the hirer sets this for their event, so the owner lock leaves it alone
        v = str(d["master_pin"]).strip()
        if v and not re.match(r"^\d{4,8}$", v):
            return "Use 4 to 8 digits, or leave empty to turn it off"
        PINS["master"] = v
        for k in [k for k, o in officials.items() if o["role"] == "master" and k != d.get("_tok")]:
            del officials[k]                       # other phones need the new PIN; the one changing it stays
    else:
        return "not allowed"
    save_settings()
    return "ok"


def access_view(role, tok):
    # a Pi with its own hotspot: the join card is always the hotspot (phones join it), whatever Wi-Fi the Pi is on
    on_hs = bool(WIFI["on"] and WIFI["hotspot"] and WIFI["hs_ssid"])
    d = {"join": {"ssid": WIFI["hs_ssid"] if on_hs else NET["ssid"], "pass": WIFI["hs_pass"] if on_hs else NET["pass"],
                  "url": "http://%s:%d/" % (WIFI["hs_ip"] or "10.42.0.1", HTTP_PORT) if on_hs else app_url()}}
    if tok in requests_:
        d["me"] = {"name": requests_[tok]["name"], "code": requests_[tok]["code"]}
    elif tok in officials:
        d["me"] = {"name": officials[tok]["name"]}
    if role == "master":
        now = time.time()
        d["access"] = {
            "requests": [{"id": tid(k), "name": v["name"], "code": v["code"], "mins": int((now - v["at"]) // 60),
                          "usual": (regulars.get(v["name"].lower()) or {}).get("role")}
                         for k, v in sorted(requests_.items(), key=lambda x: x[1]["at"])],
            "officials": [{"id": tid(k), "name": v["name"], "role": v["role"], "mins": int((now - v.get("seen", 0)) // 60),
                           "regular": v["name"].lower() in regulars, "me": k == tok}
                          for k, v in sorted(officials.items(), key=lambda x: x[1]["name"].lower())],
            "regulars": sorted(regulars.values(), key=lambda x: x["name"].lower()),
            "master_pin": PINS["master"], "net": dict(NET), "auto_url": "http://%s:%d/" % (lan_ip() or "127.0.0.1", HTTP_PORT)}
    return d


ADMIN_CMDS = re.compile(r"^(j|p|ok|place|dq|dnf|clear|legs|tie)\b")
STARTER_CMDS = ("set", "go", "f", "test on", "test off", "j",
                "order learn", "order undo", "order done", "order cancel", "order reset")


role_fix = {}            # "crew|person" (lower case) -> "Driver" | "Crew" | "Patient"


def load_roles():
    try:
        with open(ROLES_FILE, encoding="utf-8") as fh:
            role_fix.update({k: v for k, v in json.load(fh).items() if v in ("Driver", "Crew", "Patient")})
    except (OSError, ValueError):
        pass


ROLE_LOG_FILE = os.path.join(DATA, "role_changes.json")
try:
    with open(ROLE_LOG_FILE, encoding="utf-8") as _fh:
        ROLE_LOG.extend(x for x in json.load(_fh) if isinstance(x, dict))
except (OSError, ValueError):
    pass


def crew_places(crew, person):
    # every heat/lane where this crew races with this person in it
    out = []
    for dv in all_divisions():
        for h in dv["heats"]:
            hi = heat_info(dv, h)
            for lane, name in (hi.get("crews") or {}).items():
                if name == crew and any(m and m[0] == person for m in (hi["members"].get(str(lane)) or [])):
                    lh = next((m[1] for m in hi["members"][str(lane)] if m[0] == person), "") or ""
                    out.append((h["id"], hi, str(lane), lh))
    return out


def set_role(d, official=False, club="", who=""):
    crew = re.sub(r"\s+", " ", str(d.get("crew") or "")).strip()[:80]
    person = re.sub(r"\s+", " ", str(d.get("person") or "")).strip()[:60]
    role = str(d.get("role") or "")
    if not crew or not person or role not in ("Driver", "Crew", "Patient", ""):
        return "not allowed"
    if not official and not club:
        return "Unlock your club first: tap Unlock changes and enter your club code from the timing desk"
    with lock:
        places = crew_places(crew, person)
        if not places:
            return "%s isn't in %s" % (person, crew)
        if not official and not any(club_match(club, hi, lane) for _, hi, lane, _ in places):
            return "Only %s's team manager can change %s" % (crew, crew)
        on_water = [hid for hid, _, _, _ in places if hid in sent and hid not in raced]
        if on_water and not official:
            return "Patients for %s are already on the water - ask the marshal or timing desk" % heat_name(on_water[0])
        k = (crew + "|" + person).lower()
        lh = places[0][3]
        old = role_fix.get(k) or lh
        if role and role != lh:
            role_fix[k] = role
        else:
            role_fix.pop(k, None)                    # same as LiveHeats (or reset): nothing to keep
        new_role = role_fix.get(k) or lh
        if len(role_fix) > 3000:
            return "Too many roles saved"
        try:
            with open(ROLES_FILE, "w", encoding="utf-8") as fh:
                json.dump(role_fix, fh)
        except OSError:
            pass
        if old != new_role:
            ROLE_LOG.append({"t": datetime.now().strftime("%H:%M"), "who": who[:40], "crew": crew, "person": person,
                             "old": old or "not set", "new": new_role or "not set", "lh": lh or "not set"})
            del ROLE_LOG[:-300]
            try:
                with open(ROLE_LOG_FILE, "w", encoding="utf-8") as fh:
                    json.dump(ROLE_LOG, fh)
            except OSError:
                pass
    if old != new_role:
        note("Role change: %s (%s) %s -> %s, by %s" % (person, crew, old or "not set", new_role or "not set", who))
    return "ok"


def club_code(club):
    if club not in CLUB_CODES:
        used = set(CLUB_CODES.values())
        c = "%04d" % secrets.randbelow(10000)
        while c in used or c == PINS["master"]:
            c = "%04d" % secrets.randbelow(10000)
        CLUB_CODES[club] = c
    return CLUB_CODES[club]


def clubs_view():
    out, added = [], False
    for c in club_list():
        added = added or c not in CLUB_CODES
        out.append({"club": c, "code": club_code(c), "coaches": sum(1 for v in COACHES.values() if v["club"] == c)})
    if added:
        save_settings()
    return out


def club_unlock(d, tok, ip):
    now = time.time()
    tries = [t for t in CODE_TRIES.get(ip, []) if now - t < 600]
    if len(tries) >= 6:                          # 6 wrong in 10 min: stop guessing for a while
        return "Too many wrong codes - wait %d min and try again" % max(1, int((600 - (now - tries[0])) // 60) + 1)
    want = str(d.get("club") or "").strip().lower()
    code = str(d.get("code") or "").strip()
    club = next((c for c in club_list() if c.lower() == want), None)
    if not club:
        return "Pick your club first"
    if not code or code != club_code(club):
        CODE_TRIES[ip] = tries + [now]
        return "Wrong code for %s - check with the timing desk" % club
    COACHES[tok] = {"club": club, "since": now, "seen": now}
    access_day[0] = access_day[0] or today()
    save_settings()
    return "ok"


def club_action(d):
    c = str(d.get("new_code") or "")
    if c not in CLUB_CODES:
        return "not allowed"
    del CLUB_CODES[c]
    for k in [k for k, v in COACHES.items() if v["club"] == c]:
        del COACHES[k]                           # anyone with the old code has to unlock again
    club_code(c)
    save_settings()
    return "ok"


# ---------------- updates (from GitHub, Master only) ----------------
update_lock = threading.Lock()
UPD = {"latest": None, "notes": [], "checked": None, "msg": "", "busy": False, "pico": "", "pico_sha": ""}


def vtuple(v):
    return tuple(int(x) for x in re.findall(r"\d+", str(v or "0"))[:4]) or (0,)


def fetch_url(name, timeout=20):
    if UPD_KEY["v"]:
        req = urllib.request.Request(UPDATE_API + name + "?ref=main",
                                     headers={"User-Agent": "IRB-timing-app/" + APP_VERSION, "Authorization": "Bearer " + UPD_KEY["v"],
                                              "Accept": "application/vnd.github.raw", "X-GitHub-Api-Version": "2022-11-28",
                                              "Cache-Control": "no-cache"})
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.read()
    req = urllib.request.Request(UPDATE_URL + name + "?t=%d" % time.time(),
                                 headers={"User-Agent": "IRB-timing-app/" + APP_VERSION, "Cache-Control": "no-cache"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def upd_error(e):
    code = getattr(e, "code", None)
    if code in (401, 403) and UPD_KEY["v"]:
        return "The updates key was refused - it may have expired. The owner adds a new one under System › Kit owner › Updates › Updates key."
    if code == 404:
        return ("Updates not found - check the updates key can read the repository." if UPD_KEY["v"] else
                "Updates not found - if the repository is private, the owner adds an updates key under System › Kit owner › Updates.")
    return "Couldn't check for updates - is the Pi on the internet? (%s)" % str(e)[:80]


def key_action(d):
    # owner only: the read-only GitHub key for a private repository ("" = none)
    if not owner_ok():
        return OWNER_MSG
    v = str(d.get("key") or "").strip()
    if v and not re.match(r"^(github_pat_|ghp_)[A-Za-z0-9_]{20,250}$", v):
        return "That doesn't look like a GitHub key - it starts with github_pat_"
    old = UPD_KEY["v"]
    UPD_KEY["v"] = v
    if v:
        update_check()
        if UPD["msg"]:
            UPD_KEY["v"] = old
            return UPD["msg"]
    save_settings()
    return "ok"


def update_check():
    try:
        info = json.loads(fetch_url("VERSION.json").decode("utf-8"))
    except Exception as e:
        UPD.update(msg=upd_error(e), checked=datetime.now().strftime("%H:%M"))
        return UPD
    files = info.get("files") if isinstance(info.get("files"), dict) else None
    UPD.update(latest=str(info.get("app") or ""), notes=[str(n)[:200] for n in (info.get("notes") or [])][:12],
               sha=str(info.get("sha256") or ""), pico=str(info.get("pico") or ""), pico_sha=str(info.get("pico_sha256") or ""),
               files={str(k): str(v) for k, v in files.items()} if files else None,
               checked=datetime.now().strftime("%H:%M"), msg="")
    return UPD


# ---- the app is a set of files (officials_app.py, and web/ from v1.38). An update downloads the whole set into
# a holding folder, checks every file's fingerprint and that the server loads, and only then swaps them in.
# The set it replaces is kept in Old/, and Go back puts that whole set back. ----
STAGE_DIR = os.path.join(BASE, ".update_new")
SAFE_PATH = re.compile(r"^(officials_app\.py|web/[A-Za-z0-9_.-]+)$")
KEEP_OLD = 6


def app_files():
    """the files that make up the running app"""
    out = ["officials_app.py"]
    web = os.path.join(BASE, "web")
    if os.path.isdir(web):
        out += ["web/" + f for f in sorted(os.listdir(web)) if SAFE_PATH.match("web/" + f)]
    return out


def backups():
    """saved earlier versions, newest first: a folder per set (v1.37+) or a single officials_app_*.py (older)"""
    found = glob.glob(os.path.join(OLD_DIR, "officials_app_*.py")) + [d for d in glob.glob(os.path.join(OLD_DIR, "set_*")) if os.path.isdir(d)]
    stamp = lambda p: re.sub(r"^(officials_app_|set_)", "", os.path.basename(p))
    return sorted(found, key=stamp, reverse=True)


def save_current(label):
    """keep a copy of the running set in Old/set_<when>_v<version>/"""
    os.makedirs(OLD_DIR, exist_ok=True)
    d = os.path.join(OLD_DIR, "set_%s_v%s" % (datetime.now().strftime("%Y%m%d-%H%M%S"), APP_VERSION))
    for f in app_files():
        src = os.path.join(BASE, f)
        if os.path.isfile(src):
            os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
            shutil.copy2(src, os.path.join(d, f))
    for old in backups()[KEEP_OLD:]:                   # only the last few are worth the space
        shutil.rmtree(old, ignore_errors=True) if os.path.isdir(old) else os.remove(old)
    return d


def stage_check(stage, version=None):
    """the set in the holding folder is whole: the server compiles (and is the version expected)"""
    try:
        with open(os.path.join(stage, "officials_app.py"), encoding="utf-8") as fh:
            code = fh.read()
    except OSError:
        return "That version has no officials_app.py - not installed"
    try:
        compile(code, "officials_app.py", "exec")
    except SyntaxError as e:
        return "That version is damaged (line %s) - not installed" % e.lineno
    if version and ('APP_VERSION = "%s"' % version) not in code:
        return "The download didn't match - GitHub may still be updating. Try again in a few minutes."
    return ""


def swap_set(stage, label):
    """put the checked set in place: web files first, the server last (it only runs after the restart)"""
    save_current(label)
    names = []
    for root, _, fs in os.walk(stage):
        for f in fs:
            rel = os.path.relpath(os.path.join(root, f), stage).replace(os.sep, "/")
            if SAFE_PATH.match(rel):
                names.append(rel)
    for rel in sorted(names, key=lambda r: r == "officials_app.py"):
        dst = os.path.join(BASE, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        tmp = dst + ".new"
        shutil.copy2(os.path.join(stage, rel), tmp)
        os.replace(tmp, dst)
    note("Program %s by the timing desk - restarting" % label)
    return "ok"


def download_set(info):
    """every file of the new version into the holding folder, each checked against its fingerprint"""
    files = info.get("files") or {"officials_app.py": info.get("sha") or ""}
    shutil.rmtree(STAGE_DIR, ignore_errors=True)
    os.makedirs(STAGE_DIR)
    for rel, sha in files.items():
        if not SAFE_PATH.match(rel):
            return "The update lists a file it shouldn't (%s) - not installed" % rel[:60]
        raw = fetch_url(rel, timeout=60)
        if sha and hashlib.sha256(raw).hexdigest() != sha:
            return "The download didn't match - GitHub may still be updating. Try again in a few minutes."
        dst = os.path.join(STAGE_DIR, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, "wb") as fh:
            fh.write(raw)
    return stage_check(STAGE_DIR, info.get("latest"))


def restart_soon():
    # give the screen a moment to hear "ok", then start the new version
    def go():
        time.sleep(1.5)
        STOPPING.set()                             # the Pico link closes its own port...
        PORT_FREE.wait(4)                          # ...and we wait for that (at most 4 s)
        time.sleep(0.5)
        if os.environ.get("IRB_LAUNCHER"):          # the Pi service starts us again
            os._exit(3)
        os.execv(sys.executable, [sys.executable, os.path.abspath(__file__)] + sys.argv[1:])
    threading.Thread(target=go, daemon=True).start()


def update_action(d):
    if (d.get("install") or d.get("rollback")) and not owner_ok():
        return OWNER_MSG
    if S["state"] in ("ARMED", "RACING"):
        return "Not during a race - update between races or after racing"
    if UPD["busy"]:
        return "Already updating"
    if d.get("check"):
        update_check()
        return UPD["msg"] or "ok"
    if d.get("install"):
        UPD["busy"] = True
        try:
            info = update_check()
            if info["msg"]:
                return info["msg"]
            if vtuple(info["latest"]) <= vtuple(APP_VERSION) and not d.get("again"):
                return "You already have the newest version (v%s)" % APP_VERSION
            bad = download_set(info)
            if bad:
                return bad
            r = swap_set(STAGE_DIR, "updated to v%s" % info["latest"])
            if r == "ok":
                restart_soon()
            return r
        except Exception as e:
            return "Update failed - nothing was changed. " + upd_error(e)
        finally:
            shutil.rmtree(STAGE_DIR, ignore_errors=True)
            UPD["busy"] = False
    if d.get("rollback"):
        b = backups()
        if not b:
            return "No earlier version saved on the Pi"
        shutil.rmtree(STAGE_DIR, ignore_errors=True)
        if os.path.isdir(b[0]):
            shutil.copytree(b[0], STAGE_DIR)
        else:
            os.makedirs(STAGE_DIR)
            shutil.copy2(b[0], os.path.join(STAGE_DIR, "officials_app.py"))
        try:
            bad = stage_check(STAGE_DIR)
            if bad:
                return bad
            r = swap_set(STAGE_DIR, "put back to " + os.path.basename(b[0]))
        finally:
            shutil.rmtree(STAGE_DIR, ignore_errors=True)
        if r == "ok":
            shutil.rmtree(b[0], ignore_errors=True) if os.path.isdir(b[0]) else os.remove(b[0])   # it's the live one now
            restart_soon()
        return r
    return "not allowed"


# ---------------- new event: put today's data away and start clean ----------------
EVENTS_DIR = os.path.join(DATA, "past_events")


def past_events():
    try:
        return sorted((d for d in os.listdir(EVENTS_DIR) if os.path.isdir(os.path.join(EVENTS_DIR, d))), reverse=True)[:20]
    except OSError:
        return []


def new_event(d):
    global draw
    if S["state"] in ("ARMED", "RACING") or S["test"]:
        return "Not during a race or button test"
    with lock:
        name = re.sub(r"[^\w\- ]", "", str(d.get("name") or (draw or {}).get("name") or "event")).strip()[:50] or "event"
        folder = os.path.join(EVENTS_DIR, "%s %s" % (datetime.now().strftime("%Y-%m-%d %H%M"), name))
        os.makedirs(folder, exist_ok=True)
        # keep everything from this event: results (also as a spreadsheet), program, LiveHeats ticks, draw, roles, Pico log
        if history:
            with open(os.path.join(folder, "results.csv"), "w", encoding="utf-8", newline="") as fh:
                fh.write(history_csv())
        for f in (HIST_FILE, FLAGS_FILE, PROGRAM_FILE, DRAW_FILE, ROLES_FILE, ROLE_LOG_FILE, COND_FILE, TIDES_FILE):
            if os.path.exists(f):
                shutil.copy2(f, folder)
        for f in glob.glob(os.path.join(DATA, "pico_log_*.txt")):
            shutil.copy2(f, folder)
        # start clean (settings, Wi-Fi, templates and remembered officials stay)
        history.clear(); flags.clear(); raced.clear(); checkin.clear(); sent.clear(); calls.clear(); role_fix.clear()
        CLUB_CODES.clear(); ROLE_LOG.clear()        # new event: new club codes
        program.update({"mode": None, "items": [], "lh_sig": "", "ver": program.get("ver", 0) + 1, "manual": [], "seq": 0,
                        "last_block": [], "breaks": {}, "timing": {}})
        clear_officials(keep=d.get("_tok"))
        S["co"] = False                             # new event: changeovers back off
        pico_co()
        SETUP["done"] = False                       # the Get started steps show again for the next event
        BRAND["event"] = ""
        S.update(heat=None, race_heat=None, results=None, race_event=None, event="")
        for f in (HIST_FILE, FLAGS_FILE, ROLES_FILE, ROLE_LOG_FILE, COND_FILE):
            try:
                os.remove(f)
            except OSError:
                pass
        if not d.get("keep_draw"):
            draw = None
            try:
                os.remove(DRAW_FILE)
            except OSError:
                pass
        save_program()
        save_settings()
    note("New event started - the last one is saved in %s" % folder)
    return "ok:" + os.path.basename(folder)


# ---------------- remote access: Tailscale (the app from the owner's phone) + Raspberry Pi Connect (backup terminal) ----------------
TS = os.environ.get("IRB_TAILSCALE") or "tailscale"
RPC = os.environ.get("IRB_RPICONNECT") or "rpi-connect"
TS_INSTALL = os.environ.get("IRB_TS_INSTALL") or "curl -fsSL https://tailscale.com/install.sh | sh"
RPC_INSTALL = os.environ.get("IRB_RPC_INSTALL") or "apt-get update -qq; apt-get install -y rpi-connect"
REMOTE = {"name": "irb-kit-1", "busy": "", "msg": "", "checked": 0,
          "ts": {"inst": False, "state": "", "url": "", "host": "", "dns": "", "ip": "", "expiry": ""},
          "pc": {"inst": False, "on": False, "signed": False, "url": "", "shell": False, "screen": False}}
remote_lock = threading.Lock()
remote_wake = threading.Event()          # an action wakes the status loop straight away


def remote_test():
    return bool(os.environ.get("IRB_TAILSCALE") or os.environ.get("IRB_RPICONNECT"))


def remote_run(args, root=False, timeout=60, user_env=False):
    env = None
    if user_env and IS_LINUX and hasattr(os, "getuid"):
        run = "/run/user/%d" % os.getuid()                      # rpi-connect is a per-user service
        env = dict(os.environ, XDG_RUNTIME_DIR=os.environ.get("XDG_RUNTIME_DIR") or run,
                   DBUS_SESSION_BUS_ADDRESS=os.environ.get("DBUS_SESSION_BUS_ADDRESS") or "unix:path=%s/bus" % run)
    try:
        r = subprocess.run(as_root(args, remote_test()) if root else args, capture_output=True, text=True, timeout=timeout, env=env)
        return r.returncode, (r.stdout or ""), (r.stderr or "").strip()
    except (OSError, subprocess.SubprocessError) as e:
        return 1, "", str(e)


def remote_name_ok(n):
    n = re.sub(r"[^a-z0-9-]+", "-", str(n or "").strip().lower()).strip("-")[:40]
    return n or "irb-kit-1"


def remote_poll():
    """how Tailscale and Pi Connect are doing - cheap commands, run every few seconds while signing in"""
    t, c = REMOTE["ts"], REMOTE["pc"]
    t["inst"] = bool(shutil.which(TS))
    if t["inst"]:
        rc, out, err = remote_run([TS, "status", "--json"], timeout=10)
        try:
            j = json.loads(out or "{}")
        except ValueError:
            j = {}
        me = j.get("Self") or {}
        t["state"] = j.get("BackendState") or ("Stopped" if "stopped" in (out + err).lower() else "NoState")
        t["url"] = j.get("AuthURL") or (t["url"] if t["state"] == "NeedsLogin" else "")
        t["host"] = me.get("HostName") or ""
        t["dns"] = (me.get("DNSName") or "").rstrip(".")
        ips = [x for x in (me.get("TailscaleIPs") or j.get("TailscaleIPs") or []) if "." in x]
        t["ip"] = ips[0] if ips else ""
        t["expiry"] = me.get("KeyExpiry") or ""
    c["inst"] = bool(shutil.which(RPC))
    if c["inst"]:
        rc, out, err = remote_run([RPC, "status"], timeout=10, user_env=True)
        low = (out + "\n" + err).lower()
        c["on"] = not rc and "signed in" in low
        c["signed"] = bool(re.search(r"signed in:\s*yes", low))
        c["shell"] = bool(re.search(r"remote shell:\s*allowed", low))
        c["screen"] = bool(re.search(r"screen sharing:\s*allowed", low))
        if c["signed"]:
            c["url"] = ""
    REMOTE["checked"] = time.time()


def remote_loop():
    while True:
        try:
            remote_poll()
        except Exception as e:
            note_held("Remote access check: %s" % e)
        waiting = REMOTE["ts"]["state"] == "NeedsLogin" or (REMOTE["pc"]["url"] and not REMOTE["pc"]["signed"]) or REMOTE["busy"]
        remote_wake.wait(3 if waiting else 60)
        remote_wake.clear()


def remote_bg(label, fn):
    def go():
        with remote_lock:
            REMOTE["busy"], REMOTE["msg"] = label, ""
            try:
                REMOTE["msg"] = fn() or ""
            except Exception as e:
                REMOTE["msg"] = "Didn't work: %s" % e
            finally:
                REMOTE["busy"] = ""
                remote_wake.set()
        if REMOTE["msg"]:
            note(REMOTE["msg"])
    threading.Thread(target=go, daemon=True).start()


def find_url(text, host):
    m = re.search(r"https://%s\S*" % re.escape(host), text or "")
    return m.group(0).rstrip(".,)") if m else ""


def ts_up():
    # 'tailscale up' waits until someone approves the kit, so it runs on in the background; the sign-in link comes from status
    me = os.environ.get("USER") or ""
    if me and not remote_test():
        remote_run([TS, "set", "--operator=" + me], root=True, timeout=20)
    args = as_root([TS, "up", "--ssh", "--accept-dns=false", "--hostname=" + REMOTE["name"]], remote_test())
    try:
        pr = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    except OSError as e:
        return "Tailscale didn't start: %s" % e
    got, end = "", time.time() + 25
    while time.time() < end:
        remote_poll()
        t = REMOTE["ts"]
        if t["state"] == "Running":
            return "Remote access on"
        if t["url"]:
            return ""
        if pr.poll() is not None:
            got += pr.stdout.read() or ""
            u = find_url(got, "login.tailscale.com")
            if u:
                REMOTE["ts"]["url"] = u
                return ""
            if pr.returncode:
                return "Tailscale didn't start: " + (got.strip().splitlines() or ["no answer"])[-1][:200]
            return ""
        time.sleep(1)
    return "" if REMOTE["ts"]["url"] else "No sign-in link yet - check the kit has internet"


def pc_signin():
    me = os.environ.get("USER") or ""
    if me and not remote_test():
        remote_run(["loginctl", "enable-linger", me], root=True, timeout=20)   # the terminal works with nobody logged in
    remote_run([RPC, "on"], timeout=30, user_env=True)
    remote_run([RPC, "shell", "on"], timeout=20, user_env=True)
    run = "/run/user/%d" % os.getuid() if hasattr(os, "getuid") else ""
    env = dict(os.environ, XDG_RUNTIME_DIR=os.environ.get("XDG_RUNTIME_DIR") or run,
               DBUS_SESSION_BUS_ADDRESS=os.environ.get("DBUS_SESSION_BUS_ADDRESS") or "unix:path=%s/bus" % run) if run else None
    try:
        pr = subprocess.Popen([RPC, "signin"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
    except OSError as e:
        return "Pi Connect didn't start: %s" % e
    got = []

    def read():
        for line in pr.stdout:
            got.append(line)
    threading.Thread(target=read, daemon=True).start()
    end = time.time() + 25
    while time.time() < end:
        u = find_url("".join(got), "connect.raspberrypi.com")
        if u:
            REMOTE["pc"]["url"] = u
            return ""
        if pr.poll() is not None and not any("http" in x for x in got):
            break
        time.sleep(0.5)
    remote_poll()
    if REMOTE["pc"]["signed"]:
        return "Pi Connect signed in"
    tail = "".join(got).strip().splitlines()
    return "Pi Connect didn't give a sign-in link" + (": " + tail[-1][:200] if tail else " - check the kit has internet")


def remote_action(d):
    if not owner_ok():
        return OWNER_MSG
    if REMOTE["busy"]:
        return "Busy: " + REMOTE["busy"]
    a, svc = str(d.get("act") or ""), str(d.get("svc") or "")
    if "name" in d:
        REMOTE["name"] = remote_name_ok(d["name"])
        save_settings()
    if svc == "ts":
        if a == "install":
            def inst():
                rc, out, err = remote_run(["sh", "-c", TS_INSTALL], root=True, timeout=900)
                return "Tailscale installed" if not rc else "Tailscale didn't install: " + ((err or out).strip().splitlines() or ["check the internet"])[-1][:200]
            remote_bg("Installing Tailscale (a minute or two)", inst)
            return "ok"
        if a in ("signin", "on"):
            remote_bg("Starting Tailscale", ts_up)
            return "ok"
        if a == "off":
            remote_bg("Turning Tailscale off", lambda: "Remote access off" if not remote_run([TS, "down"], root=True, timeout=30)[0] else "Tailscale didn't stop")
            return "ok"
        if a == "signout":
            remote_bg("Signing Tailscale out", lambda: "Tailscale signed out" if not remote_run([TS, "logout"], root=True, timeout=30)[0] else "Tailscale didn't sign out")
            return "ok"
        if a == "rename":
            remote_bg("Renaming", lambda: "Kit name now " + REMOTE["name"] if not remote_run([TS, "set", "--hostname=" + REMOTE["name"]], root=True, timeout=30)[0] else "Tailscale didn't take the name")
            return "ok"
    if svc == "pc":
        if a == "install":
            def inst():
                rc, out, err = remote_run(["sh", "-c", RPC_INSTALL], root=True, timeout=900)
                return "Pi Connect installed" if not rc else "Pi Connect didn't install: " + ((err or out).strip().splitlines() or ["check the internet"])[-1][:200]
            remote_bg("Installing Pi Connect (a minute or two)", inst)
            return "ok"
        if a == "signin":
            remote_bg("Starting Pi Connect", pc_signin)
            return "ok"
        if a == "on":
            remote_bg("Turning Pi Connect on", lambda: "Pi Connect on" if not remote_run([RPC, "on"], timeout=30, user_env=True)[0] else "Pi Connect didn't start")
            return "ok"
        if a == "off":
            remote_bg("Turning Pi Connect off", lambda: "Pi Connect off" if not remote_run([RPC, "off"], timeout=30, user_env=True)[0] else "Pi Connect didn't stop")
            return "ok"
        if a == "signout":
            remote_bg("Signing Pi Connect out", lambda: "Pi Connect signed out" if not remote_run([RPC, "signout"], timeout=30, user_env=True)[0] else "Pi Connect didn't sign out")
            return "ok"
    if a == "check":
        remote_poll()
        return "ok"
    return "not allowed"


def remote_view():
    t, c = REMOTE["ts"], REMOTE["pc"]
    v = {"name": REMOTE["name"], "busy": REMOTE["busy"], "msg": REMOTE["msg"],
         "ts": {k: t[k] for k in ("inst", "state", "host", "dns", "ip", "expiry")},
         "pc": {k: c[k] for k in ("inst", "on", "signed", "shell", "screen")}}
    if owner_ok():                       # a sign-in link adds the kit to whoever opens it: the owner only
        v["ts"]["url"], v["pc"]["url"] = t["url"], c["url"]
    return v


def hire_reset(d):
    """owner: get the kit ready for the next hirer. Today's data is saved first (like Start new event), then
    officials, remembered officials, the timing desk PIN, the join-card Wi-Fi, club name and logo are cleared
    and Get started shows again. Kept: owner PIN, hotspot, lanes, e-stop, battery calibration, updates key, kit list."""
    if not OWNER["pin"]:
        return "Set an owner PIN first (Owner lock)"
    if str(d.get("pin") or "") != OWNER["pin"] and not owner_ok():
        time.sleep(1)
        return "Wrong owner PIN"
    if S["state"] in ("ARMED", "RACING") or S["test"]:
        return "Not during a race or button test"
    r = new_event({"name": "before hire reset"})
    if not r.startswith("ok"):
        return r
    with lock:
        clear_officials()                           # every phone, the timing desk ones too
        regulars.clear()
        PINS["master"] = ""
        NET["ssid"] = NET["pass"] = ""
        BRAND["club"] = BRAND["event"] = ""
        try:
            os.remove(LOGO_FILE)
        except OSError:
            pass
        S["last_test"] = None
        S["backup"] = None
        SETUP["done"] = False
        MODE["v"] = None                             # the next hirer picks Basic or Full
        OWNER["open_until"] = 0.0                    # locked again for the hirer
        moved = 0
        if d.get("archive", True):                   # earlier hires' saved events: out of the list, still on the kit
            dest = os.path.join(DATA, "hire_archive", datetime.now().strftime("%Y-%m-%d %H%M%S"))
            try:
                for e in os.listdir(EVENTS_DIR):
                    os.makedirs(dest, exist_ok=True)
                    shutil.move(os.path.join(EVENTS_DIR, e), os.path.join(dest, e))
                    moved += 1
            except OSError:
                pass
        save_settings()
    note("Hire-out reset: kit cleared for the next hirer%s" % (" (%d saved events moved to hire_archive)" % moved if moved else ""))
    return "ok"


# ---------------- location, venue, weather and tides ----------------
# Where is the kit? A USB GPS (through gpsd) picks the nearest saved venue; without GPS the last venue used
# stays until an official changes it. Weather, swell, water temperature and tides come from Open-Meteo by
# lat/lon (forecast, not measured), cached so they still show offline. GPS also sets the clock offline.
LOC_FILE = os.path.join(DATA, "location.json")
COND_FILE = os.path.join(DATA, "conditions.csv")       # every forecast update today (saved with the event, backed up)
TIDES_FILE = os.path.join(DATA, "tides.csv")           # the tide times around today
WX_URL = os.environ.get("IRB_WX_URL", "https://api.open-meteo.com/v1/forecast")
MARINE_URL = os.environ.get("IRB_MARINE_URL", "https://marine-api.open-meteo.com/v1/marine")
TIDES_URL = os.environ.get("IRB_TIDES_URL", "https://www.worldtides.info/api/v3")
GPSD = os.environ.get("IRB_GPSD", "127.0.0.1:2947")
LOC = {"venues": [], "venue": None, "how": "", "picked": "", "newspot": False, "fix": None,
       "keys": {"worldtides": "", "arcgis": ""}, "gps": {"state": "none"}, "wx": None, "tcache": {}, "tide_calls": 0, "spot": None, "at_spot": False, "msg": "", "wx_msg": "", "gps_msg": "",
       "next_fix": 0.0, "next_wx": 0.0, "wx_for": None, "gps_clock": 0.0}


def loc_load():
    try:
        with open(LOC_FILE) as fh:
            d = json.load(fh)
        for k in ("venues", "venue", "how", "picked", "fix", "wx", "tcache", "tide_calls", "spot", "at_spot"):
            if k in d:
                LOC[k] = d[k]
        LOC["keys"]["worldtides"] = (d.get("keys") or {}).get("worldtides", "")
        LOC["keys"]["arcgis"] = (d.get("keys") or {}).get("arcgis", "")
    except (OSError, ValueError):
        pass


def loc_save():
    try:
        tmp = LOC_FILE + ".tmp"
        with open(tmp, "w") as fh:
            json.dump({k: LOC[k] for k in ("venues", "venue", "how", "picked", "fix", "keys", "wx", "tcache", "tide_calls", "spot", "at_spot")}, fh)
        os.replace(tmp, LOC_FILE)
    except OSError:
        pass


def http_json(url, data=None, timeout=8):
    req = urllib.request.Request(url, data=json.dumps(data).encode() if data is not None else None,
                                 headers={"User-Agent": "IRB-timing-app/" + APP_VERSION, "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode())


def dist_m(a_lat, a_lon, b_lat, b_lon):
    import math
    p1, p2 = math.radians(a_lat), math.radians(b_lat)
    dp, dl = p2 - p1, math.radians(b_lon - a_lon)
    h = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 6371000 * 2 * math.asin(min(1, math.sqrt(h)))


def gps_read():
    """one look at gpsd: fix mode, position, accuracy, satellites and time. No gpsd = no GPS."""
    host, _, port = GPSD.partition(":")
    g = {"state": "none"}
    try:
        with socket.create_connection((host, int(port or 2947)), timeout=2) as sk:
            sk.settimeout(3)
            sk.sendall(b'?WATCH={"enable":true,"json":true}\n')
            buf, end = b"", time.time() + 3
            tpv, sky, seen = None, None, False
            while time.time() < end and not (tpv and sky):
                try:
                    chunk = sk.recv(4096)
                except socket.timeout:
                    break
                if not chunk:
                    break
                buf += chunk
                while b"\n" in buf:
                    line, buf = buf.split(b"\n", 1)
                    try:
                        m = json.loads(line)
                    except ValueError:
                        continue
                    seen = True
                    if m.get("class") == "TPV":
                        tpv = m
                    elif m.get("class") == "SKY":
                        sky = m
            g = {"state": "nofix" if seen else "none"}
            if sky:
                sats = sky.get("satellites") or []
                g["sats"] = sky.get("uSat", sum(1 for x in sats if x.get("used")))
            if tpv and tpv.get("mode", 0) >= 2 and "lat" in tpv:
                g.update(state="3d" if tpv["mode"] >= 3 else "2d", lat=tpv["lat"], lon=tpv["lon"],
                         acc=round(tpv.get("eph") or max(tpv.get("epx", 15), tpv.get("epy", 15))), time=tpv.get("time"))
    except (OSError, ValueError):
        pass
    return g


def get_fix():
    """the kit's position: GPS with a 3D fix, or nothing"""
    g = LOC["gps"]
    if g.get("state") == "3d":
        return {"lat": g["lat"], "lon": g["lon"], "acc": g.get("acc") or 15, "src": "gps", "at": time.time()}
    return None


def venue_by_id(i):
    return next((v for v in LOC["venues"] if v["id"] == i), None)


SPOT_M = 2000


def pick_venue():
    """GPS picks the nearest saved venue in range; a venue chosen by an official today holds; otherwise the last one stays"""
    today = datetime.now().strftime("%Y-%m-%d")
    f = LOC["fix"] if LOC["gps"].get("state") == "3d" else None
    LOC["newspot"] = False
    if LOC["how"] == "manual" and LOC["picked"] == today and venue_by_id(LOC["venue"]):
        return
    if LOC["how"] == "manual":
        LOC["how"] = "last"
    if not f:
        if LOC["how"] == "auto":
            LOC["how"] = "last"
        return
    near = sorted((dist_m(f["lat"], f["lon"], v["lat"], v["lon"]), v["id"], v["name"]) for v in LOC["venues"]
                  if dist_m(f["lat"], f["lon"], v["lat"], v["lon"]) <= v.get("radius", 2000))
    if near:
        if LOC["venue"] != near[0][1] or LOC["how"] != "auto":
            note("Venue: %s (GPS)" % near[0][2])
        LOC.update(venue=near[0][1], how="auto", at_spot=False)
    else:
        LOC["newspot"] = True                  # somewhere not saved yet: offer "Save this spot"
        if LOC["how"] == "auto":
            LOC["how"] = "last"
        # weather and tides for where the kit actually is. The spot only moves when the kit is over 2 km away,
        # so GPS drift and power cycles reuse the same saved tides (tides hardly change within 2 km)
        sp = LOC.get("spot")
        if not sp or dist_m(f["lat"], f["lon"], sp["lat"], sp["lon"]) > SPOT_M:
            LOC["spot"] = {"lat": round(f["lat"], 3), "lon": round(f["lon"], 3)}
        if not LOC.get("at_spot"):
            note("Not at a saved venue – weather and tides for the GPS position")
        LOC["at_spot"] = True


def tide_extremes(times, heights, offset):
    """high and low tides from an hourly sea-level series (parabolic fit around each turning point)"""
    out = []
    for i in range(1, len(heights) - 1):
        a, b, c = heights[i - 1], heights[i], heights[i + 1]
        if None in (a, b, c):
            continue
        if (b > a and b >= c) or (b < a and b <= c):
            den = a - 2 * b + c
            dx = 0.5 * (a - c) / den if den else 0
            t = (datetime.fromisoformat(times[i]) - datetime(1970, 1, 1)).total_seconds() - offset + dx * 3600   # local → UTC
            out.append({"t": int(t * 1000), "type": "High" if b > a else "Low", "h": round(b - 0.25 * (a - c) * dx, 2)})
    return out


def wx_fetch(lat, lon):
    q = "latitude=%.4f&longitude=%.4f&timezone=auto" % (lat, lon)
    w = http_json(WX_URL + "?" + q + "&current=temperature_2m,apparent_temperature,weather_code,wind_speed_10m,wind_direction_10m,wind_gusts_10m,uv_index"
                  "&daily=sunrise,sunset,uv_index_max&forecast_days=1&wind_speed_unit=kmh")
    out = {"at": int(time.time() * 1000), "lat": lat, "lon": lon, "now": {}, "tides": [], "tide_src": ""}
    c = w.get("current") or {}
    out["now"].update(air=c.get("temperature_2m"), feels=c.get("apparent_temperature"), code=c.get("weather_code"),
                      wind=c.get("wind_speed_10m"), wind_dir=c.get("wind_direction_10m"), gust=c.get("wind_gusts_10m"), uv=c.get("uv_index"))
    off = w.get("utc_offset_seconds", 0)
    dl = w.get("daily") or {}
    if dl.get("uv_index_max"):
        out["now"]["uv_max"] = dl["uv_index_max"][0]
    for k in ("sunrise", "sunset"):
        if dl.get(k):
            out["now"][k] = int(((datetime.fromisoformat(dl[k][0]) - datetime(1970, 1, 1)).total_seconds() - off) * 1000)
    try:
        m = http_json(MARINE_URL + "?" + q + "&current=wave_height,wave_direction,wave_period,sea_surface_temperature"
                      "&hourly=sea_level_height_msl&past_days=1&forecast_days=2")
        mc = m.get("current") or {}
        out["now"].update(swell=mc.get("wave_height"), swell_dir=mc.get("wave_direction"), swell_per=mc.get("wave_period"),
                          water=mc.get("sea_surface_temperature"))
        h = m.get("hourly") or {}
        if h.get("sea_level_height_msl"):
            out["tides"] = tide_extremes(h["time"], h["sea_level_height_msl"], m.get("utc_offset_seconds", off))
            out["tide_src"] = "model"
    except Exception:
        out["marine_err"] = True
    if LOC["keys"].get("worldtides"):               # real tide times: a week per venue, kept on the Pi
        t = worldtides(lat, lon)
        if t:
            out.update(tides=t["tides"], tide_src="worldtides", tide_station=t.get("station", ""), tides_until=t["until"])
    return out


def worldtides(lat, lon):
    """WorldTides charges per request and one request covers up to 7 days, so fetch a week for this spot and keep it.
    Ask again only when under 2 days are left (about 1 credit per venue every 5 days). A tide station within 50 km is
    used when there is one (more accurate than the global model); heights are above LAT, like BOM tide tables."""
    key = "%.3f,%.3f" % (lat, lon)
    tc = LOC["tcache"].get(key)
    now_ms = time.time() * 1000
    if tc and tc.get("for_key") == LOC["keys"]["worldtides"][-6:] and tc["until"] - now_ms > 2 * 86400000:
        return tc
    try:
        r = http_json(TIDES_URL + "?extremes&date=today&days=7&datum=LAT&stationDistance=50&lat=%.4f&lon=%.4f&key=%s"
                      % (lat, lon, urllib.parse.quote(LOC["keys"]["worldtides"])))
        LOC["tide_calls"] = LOC.get("tide_calls", 0) + int(r.get("callCount") or 1)
        ex = r.get("extremes") or []
        if ex:
            tc = {"tides": [{"t": int(x["dt"]) * 1000, "type": x.get("type", ""), "h": round(x.get("height", 0), 2)} for x in ex],
                  "until": int(ex[-1]["dt"]) * 1000, "at": time.time(), "station": r.get("station") or "", "for_key": LOC["keys"]["worldtides"][-6:]}
            LOC["tcache"][key] = tc
            if len(LOC["tcache"]) > 20:              # keep the 20 most recent spots
                for k in sorted(LOC["tcache"], key=lambda z: LOC["tcache"][z]["at"])[:-20]:
                    LOC["tcache"].pop(k, None)
            LOC["tide_msg"] = ""
            return tc
        LOC["tide_msg"] = "WorldTides: %s" % (r.get("error") or "no tide times returned")
    except Exception as e:
        LOC["tide_msg"] = "WorldTides didn't answer (%s) – using %s" % (getattr(e, "code", "") or "no internet", "the saved tide times" if tc else "the approximate tide times")
    return tc                                      # whatever we saved last time, even if it's running short


def tide_at(tides, t_ms):
    """tide height and direction at a moment, between the high/low either side (cosine curve)"""
    import math
    tl = sorted(tides or [], key=lambda x: x["t"])
    for a, b in zip(tl, tl[1:]):
        if a["t"] <= t_ms <= b["t"]:
            f = (t_ms - a["t"]) / max(1, b["t"] - a["t"])
            h = (a["h"] + b["h"]) / 2 + (a["h"] - b["h"]) / 2 * math.cos(math.pi * f)
            return {"h": round(h, 2), "state": "rising" if b["type"] == "High" else "falling", "next": b}
    nxt = next((x for x in tl if x["t"] > t_ms), None)       # before the first high/low we know: direction only
    return {"h": None, "state": "rising" if nxt["type"] == "High" else "falling", "next": nxt} if nxt else None


def cond_now(t_ms=None):
    """the conditions for one moment (a race) from the latest forecast – saved with each race"""
    w = LOC["wx"]
    if not w:
        return None
    t_ms = t_ms or int(time.time() * 1000)
    n = w.get("now") or {}
    c = {k: n.get(k) for k in ("air", "wind", "wind_dir", "gust", "swell", "swell_per", "swell_dir", "water", "uv")}
    c.update(venue=w.get("for") if w.get("for") == SPOT_NAME else (venue_by_id(LOC["venue"]) or {}).get("name") or w.get("for") or "", forecast_at=w.get("at"),
             tide_src=w.get("tide_src", ""), tide_station=w.get("tide_station", ""), old=t_ms - (w.get("at") or 0) > 3 * 3600 * 1000)
    td = tide_at(w.get("tides"), t_ms)
    if td:
        c.update(tide_h=td["h"], tide_state=td["state"], next_tide=td["next"])
    return c


def compass_py(d):
    return "" if d is None else ["N", "NNE", "NE", "ENE", "E", "ESE", "SE", "SSE", "S", "SSW", "SW", "WSW", "W", "WNW", "NW", "NNW"][int(round((d % 360) / 22.5)) % 16]


def cond_log(w):
    """append the new forecast to today's conditions log, and rewrite the tide times"""
    c = cond_now()
    if not c:
        return
    nt = c.get("next_tide") or {}
    row = [datetime.now().strftime("%Y-%m-%d %H:%M"), c["venue"], round(w.get("lat", 0), 5), round(w.get("lon", 0), 5),
           c["air"], c["wind"], compass_py(c["wind_dir"]), c["gust"], c["swell"], c["swell_per"], compass_py(c["swell_dir"]), c["water"],
           c.get("tide_h", ""), c.get("tide_state", ""),
           ("%s %s %.2f m" % (nt["type"], datetime.fromtimestamp(nt["t"] / 1000).strftime("%H:%M"), nt["h"])) if nt else "",
           ("WorldTides" + (" – %s" % c["tide_station"] if c.get("tide_station") else "")) if c["tide_src"] == "worldtides" else "Open-Meteo (approximate)",
           c.get("uv") if c.get("uv") is not None else ""]
    if LOC.get("_last_row") == row:            # the same minute and the same numbers: once is enough
        return
    LOC["_last_row"] = row
    try:
        new = not os.path.exists(COND_FILE)
        if not new:                            # a log from before UV was added: add the column to its heading
            with open(COND_FILE, encoding="utf-8") as fh:
                old = fh.read()
            if old and not old.split("\n", 1)[0].endswith(",uv"):
                hd, _, rest = old.partition("\n")
                with open(COND_FILE, "w", encoding="utf-8", newline="") as fh:
                    fh.write(hd.rstrip("\r") + ",uv\r\n" + rest)
        with open(COND_FILE, "a", encoding="utf-8", newline="") as fh:
            wr = csv.writer(fh)
            if new:
                wr.writerow(["time", "venue", "lat", "lon", "air_c", "wind_kmh", "wind_dir", "gust_kmh", "swell_m", "swell_period_s",
                             "swell_dir", "water_c", "tide_m", "tide", "next_tide", "tide_source", "uv"])
            wr.writerow(row)
        with open(TIDES_FILE, "w", encoding="utf-8", newline="") as fh:
            wr = csv.writer(fh)
            wr.writerow(["date", "time", "tide", "height_m", "venue", "source"])
            for x in sorted(w.get("tides") or [], key=lambda z: z["t"]):
                d = datetime.fromtimestamp(x["t"] / 1000)
                wr.writerow([d.strftime("%Y-%m-%d"), d.strftime("%H:%M"), x["type"], x["h"], c["venue"], row[-1]])
    except OSError:
        pass


SPOT_NAME = "Unsaved spot (GPS)"


def wx_point():
    sp = LOC.get("spot")
    if LOC.get("at_spot") and sp and LOC["how"] != "manual":     # GPS says we're at an unsaved spot
        return sp["lat"], sp["lon"], SPOT_NAME
    v = venue_by_id(LOC["venue"])
    if v:
        return v["lat"], v["lon"], v["name"]
    f = LOC["fix"]
    if f and LOC["gps"].get("state") == "3d":
        return f["lat"], f["lon"], ""
    return None


def loc_tick(force=False):
    now = time.time()
    was3d = LOC["gps"].get("state") == "3d"
    LOC["gps"] = gps_read()
    g = LOC["gps"]
    if g.get("state") == "3d" and not was3d:         # the GPS just got its fix (a few minutes after power-up): use it now
        force = True
    if g.get("state") == "3d" and g.get("time") and now - LOC["gps_clock"] > 3600:     # GPS time keeps results right offline
        try:
            gt = (datetime.strptime(g["time"][:19], "%Y-%m-%dT%H:%M:%S") - datetime(1970, 1, 1)).total_seconds()
            if abs(gt - time.time()) > 5:
                LOC["gps_clock"] = now
                if clock_set(gt * 1000) == "ok":
                    note("Clock set from GPS")
            else:
                LOC["gps_clock"] = now
        except ValueError:
            pass
    if force or now >= LOC["next_fix"]:
        LOC["next_fix"] = now + (60 if g.get("state") == "3d" else 300)
        f = get_fix()
        if f:
            LOC["fix"], LOC["msg"] = f, ""
        pick_venue()
        loc_save()
    pt = wx_point()     # the venue, or where the GPS says
    if pt and (force or now >= LOC["next_wx"] or LOC["wx_for"] != pt[:2]):
        LOC["next_wx"], LOC["wx_for"] = now + 20 * 60, pt[:2]
        try:
            w = wx_fetch(pt[0], pt[1])
            w["for"] = pt[2]
            LOC["wx"], LOC["wx_msg"], LOC["wx_ok"] = w, "", True
            loc_save()
            cond_log(w)
        except Exception:
            LOC["next_wx"] = now + (5 * 60 if LOC.get("wx_ok") else 60)   # after power-up: try every minute until internet is up
            LOC["wx_msg"] = "No internet – showing the last weather" if LOC["wx"] else "No internet for weather yet"


LOC_KICK = threading.Event()


def loc_loop():
    while True:
        force = LOC_KICK.is_set()
        LOC_KICK.clear()
        try:
            loc_tick(force)
        except Exception as e:
            LOC["msg"] = "Location error: %s" % e
        LOC_KICK.wait(60)


def board_strip():
    """tide now and UV for the big screens – only what's known; nothing when there's nothing"""
    w = LOC["wx"]
    if not w:
        return None
    out = {}
    td = tide_at(w.get("tides"), int(time.time() * 1000))
    if td:
        out["tide"] = td
    n = w.get("now") or {}
    if n.get("uv") is not None and time.time() * 1000 - (w.get("at") or 0) < 3 * 3600 * 1000 and n["uv"] >= 0.5:
        out["uv"] = n["uv"]
    return out or None


def loc_view():
    v = venue_by_id(LOC["venue"])
    if wx_point() and wx_point()[2] == SPOT_NAME:
        v = {"id": "", "name": SPOT_NAME}
    f = LOC["fix"] if LOC["gps"].get("state") == "3d" else None
    near = sorted(({"id": x["id"], "d": round(dist_m(f["lat"], f["lon"], x["lat"], x["lon"]))} for x in LOC["venues"]), key=lambda z: z["d"]) if f else []
    return {"venue": {"id": v["id"], "name": v["name"]} if v else None, "how": LOC["how"], "newspot": LOC["newspot"],
            "fix": {k: f.get(k) for k in ("lat", "lon", "acc")} if f else None, "near": near, "gps": LOC["gps"], "gps_msg": LOC["gps_msg"],
            "venues": LOC["venues"], "keys": {"worldtides": bool(LOC["keys"].get("worldtides")), "arcgis": bool(LOC["keys"].get("arcgis"))},
            "wx": LOC["wx"], "msg": LOC["msg"], "wx_msg": LOC["wx_msg"],
            "tide_now": tide_at((LOC["wx"] or {}).get("tides"), int(time.time() * 1000)),
            "tide_calls": LOC.get("tide_calls", 0), "tide_msg": LOC.get("tide_msg", "")}


def gps_setup():
    """install gpsd so a USB GPS just works (needs internet once). Debian's gpsd finds USB GPS receivers by itself."""
    cmd = os.environ.get("IRB_GPS_SETUP")
    LOC["gps_msg"] = "Setting up GPS… (needs internet, about a minute)"
    try:
        if cmd:
            r = subprocess.run([cmd], capture_output=True, text=True, timeout=600)
        elif IS_LINUX:
            r = subprocess.run(as_root(["sh", "-c", "DEBIAN_FRONTEND=noninteractive apt-get install -y gpsd gpsd-clients"
                                        " && sed -i 's/^USBAUTO=.*/USBAUTO=\"true\"/' /etc/default/gpsd"
                                        " && systemctl enable --now gpsd.socket && systemctl restart gpsd"]),
                               capture_output=True, text=True, timeout=600)
        else:
            LOC["gps_msg"] = "GPS set-up is for the Raspberry Pi"
            return
        LOC["gps_msg"] = "GPS ready – plug in the USB GPS with a view of the sky" if r.returncode == 0 else \
            "GPS set-up failed – is there internet? " + (r.stderr or r.stdout or "")[-160:].strip()
    except (OSError, subprocess.SubprocessError) as e:
        LOC["gps_msg"] = "GPS set-up failed: %s" % e
    note(LOC["gps_msg"])
    LOC["next_fix"] = 0
    LOC_KICK.set()


# ---------------- venue map: address search (OpenStreetMap Nominatim) and Google Maps links ----------------
# Nominatim's rules (operations.osmfoundation.org/policies/nominatim): at most 1 request a second for the whole app,
# a User-Agent naming the app, cache results, no search-as-you-type. One search per tap, sent by the Pi, cached.
NOMINATIM = os.environ.get("IRB_NOMINATIM") or "https://nominatim.openstreetmap.org"
GEO_UA = "IRB-Timing-Kit/%s (surf lifesaving IRB race timing; +https://github.com/Lifesavingequipment/Official-App)" % APP_VERSION
LINK_HOSTS = ("maps.app.goo.gl", "goo.gl", "g.co", "maps.google.com", "www.google.com", "google.com", "www.google.com.au",
              "google.com.au", "maps.google.com.au") + tuple(x for x in (os.environ.get("IRB_LINK_HOSTS") or "").split(",") if x)
geo_lock = threading.Lock()
GEO = {"last": 0.0, "cache": {}}


def geo_search(q):
    q = re.sub(r"\s+", " ", str(q or "")).strip()[:120]
    if len(q) < 3:
        return {"result": "Type a beach, club or address"}
    key = q.lower()
    if key in GEO["cache"]:
        return {"result": "ok", "places": GEO["cache"][key]}
    with geo_lock:                                   # one request a second for the whole kit
        gap = 1.1 - (time.time() - GEO["last"])
        if gap > 0:
            time.sleep(gap)
        GEO["last"] = time.time()
        try:
            rq = urllib.request.Request(NOMINATIM + "/search?" + urllib.parse.urlencode({"q": q, "format": "jsonv2", "limit": 6}),
                                        headers={"User-Agent": GEO_UA, "Accept-Language": "en"})
            with urllib.request.urlopen(rq, timeout=12) as r:
                got = json.load(r)
        except Exception as e:
            return {"result": "Search needs internet on the Pi (%s)" % str(e)[:80]}
    places = []
    for x in got or []:
        try:
            places.append({"name": str(x.get("display_name") or "")[:160], "lat": round(float(x["lat"]), 6), "lon": round(float(x["lon"]), 6)})
        except (KeyError, TypeError, ValueError):
            pass
    if len(GEO["cache"]) > 200:
        GEO["cache"].clear()
    GEO["cache"][key] = places
    return {"result": "ok", "places": places}


def link_coords(u):
    """latitude/longitude from a Google Maps link: the pin (!3d..!4d..) first, then q=/ll=/query=, then the map centre (@..)"""
    u = urllib.parse.unquote(urllib.parse.unquote(u or ""))
    num = r"(-?\d{1,3}\.\d+)"
    for pat in (r"!3d" + num + r"!4d" + num, r"[?&](?:q|ll|query|destination|center|sll)=(?:loc:)?" + num + r"\s*,\s*\+?" + num,
                r"/search/" + num + r",\s*\+?" + num, r"/place/" + num + r",\s*\+?" + num, r"@" + num + r"," + num):
        m = re.search(pat, u)
        if m:
            lat, lon = float(m.group(1)), float(m.group(2))
            if -90 <= lat <= 90 and -180 <= lon <= 180:
                return round(lat, 6), round(lon, 6)
    return None


def geo_link(text):
    text = str(text or "").strip()[:2000]
    m = re.match(r"^\s*(-?\d{1,2}\.\d+)\s*[, ]\s*(-?\d{1,3}\.\d+)\s*$", text)
    if m:
        return {"result": "ok", "lat": float(m.group(1)), "lon": float(m.group(2))}
    um = re.search(r"https?://\S+", text)
    if not um:
        return {"result": "Paste a Google Maps link, or latitude, longitude"}
    u = um.group(0)
    c = link_coords(u)
    if not c:
        host = (urllib.parse.urlsplit(u).hostname or "").lower()
        if host not in LINK_HOSTS and not host.endswith(".google.com") and not host.endswith(".google.com.au"):
            return {"result": "That isn't a Google Maps link"}
        try:                                         # a short link: follow it to the full one (needs internet on the Pi)
            rq = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0 (Linux; Android 14) IRB-Timing-Kit"})
            with urllib.request.urlopen(rq, timeout=12) as r:
                final = r.geturl()
                page = r.read(300000).decode("utf-8", "ignore") if not link_coords(final) else ""
        except Exception as e:
            return {"result": "Couldn't open the link – the Pi needs internet for short links (%s)" % str(e)[:80]}
        c = link_coords(final) or link_coords(page)
        if not c:
            qm = re.search(r"[?&]q=([^&]+)", urllib.parse.unquote(final))
            if qm:                                   # a link to a named place with no position in it: search the name
                r = geo_search(qm.group(1).replace("+", " "))
                if r.get("places"):
                    p = r["places"][0]
                    return {"result": "ok", "lat": p["lat"], "lon": p["lon"], "name": p["name"]}
            return {"result": "No position in that link – in Google Maps, drop a pin first, then Share › Copy link"}
    return {"result": "ok", "lat": c[0], "lon": c[1]}


def loc_action(d, role):
    if role not in ("master", "admin"):
        return "Only the timing desk or an Admin can do that"
    today = datetime.now().strftime("%Y-%m-%d")
    msg = ""
    with lock:                                     # note() takes the lock too, so it's called after
        if "venue" in d:
            v = venue_by_id(d["venue"])
            if not v:
                return "That venue isn't saved"
            LOC.update(venue=v["id"], how="manual", picked=today, newspot=False, at_spot=False)
            msg = "Venue: %s (chosen)" % v["name"]
        elif d.get("gps"):                         # back to GPS choosing
            LOC.update(how="last", picked="")
        elif d.get("refresh"):
            pass
        elif role != "master":
            return "Only the timing desk can do that"
        elif "save" in d:
            x = d["save"] or {}
            try:
                name = str(x.get("name") or "").strip()[:60]
                lat, lon, rad = float(x["lat"]), float(x["lon"]), int(float(x.get("radius") or 2000))
            except (KeyError, TypeError, ValueError):
                return "Enter a name, latitude and longitude"
            if not name or not (-90 <= lat <= 90 and -180 <= lon <= 180) or not 100 <= rad <= 50000:
                return "Check the name, latitude (−90 to 90), longitude (−180 to 180) and radius (100–50000 m)"
            old = venue_by_id(x.get("id"))
            if old:
                old.update(name=name, lat=lat, lon=lon, radius=rad)
            else:
                LOC["venues"].append({"id": secrets.token_hex(4), "name": name, "lat": lat, "lon": lon, "radius": rad})
                if not LOC["venue"]:
                    LOC.update(venue=LOC["venues"][-1]["id"], how="manual", picked=today)
        elif "here" in d:
            f = LOC["fix"]
            if not f or LOC["gps"].get("state") != "3d":
                return "No GPS position yet – the GPS needs a view of the sky"
            name = str(d.get("here") or "").strip()[:60]
            if not name:
                return "Enter a name"
            LOC["venues"].append({"id": secrets.token_hex(4), "name": name, "lat": round(f["lat"], 6), "lon": round(f["lon"], 6), "radius": 2000})
            nv = LOC["venues"][-1]
            sp = LOC.get("spot")
            if sp and dist_m(nv["lat"], nv["lon"], sp["lat"], sp["lon"]) <= SPOT_M:     # reuse this spot's tides: no extra credit
                tc = LOC["tcache"].get("%.3f,%.3f" % (sp["lat"], sp["lon"]))
                if tc:
                    LOC["tcache"]["%.3f,%.3f" % (nv["lat"], nv["lon"])] = tc
            LOC.update(venue=nv["id"], how="auto", newspot=False, at_spot=False)
            LOC["next_wx"] = 0
            msg = "Venue saved: %s" % name
        elif "delete" in d:
            LOC["venues"] = [v for v in LOC["venues"] if v["id"] != d["delete"]]
            if LOC["venue"] == d["delete"]:
                LOC.update(venue=None, how="")
        elif isinstance(d.get("keys"), dict):
            if d["keys"].get("worldtides") is not None:
                LOC["keys"]["worldtides"] = str(d["keys"]["worldtides"]).strip()[:200]
                LOC["tcache"] = {}                       # a new key: fetch tide times straight away
            if d["keys"].get("arcgis") is not None:      # satellite map pictures (ArcGIS Location Platform, free tier)
                LOC["keys"]["arcgis"] = re.sub(r"\s+", "", str(d["keys"]["arcgis"]))[:400]
        elif d.get("gps_setup"):
            threading.Thread(target=gps_setup, daemon=True).start()
            return "ok"
        else:
            return "Nothing to do"
        LOC["next_fix"] = LOC["next_wx"] = 0
        loc_save()
    if msg:
        note(msg)
    LOC_KICK.set()
    return "ok"


def update_view():
    b = backups()
    prev = re.search(r"_v([\d.]+?)(?:\.py)?$", b[0]) if b else None
    return {"current": APP_VERSION, "latest": UPD["latest"], "notes": UPD["notes"], "checked": UPD["checked"],
            "msg": UPD["msg"], "newer": bool(UPD["latest"]) and vtuple(UPD["latest"]) > vtuple(APP_VERSION),
            "prev": (prev.group(1) if prev else ("earlier" if b else None))}


# ---------------- hire kits: owner lock, branding, events, packs ----------------
OWNER_MSG = "Locked by the owner – unlock with the owner PIN (System › Kit owner › Owner and hire)"


def owner_ok():
    return not OWNER["pin"] or time.time() < OWNER["open_until"]


def owner_action(d):
    if "pin" in d:                                   # unlock for 20 minutes
        if OWNER["pin"] and str(d["pin"]) == OWNER["pin"]:
            OWNER["open_until"] = time.time() + 20 * 60
            return "ok"
        time.sleep(1)
        return "Wrong owner PIN"
    if d.get("lock"):
        OWNER["open_until"] = 0.0
        return "ok"
    if "set_pin" in d:
        if not owner_ok():
            return OWNER_MSG
        v = str(d["set_pin"]).strip()
        if v and not re.match(r"^\d{4,8}$", v):
            return "Use 4 to 8 digits, or leave empty to turn the lock off"
        OWNER["pin"] = v
        OWNER["open_until"] = time.time() + 20 * 60 if v else 0.0
        save_settings()
        return "ok"
    if "kit" in d:
        if not owner_ok():
            return OWNER_MSG
        KIT["text"] = str(d["kit"]).strip()[:2000] or DEFAULT_KIT
        save_settings()
        return "ok"
    return "not allowed"


def brand_action(d):
    if "logo" in d:
        v = str(d["logo"] or "")
        if not v:
            try:
                os.remove(LOGO_FILE)
            except OSError:
                pass
            return "ok"
        m = re.match(r"^data:image/png;base64,([A-Za-z0-9+/=]+)$", v)
        if not m or len(v) > 400000:
            return "Use a smaller picture (PNG or JPG)"
        os.makedirs(DATA, exist_ok=True)
        with open(LOGO_FILE, "wb") as fh:
            fh.write(base64.b64decode(m.group(1)))
        return "ok"
    for k in BRAND:
        if k in d:
            BRAND[k] = re.sub(r"\s+", " ", str(d[k] or "")).strip()[:40]
    if "setup_done" in d:
        SETUP["done"] = bool(d["setup_done"])
    save_settings()
    return "ok"


# ---------------- Raspberry Pi: home Wi-Fi / timing hotspot switch, safe power off ----------------
WIFI = {"on": False, "mode": "", "name": "", "ip": "", "hotspot": "", "hs_ssid": "", "hs_pass": "", "hs_ip": "",
        "saved": [], "busy": "", "msg": ""}
NMCLI = os.environ.get("IRB_NMCLI") or "nmcli"
# ---- Pi temperature: a sealed box in the sun gets hot. Pi 5 slows itself down from 80 C and hard-limits at 85 C ----
TEMP_FILE = os.environ.get("IRB_TEMP_FILE") or "/sys/class/thermal/thermal_zone0/temp"
TEMP_WARM, TEMP_HOT, TEMP_CRIT = 65.0, 75.0, 80.0
VOLT_FILE = os.environ.get("IRB_VOLT_FILE")      # tests: a stand-in for the Pi 5's own 5 V reading
PITEMP = {"volt": None, "temp": None, "max": None, "max_at": "", "day": "", "throttled": None, "under_volt": None, "hot_since": None}


def pi_temp_read():
    try:
        with open(TEMP_FILE) as fh:
            t = int(fh.read().strip()) / 1000.0
    except (OSError, ValueError):
        return
    now = datetime.now()
    PITEMP["temp"] = round(t, 1)
    day = now.strftime("%Y-%m-%d")
    if PITEMP["day"] != day:
        PITEMP.update(day=day, max=None, max_at="")
    if PITEMP["max"] is None or t > PITEMP["max"]:
        PITEMP["max"], PITEMP["max_at"] = round(t, 1), now.strftime("%H:%M")
    PITEMP["hot_since"] = (PITEMP["hot_since"] or now.strftime("%H:%M")) if t >= TEMP_HOT else None
    try:                                         # the Pi 5 measures its own 5 V supply
        if VOLT_FILE:
            with open(VOLT_FILE) as fh:
                PITEMP["volt"] = round(float(fh.read().strip()), 2)
        elif IS_PI:
            r = subprocess.run(["vcgencmd", "pmic_read_adc", "EXT5V_V"], capture_output=True, text=True, timeout=5)
            m = re.search(r"=\s*([0-9.]+)V", r.stdout)
            if m:
                PITEMP["volt"] = round(float(m.group(1)), 2)
    except (OSError, ValueError, subprocess.SubprocessError):
        pass
    if IS_PI and not os.environ.get("IRB_TEMP_FILE"):
        try:                                     # is it slowing down (heat) or short of power right now?
            r = subprocess.run(["vcgencmd", "get_throttled"], capture_output=True, text=True, timeout=5)
            v = int(r.stdout.strip().split("=")[-1], 16)
            PITEMP["throttled"] = bool(v & 0x4 or v & 0x2 or v & 0x8)
            PITEMP["under_volt"] = bool(v & 0x1)
        except (OSError, ValueError, subprocess.SubprocessError):
            pass


# ---- Pi power: short dips are what switch a Pi off on the beach. Counted from the kernel's own messages,
# kept with the temperatures in a small file so a report made after a power cut still shows what led up to it ----
HEALTH_FILE = os.path.join(DATA, "pi_health.jsonl")
DIPS_FILE = os.environ.get("IRB_DIPS_FILE")        # tests: a stand-in total of "Undervoltage detected!" messages
PREV_FILE = os.environ.get("IRB_PREV_BOOT")         # tests: a stand-in for how the last power-on ended
PWR = {"dips": [], "today": 0, "day": "", "last": "", "total": None, "prev": None, "minute": 0}


def dips_total():
    """how many times the Pi has run short of power since it switched on"""
    if DIPS_FILE:
        try:
            with open(DIPS_FILE) as fh:
                return int(fh.read().strip() or 0)
        except (OSError, ValueError):
            return None
    if not IS_PI or not shutil.which("journalctl"):
        return None
    try:
        r = subprocess.run(["journalctl", "-k", "-b", "-q", "--no-pager", "-o", "cat"], capture_output=True, text=True, timeout=10)
        return r.stdout.count("Undervoltage detected") if r.returncode == 0 else None
    except (OSError, subprocess.SubprocessError):
        return None


def power_sample(sticky_hit):
    now = time.time()
    day = datetime.now().strftime("%Y-%m-%d")
    if PWR["day"] != day:
        PWR.update(day=day, today=0)
    n = dips_total()
    new = 0
    if n is not None:
        if PWR["total"] is not None and n > PWR["total"]:
            new = n - PWR["total"]
        elif PWR["total"] is None and n:
            new = n                                      # dips since switch-on, before the app started
        PWR["total"] = n
    elif sticky_hit:
        new = 1                                          # no kernel log: count what the 10 s check saw
    if new:
        PWR["dips"].append((now, new))
        PWR["today"] += new
        PWR["last"] = datetime.now().strftime("%H:%M")
    PWR["dips"] = [x for x in PWR["dips"] if now - x[0] < 3600]
    return new


def health_write(new):
    rec = {"d": datetime.now().strftime("%Y-%m-%d"), "t": datetime.now().strftime("%H:%M"), "pi_c": PITEMP["temp"],
           "pi_v": PITEMP["volt"], "dips": new, "box_c": S.get("box_temp"), "batt": S.get("batt"),
           "wifi": WIFI.get("name") if WIFI.get("on") else None, "router": NETDOG.get("gw_ok"),
           "box_q": int(time.time() - BOXDOG["rx"]) if BOXDOG["rx"] else None}
    try:
        os.makedirs(DATA, exist_ok=True)
        with open(HEALTH_FILE, "a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec) + "\n")
        if os.path.getsize(HEALTH_FILE) > 1_500_000:     # about a week of minutes
            with open(HEALTH_FILE, encoding="utf-8") as fh:
                keep = fh.readlines()[-10000:]
            with open(HEALTH_FILE, "w", encoding="utf-8") as fh:
                fh.writelines(keep)
    except OSError:
        pass


def prev_boot():
    """how did the last power-on end? A sudden end after power dips is worth saying on the next start"""
    if PREV_FILE:
        try:
            with open(PREV_FILE) as fh:
                return json.load(fh)
        except (OSError, ValueError):
            return None
    if not IS_PI or not shutil.which("journalctl"):
        return None
    try:
        k = subprocess.run(["journalctl", "-k", "-b", "-1", "-q", "--no-pager", "-o", "cat"], capture_output=True, text=True, timeout=20)
        if k.returncode:
            return None
        last = subprocess.run(["journalctl", "-b", "-1", "-n", "40", "-q", "--no-pager", "-o", "short-iso"], capture_output=True, text=True, timeout=20)
        lines = (last.stdout or "").strip().splitlines()
        if not lines:
            return None
        m = re.match(r"(\d{4}-\d\d-\d\d)T(\d\d:\d\d)", lines[-1])
        clean = any(w in ln for ln in lines for w in ("Reached target System Power Off", "Reached target System Reboot",
                                                     "Reached target reboot", "Reached target poweroff", "systemd-shutdown", "Journal stopped"))
        return {"dips": k.stdout.count("Undervoltage detected"), "day": m.group(1) if m else "", "at": m.group(2) if m else "", "clean": clean}
    except (OSError, subprocess.SubprocessError):
        return None


def power_view():
    now = time.time()
    p = PWR["prev"]
    prev = None
    if p and (p.get("dips") or (not p.get("clean") and p.get("day") == datetime.now().strftime("%Y-%m-%d"))):
        prev = {"dips": p.get("dips", 0), "at": p.get("at", ""), "clean": bool(p.get("clean")),
                "today": p.get("day") == datetime.now().strftime("%Y-%m-%d"), "day": p.get("day", "")}
    return {"d10": sum(n for t, n in PWR["dips"] if now - t < 600), "today": PWR["today"], "last": PWR["last"], "prev": prev}


def temp_loop():
    PWR["prev"] = prev_boot()
    while not STOPPING.is_set():
        pi_temp_read()
        stations_read()
        try:
            if time.time() - PWR["minute"] >= (int(os.environ.get("IRB_HEALTH_EVERY", "60"))):
                PWR["minute"] = time.time()
                try:
                    net_dog()
                except Exception as e:
                    note("Wi-Fi check: %s" % str(e)[:80])
                health_write(power_sample(PWR.pop("seen", False) or bool(PITEMP["under_volt"])))
            elif PITEMP["under_volt"]:
                PWR["seen"] = True
        except Exception:
            pass
        time.sleep(float(os.environ.get("IRB_TEMP_EVERY", "10")))


BATTLOG = {"day": "", "start": None, "samples": []}     # (time, volts) through the day, for "used today" and "hours left"


def batt_log(v):
    if not isinstance(v, (int, float)) or v < 5:
        return
    now, day = time.time(), datetime.now().strftime("%Y-%m-%d")
    if BATTLOG["day"] != day:
        BATTLOG.update(day=day, start=(now, v), samples=[])
    sm = BATTLOG["samples"]
    if not sm or now - sm[-1][0] >= 300:                  # one sample every 5 minutes is plenty
        sm.append((now, v))
        del sm[:-200]


LFP = [(13.6, 100), (13.4, 99), (13.3, 90), (13.2, 70), (13.1, 40), (13.0, 30), (12.9, 20), (12.8, 17), (12.5, 14), (12.0, 9), (11.0, 3), (10.0, 0)]


def batt_pct(v):
    if v >= LFP[0][0]:
        return 100
    for (a, pa), (b, pb) in zip(LFP, LFP[1:]):
        if v >= b:
            return round(pb + (v - b) / (a - b) * (pa - pb))
    return 0


def batt_usage():
    st0, v = BATTLOG["start"], S["batt"]
    if not st0 or v is None or BATTLOG["day"] != datetime.now().strftime("%Y-%m-%d"):
        return None
    out = {"start_v": st0[1], "start_at": datetime.fromtimestamp(st0[0]).strftime("%H:%M"),
           "start_pct": batt_pct(st0[1]), "pct": batt_pct(v), "hours_left": None, "per_hour": None}
    # rough rate from the last 2 hours of samples (at least 45 minutes' worth)
    now = time.time()
    sm = [x for x in BATTLOG["samples"] if now - x[0] <= 7200] or BATTLOG["samples"][-1:]
    if sm and now - sm[0][0] >= 2700:
        used = batt_pct(sm[0][1]) - out["pct"]
        hrs = (now - sm[0][0]) / 3600
        if used > 0:
            rate = used / hrs
            out["per_hour"] = round(rate)
            out["hours_left"] = round(max(0, out["pct"] - 10) / rate, 1)     # down to a 10 % reserve
    return out


SEEN = {}                     # phone / laptop address -> last time it asked for the app's state


def app_devices():
    now = time.time()
    for k in [k for k, t in SEEN.items() if now - t > 600]:
        SEEN.pop(k, None)
    return sum(1 for t in SEEN.values() if now - t <= 60)


STATIONS = {"n": None}        # phones joined to the Pi's hotspot (Wi-Fi level)
STATIONS_FILE = os.environ.get("IRB_STATIONS_FILE")


def stations_read():
    try:
        if STATIONS_FILE:
            with open(STATIONS_FILE) as fh:
                STATIONS["n"] = int(fh.read().strip())
            return
        if not IS_LINUX or not shutil.which("iw"):
            return
        dev = INET.get("hs_dev") or ("wlan0" if WIFI.get("mode") == "hotspot" else "")
        if not dev:
            STATIONS["n"] = None
            return
        r = subprocess.run(["iw", "dev", dev, "station", "dump"], capture_output=True, text=True, timeout=5)
        STATIONS["n"] = r.stdout.count("Station ") if r.returncode == 0 else None
    except (OSError, ValueError, subprocess.SubprocessError):
        pass


def clock_set(ms):
    """set the Pi's clock from an official's phone (phones get the time from the mobile network)"""
    try:
        sec = int(ms) / 1000
        if not 1.7e9 < sec < 4.1e9:
            raise ValueError
    except (TypeError, ValueError):
        return "That time doesn't look right"
    cmd = os.environ.get("IRB_DATE")
    try:
        if cmd:
            subprocess.run([cmd, "@%d" % sec], timeout=10, check=True)
        elif IS_LINUX:
            subprocess.run(as_root(["date", "-s", "@%d" % sec]), capture_output=True, timeout=10, check=True)
            subprocess.run(as_root(["hwclock", "--systohc"]), capture_output=True, timeout=10)   # save to the RTC (if fitted)
        else:
            return "Set the Pi's clock in its own settings"
    except (OSError, subprocess.SubprocessError):
        return "Couldn't set the Pi's clock"
    with lock:
        if ser:
            try:
                ser.write(("clock %s\r\n" % datetime.now().strftime("%Y %m %d %H %M %S")).encode())
            except (serial.SerialException, OSError):
                pass
    note("Pi clock set from a phone: " + datetime.now().strftime("%Y-%m-%d %H:%M:%S"))
    return "ok"


def storage_view():
    try:
        u = shutil.disk_usage(DATA)
        return {"free_gb": round(u.free / 1e9, 1), "total_gb": round(u.total / 1e9, 1)}
    except OSError:
        return None


def pi_temp_view():
    t = PITEMP["temp"]
    if t is None:
        return None
    lvl = "crit" if t >= TEMP_CRIT or PITEMP["throttled"] else "hot" if t >= TEMP_HOT else "warm" if t >= TEMP_WARM else "ok"
    return {"temp": t, "volt": PITEMP["volt"], "max": PITEMP["max"], "max_at": PITEMP["max_at"], "level": lvl, "since": PITEMP["hot_since"],
            "throttled": PITEMP["throttled"], "under_volt": PITEMP["under_volt"], "hot": TEMP_HOT, "crit": TEMP_CRIT}
POWER = os.environ.get("IRB_POWER")          # tests: a stand-in for systemctl
IS_LINUX = sys.platform.startswith("linux")
try:
    with open("/proc/device-tree/model") as _f:
        IS_PI = "Raspberry Pi" in _f.read()
except OSError:
    IS_PI = False


def as_root(args, test=False):
    # Raspberry Pi OS lets its first user use sudo without a password; -n never waits for one
    if test or os.name == "nt" or (hasattr(os, "geteuid") and os.geteuid() == 0) or not shutil.which("sudo"):
        return args
    return ["sudo", "-n"] + args


def nm(args, timeout=15):
    test = bool(os.environ.get("IRB_NMCLI"))
    if not test and args and args[0] in ("-t", "-g"):      # reading only: no sudo needed, and nothing in the logs
        try:
            r = subprocess.run([NMCLI] + args, capture_output=True, text=True, timeout=timeout)
            if not r.returncode:
                return 0, r.stdout or "", (r.stderr or "").strip()
        except (OSError, subprocess.SubprocessError):
            pass
    r = subprocess.run(as_root([NMCLI] + args, test), capture_output=True, text=True, timeout=timeout)
    if r.returncode and "password" in (r.stderr or "") and not test:      # no sudo: try as this user
        r = subprocess.run([NMCLI] + args, capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout or "", (r.stderr or "").strip()


def nm_fields(line):
    return [x.replace("\\:", ":") for x in re.split(r"(?<!\\):", line)]


INET = {"two": False, "dev": "", "hs_dev": "", "state": "", "name": "", "ip": "", "net": "", "saved": [],
        "scan": [], "scanned": 0, "busy": "", "msg": "", "pinned": False}


HS_CACHE = {}          # the hotspot's name and password: read with sudo once, again only after a change


def wifi_refresh():
    if not IS_LINUX or not (os.environ.get("IRB_NMCLI") or shutil.which("nmcli")):
        WIFI["on"] = False
        return
    try:
        rc, out, _ = nm(["-t", "-f", "NAME,TYPE", "connection", "show"])
        if rc:
            WIFI["on"] = False
            return
        wifis = [f[0] for f in map(nm_fields, out.splitlines()) if len(f) >= 2 and f[1] == "802-11-wireless"]
        saved, aps, ssids = [], [], {}
        for n in wifis:
            _, o2, _ = nm(["-g", "802-11-wireless.mode,802-11-wireless.ssid", "connection", "show", n])
            l2 = o2.splitlines() + ["", ""]
            ssids[n] = l2[1].strip() or n
            (aps if l2[0].strip() == "ap" else saved).append(n)
        # Wi-Fi radios: built-in only, or built-in + a USB adapter
        _, out, _ = nm(["-t", "-f", "DEVICE,TYPE,STATE,CONNECTION", "device"])
        devs = [f for f in map(nm_fields, out.splitlines()) if len(f) >= 4 and f[1] == "wifi"]
        on_dev = {f[0]: ("" if f[3] in ("--", "") else f[3]) for f in devs}
        hs = next((c for c in on_dev.values() if c in aps), "") or ("IRB Timing" if "IRB Timing" in aps else (aps[0] if aps else ""))
        if len(devs) >= 2:
            hs_dev = next((d for d, c in on_dev.items() if c == hs), "") or ("wlan0" if "wlan0" in on_dev else devs[0][0])
            usb = next(d for d in on_dev if d != hs_dev)
            name = hs if on_dev.get(hs_dev) == hs else ""
            ip = ""
            if name:
                _, o3, _ = nm(["-g", "IP4.ADDRESS", "device", "show", hs_dev])
                ip = o3.strip().split("|")[0].split("/")[0].strip()
            if hs and not INET["pinned"]:            # the hotspot always lives on the built-in Wi-Fi
                _, o4, _ = nm(["-g", "connection.interface-name", "connection", "show", hs])
                if o4.strip() != hs_dev:
                    nm(["connection", "modify", hs, "connection.interface-name", hs_dev])
                    note("Timing hotspot pinned to the built-in Wi-Fi (%s); the USB Wi-Fi is for internet" % hs_dev)
                INET["pinned"] = True
            st_ = next((f[2] for f in devs if f[0] == usb), "")
            iname = on_dev.get(usb, "")
            iip = ""
            if iname:
                _, o5, _ = nm(["-g", "IP4.ADDRESS", "device", "show", usb])
                iip = o5.strip().split("|")[0].split("/")[0].strip()
            net = ""
            if iname and st_ == "connected":
                _, o6, _ = nm(["networking", "connectivity", "check"], timeout=12)
                net = o6.strip()                   # full / limited / portal / none
            INET.update(two=True, dev=usb, hs_dev=hs_dev, state=st_, name=iname, ip=iip, net=net,
                        saved=[{"name": n, "ssid": ssids[n]} for n in saved][:12])
        else:
            INET.update(two=False, dev="", state="", name="", ip="", net="")
            _, out, _ = nm(["-t", "-f", "NAME,TYPE", "connection", "show", "--active"])
            act = [f[0] for f in map(nm_fields, out.splitlines()) if len(f) >= 2 and f[1] == "802-11-wireless"]
            name = act[0] if act else ""
            ip = ""
            if name:
                _, o3, _ = nm(["-g", "IP4.ADDRESS", "connection", "show", name])
                ip = o3.strip().split("|")[0].split("/")[0].strip()
        ssid = pw = ""
        hs_ip = "10.42.0.1"                        # NetworkManager's own hotspot address, unless one was set
        if hs:
            if HS_CACHE.get("name") != hs or not HS_CACHE.get("out"):
                _, o7, _ = nm(["-s", "-g", "802-11-wireless.ssid,802-11-wireless-security.psk", "connection", "show", hs])
                HS_CACHE.update(name=hs, out=o7)
            lines = HS_CACHE["out"].splitlines() + ["", ""]
            ssid, pw = lines[0].strip(), lines[1].strip()
            _, o8, _ = nm(["-g", "ipv4.addresses", "connection", "show", hs])
            hs_ip = (o8.strip().split(",")[0].split("/")[0].strip() or hs_ip) if re.match(r"^\d", o8.strip()) else hs_ip
        WIFI.update(on=True, mode="hotspot" if name and name == hs else ("wifi" if name else "none"),
                    name=name, ip=ip, hotspot=hs, hs_ssid=ssid or hs, hs_pass=pw, hs_ip=hs_ip, saved=saved[:6])
    except Exception:
        WIFI["on"] = False


def hotspot_action(d):
    if not WIFI["on"] or not WIFI["hotspot"]:
        return "No timing hotspot on the Pi"
    if not owner_ok():
        return OWNER_MSG
    if racing_now():
        return "Change the hotspot between races"
    name = re.sub(r"\s+", " ", str(d.get("name") or "")).strip()
    pw = str(d.get("password") or "")
    if not 1 <= len(name.encode()) <= 32:
        return "The Wi-Fi name must be 1 to 32 characters"
    if pw and not (8 <= len(pw) <= 63 and all(32 <= ord(c) < 127 for c in pw)):
        return "The password must be 8 to 63 letters, numbers or symbols"
    if name == WIFI["hs_ssid"] and not pw:
        return "Nothing changed"
    hs, live = WIFI["hotspot"], WIFI["mode"] == "hotspot"
    args = ["connection", "modify", hs, "802-11-wireless.ssid", name]
    if pw:
        args += ["wifi-sec.key-mgmt", "wpa-psk", "wifi-sec.psk", pw]
    rc, out, err = nm(args)
    if rc:
        return "Couldn't change the hotspot: %s" % (err or out).strip()[:100]
    note("Timing hotspot is now called %s%s" % (name, " (new password)" if pw else ""))
    HS_CACHE.clear()
    def go():
        time.sleep(2)                            # let this answer reach the phone before the hotspot restarts
        if live:
            nm(["connection", "up", hs], timeout=60)
        wifi_refresh()
    threading.Thread(target=go, daemon=True).start()
    return "ok"


def inet_view():
    return {k: INET[k] for k in ("two", "dev", "state", "name", "ip", "net", "saved", "scan", "scanned", "busy", "msg")}


def inet_scan():
    rc, out, err = nm(["-t", "-f", "SSID,SIGNAL,SECURITY", "device", "wifi", "list", "ifname", INET["dev"], "--rescan", "yes"], timeout=40)
    if rc:
        raise RuntimeError((err or out).strip()[:100] or "scan failed")
    best = {}
    for f in map(nm_fields, out.splitlines()):
        if len(f) < 3 or not f[0].strip() or f[0] == WIFI["hs_ssid"]:
            continue
        sig = int(f[1]) if f[1].isdigit() else 0
        if f[0] not in best or sig > best[f[0]]["signal"]:
            best[f[0]] = {"ssid": f[0][:64], "signal": sig, "lock": f[2].strip() not in ("", "--")}
    INET["scan"] = sorted(best.values(), key=lambda x: -x["signal"])[:30]
    INET["scanned"] = time.time()


def inet_action(d):
    if not INET["two"]:
        return "Plug in the USB Wi-Fi adapter first"
    if INET["busy"]:
        return "Busy - wait a moment"
    usb = INET["dev"]
    def run(label, fn):
        def go():
            INET.update(busy=label, msg="")
            try:
                fn()
            except Exception as e:
                INET["msg"] = str(e)[:160]
                note("Internet Wi-Fi: %s" % INET["msg"])
            finally:
                INET["busy"] = ""
                wifi_refresh()
        threading.Thread(target=go, daemon=True).start()
        return "ok"
    if d.get("scan"):
        return run("Looking for Wi-Fi", inet_scan)
    if d.get("forget"):
        n = str(d["forget"])
        if n not in [x["name"] for x in INET["saved"]]:
            return "not allowed"
        def forget():
            nm(["connection", "delete", n])
            INET["msg"] = "Forgot %s" % n
        return run("Forgetting %s" % n, forget)
    if d.get("use"):
        n = str(d["use"])
        if n not in [x["name"] for x in INET["saved"]]:
            return "not allowed"
        def use():
            rc, out, err = nm(["connection", "up", n, "ifname", usb], timeout=60)
            if rc:
                raise RuntimeError("Couldn't join %s - is it in range?" % n)
            INET["msg"] = "Joined %s" % n
            note("Internet Wi-Fi: joined %s" % n)
        return run("Joining %s" % n, use)
    if "join" in d:
        ssid = str(d.get("join") or "").strip()[:64]
        pw = str(d.get("password") or "")
        if not ssid:
            return "Type the Wi-Fi name"
        if pw and not 8 <= len(pw) <= 63:
            return "Wi-Fi passwords are 8 to 63 characters"
        known = next((x["name"] for x in INET["saved"] if x["ssid"] == ssid), "")
        before = set(x["name"] for x in INET["saved"])
        def join():
            if known and not pw:
                rc, out, err = nm(["connection", "up", known, "ifname", usb], timeout=60)
            else:
                if known:                          # new password for a saved network: start that one fresh
                    nm(["connection", "delete", known])
                args = ["device", "wifi", "connect", ssid] + (["password", pw] if pw else []) + ["ifname", usb]
                if d.get("hidden"):
                    args += ["hidden", "yes"]
                rc, out, err = nm(args, timeout=90)
            # the profile NetworkManager made for this network
            _, o, _ = nm(["-t", "-f", "NAME,TYPE", "connection", "show"])
            names = [f[0] for f in map(nm_fields, o.splitlines()) if len(f) >= 2 and f[1] == "802-11-wireless"]
            made = [n for n in names if n not in before and n != WIFI["hotspot"]]
            if rc:
                for n in made:                     # don't keep a profile that never worked
                    nm(["connection", "delete", n])
                e = (err or out).lower().replace(ssid.lower(), "")      # the network's own name can't fool the check
                raise RuntimeError("Couldn't join %s - %s" % (ssid, "is it in range?" if "no network with ssid" in e
                                                               else "check the password" if ("secrets were required" in e or "802-1x" in e or "password" in e)
                                                               else "try again"))
            for n in made or ([known] if known else []):
                nm(["connection", "modify", n, "connection.interface-name", usb, "connection.autoconnect", "yes"])
            INET["msg"] = "Joined %s" % ssid
            note("Internet Wi-Fi: joined %s" % ssid)
        return run("Joining %s" % ssid, join)
    return "not allowed"


WIFI_EVERY = int(os.environ.get("IRB_WIFI_EVERY", "60"))     # changes made in the app are read straight away


def wifi_loop():
    while True:
        if not WIFI["busy"]:
            wifi_refresh()
            if not WIFI["on"] and not os.environ.get("IRB_NMCLI"):
                return                           # not a Pi / no NetworkManager: nothing to watch
        time.sleep(WIFI_EVERY)


NETDOG = {"gw_ok": None, "seen": "", "bad": 0, "retried": False}
PING = os.environ.get("IRB_PING")          # tests: a stand-in for ping


def gw_ok():
    """does the router answer? (None if there's no router route, e.g. on the hotspot)"""
    try:
        if PING:
            return subprocess.run([PING], capture_output=True, timeout=5).returncode == 0
        r = subprocess.run(["ip", "route", "show", "default"], capture_output=True, text=True, timeout=5)
        m = re.search(r"default via (\S+)", r.stdout or "")
        if not m:
            return None
        return subprocess.run(["ping", "-c", "1", "-W", "2", m.group(1)], capture_output=True, timeout=6).returncode == 0
    except (OSError, subprocess.SubprocessError):
        return None


def net_dog():
    """once a minute: on a saved Wi-Fi (not the hotspot), if the Wi-Fi drops or the router stops answering for
    5 minutes (and it did answer before), go back to the timing hotspot so phones can always reach the kit"""
    if not WIFI.get("on") or WIFI.get("busy") or INET.get("two") or not WIFI.get("hotspot"):
        NETDOG.update(gw_ok=None, bad=0)
        return
    mode, name = WIFI.get("mode"), WIFI.get("name")
    if mode == "hotspot":
        NETDOG.update(gw_ok=None, bad=0, seen="", retried=False)
        return
    ok = gw_ok() if mode == "wifi" else None
    NETDOG["gw_ok"] = ok
    if mode == "wifi" and name != NETDOG["seen"]:
        NETDOG.update(seen=name if ok else "", bad=0, retried=False)
    if ok:
        NETDOG.update(seen=name, bad=0, retried=False)
        return
    if mode == "wifi" and NETDOG["seen"] != name:
        return                                     # this router never answered: maybe it just doesn't answer pings
    NETDOG["bad"] += 1
    if racing_now():
        return
    if mode == "wifi" and NETDOG["bad"] == 3 and not NETDOG["retried"]:
        NETDOG["retried"] = True
        note("Wi-Fi %s not answering for 3 minutes - reconnecting" % name)
        nm(["connection", "up", name], timeout=60)
        wifi_refresh()
    elif NETDOG["bad"] >= 5 or (mode == "none" and NETDOG["bad"] >= 3):
        note("%s - back on the timing hotspot so phones can reach the kit" % ("Lost Wi-Fi %s for 5 minutes" % name if mode == "wifi" else "No Wi-Fi for 3 minutes"))
        NETDOG.update(bad=0, seen="", retried=False)
        nm(["connection", "up", WIFI["hotspot"]], timeout=60)
        wifi_refresh()


def racing_now():
    with lock:
        return S["state"] in ("ARMED", "RACING")


def wifi_action(d):
    if not WIFI["on"]:
        return "Only on the Raspberry Pi"
    if racing_now():
        return "Wait until the race is finished"
    if WIFI["busy"]:
        return "Already switching – wait a moment"
    to = d.get("to")
    if to == "hotspot":
        target = WIFI["hotspot"]
        if not target:
            return "No timing hotspot is set up on this Pi"
    elif to == "wifi":
        target = str(d.get("name", ""))
        if target not in WIFI["saved"]:
            return "That Wi-Fi isn't saved on this Pi"
    else:
        return "not allowed"
    if target == WIFI["name"]:
        return "Already on %s" % target
    def go():
        WIFI["busy"], WIFI["msg"] = target, ""
        time.sleep(2)                            # let this answer reach the phone before its Wi-Fi drops
        try:
            rc, out, err = nm(["connection", "up", target], timeout=60)
            if rc:
                note("Couldn't join %s: %s" % (target, (err or out).strip()[:80]))
                WIFI["msg"] = "Couldn't join %s" % target
                if WIFI["hotspot"] and target != WIFI["hotspot"]:
                    nm(["connection", "up", WIFI["hotspot"]], timeout=60)     # never leave the Pi on nothing
                    WIFI["msg"] += " – back on the timing hotspot"
            else:
                note("Wi-Fi: now on %s" % target)
        except Exception as e:
            note("Wi-Fi switch failed: %s" % str(e)[:80])
        finally:
            WIFI["busy"] = ""
            wifi_refresh()
    threading.Thread(target=go, daemon=True).start()
    return "ok"


def power_action(d):
    if not IS_LINUX:
        return "Only on the Raspberry Pi"
    a = d.get("action")
    if a not in ("off", "restart"):
        return "not allowed"
    if racing_now():
        return "Wait until the race is finished"
    if d.get("now") and POWEROFF["phase"] == "sending":
        POWEROFF["skip"] = True                  # "Turn off now": stop waiting for emails
        return "ok"
    if POWEROFF["phase"] == "sending":
        return "ok"
    POWEROFF["action"] = a
    def go():
        if a == "off" and not d.get("now"):
            # the day's results and kit report go first, shown on the countdown
            threading.Thread(target=poweroff_mail, daemon=True).start()
            time.sleep(0.3)
            t0 = time.time()
            while POWEROFF["phase"] != "off" and not POWEROFF["skip"] and time.time() - t0 < 40:
                time.sleep(0.2)
            POWEROFF["phase"] = "off"
        time.sleep(2)                            # let this answer reach the phone first
        note("Powering off" if a == "off" else "Restarting the Pi")
        try:
            subprocess.run(["sync"], timeout=20)                 # everything on the card before the power goes
            args = [POWER, a] if POWER else as_root(["systemctl", "poweroff" if a == "off" else "reboot"])
            r = subprocess.run(args, capture_output=True, text=True, timeout=30)
            if r.returncode:
                note("Couldn't %s: %s" % ("power off" if a == "off" else "restart", (r.stderr or "").strip()[:80]))
        except Exception as e:
            note("Couldn't power off: %s" % str(e)[:80])
    threading.Thread(target=go, daemon=True).start()
    return "ok"


# ---------------- timing box (Pico) updates over its USB cable ----------------
# The new program is sent through MicroPython's raw REPL as main_new.py, checked (size + SHA-256),
# then swapped in with the old one kept as main_old.py. If the new one doesn't say hello within
# 25 s, the old one is put back by itself.
PICO_UPD = {"busy": "", "msg": "", "prev": "", "job": None, "wait": None}
PICO_FILE_RE = re.compile(rb'"fw": "([^"]+)"')


def app_behind():
    # a newer app is waiting: it goes in first, so the timing box never runs ahead of the app
    return bool(UPD["latest"]) and vtuple(UPD["latest"]) > vtuple(APP_VERSION)


def pico_update_view():
    latest, cur = UPD.get("pico") or "", S["fw"] or ""
    return {"latest": latest, "current": cur, "busy": PICO_UPD["busy"], "msg": PICO_UPD["msg"], "prev": PICO_UPD["prev"],
            "newer": bool(latest) and (not cur or vtuple(latest) > vtuple(cur)), "app_first": UPD["latest"] if app_behind() else ""}


def pico_update_action(d):
    if (d.get("install") or d.get("rollback")) and not owner_ok():
        return OWNER_MSG
    if racing_now():
        return "Not during a race - update between races or after racing"
    if PICO_UPD["busy"] or PICO_UPD["job"] or PICO_UPD["wait"]:
        return "Already updating the timing box"
    with lock:
        connected = bool(ser)
    if not connected:
        return "Timing box not connected"
    if d.get("rollback"):
        if not PICO_UPD["prev"]:
            return "No earlier timing box program to go back to"
        PICO_UPD.update(msg="", busy="Starting", job=("rollback", None, PICO_UPD["prev"]))
        return "ok"
    if not d.get("install"):
        return "not allowed"
    if app_behind():
        return "Update the app to v%s first (Timing app, just above), then the timing box" % UPD["latest"]
    def get():
        PICO_UPD.update(busy="Downloading", msg="")
        try:
            update_check()
            if UPD["msg"]:
                raise RuntimeError(UPD["msg"])
            if app_behind():
                raise RuntimeError("a newer app (v%s) came out - update the app first" % UPD["latest"])
            code = fetch_url("main.py", timeout=30)
            m = PICO_FILE_RE.search(code)
            if not m or m.group(1).decode() != UPD["pico"]:
                raise RuntimeError("The download doesn't match v%s - try again in a minute" % UPD["pico"])
            if UPD["pico_sha"] and hashlib.sha256(code).hexdigest() != UPD["pico_sha"]:
                raise RuntimeError("The download was damaged - try again")
            compile(code, "main.py", "exec")
            PICO_UPD.update(busy="Starting", job=("install", code, UPD["pico"]))
        except Exception as e:
            PICO_UPD.update(busy="", msg="Timing box not updated: %s" % str(e)[:160])
    threading.Thread(target=get, daemon=True).start()
    return "ok"


def rx_until(s, done, timeout):
    data, end = b"", time.time() + timeout
    while time.time() < end:
        c = s.read(256)
        if c:
            data += c
            if done(data):
                return data
    raise RuntimeError("the timing box stopped answering")


def raw_enter(s):
    s.write(b"\r\x03")              # stop main.py
    time.sleep(0.1)
    s.write(b"\x03")
    time.sleep(0.4)
    s.reset_input_buffer()
    s.write(b"\r\x01")              # raw REPL: no echo, Ctrl-D runs what was sent
    rx_until(s, lambda d: d.endswith(b"raw REPL; CTRL-B to exit\r\n>"), 5)


def raw_exec(s, code, timeout=15):
    b = code.encode()
    for i in range(0, len(b), 256):     # small pieces with a breath between, like mpremote
        s.write(b[i:i + 256])
        time.sleep(0.01)
    s.write(b"\x04")
    r = rx_until(s, lambda d: d.count(b"\x04") >= 2 and d.endswith(b">"), timeout)
    if not r.startswith(b"OK"):
        raise RuntimeError("the timing box didn't take the program")
    out, err = r[2:].split(b"\x04")[:2]
    if err.strip():
        raise RuntimeError(err.decode("utf-8", "ignore").strip().splitlines()[-1][:120])
    return out.decode("utf-8", "ignore").strip()


def raw_reboot(s):
    s.write(b"\x02")                # back to the normal prompt...
    time.sleep(0.3)
    s.write(b"\x04")                # ...and a soft reboot, which runs main.py


PICO_HASH = """import hashlib
h=hashlib.sha256()
f=open('main_new.py','rb')
while 1:
 d=f.read(512)
 if not d:
  break
 h.update(d)
f.close()
print(binascii.hexlify(h.digest()).decode())"""
PICO_SWAP = """try:
 os.remove('main_old.py')
except OSError:
 pass
try:
 os.rename('main.py','main_old.py')
except OSError:
 pass
os.rename('main_new.py','main.py')"""
PICO_BACK = """import os
os.stat('main_old.py')
try:
 os.remove('main_bad.py')
except OSError:
 pass
os.rename('main.py','main_bad.py')
os.rename('main_old.py','main.py')"""


def pico_flash(s, job):
    kind, code, ver = job
    old = S["fw"] or ""
    entered = False
    try:
        PICO_UPD["busy"] = "Stopping the timing program"
        raw_enter(s)
        entered = True
        if kind == "install":
            raw_exec(s, "import os, binascii\nf=open('main_new.py','wb')\nw=f.write\nb=binascii.a2b_base64")
            step = 768
            for i in range(0, len(code), step):
                PICO_UPD["busy"] = "Sending %d%%" % (100 * i // len(code))
                raw_exec(s, "w(b('%s'))" % base64.b64encode(code[i:i + step]).decode())
            raw_exec(s, "f.close()")
            PICO_UPD["busy"] = "Checking"
            if raw_exec(s, "print(os.stat('main_new.py')[6])") != str(len(code)):
                raise RuntimeError("the program arrived incomplete")
            try:
                h = raw_exec(s, PICO_HASH)
            except RuntimeError:
                h = ""                   # no hashlib on this firmware: the size check stands
            if h and h != hashlib.sha256(code).hexdigest():
                raise RuntimeError("the program arrived damaged")
            raw_exec(s, PICO_SWAP)
            note("Timing box: v%s copied in - restarting" % ver)
        else:
            raw_exec(s, PICO_BACK)
            note("Timing box: going back to v%s - restarting" % ver)
        with lock:
            S["fw"] = None
        PICO_UPD.update(busy="Restarting", wait=(kind, ver, old, time.time() + 25))
        raw_reboot(s)
    except Exception as e:
        PICO_UPD.update(busy="", msg="Timing box not %s: %s. It's still on v%s." % (
            "updated" if kind == "install" else "changed", str(e)[:120], old or "?"))
        note(PICO_UPD["msg"])
        if entered:
            try:
                raw_exec(s, "import os\ntry:\n os.remove('main_new.py')\nexcept OSError:\n pass", timeout=5)
            except Exception:
                pass
        try:
            raw_reboot(s)                # back to the program it already had
        except Exception:
            pass
        if isinstance(e, (serial.SerialException, OSError)):
            raise


def pico_wait_check():
    # after the restart: did the timing program come back on the expected version?
    w = PICO_UPD["wait"]
    if not w:
        return
    kind, ver, old, deadline = w
    if S["fw"] and S["fw"] == ver:
        PICO_UPD.update(wait=None, busy="", msg="")
        PICO_UPD["prev"] = old if kind == "install" and old and old != ver else ""
        save_settings()
        note("Timing box now on v%s" % ver)
        failed = PICO_UPD.pop("failed", "")
        PICO_UPD["msg"] = ("Timing box updated to v%s" % ver if kind == "install" else
                           "v%s didn't start, so the timing box is back on v%s" % (failed, ver) if failed else
                           "Timing box back on v%s" % ver)
    elif time.time() > deadline:
        PICO_UPD["wait"] = None
        if kind == "install" and old:
            PICO_UPD.update(busy="Going back", msg="v%s didn't start - putting v%s back" % (ver, old),
                            job=("rollback", None, old), failed=ver)
            note(PICO_UPD["msg"])
        else:
            PICO_UPD.update(busy="", msg="The timing box didn't restart - unplug its USB cable, wait 3 seconds and plug it back in")
            note(PICO_UPD["msg"])


def zip_bytes(files, extra=None):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        for f in files:
            if os.path.isfile(f):
                z.write(f, os.path.basename(f))
        for name, text in (extra or {}).items():
            z.writestr(name, text)
    return buf.getvalue()


def event_pack(name):
    # one saved event (or today's, name "") as a zip the hirer takes home
    if name:
        if name not in past_events():
            return None
        folder = os.path.join(EVENTS_DIR, name)
        return zip_bytes(sorted(glob.glob(os.path.join(folder, "*"))))
    with lock:
        csv_text = history_csv() if history else ""
    return zip_bytes([HIST_FILE, FLAGS_FILE, PROGRAM_FILE, COND_FILE, TIDES_FILE], {"results.csv": csv_text} if csv_text else None)


def diagnostics():
    # everything needed to work out a problem, with passwords and PINs left out
    with lock:
        try:
            with open(SETTINGS_FILE, encoding="utf-8") as fh:
                s = json.load(fh)
        except (OSError, ValueError):
            s = {}
        for k in ("master_pin", "owner_pin", "upd_key"):
            if s.get(k):
                s[k] = "(set)"
        if isinstance(s.get("report"), dict):
            for k in ("pw", "key"):
                if s["report"].get(k):
                    s["report"][k] = "(set)"
        for k in ("officials", "regulars", "coaches", "club_codes"):     # names and club codes stay on the kit
            if s.get(k):
                s[k] = "(%d)" % len(s[k])
        s.pop("heat", None)
        hist = []
        try:
            with open(HIST_FILE, encoding="utf-8") as fh:
                for ln in fh:
                    try:
                        h = json.loads(ln)
                    except ValueError:
                        continue
                    if isinstance(h.get("heat"), dict):
                        h["heat"] = {k: v for k, v in h["heat"].items() if k not in ("crews", "members", "athletes", "checks")}
                    hist.append(json.dumps(h))
        except OSError:
            pass
        if isinstance(s.get("net"), dict) and s["net"].get("pass"):
            s["net"]["pass"] = "(set)"
        info = ["IRB timing problem report", "Made: %s" % datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                "App: v%s   Pico program: v%s   Python %s   %s" % (APP_VERSION, S["fw"], platform.python_version(), platform.platform()),
                "Pico: %s on %s   state %s   race %s   lanes %s   faults %s" % ("connected" if S["connected"] else "NOT connected", S["port"],
                                                                              S["state"], S["race"], S["lanes"], S["faults"]),
                "Battery: %s V   App address: %s" % (S["batt"], app_url()),
                "Update: %s" % json.dumps(update_view()), "Officials: %d   Requests: %d" % (len(officials), len(requests_)),
                power_summary(),
                "", "Recent messages:"] + ["  ".join(str(x) for x in (m if isinstance(m, (list, tuple)) else [m])) for m in list(messages)]
    logs = sorted(glob.glob(os.path.join(DATA, "pico_log_*.txt")))[-3:]
    extra = {"report.txt": "\n".join(info), "settings.json": json.dumps(s, indent=1), "history.jsonl": "\n".join(hist[-400:])}
    h = health_table()
    if h:
        extra["pi_health.txt"] = h
    if IS_LINUX and shutil.which("journalctl"):
        for name, args in (("pi_restarts.txt", ["journalctl", "--list-boots", "--no-pager"]),
                           ("app_log_before_restart.txt", ["journalctl", "-b", "-1", "-u", "irb-timing", "-n", "4000", "--no-pager"]),
                           ("pi_warnings_before_restart.txt", ["journalctl", "-b", "-1", "-p", "warning", "--since", "-2days", "-n", "20000", "--no-pager"]),
                           ("pi_warnings_now.txt", ["journalctl", "-b", "-p", "warning", "-n", "20000", "--no-pager"]),
                           ("wifi_log.txt", ["journalctl", "-u", "NetworkManager", "--since", "-2days", "-n", "20000", "--no-pager"]),
                           ("app_log_now.txt", ["journalctl", "-b", "-u", "irb-timing", "-n", "4000", "--no-pager"])):
            try:
                r = subprocess.run(args, capture_output=True, text=True, timeout=20)
                out = r.stdout or r.stderr
                if name.startswith("app_log"):
                    out = log_clean(out)
                elif name.startswith("pi_warnings") or name == "wifi_log.txt":
                    out = "\n".join(ln for ln in out.splitlines() if not NOISE.search(ln))[-150000:]
                extra[name] = out[-200000:]
            except (OSError, subprocess.SubprocessError):
                pass
        if IS_PI:
            try:
                extra["pi_power.txt"] = subprocess.run(["vcgencmd", "get_throttled"], capture_output=True, text=True, timeout=5).stdout
            except (OSError, subprocess.SubprocessError):
                pass
    return zip_bytes([FLAGS_FILE] + logs, extra)


LOG_NOISE = re.compile(r"\bsudo\[\d+\]|pam_unix\(sudo|COMMAND=|session (opened|closed) for user root")


def log_clean(text, keep=300):
    """the app's log without the sudo housekeeping lines (they once filled the whole report)"""
    lines = [ln for ln in text.splitlines() if not LOG_NOISE.search(ln)]
    return "\n".join(lines[-keep:]) + ("\n" if lines else "")


def power_summary():
    t, pv = PITEMP, power_view()
    out = "Pi: %s °C (hottest today %s °C at %s)   5 V supply: %s V   power dips: %d in the last 10 min, %d today%s" % (
        t["temp"], t["max"], t["max_at"] or "-", t["volt"], pv["d10"], pv["today"], (" (last %s)" % pv["last"]) if pv["last"] else "")
    p = PWR["prev"]
    if p:
        out += "\nLast power-on ended %s %s – %s, %d power dips before that" % (
            p.get("day", ""), p.get("at", ""), "shut down properly" if p.get("clean") else "SUDDENLY (power lost)", p.get("dips", 0))
    return out


NOISE = re.compile(r"bgscan simple: Failed to enable signal strength monitoring|sudo\[\d+\]|pam_unix\(sudo|brcmf_cfg80211_set_power_mgmt")


def health_table(days=2):
    """the last couple of days of Pi temperature, power and battery, one line a minute"""
    try:
        with open(HEALTH_FILE, encoding="utf-8") as fh:
            rows = fh.readlines()[-3000:]
    except OSError:
        return ""
    keep = {(datetime.now() - timedelta(days=i)).strftime("%Y-%m-%d") for i in range(days)}
    out = ["Pi health, one line a minute (a gap means the Pi was off)", "",
           "%-10s %-5s %6s %7s %6s %6s %8s %7s  %s" % ("date", "time", "pi °C", "5 V", "dips", "box °C", "battery", "box q s", "Wi-Fi (router answers?)")]
    f = lambda v, fmt: (fmt % v) if isinstance(v, (int, float)) else "-"
    for ln in rows:
        try:
            r = json.loads(ln)
        except ValueError:
            continue
        if r.get("d") not in keep:
            continue
        w = r.get("wifi")
        wtxt = "-" if w is None else (w or "(none)") + ("" if r.get("router") is None else " (yes)" if r.get("router") else " (NO)")
        out.append("%-10s %-5s %6s %7s %6s %6s %8s %7s  %s" % (r.get("d"), r.get("t"), f(r.get("pi_c"), "%.1f"), f(r.get("pi_v"), "%.2f"),
                                                            r.get("dips") or "", f(r.get("box_c"), "%.1f"), f(r.get("batt"), "%.2f"),
                                                            f(r.get("box_q"), "%d"), wtxt))
    return "\n".join(out) + "\n" if len(out) > 3 else ""


# ---------- problem reports: emailed to the kit owner from the kit's own Gmail; queued until there's internet ----------
EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")


class MailFail(Exception):
    """every way of reaching Gmail failed; .tries says how each one went"""
    def __init__(self, tries):
        super().__init__("; ".join("%s: %s" % t[:2] for t in tries))
        self.tries = tries


def mail_routes():
    """Gmail takes mail on 465 (secure from the start) and 587 (made secure after connecting).
    Some networks block one but not the other, so try both, the one that worked last time first."""
    spec = os.environ.get("IRB_SMTP")
    if spec:
        out = []
        for part in spec.split(","):
            bits = part.strip().split(":")
            mode = bits[2] if len(bits) > 2 else ("plain" if os.environ.get("IRB_SMTP_PLAIN") else "ssl")
            out.append((bits[0], int(bits[1]), mode))
    else:
        out = [("smtp.gmail.com", 465, "ssl"), ("smtp.gmail.com", 587, "starttls")]
    good = REPORT.get("route")
    out.sort(key=lambda r: 0 if "%s:%d" % r[:2] == good else 1)
    return out


def mail_step(e):
    """a plain word for where the connection to Gmail broke"""
    import ssl
    if isinstance(e, socket.gaierror):
        return "no internet"
    if isinstance(e, ssl.SSLCertVerificationError):
        return "certificate refused (clock wrong?)"
    if isinstance(e, ssl.SSLError):
        return "secure link failed"
    if isinstance(e, (smtplib.SMTPServerDisconnected, ConnectionResetError, ConnectionAbortedError, BrokenPipeError)):
        return "hung up"
    if isinstance(e, ConnectionRefusedError):
        return "refused"
    if isinstance(e, (socket.timeout, TimeoutError)):
        return "timed out"
    if isinstance(e, OSError) and getattr(e, "errno", None) in (101, 113):
        return "no internet"
    return type(e).__name__


def smtp_send(subject, body, attach=None, fname=None):
    msg = EmailMessage()
    msg["Subject"], msg["From"], msg["To"] = subject, REPORT["from"], REPORT["to"]
    msg.set_content(body)
    if attach:
        msg.add_attachment(attach, maintype="application", subtype="zip", filename=fname)
    tries = []
    for host, port, mode in mail_routes():
        try:
            if mode == "ssl":
                sm = smtplib.SMTP_SSL(host, port, timeout=20)
            else:
                sm = smtplib.SMTP(host, port, timeout=20)
            with sm:
                if mode == "starttls":
                    sm.ehlo(); sm.starttls(); sm.ehlo()
                sm.login(REPORT["from"], REPORT["pw"])
                sm.send_message(msg)
        except smtplib.SMTPAuthenticationError:
            raise
        except Exception as e:
            tries.append((str(port), mail_step(e), e))
            continue
        route = "%s:%d" % (host, port)
        if REPORT.get("route") != route or REPORT.get("err"):
            REPORT["route"], REPORT["err"] = route, ""
            save_settings()
        return port
    REPORT["err"] = mail_problem(tries) + " (%s)" % datetime.now().strftime("%d %b %H:%M")
    raise MailFail(tries)


def mail_problem(tries):
    steps = [t[1] for t in tries]
    detail = " · ".join("port %s %s" % t[:2] for t in tries)
    if steps and all(x == "no internet" for x in steps):
        return "The kit has no internet right now – reports wait and send later"
    if any("clock" in x for x in steps):
        return "Gmail's secure link was refused – the kit's clock may be wrong (%s)" % detail
    return "This network is blocking email (%s) – reports wait and send on another network, e.g. a phone hotspot" % detail


def report_ready():
    """somewhere to send to, and a way to send: the web helper, or Gmail with an app password"""
    return bool(REPORT["to"] and (REPORT.get("web") or (REPORT["from"] and REPORT["pw"])))


# ---------- kit email: one budget per kit a day (results first), sent through the web helper or Gmail ----------
MAIL_FILE = os.path.join(DATA, "mail_state.json")
MAIL = {"day": "", "sent": 0, "fb_now": 0, "fb_last": 0, "res": {}, "kr": {}, "held": ""}
RESERVE = 10                                   # the last 10 of a kit's day are kept for results and the kit report
FB_NOW = 5                                     # problem reports that go straight away each day; after that, hourly bundles
FB_EVERY = int(os.environ.get("IRB_FB_EVERY", "3600"))


def mail_cap():
    try:
        return max(5, min(100, int(REPORT.get("cap") or 50)))
    except (TypeError, ValueError):
        return 50


def mail_load():
    try:
        with open(MAIL_FILE, encoding="utf-8") as fh:
            m = json.load(fh)
        if isinstance(m, dict):
            MAIL.update({k: m[k] for k in MAIL if k in m})
    except (OSError, ValueError):
        pass


def mail_save():
    try:
        os.makedirs(DATA, exist_ok=True)
        tmp = MAIL_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(MAIL, fh)
        os.replace(tmp, MAIL_FILE)
    except OSError:
        pass


def mail_day():
    day = datetime.now().strftime("%Y-%m-%d")
    if MAIL["day"] != day:
        MAIL.update(day=day, sent=0, fb_now=0, held="")
        for k in ("res", "kr"):                                    # only the last couple of weeks are worth remembering
            MAIL[k] = {d: v for d, v in MAIL[k].items() if d >= (datetime.now() - timedelta(days=21)).strftime("%Y-%m-%d")}
        mail_save()
    return day


def kit_tag():
    return REPORT.get("kit") or BRAND.get("club") or "IRB kit"


class MailHeld(Exception):
    """the shared Gmail account is nearly out of emails for today: this one waits"""


def web_send(subject, body, attach=None, fname=None, kind="feedback"):
    import base64
    payload = {"key": REPORT.get("key", ""), "to": REPORT["to"], "subject": subject, "body": body, "kind": kind, "kit": kit_tag()}
    if attach:
        payload["file"], payload["data"] = fname or "attachment.zip", base64.b64encode(attach).decode()
    rq = urllib.request.Request(REPORT["web"], json.dumps(payload).encode(), method="POST",
                                headers={"Content-Type": "application/json", "User-Agent": "IRB-timing/" + APP_VERSION})
    with urllib.request.urlopen(rq, timeout=25) as r:       # Google answers with a redirect; urllib follows it
        txt = r.read().decode("utf-8", "replace")
    try:
        j = json.loads(txt)
    except ValueError:
        raise RuntimeError("the helper link didn't answer like the IRB helper – check the link and that it's deployed for Anyone")
    if j.get("ok"):
        return j
    if j.get("error") == "held":
        raise MailHeld(j.get("left"))
    raise RuntimeError(str(j.get("error") or "the helper refused it")[:120])


def web_problem(e):
    if isinstance(e, urllib.error.HTTPError):
        return "The email helper answered %d – check the link, and that it's deployed with access for Anyone" % e.code
    if isinstance(e, urllib.error.URLError) and isinstance(getattr(e, "reason", None), socket.gaierror):
        return "The kit has no internet right now – emails wait and send later"
    if isinstance(e, (urllib.error.URLError, socket.timeout, TimeoutError, OSError)):
        return "Couldn't reach the email helper (%s) – emails wait and send later" % (getattr(e, "reason", None) or type(e).__name__)
    return "The email helper said: %s" % str(e)[:140]


def mail_send(subject, body, attach=None, fname=None, kind="feedback"):
    """the web helper first (same route as updates), Gmail's own mail ports as the back-up"""
    werr = None
    if REPORT.get("web"):
        try:
            web_send(subject, body, attach, fname, kind)
            if REPORT.get("err"):
                REPORT["err"] = ""
                save_settings()
            return "web"
        except MailHeld:
            raise
        except Exception as e:
            werr = web_problem(e)
    if REPORT["from"] and REPORT["pw"]:
        try:
            smtp_send(subject, body, attach, fname)
            return "gmail"
        except Exception:
            if werr:
                REPORT["err"] = werr + " · " + (REPORT.get("err") or "")
            raise
    REPORT["err"] = (werr or "No way to send email set up") + " (%s)" % datetime.now().strftime("%d %b %H:%M")
    raise RuntimeError(REPORT["err"])


def report_setup(d):
    """the kit's email: where it goes, the kit's name, how it's sent (web helper and/or Gmail app password), daily limit"""
    to = str(d.get("to", "")).strip()[:120]
    fr = str(d.get("from", "")).strip()[:120]
    pw = re.sub(r"\s+", "", str(d.get("pw", "")))[:64]
    web = str(d.get("web", REPORT.get("web", ""))).strip()[:300]
    key = str(d.get("key", REPORT.get("key", ""))).strip()[:80]
    if not to and not fr and not web:
        REPORT.update({"to": "", "from": "", "pw": "", "last": "", "web": "", "err": ""})
        save_settings()
        return "ok"
    if not EMAIL_RE.match(to):
        return "Enter the email address the kit sends to"
    if web and not re.match(r"^https?://\S+$", web):
        return "The helper link should start with https://script.google.com/"
    if web and len(key) < 8:
        return "Enter the helper key (at least 8 letters) – the same one that's in the helper script"
    if fr and not EMAIL_RE.match(fr):
        return "Enter the kit's Gmail address"
    if fr and not pw and fr == REPORT["from"]:
        pw = REPORT["pw"]
    if fr and not pw and not web:
        return "Enter the app password"
    if not web and not fr:
        return "Add the helper link, or the kit's Gmail and app password"
    try:
        cap = max(5, min(100, int(d.get("cap") or REPORT.get("cap") or 50)))
    except (TypeError, ValueError):
        return "Daily limit: a number from 5 to 100"
    REPORT.update({"to": to, "from": fr, "pw": pw if fr else "", "web": web, "key": key, "cap": cap,
                   "kit": re.sub(r"[\r\n]", " ", str(d.get("kit", REPORT.get("kit", "")))).strip()[:40]})
    save_settings()
    try:
        how = mail_send("%s – test email" % kit_tag(),
                        "Results, kit reports and problem reports from this IRB timing kit (%s) will come to this address.\n\n"
                        "Up to %d emails a day from this kit." % (kit_tag(), REPORT["cap"]), kind="results")
    except smtplib.SMTPAuthenticationError:
        return "Saved, but Gmail didn't accept the login – check the kit's Gmail address and the app password"
    except MailFail as e:
        return "Saved, but the test didn't send. " + (REPORT.get("err") if REPORT.get("web") else mail_problem(e.tries))
    except MailHeld:
        return "Saved, but the kits' Gmail has used today's emails – try again tomorrow"
    except Exception as e:
        return "Saved, but the test didn't send. " + (REPORT.get("err") or type(e).__name__)
    REPORT["last"] = "test sent %s%s" % (datetime.now().strftime("%d %b %H:%M"), " (web helper)" if how == "web" else "")
    REPORT["err"] = ""
    mail_day()
    MAIL["sent"] += 1
    mail_save()
    save_settings()
    report_flush()
    return "ok"


def report_queued():
    try:
        return len(glob.glob(os.path.join(OUTBOX, "*.json")))
    except OSError:
        return 0


def outbox_add(kind, meta, attach=None, replace_key=None):
    """a waiting email. A newer results email (or kit report) for the same day replaces an older waiting one."""
    os.makedirs(OUTBOX, exist_ok=True)
    if replace_key:
        for f in glob.glob(os.path.join(OUTBOX, "*.json")):
            try:
                with open(f, encoding="utf-8") as fh:
                    m = json.load(fh)
            except (OSError, ValueError):
                continue
            if m.get("kind") == kind and m.get("rkey") == replace_key:
                for x in (f, f[:-5] + ".zip"):
                    try:
                        os.remove(x)
                    except OSError:
                        pass
    rid = datetime.now().strftime("%Y%m%d_%H%M%S") + "_" + secrets.token_hex(2)
    meta = dict(meta, kind=kind, rkey=replace_key or "")
    if attach is not None:
        with open(os.path.join(OUTBOX, rid + ".zip"), "wb") as fh:
            fh.write(attach)
    with open(os.path.join(OUTBOX, rid + ".json"), "w", encoding="utf-8") as fh:
        json.dump(meta, fh)
    fb = sorted(f for f in glob.glob(os.path.join(OUTBOX, "*.json")) if outbox_kind(f) == "feedback")
    for old in fb[:-30]:                                         # problem reports: keep the newest 30
        for f in (old, old[:-5] + ".zip"):
            try:
                os.remove(f)
            except OSError:
                pass
    return rid


def outbox_kind(f):
    try:
        with open(f, encoding="utf-8") as fh:
            return json.load(fh).get("kind") or "feedback"
    except (OSError, ValueError):
        return ""


def report_new(who, note):
    meta = {"who": who, "note": note, "at": datetime.now().strftime("%a %d %b %Y %H:%M"), "club": BRAND.get("club", ""),
            "event": BRAND.get("event", ""), "app": APP_VERSION, "fw": S["fw"], "race": S["race"], "mode": MODE["v"]}
    outbox_add("feedback", meta, diagnostics())


def feedback_body(m):
    return "From: %s\nWhen: %s\nClub: %s\nEvent: %s\nMode: %s · race %s · app v%s · timing box v%s\n\nWhat happened:\n%s\n" % (
        m.get("who"), m.get("at"), m.get("club") or "-", m.get("event") or "-", m.get("mode"), m.get("race"), m.get("app"), m.get("fw"),
        m.get("note") or "(no note)")


def outbox_items():
    out = []
    for mf in sorted(glob.glob(os.path.join(OUTBOX, "*.json"))):
        try:
            with open(mf, encoding="utf-8") as fh:
                m = json.load(fh)
        except (OSError, ValueError):
            continue
        out.append((mf, m))
    order = {"results": 0, "kitreport": 1}
    out.sort(key=lambda x: (order.get(x[1].get("kind") or "feedback", 2), x[0]))
    return out


def outbox_drop(mf):
    for f in (mf, mf[:-5] + ".zip"):
        try:
            os.remove(f)
        except OSError:
            pass


def read_zip(mf):
    try:
        with open(mf[:-5] + ".zip", "rb") as fh:
            return fh.read()
    except OSError:
        return None


def late(deadline):
    return bool(deadline) and (time.time() > deadline or POWEROFF["skip"])


def report_flush(final=False, deadline=None, progress=None):
    """send what's waiting, within this kit's daily budget: results and kit reports first, then problem reports
    (5 a day straight away, then one bundle an hour, then only at the end of the day). Stops at the first failure."""
    if not report_ready():
        return 0
    mail_day()                                 # a new day starts a new budget
    cap, n = mail_cap(), 0
    items = outbox_items()
    def step(label, state):
        if progress is not None:
            progress.append({"label": label, "state": state})
    def spent(kind):
        MAIL["sent"] += 1
        if kind == "feedback-now":
            MAIL["fb_now"] += 1
            if MAIL["fb_now"] >= FB_NOW:
                MAIL["fb_last"] = time.time()          # the hourly bundles start an hour after the fifth
        if kind == "feedback-bundle":
            MAIL["fb_last"] = time.time()
        mail_save()
    fb = []
    for mf, m in items:
        kind = m.get("kind") or "feedback"
        if kind == "feedback":
            fb.append((mf, m))
            continue
        if late(deadline):
            return n
        if MAIL["sent"] >= cap:
            MAIL["held"] = "This kit has used its %d emails for today – the rest go tomorrow" % cap
            return n
        label = m.get("label") or ("Results" if kind == "results" else "Kit report")
        step(label, "sending")
        try:
            mail_send(m["subject"], m["body"], read_zip(mf), m.get("file"), kind)
        except MailHeld:
            if progress is not None: progress[-1]["state"] = "held"
            MAIL["held"] = "The kits' shared Gmail is nearly out of emails for today – results go first, the rest wait"
            return n
        except Exception:
            if progress is not None: progress[-1]["state"] = "failed"
            return n
        if progress is not None: progress[-1]["state"] = "sent"
        if kind == "results" and m.get("day"):
            MAIL["res"][m["day"]] = max(MAIL["res"].get(m["day"], 0), m.get("sig", 0))
        if kind == "kitreport" and m.get("day"):
            MAIL["kr"][m["day"]] = m.get("sig", "")
        spent(kind)
        outbox_drop(mf)
        n += 1
        REPORT["last"] = "%s sent %s" % (label.split(" –")[0], datetime.now().strftime("%d %b %H:%M"))
    if not fb:
        if n:
            save_settings()
        return n
    # problem reports
    room = cap - RESERVE - MAIL["sent"]
    if room <= 0 and not (final and MAIL["sent"] < cap):
        MAIL["held"] = "Problem reports wait for the end of the day – this kit has used %d of its %d emails" % (MAIL["sent"], cap)
        if n:
            save_settings()
        return n
    sent_fb = 0
    while fb and MAIL["fb_now"] < FB_NOW and (room > 0 or final) and MAIL["sent"] < cap:
        mf, m = fb.pop(0)
        if late(deadline):
            break
        step("Problem report from %s" % m.get("who"), "sending")
        try:
            mail_send("IRB kit problem report – %s – %s" % (kit_tag(), m.get("at")), "Problem report from an IRB timing kit\n\n" + feedback_body(m),
                      read_zip(mf), os.path.basename(mf).replace(".json", "_IRB_report.zip"), "feedback")
        except MailHeld:
            if progress is not None: progress[-1]["state"] = "held"
            MAIL["held"] = "The kits' shared Gmail is nearly out of emails for today – problem reports wait"
            fb = []
            break
        except Exception:
            if progress is not None: progress[-1]["state"] = "failed"
            fb = []
            break
        if progress is not None: progress[-1]["state"] = "sent"
        spent("feedback-now"); outbox_drop(mf); n += 1; sent_fb += 1; room -= 1
        REPORT["last"] = "report sent %s" % datetime.now().strftime("%d %b %H:%M")
    if fb and (final or (room > 0 and time.time() - MAIL["fb_last"] >= FB_EVERY)) and MAIL["sent"] < cap and not (late(deadline)):
        step("%d problem reports in one email" % len(fb), "sending")
        body = "%d problem reports from an IRB timing kit (%s), sent together to save emails. The logs attached are from the newest one.\n" % (len(fb), kit_tag())
        for i, (mf, m) in enumerate(fb, 1):
            body += "\n---- %d of %d ----\n%s" % (i, len(fb), feedback_body(m))
        try:
            mail_send("IRB kit – %d problem report%s – %s – %s" % (len(fb), "" if len(fb) == 1 else "s", kit_tag(), datetime.now().strftime("%a %d %b %H:%M")), body,
                      read_zip(fb[-1][0]), os.path.basename(fb[-1][0]).replace(".json", "_IRB_report.zip"), "feedback")
            if progress is not None: progress[-1]["state"] = "sent"
            spent("feedback-bundle")
            for mf, m in fb:
                outbox_drop(mf)
            n += 1
            REPORT["last"] = "reports sent %s" % datetime.now().strftime("%d %b %H:%M")
        except MailHeld:
            if progress is not None: progress[-1]["state"] = "held"
            MAIL["held"] = "The kits' shared Gmail is nearly out of emails for today – problem reports wait"
        except Exception:
            if progress is not None: progress[-1]["state"] = "failed"
    elif fb and not sent_fb:
        MAIL["held"] = "Problem reports now go together, once an hour, to save emails"
    if n:
        save_settings()
    return n


# ---------- the day's results and kit report: queued at Power off, and at start-up for days that were missed ----------
def history_all_days(days=8):
    """every saved race of the last few days: today's history plus events saved with New event"""
    since = (datetime.now() - timedelta(days=days)).strftime("%Y-%m-%d")
    recs = []
    files = [HIST_FILE] + sorted(glob.glob(os.path.join(EVENTS_DIR, "*", "history.jsonl")))[-15:]
    for f in files:
        try:
            with open(f, encoding="utf-8") as fh:
                for ln in fh:
                    try:
                        h = json.loads(ln)
                    except ValueError:
                        continue
                    if str(h.get("saved_at", ""))[:10] >= since:
                        recs.append(h)
        except OSError:
            pass
    return recs


def results_summary(recs):
    """the email's own text: each race's latest version, top three"""
    latest = {}
    for h in recs:
        k = (h.get("saved_at", "")[:10], h.get("race"))
        if h.get("version", 0) >= latest.get(k, {}).get("version", -1):
            latest[k] = h
    lines = []
    for h in sorted(latest.values(), key=lambda x: (x.get("go_wall") or 0, x.get("race") or 0)):
        ht = h.get("heat") or {}
        crews = ht.get("crews") or {}
        what = " · ".join(x for x in (h.get("event") or "", ht.get("div", ""), ht.get("round", ""),
                                      ("Heat %s" % ht["no"]) if ht.get("no") else "") if x) or "Race"
        rows = sorted((r for r in h.get("rows", []) if r.get("place")), key=lambda r: r["place"])[:3]
        pl = ", ".join("%s %s%s %s" % ({1: "1st", 2: "2nd", 3: "3rd"}.get(r["place"], r["place"]), "lane %s" % r.get("lane"),
                                       (" " + crews[str(r.get("lane"))]) if crews.get(str(r.get("lane"))) else "", fmt_s(r.get("t_us"))) for r in rows)
        lines.append("Race %s  %s  %s\n   %s" % (h.get("race"), datetime.fromtimestamp(h["go_wall"]).strftime("%H:%M") if h.get("go_wall") else "",
                                               what, pl or "no finishers"))
    return lines


def results_queue(day, label="results so far"):
    """queue the day's results if there's anything not emailed yet; returns the number of races"""
    recs = [h for h in history_all_days() if str(h.get("saved_at", ""))[:10] == day and not h.get("practice")]
    sig = len(recs)
    if not sig or sig <= MAIL["res"].get(day, 0):
        return 0
    races = len({h.get("race") for h in recs})
    dname = datetime.strptime(day, "%Y-%m-%d").strftime("%a %d %b")
    events = sorted({h.get("event") for h in recs if h.get("event")})
    head = "%s – %s\n%s · %d race%s%s\n\nThe results spreadsheet (every lane, time and press) is attached.\n\n" % (
        kit_tag(), dname, BRAND.get("event") or ", ".join(events) or "Results", races, "" if races == 1 else "s",
        " · " + label if label else "")
    body = head + "\n".join(results_summary(recs)) + "\n"
    att = zip_bytes([], {"results_%s.csv" % day: history_csv(recs, {} if day != datetime.now().strftime("%Y-%m-%d") else None)})
    what = (BRAND.get("event") if day == datetime.now().strftime("%Y-%m-%d") else "") or ", ".join(events[:2]) or BRAND.get("club") or "IRB"
    outbox_add("results", {"subject": "%s – Results – %s – %s (%d race%s)" % (kit_tag(), what, dname, races, "" if races == 1 else "s"),
                           "body": body, "file": "IRB_results_%s.zip" % day, "day": day, "sig": sig,
                           "label": "Results – %d races" % races}, att, replace_key=day)
    return races


def health_rows(day):
    try:
        with open(HEALTH_FILE, encoding="utf-8") as fh:
            return [r for r in (json.loads(x) for x in fh.readlines()[-12000:] if x.strip()) if r.get("d") == day]
    except (OSError, ValueError):
        return []


def kitreport_text(day):
    rows = health_rows(day)
    recs = [h for h in history_all_days() if str(h.get("saved_at", ""))[:10] == day]
    races = len({h.get("race") for h in recs})
    dips = sum(r.get("dips") or 0 for r in rows)
    num = lambda k: [r[k] for r in rows if isinstance(r.get(k), (int, float))]
    pic, box, bat = num("pi_c"), num("box_c"), num("batt")
    spikes = reconnects = 0
    try:
        with open(os.path.join(DATA, "pico_log_%s.txt" % day), encoding="utf-8", errors="replace") as fh:
            for ln in fh:
                if "Ignored electrical spikes" in ln:
                    spikes += 1
                if '"ev": "hello"' in ln or '"ev":"hello"' in ln:
                    reconnects += 1
    except OSError:
        pass
    p = PWR.get("prev") or {}
    sudden = p if (p and p.get("day") == day and not p.get("clean")) else None
    lt = S.get("last_test") or {}
    problems = []
    if dips:
        problems.append("Power dipped too low %d time%s – check the battery, 5 V converter and cable" % (dips, "" if dips == 1 else "s"))
    if sudden:
        problems.append("The Pi switched off suddenly at %s" % sudden.get("at", "?"))
    if pic and max(pic) >= 75:
        problems.append("The Pi got hot: %.0f °C" % max(pic))
    if box and max(box) >= 50:
        problems.append("The timing box got hot: %.0f °C" % max(box))
    if spikes:
        problems.append("Electrical spikes on the lane cables %d time%s" % (spikes, "" if spikes == 1 else "s"))
    if reconnects > 1:
        problems.append("The timing box reconnected %d times" % (reconnects - 1))
    test = ("done at %s" % lt.get("at")) if lt.get("date") == day else ("not recorded" if (lt.get("date") or "") > day else "not done")
    if races and test == "not done":
        problems.append("No button test was done")
    on = len(rows)
    lines = ["%s – kit report – %s" % (kit_tag(), datetime.strptime(day, "%Y-%m-%d").strftime("%a %d %b %Y")), "",
             ("Things to check:\n" + "\n".join("  • " + x for x in problems)) if problems else "Nothing to check – no faults seen.", "",
             "Races timed: %d" % races,
             "On for: about %d h %02d min%s" % (on // 60, on % 60, (" (%s to %s)" % (rows[0]["t"], rows[-1]["t"])) if rows else ""),
             "Power dips: %d" % dips,
             "Pi temperature: %s" % (("%.0f–%.0f °C" % (min(pic), max(pic))) if pic else "-"),
             "Timing box temperature: %s" % (("%.0f–%.0f °C" % (min(box), max(box))) if box else "-"),
             "Battery: %s" % (("%.2f V at the start, %.2f V at the end" % (bat[0], bat[-1])) if bat else "-"),
             "Button test: %s" % test,
             "Mode: %s · app v%s · timing box v%s" % (MODE["v"], APP_VERSION, S["fw"] or "-"), ""]
    sig = "%d|%d|%d|%s" % (races, dips, spikes, bool(sudden))
    return "\n".join(lines), sig, bool(races or dips or sudden), problems


def kitreport_queue(day):
    text, sig, worth, problems = kitreport_text(day)
    if not worth or MAIL["kr"].get(day) == sig:
        return False
    dname = datetime.strptime(day, "%Y-%m-%d").strftime("%a %d %b")
    outbox_add("kitreport", {"subject": "%s – Kit report – %s%s" % (kit_tag(), dname, (" – %d to check" % len(problems)) if problems else " – all good"),
                             "body": text, "day": day, "sig": sig, "label": "Kit report"}, None, replace_key=day)
    return True


def missed_days_queue():
    """at start-up: any earlier day with results or a kit report that never went (power cut, no internet)"""
    today = datetime.now().strftime("%Y-%m-%d")
    days = sorted({str(h.get("saved_at", ""))[:10] for h in history_all_days()} | {r.get("d") for r in health_rows_all()})
    for d in days:
        if d and d < today:
            results_queue(d, "full day")
            kitreport_queue(d)


def health_rows_all():
    try:
        with open(HEALTH_FILE, encoding="utf-8") as fh:
            return [json.loads(x) for x in fh.readlines()[-12000:] if x.strip()]
    except (OSError, ValueError):
        return []


def report_loop():
    first = True
    while True:
        time.sleep(int(os.environ.get("IRB_REPORT_EVERY", "120")))
        try:
            with report_lock:
                if first and report_ready():
                    first = False
                    missed_days_queue()
                if report_queued():
                    report_flush()
        except Exception:
            pass


# ---------- Power off: send the day's emails first, with the progress on the countdown ----------
POWEROFF = {"phase": "", "steps": [], "until": 0, "skip": False, "action": ""}


def poweroff_mail():
    """queue today's results and kit report, then send for up to 30 s (less if there's no internet)"""
    POWEROFF.update(phase="sending", steps=[], until=time.time() + float(os.environ.get("IRB_OFF_WAIT", "30")), skip=False)
    try:
        with report_lock:
            day = mail_day()
            results_queue(day)
            kitreport_queue(day)
            if report_queued() and report_ready():
                report_flush(final=True, deadline=POWEROFF["until"], progress=POWEROFF["steps"])
            elif report_queued():
                POWEROFF["steps"].append({"label": "Emails", "state": "noemail"})
    except Exception as e:
        POWEROFF["steps"].append({"label": "Emails (%s)" % type(e).__name__, "state": "failed"})
    if report_queued() and report_ready() and not any(x["state"] == "noemail" for x in POWEROFF["steps"]):
        POWEROFF["steps"].append({"label": "%d waiting – they send next time the kit is on with internet" % report_queued(), "state": "later"})
    POWEROFF["phase"] = "off"


def poweroff_view():
    if not POWEROFF["phase"]:
        return None
    return {"phase": POWEROFF["phase"], "steps": POWEROFF["steps"][-8:], "left": max(0, int(POWEROFF["until"] - time.time())),
            "action": POWEROFF["action"]}


def allowed(role, path, data):
    """None if this level may do it, else the reason shown on screen"""
    if role == "master":
        return None
    who = ROLE_NAME.get(role, "Viewer")
    if role == "viewer":
        return "View only - ask the timing desk for access"
    cmd = str(data.get("cmd", "")).strip().lower()
    if path.startswith("/api/marshal"):
        return None if role in ("admin", "marshal") else "Only the Marshal or Admin can check crews in"
    if role == "admin":
        if path.startswith("/api/cmd"):
            return None if ADMIN_CMDS.match(cmd) else "SET, GO and FINISH are for the Starter"
        if any(path.startswith(p) for p in ("/api/confirm", "/api/note", "/api/entered", "/api/rflag", "/api/draw/load",
                                             "/api/program", "/api/heat", "/api/template")):
            return None
        return "Only the timing desk can do that"
    if path.split("?")[0] == "/api/co":
        return None if role == "starter" else "Only the Starter or the timing desk can switch changeovers"
    if role == "starter":
        if path.startswith("/api/cmd"):
            return None if cmd in STARTER_CMDS else "Only the Admin can change results"
        if path.startswith("/api/heat") and data.get("next") and len([k for k in data if k not in ("who", "next")]) == 0:
            return None if prog_on() else "The Admin chooses the heats when there's no program"
        return "%s can't do that - ask the Admin" % who
    return "%s can't do that" % who


def save_flags():
    try:
        with open(FLAGS_FILE, "w", encoding="utf-8") as fh:
            json.dump(flags, fh)
    except OSError:
        pass


def is_confirmed(race):
    return bool(flags.get(str(race), {}).get("confirmed"))


def confirm_results(race, undo, who="?"):
    with lock:
        res = S["results"]
        if not res or res.get("race") != race:
            # an earlier race, confirmed later from the Confirm or Results tab
            if not any(r.get("race") == race for r in history_summary()):
                return "That race isn't in today's results"
            f = flags.setdefault(str(race), {})
            if undo:
                f.pop("confirmed", None)
            else:
                f["confirmed"] = datetime.now().strftime("%H:%M:%S")
            f.setdefault("log", []).append([datetime.now().strftime("%H:%M:%S"), who, "reopened" if undo else "results final (later)"])
            save_flags()
            return "ok"
        f = flags.setdefault(str(race), {})
        if undo:
            f.pop("confirmed", None)
        else:
            f["confirmed"] = datetime.now().strftime("%H:%M:%S")
        f.setdefault("log", []).append([datetime.now().strftime("%H:%M:%S"), who, "reopened" if undo else "results final"])
        save_flags()
        h = res.get("heat")
        move_on = (not undo and h and S["heat"] and S["heat"].get("heat_id") == h.get("heat_id"))
    if move_on:
        select_heat({"next": True})        # results final -> the next heat is ready
    return "ok"


def save_note(race, text, who):
    with lock:
        f = flags.setdefault(str(race), {})
        f["note"] = str(text or "").strip()[:500]
        f["note_by"] = str(who or "?")[:30]
        save_flags()
    return "ok"


def mark_entered(race, undo):
    with lock:
        f = flags.setdefault(str(race), {})
        if undo:
            f.pop("entered", None)
        else:
            f["entered"] = datetime.now().strftime("%Y-%m-%d %H:%M")
            f.pop("changed", None)
        save_flags()
    return "ok"


PROTEST_REASONS = ("Crossed course", "False start", "Patient pick-up", "Equipment", "Interference", "Other")


def rflag_action(d):
    """Results tab: a race under protest (and how it ended), or not needed in LiveHeats (and undo)"""
    race, who = d.get("race"), str(d.get("who") or "?")[:30]
    now = datetime.now().strftime("%H:%M:%S")
    with lock:
        if not any(r.get("race") == race for r in history_summary()):
            return "That race isn't in today's results"
        f = flags.setdefault(str(race), {})
        log = f.setdefault("log", [])
        if "protest" in d:
            p = d["protest"]
            if p:
                lanes = [int(x) for x in (p.get("lanes") or []) if str(x).isdigit()][:10]
                reason = str(p.get("reason") or "")[:40]
                note = str(p.get("note") or "").strip()[:200]
                f["protest"] = {"lanes": lanes, "reason": reason, "note": note, "at": now[:5], "by": who}
                f.pop("entered", None)
                log.append([now, who, "under protest: %s%s%s" % (", ".join("lane %d" % x for x in lanes) or "whole race",
                                                                    " - " + reason if reason else "", " (%s)" % note if note else "")])
            else:
                out = str(d.get("outcome") or "cleared")[:20]
                if f.pop("protest", None):
                    f.setdefault("protests", []).append({"at": now[:5], "by": who, "outcome": out})
                    log.append([now, who, "protest %s" % out])
        elif "call" in d:                    # presses didn't match: the judges' answer after the next SET
            c = d.get("call") or {}
            lane, what = str(c.get("lane") or ""), str(c.get("what") or "")
            if not lane.isdigit() or what not in ("dnf", "dq", "fine", ""):
                return "Choose DNF, DQ or It's fine"
            calls = f.setdefault("calls", {})
            if what:
                calls[lane] = what
            else:
                calls.pop(lane, None)
            log.append([now, who, "lane %s: %s (presses didn't match)" % (lane, {"dnf": "DNF", "dq": "DQ", "fine": "judges say OK", "": "answer cleared"}[what])])
        elif "skip" in d:
            if d["skip"]:
                f["skip"] = {"at": now[:5], "by": who, "why": str(d.get("why") or "")[:80]}
                log.append([now, who, "not needed in LiveHeats" + (" - " + f["skip"]["why"] if f["skip"]["why"] else "")])
            elif f.pop("skip", None):
                log.append([now, who, "back on the to-do list"])
        else:
            return "Nothing to change"
        save_flags()
    return "ok"


def to_enter(race):
    """still to tick off in LiveHeats: not entered, not 'not needed'"""
    f = flags.get(str(race), {})
    return not f.get("entered") and not f.get("skip")


def entry_queue():
    # finished races (latest version) not yet ticked off as entered in LiveHeats, oldest first
    out = []
    for r in sorted(history_summary(), key=lambda r: r.get("race") or 0):
        f = flags.get(str(r.get("race")), {})
        if to_enter(r.get("race")):
            rec = dict(r)
            rec["confirmed"] = bool(f.get("confirmed"))
            out.append(rec)
    return out[-60:]


# ---------------- LiveHeats draw (read-only, public events) ----------------
DRAW_QUERY = """query($id: ID!){ event(id:$id){ id name %s eventDivisions { id division { name }
  heats { id round roundPosition position scheduledTime competitors { position teamName athlete { name } MEMBERS } } } } }"""
MEMBERS_SEL = "teamMembers { order teamRoleName athlete { name } }"    # driver, crew, patients (public fields only)
_sched_sel = None


def schedule_selection():
    # LiveHeats keeps its running order in Event.fullSchedule. Its shape isn't documented, so ask the
    # API what it looks like once and request every plain field (heat ids are then found in order).
    global _sched_sel
    if _sched_sel is not None:
        return _sched_sel
    _sched_sel = ""
    try:
        def ask(q, v=None):
            body = json.dumps({"query": q, "variables": v or {}}).encode()
            req = urllib.request.Request(LIVEHEATS_API, body, {"Content-Type": "application/json",
                                                               "User-Agent": "IRB-timing-app/" + APP_VERSION})
            with urllib.request.urlopen(req, timeout=20) as r:
                return json.loads(r.read().decode("utf-8"))
        tq = """query($n:String!){ __type(name:$n){ fields { name args { name }
                type { kind name ofType { kind name ofType { kind name ofType { kind name } } } } } } }"""

        def base(ty):
            while ty and ty.get("ofType"):
                ty = ty["ofType"]
            return ty or {}

        def fields(name):
            r = ask(tq, {"n": name})
            return ((r.get("data") or {}).get("__type") or {}).get("fields") or []

        def sel(name, depth):
            parts = []
            for f in fields(name):
                if f.get("args"):
                    continue
                b = base(f["type"])
                if b.get("kind") in ("SCALAR", "ENUM"):
                    parts.append(f["name"])
                elif b.get("kind") == "OBJECT" and depth > 0:
                    sub = sel(b["name"], depth - 1)
                    if sub:
                        parts.append("%s { %s }" % (f["name"], sub))
            return " ".join(parts)

        fs = next((f for f in fields("Event") if f["name"] == "fullSchedule"), None)
        if fs:
            b = base(fs["type"])
            if b.get("kind") in ("SCALAR", "ENUM"):
                _sched_sel = "fullSchedule"
            elif b.get("kind") == "OBJECT":
                inner = sel(b["name"], 2)
                if inner:
                    _sched_sel = "fullSchedule { %s }" % inner
    except Exception as e:
        print("LiveHeats schedule not available:", e)
    return _sched_sel


def schedule_order(ev, heat_ids):
    # heat ids in the order they appear in LiveHeats' fullSchedule (any structure), else by scheduled time
    found = []

    def walk(x):
        if isinstance(x, dict):
            for k in ("heatId", "id"):
                v = x.get(k)
                if v is not None and str(v) in heat_ids and str(v) not in found:
                    found.append(str(v))
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)
        elif isinstance(x, str) and x.strip().startswith(("{", "[")):
            try:
                walk(json.loads(x))
            except ValueError:
                pass
    walk(ev.get("fullSchedule"))
    if found:
        return found, "LiveHeats schedule"
    timed = []
    for dv in ev.get("eventDivisions") or []:
        for h in dv.get("heats") or []:
            if h.get("scheduledTime"):
                timed.append((h["scheduledTime"], str(h.get("id"))))
    if timed:
        return [i for _, i in sorted(timed)], "LiveHeats heat times"
    return [], ""


def event_for(division_name):
    n = division_name.lower()
    for e in EVENTS:
        if e["id"].startswith("c") and e["name"].lower() in n:
            return e["id"]
    for key, eid in (("mass rescue", "mass"), ("teams rescue", "teams"), ("tube rescue", "tube"),
                     ("relay", "relay"), ("rescue", "rescue")):
        if key in n:
            return eid
    return ""


def compact_draw(ev):
    divs = []
    for dv in ev.get("eventDivisions") or []:
        dname = (dv.get("division") or {}).get("name") or "Division"
        heats = []
        for h in sorted(dv.get("heats") or [], key=lambda h: (h.get("roundPosition") or 0, h.get("position") or 0)):
            crews, clubs, members = [], {}, {}
            for c in sorted(h.get("competitors") or [], key=lambda c: c.get("position") or 0):
                ppl = [[(x.get("athlete") or {}).get("name") or "", x.get("teamRoleName") or ""]
                       for x in sorted(c.get("teamMembers") or [], key=lambda x: x.get("order") if x.get("order") is not None else 99)
                       if (x.get("athlete") or {}).get("name")]
                if ppl:
                    members[str((c.get("position") or 0) + 1)] = ppl     # [[name, "Driver"|"Crew"|"Patient"|""], ...]
                nm = (c.get("athlete") or {}).get("name") or c.get("teamName") or "?"
                if nm.endswith(" - " + dname):
                    nm = nm[:-len(" - " + dname)]
                crews.append([(c.get("position") or 0) + 1, nm])     # LiveHeats slot 0 = lane 1
                if c.get("teamName"):
                    clubs[str((c.get("position") or 0) + 1)] = c["teamName"]
            heats.append({"id": str(h.get("id")), "round": h.get("round") or "",
                          "no": (h.get("position") or 0) + 1, "time": h.get("scheduledTime"), "crews": crews,
                          "clubs": clubs, "members": members})
        if heats:
            divs.append({"id": str(dv.get("id")), "name": dname, "event": event_for(dname), "heats": heats})
    ids = set(h["id"] for d in divs for h in d["heats"])
    order, src = schedule_order(ev, ids)
    return {"id": str(ev.get("id")), "name": ev.get("name") or "", "divisions": divs,
            "schedule": order, "schedule_src": src,
            "loaded_at": datetime.now().strftime("%Y-%m-%d %H:%M")}


def load_draw(link):
    global draw
    m = re.search(r"(\d{3,})", link or "")
    if not m:
        return "Paste the LiveHeats event link, e.g. https://www.liveheats.com/events/505147"

    def fetch(q):
        body = json.dumps({"query": q, "variables": {"id": m.group(1)}}).encode()
        req = urllib.request.Request(LIVEHEATS_API, body, {"Content-Type": "application/json",
                                                           "User-Agent": "IRB-timing-app/" + APP_VERSION})
        with urllib.request.urlopen(req, timeout=40) as r:
            return json.loads(r.read().decode("utf-8"))
    ev = None
    sched = schedule_selection()
    # most to least: names of the people in each crew + schedule, then without each part LiveHeats refuses
    tries = [(sched, MEMBERS_SEL), ("", MEMBERS_SEL), (sched, ""), ("", "")]
    seen = set()
    for k, (s, mem) in enumerate(tries):
        q = (DRAW_QUERY % s).replace("MEMBERS", mem)
        if q in seen:
            continue
        seen.add(q)
        try:
            reply = fetch(q)
        except Exception as e:
            if k == 0:
                return "Couldn't reach LiveHeats - is the Pi on the internet? (%s)" % e
            continue
        ev = (reply.get("data") or {}).get("event")
        if ev:
            break
    if not ev:
        return "LiveHeats didn't return that event. Check the link (the event must be public)."
    d = compact_draw(ev)
    if not d["divisions"]:
        return "That event has no heats drawn yet."
    with lock:
        draw = d
        cur = S["heat"]
        if cur:
            for dv in d["divisions"]:
                for h in dv["heats"]:
                    if h["id"] == cur.get("heat_id"):
                        new = heat_info(dv, h)            # crews may have been filled in since
                        for a, b in cur.get("swaps") or []:   # keep any lane swaps the officials made
                            a, b = str(a), str(b)
                            ca, cb = new["crews"].pop(a, None), new["crews"].pop(b, None)
                            if ca:
                                new["crews"][b] = ca
                            if cb:
                                new["crews"][a] = cb
                        if cur.get("swaps"):
                            new["swaps"] = cur["swaps"]
                        S["heat"] = new
            save_settings()
        try:
            with open(DRAW_FILE, "w", encoding="utf-8") as fh:
                json.dump(d, fh)
        except OSError:
            pass
    return "ok"


reloading = False


def auto_reload():
    # after each FINISH: fetch the latest draw in the background. A race that has run keeps
    # the crews it had at GO, so this only changes the heats still to come.
    global reloading
    if reloading or not draw:
        return
    reloading = True
    try:
        r = load_draw("https://www.liveheats.com/events/" + draw["id"])
        with lock:
            messages.append([datetime.now().strftime("%H:%M:%S"),
                             "Draw updated from LiveHeats" if r == "ok"
                             else "Draw not updated (no internet?) - using the saved draw"])
    finally:
        reloading = False


program = {"mode": None, "items": [], "lh_sig": "", "ver": 0, "manual": [], "seq": 0, "last_block": [],
           "breaks": {}, "timing": {}}
checkin = {}              # heat id -> {"lane": "present" | "scratched"} from the marshals
calls = {}                # heat id -> {"lane": {"at", "ts"}} - the Marshal has called that crew's patients
sent = {}                 # heat id -> {"at", "who", "missing": [lanes]} once the Marshal sends the patients out
templates = {}            # name -> saved program
# manual: divisions typed in on the Program tab, same shape as LiveHeats divisions:
#   {"id": "m1", "name": "Open Male Rescue Tube", "event": "tube", "manual": true,
#    "heats": [{"id": "m1-3", "round": "Round 1", "no": 1, "time": null, "crews": [[lane, name], ...]}]}
# mode: None = not decided yet, "on" = follow the program, "off" = choose heats one at a time


def load_templates():
    try:
        with open(TEMPLATES_FILE, encoding="utf-8") as fh:
            templates.update(json.load(fh))
    except (OSError, ValueError):
        pass


def save_templates():
    try:
        with open(TEMPLATES_FILE, "w", encoding="utf-8") as fh:
            json.dump(templates, fh)
    except OSError:
        pass


def load_program():
    try:
        with open(PROGRAM_FILE, encoding="utf-8") as fh:
            p = json.load(fh)
        if isinstance(p, dict) and isinstance(p.get("items"), list):
            program.update({k: p[k] for k in ("mode", "items", "lh_sig", "manual", "seq", "last_block",
                                               "breaks", "timing") if k in p})
            checkin.update(p.get("checkin") or {})
            sent.update(p.get("sent") or {})
    except (OSError, ValueError):
        pass


def save_program():
    program["ver"] += 1
    try:
        with open(PROGRAM_FILE, "w", encoding="utf-8") as fh:
            d = {k: program[k] for k in ("mode", "items", "lh_sig", "manual", "seq", "last_block", "breaks", "timing")}
            d["checkin"] = checkin
            d["sent"] = sent
            json.dump(d, fh)
    except OSError:
        pass


def all_divisions():
    # LiveHeats divisions plus the ones typed in here
    return list((draw or {}).get("divisions", [])) + list(program["manual"])


def have_heats():
    return bool(draw) or any(d["heats"] for d in program["manual"])


def create_heats(c):
    # add typed-in heats: event, division name, round, how many; returns the new heat ids
    ev = find_event(str(c.get("event") or ""))
    if str(c.get("event")) == "other":
        oname = re.sub(r"\s+", " ", str(c.get("event_name") or "")).strip()[:40]
        if not oname:
            return None, "Type the event name"
        ev = {"id": "other", "name": oname, "legs": 0}
    div = re.sub(r"\s+", " ", str(c.get("div") or "")).strip()[:40]
    rnd = re.sub(r"\s+", " ", str(c.get("round") or "Round 1")).strip()[:30] or "Round 1"
    try:
        n = int(c.get("heats") or 1)
    except (TypeError, ValueError):
        n = 0
    if not ev or not ev["id"]:
        return None, "Choose the event"
    if not div:
        return None, "Choose the age group and Male / Female / Mixed"
    if not 1 <= n <= 30:
        return None, "Number of heats must be 1 to 30"
    name = ("%s %s" % (div, ev["name"])).strip()
    dv = next((d for d in program["manual"] if d["name"].lower() == name.lower()), None)
    if not dv:
        program["seq"] += 1
        # an "other" event has no set number of legs - the Pico works it out from the presses
        dv = {"id": "m%d" % program["seq"], "name": name, "event": ev["id"] if ev["id"] != "other" else "",
              "manual": True, "heats": []}
        program["manual"].append(dv)
    start = max([h["no"] for h in dv["heats"] if h["round"].lower() == rnd.lower()] or [0])
    ids = []
    for k in range(n):
        program["seq"] += 1
        h = {"id": "%s-%d" % (dv["id"], program["seq"]), "round": rnd, "no": start + k + 1, "time": None, "crews": []}
        dv["heats"].append(h)
        ids.append(h["id"])
    return ids, "ok"


def heat_lookup(hid):
    for dv in all_divisions():
        for h in dv["heats"]:
            if h["id"] == hid:
                return dv, h
    return None, None


def prog_on():
    return program["mode"] == "on" and bool(program["items"])


def prog_after(cur_id, n=None):
    # heats still to run after the current one, in program order (raced heats are skipped)
    items = program["items"]
    start = items.index(cur_id) + 1 if cur_id in items else 0
    out = [i for i in items[start:] if i not in raced and i != cur_id and i not in program["breaks"]]
    return out if n is None else out[:n]


def program_sync():
    # With a program on, the program decides the heat: always the first heat not raced yet.
    # Runs on every screen refresh, so the next heat is ready as soon as a race finishes,
    # and follows Admin's changes to the order. Never changes while armed or racing.
    if not prog_on() or S["state"] in ("ARMED", "RACING"):
        return
    nxt = next((i for i in program["items"] if i not in raced and i not in program["breaks"] and heat_lookup(i)[1]), None)
    cur = (S["heat"] or {}).get("heat_id")
    if nxt == cur:
        return
    if nxt is None:
        if cur and cur in raced:
            S["heat"] = None
            save_settings()
        return
    dv, h = heat_lookup(nxt)
    S["heat"] = heat_info(dv, h)
    if dv["event"] or dv.get("manual"):
        S["event"] = dv["event"]
    save_settings()


def out_order():
    # for each heat whose patients are on the water: the heats still to race ahead of it
    its = [i for i in program["items"] if i not in program["breaks"] and i not in raced]
    return {h: tuple(its[:its.index(h)]) for h in sent if h in its and h not in raced}, \
        [h for h in sent if h not in raced and h not in its]


def program_action(d):
    with lock:
        before, before_items = out_order()[0], list(program["items"])
        r = _program_action(d)
        if r == "ok" and not d.get("force"):
            after, gone = out_order()
            moved = [h for h in before if after.get(h) != before[h]]
            if moved:
                program["items"] = before_items            # put it back and ask first
                save_program()
                return ("PATIENTS:Patients for %s are already on the water. This change would %s, so the wrong patients "
                        "could be out. Do it anyway?" % (heat_name(moved[0]), "take that heat out of the program"
                                                         if moved[0] not in program["items"] or moved[0] in gone
                                                         else "change the heats before it"))
        return r


def _program_action(d):
    if True:
        ids = [str(x) for x in (d.get("ids") or [])]
        items = program["items"]
        if d.get("mode") in ("on", "off"):
            program["mode"] = d["mode"]
            if d["mode"] == "on" and not items:
                program["mode"] = None
                save_program()
                return "The program is empty - add heats first"
        elif d.get("import"):
            sched = (draw or {}).get("schedule") or []
            if not sched:
                return "This LiveHeats event has no schedule - build the program here instead"
            done = [i for i in items if i in raced]            # heats already run stay at the top
            program["items"] = done + [i for i in sched if i not in done]
            program["lh_sig"] = ",".join(sched)
            program["mode"] = "on"
        elif d.get("create"):
            new, msg = create_heats(d["create"])
            if not new:
                return msg
            block = [i for i in program["last_block"] if i in items and i not in raced]
            if d["create"].get("alternate") and block:
                # interleave the new heats with the heats added last (gives crews a rest)
                pos = items.index(block[0])
                for i in block:
                    items.remove(i)
                mixed = []
                for k in range(max(len(block), len(new))):
                    mixed += ([block[k]] if k < len(block) else []) + ([new[k]] if k < len(new) else [])
                program["items"] = items[:pos] + mixed + items[pos:]
            else:
                program["items"] = items + new
            program["last_block"] = new
            if program["mode"] is None:
                program["mode"] = "on"
        elif d.get("add_break"):
            b = d["add_break"]
            program["seq"] += 1
            bid = "brk-%d" % program["seq"]
            until = str(b.get("until") or "").strip()
            if until and not re.match(r"^\d{1,2}:\d{2}$", until):
                return "Time like 12:30"
            try:
                mins = int(b.get("mins") or 0)
            except (TypeError, ValueError):
                return "Minutes must be a number"
            program["breaks"][bid] = {"label": re.sub(r"\s+", " ", str(b.get("label") or "Break")).strip()[:40] or "Break",
                                      "until": until or None, "mins": mins}
            cur = (S["heat"] or {}).get("heat_id")
            if b.get("after_current") and cur in items:
                items.insert(items.index(cur) + 1, bid)
            else:
                items.append(bid)
        elif d.get("timing") is not None:
            tm = d["timing"] or {}
            st_ = str(tm.get("start") or "").strip()
            if st_ and not re.match(r"^\d{1,2}:\d{2}$", st_):
                return "Start time like 09:00"
            try:
                mins = int(tm.get("mins") or 4)
            except (TypeError, ValueError):
                return "Minutes must be a number"
            if not 1 <= mins <= 60:
                return "Minutes per heat must be 1 to 60"
            program["timing"] = {"start": st_ or None, "mins": mins}
        elif d.get("next_round"):
            nr = d["next_round"]
            rnd = re.sub(r"\s+", " ", str(nr.get("round") or "")).strip()[:30]
            try:
                n = int(nr.get("heats") or 1)
            except (TypeError, ValueError):
                n = 0
            block = [i for i in program["last_block"] if heat_lookup(i)[1]]
            if not block:
                return "Add a round first - the next round follows the heats you added last"
            divs = []
            for i in block:
                dv, h = heat_lookup(i)
                if dv["id"] not in [x[0]["id"] for x in divs]:
                    divs.append((dv, h["round"]))
            groups = []
            for dv, cur_round in divs:
                if dv.get("manual"):
                    if not rnd or not 1 <= n <= 30:
                        return "Choose the round and number of heats"
                    groups.append([manual_heat(dv["name"], dv.get("event") or "", rnd) for _ in range(n)])
                else:
                    rounds = []
                    for h in dv["heats"]:
                        if h["round"] not in rounds:
                            rounds.append(h["round"])
                    k = rounds.index(cur_round) + 1 if cur_round in rounds else len(rounds)
                    if k >= len(rounds):
                        return "%s has no round after %s in LiveHeats" % (dv["name"], cur_round)
                    groups.append([h["id"] for h in dv["heats"] if h["round"] == rounds[k]])
            new = []
            for k in range(max(len(g) for g in groups)):
                new += [g[k] for g in groups if k < len(g) and g[k] not in items and g[k] not in new]
            program["items"] = items + new
            program["last_block"] = new
        elif d.get("progress"):
            r = progress_round(d["progress"])
            if not r.startswith("ok"):
                return r
            save_program()
            return r
        elif d.get("crews"):
            # crew names for a typed-in heat: {"heat": id, "crews": {"1": "name", ...}}
            c = d["crews"]
            dv, h = heat_lookup(str(c.get("heat")))
            if not h or not dv.get("manual"):
                return "Crew names can only be typed for heats added here"
            h["crews"] = sorted([[int(k), re.sub(r"\s+", " ", str(v)).strip()[:60]]
                                 for k, v in (c.get("crews") or {}).items()
                                 if str(k).isdigit() and 1 <= int(k) <= 20 and str(v).strip()])
            if S["heat"] and S["heat"].get("heat_id") == h["id"]:
                S["heat"] = heat_info(dv, h)          # the chosen heat shows the new names at once
                save_settings()
        elif d.get("delete"):
            hid = str(d["delete"])
            if hid in sent and hid not in raced and not d.get("force"):
                return "PATIENTS:Patients for %s are already on the water. Delete it anyway?" % heat_name(hid)
            dv, h = heat_lookup(hid)
            if not h or not dv.get("manual"):
                return "Only heats added here can be deleted - remove LiveHeats heats from the program instead"
            if hid in raced:
                return "That heat has been raced - it can't be deleted"
            dv["heats"].remove(h)
            if hid in items:
                items.remove(hid)
            program["manual"] = [x for x in program["manual"] if x["heats"]]
        elif d.get("add"):
            at = d.get("at")
            new = []
            for i in ids:
                if i not in items and i not in new and heat_lookup(i)[1]:
                    new.append(i)
            if not new:
                return "Those heats are already in the program"
            if isinstance(at, int) and 0 <= at <= len(items):
                program["items"] = items[:at] + new + items[at:]
            else:
                program["items"] = items + new
            if program["mode"] is None:
                program["mode"] = "on"
        elif d.get("move"):
            hid, to = str(d["move"]), d.get("to")
            if hid not in items or not isinstance(to, int):
                return "not allowed"
            items.remove(hid)
            items.insert(max(0, min(to, len(items))), hid)
        elif d.get("next_up"):
            # run this heat straight after the current one
            hid = str(d["next_up"])
            cur = (S["heat"] or {}).get("heat_id")
            if hid in items:
                items.remove(hid)
            pos = items.index(cur) + 1 if cur in items else 0
            while pos < len(items) and items[pos] in raced:
                pos += 1
            items.insert(pos, hid)
        elif d.get("remove"):
            hid = str(d["remove"])
            if hid in items:
                items.remove(hid)
            program["breaks"].pop(hid, None)
        elif d.get("clear"):
            program["items"] = [i for i in items if i in raced] if d.get("keep_done") else []
        else:
            return "not allowed"
        save_program()
    return "ok"


def manual_heat(full_name, event_id, rnd, no=None):
    # a typed-in heat in the division called full_name (created if needed); returns its id
    dv = next((d for d in program["manual"] if d["name"].lower() == full_name.lower()), None)
    if not dv:
        program["seq"] += 1
        dv = {"id": "m%d" % program["seq"], "name": full_name, "event": event_id, "manual": True, "heats": []}
        program["manual"].append(dv)
    if no is None:
        no = max([h["no"] for h in dv["heats"] if h["round"].lower() == rnd.lower()] or [0]) + 1
    old = next((h for h in dv["heats"] if h["round"].lower() == rnd.lower() and h["no"] == no), None)
    if old:
        return old["id"]
    program["seq"] += 1
    h = {"id": "%s-%d" % (dv["id"], program["seq"]), "round": rnd, "no": no, "time": None, "crews": []}
    dv["heats"].append(h)
    return h["id"]


def next_break():
    # a break straight after the current heat (shown on the Results screen instead of the next heat)
    cur = ((S["race_heat"] if S["state"] == "RACING" else S["heat"]) or {}).get("heat_id")
    items = program["items"]
    if program["mode"] != "on" or cur not in items:
        return None
    for i in items[items.index(cur) + 1:]:
        if i in program["breaks"]:
            b = dict(program["breaks"][i])
            b["id"] = i
            return b
        if i not in raced:
            return None
    return None


def hm_today(hm):
    try:
        h, m = [int(x) for x in str(hm).split(":")[:2]]
        return datetime.now().replace(hour=h, minute=m, second=0, microsecond=0)
    except (ValueError, TypeError):
        return None


def est_times():
    # planned and expected start time for every program item (needs a start time, or LiveHeats times)
    out = {}
    tm = program.get("timing") or {}
    mins = max(1, int(tm.get("mins") or 4))
    t = hm_today(tm.get("start")) if tm.get("start") else None
    for hid in program["items"]:
        if hid in program["breaks"]:
            b = program["breaks"][hid]
            if t:
                out[hid] = {"plan": t.strftime("%H:%M")}
                until = hm_today(b.get("until")) if b.get("until") else None
                t = max(t, until) if until else t + timedelta(minutes=int(b.get("mins") or 0))
            continue
        dv, h = heat_lookup(hid)
        lt = None
        if h and h.get("time"):
            try:
                lt = datetime.fromisoformat(h["time"].replace("Z", "+00:00")).astimezone().replace(tzinfo=None)
            except ValueError:
                lt = None
        plan = lt or t
        if plan:
            out[hid] = {"plan": plan.strftime("%H:%M"), "_p": plan}
            t = plan + timedelta(minutes=mins)
    # expected: nothing still to run can start earlier than now + one heat slot per heat before it
    cur = ((S["race_heat"] if S["state"] == "RACING" else S["heat"]) or {}).get("heat_id")
    items = program["items"]
    if cur in items:
        now = datetime.now()
        k = 0 if S["state"] in ("IDLE", "ARMED") else 1
        for hid in items[items.index(cur):]:
            if hid in raced and hid != cur:
                continue
            if hid in program["breaks"]:
                b = program["breaks"][hid]
                until = hm_today(b.get("until")) if b.get("until") else None
                now = max(now + timedelta(minutes=k * mins), until) if until else now + timedelta(minutes=k * mins + int(b.get("mins") or 0))
                k = 0
                if hid in out:
                    out[hid]["exp"] = now.strftime("%H:%M")
                continue
            e = now + timedelta(minutes=k * mins)
            p = out.get(hid, {}).get("_p")
            if p:
                out[hid]["exp"] = max(e, p).strftime("%H:%M")
            k += 1
    for v in out.values():
        v.pop("_p", None)
    return out


def club_list():
    names = set()
    for dv in all_divisions():
        for h in dv["heats"]:
            names.update(v for v in (h.get("clubs") or {}).values() if v)
            if dv.get("manual"):
                names.update(n for _, n in h["crews"] if n)
    return sorted(names, key=str.lower)


def club_match(club, heat_rec, lane):
    c = club.strip().lower()
    if not c:
        return False
    cl = ((heat_rec.get("clubs") or {}).get(str(lane)) or "").lower()
    cn = ((heat_rec.get("crews") or {}).get(str(lane)) or "").lower()
    return cl == c or c in cn


def team_view(club):
    # a team manager's view: their crews' heats still to come, and their results so far
    times = est_times()
    up = []
    if prog_on():
        order = [i for i in program["items"] if i not in program["breaks"] and i not in raced]
    else:
        order = [h["id"] for dv in all_divisions() for h in dv["heats"] if h["id"] not in raced]
    cur = ((S["race_heat"] if S["state"] == "RACING" else S["heat"]) or {}).get("heat_id")
    win = marsh_window()
    for pos, hid in enumerate(order):
        dv, h = heat_lookup(hid)
        if not h:
            continue
        hi = heat_info(dv, h)
        for lane, name in sorted(hi["crews"].items(), key=lambda x: int(x[0])):
            if club_match(club, hi, lane):
                away = pos - order.index(cur) if (prog_on() and cur in order) else None
                if hid in sent:
                    pat = "sent"
                elif away is not None and away <= 5:
                    pat = "now"
                elif away is not None:
                    rt = times.get(order[pos - 5]) or {}
                    pat = rt.get("exp") or rt.get("plan") or ""
                else:
                    pat = ""
                al = None if (S["state"] == "RACING" and hid == cur) else patient_alert(hid, lane, win)
                cl = calls.get(hid, {}).get(str(lane))
                up.append({"heat": hi, "lane": int(lane), "crew": name, "now": hid == cur, "patients": pat,
                           "alert": al, "called": cl and cl["at"], "call_ts": cl and cl["ts"],
                           "away": pos - order.index(cur) if (prog_on() and cur in order) else None,
                           "time": (times.get(hid) or {}).get("exp") or (times.get(hid) or {}).get("plan"),
                           "check": checkin.get(hid, {}).get(lane)})
    res = []
    for r in sorted(history_summary(), key=lambda r: r.get("race") or 0, reverse=True):
        ht = r.get("heat") or {}
        for row in r.get("rows", []):
            if club_match(club, ht, row["lane"]):
                res.append({"race": r.get("race"), "heat": ht, "lane": row["lane"], "crew": (ht.get("crews") or {}).get(str(row["lane"])),
                            "place": row.get("place"), "t_us": row.get("t_us"), "status": row.get("status"),
                            "final": is_confirmed(r.get("race")), "tie": row["lane"] in (r.get("ties") or []),
                            "protest": bool(flags.get(str(r.get("race")), {}).get("protest"))})
    return {"club": club, "upcoming": up[:40], "results": res[:60]}


def heat_name(hid):
    dv, h = heat_lookup(hid)
    return "%s %s Heat %s" % (dv["name"], h["round"], h["no"]) if h else "that heat"


def marshal_check(d):
    if "sent" in d:                          # the Marshal has sent this heat's patients out on the water
        hid = str(d.get("heat", ""))
        with lock:
            dv, h = heat_lookup(hid)
            if not h:
                return "Heat not found"
            if d["sent"]:
                ck = checkin.get(hid, {})
                lanes = [str(l) for l, _ in h["crews"]] or [str(l) for l in S["lanes"]]
                sent[hid] = {"at": datetime.now().strftime("%H:%M"), "who": str(d.get("who") or "")[:30],
                             "missing": [l for l in lanes if not ck.get(l)]}
            else:
                sent.pop(hid, None)
            save_program()
        return "ok"
    if "call" in d:                          # the Marshal calls a crew's patients - their team page alerts
        hid, lane = str(d.get("heat", "")), str(d.get("lane", ""))
        if not lane.isdigit():
            return "not allowed"
        with lock:
            if not heat_lookup(hid)[1]:
                return "Heat not found"
            if d["call"]:
                calls.setdefault(hid, {})[lane] = {"at": datetime.now().strftime("%H:%M"), "ts": int(time.time() * 1000)}
            else:
                calls.get(hid, {}).pop(lane, None)
        return "ok"
    hid, lane, status = str(d.get("heat", "")), str(d.get("lane", "")), str(d.get("status", ""))
    if not lane.isdigit() or status not in ("present", "scratched", ""):
        return "not allowed"
    with lock:
        c = checkin.setdefault(hid, {})
        if status:
            c[lane] = status
            calls.get(hid, {}).pop(lane, None)       # they've arrived - the call is answered
        else:
            c.pop(lane, None)
        save_program()
    return "ok"


CENTRE_OUT = [5, 4, 6, 3, 7, 2, 8, 1, 9, 10]


def progress_round(p):
    # typed-in heats only: fill the next round's lanes from the results (a draft for the officials to check)
    div_id, frm, to = str(p.get("div", "")), str(p.get("from", "")), str(p.get("to", ""))
    try:
        top, fast, per = int(p.get("top") or 0), int(p.get("fastest") or 0), int(p.get("per") or 9)
    except (TypeError, ValueError):
        return "Numbers only, please"
    dv = next((d for d in program["manual"] if d["id"] == div_id), None)
    if not dv:
        return "Choose a division added here (LiveHeats does its own progression)"
    src = [h for h in dv["heats"] if h["round"] == frm]
    dst = sorted([h for h in dv["heats"] if h["round"] == to], key=lambda h: h["no"])
    if not src or not dst:
        return "Add the %s heats first" % (to if src else frm)
    if not 1 <= per <= 10:
        return "Crews per heat must be 1 to 10"
    latest = {r.get("race"): r for r in history_summary()}
    rows, missing = [], []
    for h in src:
        rec = latest.get(raced.get(h["id"]))
        if not rec:
            missing.append("Heat %d" % h["no"])
            continue
        crews = (rec.get("heat") or {}).get("crews") or {}
        for row in rec.get("rows", []):
            if row.get("place"):
                rows.append({"heat": h["no"], "place": row["place"], "t": row.get("t_us"),
                             "crew": crews.get(str(row["lane"])) or "Heat %d lane %d" % (h["no"], row["lane"])})
    if missing:
        return "Not raced yet: " + ", ".join(missing)
    q = [r for r in rows if r["place"] <= top]
    rest = sorted([r for r in rows if r["place"] > top and r["t"] is not None], key=lambda r: r["t"])
    q += rest[:fast]
    if not q:
        return "No crews qualify with those numbers"
    if len(q) > per * len(dst):
        return "%d crews qualify but %d heats x %d crews only fit %d" % (len(q), len(dst), per, per * len(dst))
    # seed: best place first, then fastest time; snake across the heats; centre lanes first
    q.sort(key=lambda r: (r["place"], r["t"] if r["t"] is not None else 1e18))
    heats = [[] for _ in dst]
    for i, r in enumerate(q):
        rnd, pos = divmod(i, len(dst))
        heats[pos if rnd % 2 == 0 else len(dst) - 1 - pos].append(r["crew"])
    lanes = [l for l in CENTRE_OUT if l <= per]
    for h, crews in zip(dst, heats):
        h["crews"] = sorted([[lanes[i], c] for i, c in enumerate(crews)])
        if S["heat"] and S["heat"].get("heat_id") == h["id"]:
            S["heat"] = heat_info(dv, h)          # the chosen heat shows the new crews at once
            save_settings()
    return "ok:%d crews placed into %d heat%s" % (len(q), len(dst), "" if len(dst) == 1 else "s")


def template_action(d):
    with lock:
        name = re.sub(r"\s+", " ", str(d.get("name") or "")).strip()[:40]
        if d.get("save"):
            if not name:
                return "Give the template a name"
            items = []
            for hid in program["items"]:
                if hid in program["breaks"]:
                    b = program["breaks"][hid]
                    items.append({"break": b.get("label"), "until": b.get("until"), "mins": b.get("mins")})
                    continue
                dv, h = heat_lookup(hid)
                if h:
                    items.append({"div": dv["name"], "event": dv.get("event") or "", "round": h["round"], "no": h["no"]})
            templates[name] = {"items": items, "timing": program.get("timing") or {}}
            save_templates()
            return "ok"
        if d.get("delete"):
            templates.pop(name, None)
            save_templates()
            return "ok"
        if d.get("load"):
            tp = templates.get(name)
            if not tp:
                return "Template not found"
            done = [i for i in program["items"] if i in raced or (i in sent and i not in program["breaks"])]
            new = []
            for it in tp["items"]:
                if it.get("break") is not None:
                    program["seq"] += 1
                    bid = "brk-%d" % program["seq"]
                    program["breaks"][bid] = {"label": it.get("break") or "Break", "until": it.get("until"), "mins": it.get("mins")}
                    new.append(bid)
                    continue
                # a LiveHeats heat with the same division, round and number if the draw has one; else typed in
                hid = None
                for dv in (draw or {}).get("divisions", []):
                    if dv["name"].lower() == str(it["div"]).lower():
                        hid = next((h["id"] for h in dv["heats"] if h["round"] == it["round"] and h["no"] == it["no"]), None)
                if not hid:
                    hid = manual_heat(it["div"], it.get("event") or "", it["round"], it["no"])
                if hid not in done and hid not in new:
                    new.append(hid)
            program["items"] = done + new
            program["timing"] = dict(tp.get("timing") or {})
            program["mode"] = "on"
            save_program()
            return "ok"
    return "not allowed"


def program_list():
    out = []
    cur = (S["race_heat"] if S["state"] == "RACING" else S["heat"]) or {}
    nxt = prog_after(cur.get("heat_id"), 2) if program["items"] else []
    times = est_times()
    for i, hid in enumerate(program["items"]):
        if hid in program["breaks"]:
            b = program["breaks"][hid]
            out.append({"id": hid, "brk": True, "label": b.get("label"), "until": b.get("until"), "mins": b.get("mins"),
                        "est": times.get(hid)})
            continue
        dv, h = heat_lookup(hid)
        out.append({"id": hid, "div": dv["name"] if dv else None, "div_id": dv["id"] if dv else None,
                    "round": h["round"] if h else None, "no": h["no"] if h else None,
                    "time": h.get("time") if h else None, "crews": len(h["crews"]) if h else 0,
                    "raced": raced.get(hid), "missing": not h,
                    "now": hid == cur.get("heat_id"), "next": nxt.index(hid) + 1 if hid in nxt else 0,
                    "est": times.get(hid), "checkin": checkin.get(hid, {})})
    for o in out:
        dv, _ = heat_lookup(o["id"])
        o["manual"] = bool(dv and dv.get("manual"))
    return {"mode": program["mode"], "items": out, "ver": program["ver"], "have_heats": have_heats(),
            "timing": program.get("timing") or {}, "templates": sorted(templates),
            "lh": bool((draw or {}).get("schedule")), "lh_src": (draw or {}).get("schedule_src", "")}


def program_summary():
    cur = (S["race_heat"] if S["state"] == "RACING" else S["heat"]) or {}
    left = len(prog_after(cur.get("heat_id"))) if program["items"] else 0
    sched = (draw or {}).get("schedule") or []
    behind = None
    if cur.get("heat_id"):
        dv, h = heat_lookup(cur["heat_id"])
        if h and h.get("time"):
            try:
                when = datetime.fromisoformat(h["time"].replace("Z", "+00:00"))
                behind = round((datetime.now(when.tzinfo) - when).total_seconds() / 60)
            except ValueError:
                behind = None
    if behind is None and cur.get("heat_id") and (program.get("timing") or {}).get("start") and cur["heat_id"] not in raced:
        p = (est_times().get(cur["heat_id"]) or {}).get("plan")
        if p:
            behind = round((datetime.now() - hm_today(p)).total_seconds() / 60)
    return {"mode": program["mode"], "total": len(program["items"]), "left": left, "ver": program["ver"],
            "manual": sum(len(d["heats"]) for d in program["manual"]),
            "warn": program["mode"] == "on" and left < 2,
            "lh": bool(sched), "lh_changed": bool(program["lh_sig"] and sched and ",".join(sched) != program["lh_sig"]),
            "behind": behind}


def heat_info(dv, h):
    return {"div_id": dv["id"], "div": dv["name"], "heat_id": h["id"], "round": h["round"], "no": h["no"],
            "crews": {str(lane): name for lane, name in h["crews"]}, "clubs": dict(h.get("clubs") or {}),
            "members": dict(h.get("members") or {})}


def select_heat(data):
    """data: {div, heat} to choose, {next: true} for the following heat, {clear: true} for none"""
    with lock:
        if prog_on() and not data.get("swap"):
            # the program decides the order; Admin changes it on the Program tab
            program_sync()
            return "ok" if data.get("next") else "The program decides the heat - change the order on the Program tab"
        if data.get("clear"):
            S["heat"] = None
            save_settings()
            return "ok"
        if data.get("swap"):
            # move a crew to another lane (e.g. a broken button): swaps the two lanes' crews
            if S["state"] == "RACING":
                return "Swap lanes between races"
            if not S["heat"]:
                return "Choose a heat first"
            try:
                a, b = [str(int(x)) for x in data["swap"]]
            except (TypeError, ValueError):
                return "not allowed"
            h = dict(S["heat"])
            for key in ("crews", "clubs", "members"):          # the crew's club and people move with it
                m = dict(h.get(key) or {})
                ca, cb = m.pop(a, None), m.pop(b, None)
                if ca:
                    m[b] = ca
                if cb:
                    m[a] = cb
                h[key] = m
            h["swaps"] = (h.get("swaps") or []) + [[int(a), int(b)]]
            S["heat"] = h
            save_settings()
            return "ok"
        if not have_heats():
            return "No heats yet - load the LiveHeats draw or add heats on the Program tab"
        div_id = str(data.get("div") or (S["heat"] or {}).get("div_id") or "")
        dv = next((x for x in all_divisions() if x["id"] == div_id), None)
        if not dv:
            return "Division not found"
        if data.get("next"):
            cur = (S["heat"] or {}).get("heat_id")
            ids = [h["id"] for h in dv["heats"]]
            if cur not in ids:
                return "Choose a heat first"
            if ids.index(cur) + 1 >= len(ids):
                return "That was the last heat in this division"
            h = dv["heats"][ids.index(cur) + 1]
        else:
            h = next((x for x in dv["heats"] if x["id"] == str(data.get("heat"))), None)
            if not h:
                return "Heat not found in the loaded draw"
        S["heat"] = heat_info(dv, h)
        if dv["event"] or dv.get("manual"):
            S["event"] = dv["event"]           # the division says which event it is
        save_settings()
    return "ok"


MARSH_NEED = 3     # heats of patients seated in marshalling, ready to go

def marsh_window():
    """(about-to-race heat or None, heats still to marshal in order: the first is being marshalled now)"""
    now, nxt = upcoming(8)
    about = S["heat"] if S["state"] in ("IDLE", "ARMED", "DONE") and S["heat"] else None
    aid = (about or {}).get("heat_id")
    run = (S["race_heat"] or {}).get("heat_id") if S["state"] == "RACING" else None
    hs = ([now] if now else []) + list(nxt)
    W = [h for h in hs if h["heat_id"] not in (aid, run) and h["heat_id"] not in raced and h["heat_id"] not in sent]
    return about, W


def patient_alert(hid, lane, win=None):
    """call | late | now | None - should this crew's patients be at marshalling?  win: marsh_window(), if already worked out"""
    if hid in sent or hid in raced or checkin.get(hid, {}).get(str(lane)):
        return None
    if calls.get(hid, {}).get(str(lane)):
        return "call"
    about, W = win or marsh_window()
    if about and about["heat_id"] == hid:
        return "late"
    ids = [h["heat_id"] for h in W[:MARSH_NEED + 1]]
    if hid in ids:
        return "late" if ids.index(hid) == 0 else "now"
    return None


def marsh_status():
    """How marshalling is keeping up – for the timing desk chip. None until marshalling is used today."""
    if not (checkin or sent):
        return None
    now, nxt = upcoming(8)
    about = S["heat"] if S["state"] in ("IDLE", "ARMED", "DONE") and S["heat"] else None
    aid = (about or {}).get("heat_id")
    hs = ([now] if now else []) + list(nxt)
    def done(h):
        ck = checkin.get(h["heat_id"], {})
        lanes = list(h.get("crews") or {}) or [str(l) for l in S["lanes"]]
        return bool(lanes) and all(ck.get(str(l)) for l in lanes)
    run = (S["race_heat"] or {}).get("heat_id") if S["state"] == "RACING" else None
    # heats after the one about to race: ready = patients sent out, or every crew reported
    U = [h for h in hs if h["heat_id"] not in (aid, run) and h["heat_id"] not in raced]
    ready = lambda h: h["heat_id"] in sent or done(h)
    target = min(MARSH_NEED, len(U))
    seated = sum(1 for h in U[:MARSH_NEED] if ready(h))
    call = next((h for h in U if not ready(h)), None)
    return {"need": MARSH_NEED, "target": target, "seated": seated, "call": call and call["no"],
            "late": about["no"] if about and aid not in sent and aid not in raced else None}


def upcoming(n=2):
    # the heat on now (or next up) and the heats after it in the same division
    now = S["race_heat"] if S["state"] == "RACING" else S["heat"]
    nxt = []
    if prog_on():
        for hid in prog_after((now or {}).get("heat_id"), n):
            dv, h = heat_lookup(hid)
            if h:
                nxt.append(heat_info(dv, h))
        return now, nxt
    if now:
        dv = next((x for x in all_divisions() if x["id"] == now.get("div_id")), None)
        if dv:
            ids = [h["id"] for h in dv["heats"]]
            if now.get("heat_id") in ids:
                for h in dv["heats"][ids.index(now["heat_id"]) + 1:][:n]:
                    nxt.append(heat_info(dv, h))
    return now, nxt


def draw_info():
    if not draw:
        return None
    return {"id": draw["id"], "name": draw["name"], "loaded_at": draw.get("loaded_at"),
            "divisions": len(draw["divisions"]), "heats": sum(len(d["heats"]) for d in draw["divisions"])}


# ---------------- history (the app's own copy) ----------------
def load_history():
    if not os.path.exists(HIST_FILE):
        return
    with open(HIST_FILE, encoding="utf-8") as fh:
        for ln in fh:
            ln = ln.strip()
            if ln:
                try:
                    history.append(json.loads(ln))
                    note_raced(history[-1])
                except ValueError:
                    pass


def backup_targets():
    # only sticks that have a folder called IRB_backup at the top (so nothing else is touched)
    return [p for pat in ("/media/*/IRB_backup", "/media/*/*/IRB_backup", "/mnt/*/IRB_backup")
            for p in glob.glob(pat) if os.path.isdir(p)]


def backup():
    try:
        dests = backup_targets()
        if not dests:
            with lock:
                S["backup"] = {"ok": False, "msg": "No backup stick found"}
            return
        for dst in dests:
            out = os.path.join(dst, "timing_data")
            os.makedirs(out, exist_ok=True)
            for f in os.listdir(DATA):
                src = os.path.join(DATA, f)
                if os.path.isfile(src):
                    shutil.copy2(src, os.path.join(out, f))
        with lock:
            S["backup"] = {"ok": True, "at": datetime.now().strftime("%H:%M:%S"), "where": ", ".join(dests)}
    except OSError as e:
        with lock:
            S["backup"] = {"ok": False, "msg": "Backup failed: %s" % e}


def note_raced(d):
    h = d.get("heat")
    if h and h.get("heat_id"):
        raced[h["heat_id"]] = d.get("race")


def save_result(d):
    key = (d.get("race"), d.get("version"))
    for h in reversed(history):
        if (h.get("race"), h.get("version")) == key:
            if h.get("rows") == d.get("rows") and h.get("changes") == d.get("changes"):
                return          # already have this exact result (re-sent)
            break
    f = flags.get(str(d.get("race")), {})
    if f.get("entered"):
        prev = next((h for h in reversed(history) if h.get("race") == d.get("race")), None)
        if prev and (prev.get("rows") != d.get("rows") or prev.get("ties") != d.get("ties")):
            f.pop("entered", None)              # back on the list: LiveHeats has the old result
            f["changed"] = datetime.now().strftime("%H:%M")
            f.setdefault("log", []).append([datetime.now().strftime("%H:%M:%S"), "timing box", "changed after it was entered in LiveHeats"])
            save_flags()
    rec = dict(d)
    rec["saved_at"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    vn = venue_by_id(LOC["venue"])
    if vn:
        rec["venue"] = vn["name"]
    first = next((h for h in history if h.get("race") == d.get("race") and h.get("cond")), None)
    rec["cond"] = first["cond"] if first else cond_now(int((d.get("go_wall") or time.time()) * 1000))
    if MODE["v"] == "basic" and not d.get("practice"):     # written down off the screen, not entered in LiveHeats
        fb = flags.setdefault(str(d.get("race")), {})
        if not fb.get("basic"):
            fb["basic"] = True
            fb.setdefault("skip", {"at": datetime.now().strftime("%H:%M"), "by": "Basic mode", "why": "Basic mode"})
            save_flags()
    history.append(rec)
    with open(HIST_FILE, "a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec) + "\n")


def log_raw(line):
    name = os.path.join(DATA, "pico_log_%s.txt" % datetime.now().strftime("%Y-%m-%d"))
    with open(name, "a", encoding="utf-8") as fh:
        fh.write("%s  %s\n" % (datetime.now().strftime("%H:%M:%S.%f")[:-3], line))


def fmt_s(us):
    return "" if us is None else "%d.%02d" % (us // 1_000_000, (us % 1_000_000) // 10_000)


CS = 10_000                                    # one hundredth of a second, in microseconds


def to_hundredths(d):
    """Times are kept to the hundredth (cut, not rounded, like a stopwatch). Crews on the same hundredth
    share the place (=2, =2, 4). The raw presses stay in the timing box's log only.
    Basic: a lane with no presses at all is a DNF – an empty lane or a crew that didn't finish."""
    rows = d.get("rows") or []
    for r in rows:
        if r.get("t_us") is not None:
            r["t_us"] -= r["t_us"] % CS
        for k in ("presses_us", "outs_us", "early_us"):
            if r.get(k):
                r[k] = [x - x % CS for x in r[k]]
        if MODE["v"] == "basic" and not r.get("presses_us") and not r.get("place") and r.get("status") not in ("DQ", "DNF"):
            r["status"] = "DNF"
    ties = set(d.get("ties") or [])
    placed = sorted([r for r in rows if r.get("place")],
                    key=lambda r: (r["place"], r["t_us"] if r.get("t_us") is not None else 1 << 62, r["lane"]))
    prev = None
    for i, r in enumerate(placed):
        same = prev is not None and (r["lane"] in ties or (r.get("t_us") is not None and r["t_us"] == prev.get("t_us")))
        r["place"] = prev["place"] if same else i + 1
        if same:
            ties.add(r["lane"])
        prev = r
    d["ties"] = sorted(ties)
    if d.get("co"):
        co_review(d)
    return d


def history_csv(recs=None, flg=None):
    history_ = history if recs is None else recs
    flags_ = flags if flg is None else flg
    latest = {}
    for h in history_:
        latest[h.get("race")] = max(latest.get(h.get("race"), -1), h.get("version", 0))
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["saved_at", "race", "event", "division", "round", "heat", "version", "final", "legs", "lane", "crew", "place",
                "time_s", "behind_s", "status", "dq_code", "presses_s", "officials_changes", "changes_by", "note", "video_go",
                "venue", "air_c", "wind_kmh", "wind_dir", "gust_kmh", "swell_m", "swell_period_s", "swell_dir", "water_c",
                "tide_m", "tide", "next_tide", "uv", "conditions_from", "changeovers", "co_event", "changeover_s", "early_tag_s"])
    for h in history_:
        ch = "; ".join("lane %s %s" % (k, v) for k, v in sorted(h.get("changes", {}).items()))
        if h.get("legs_set"):
            ch = ("legs set to %d; " % h["legs_set"]) + ch
        final = "yes" if latest.get(h.get("race")) == h.get("version") else "no"
        ht = h.get("heat") or {}
        crews = ht.get("crews") or {}
        fl = flags_.get(str(h.get("race")), {})
        by = "; ".join("%s %s: %s" % tuple(x) for x in fl.get("log", []))
        go = datetime.fromtimestamp(h["go_wall"]).strftime("%H:%M:%S.%f")[:-3] if h.get("go_wall") else ""
        c = h.get("cond") or {}
        nt = c.get("next_tide") or {}
        cc = [h.get("venue") or c.get("venue", ""), c.get("air", ""), c.get("wind", ""), compass_py(c.get("wind_dir")), c.get("gust", ""),
              c.get("swell", ""), c.get("swell_per", ""), compass_py(c.get("swell_dir")), c.get("water", ""), c.get("tide_h", ""),
              c.get("tide_state", ""), ("%s %s" % (nt["type"], datetime.fromtimestamp(nt["t"] / 1000).strftime("%H:%M"))) if nt else "",
              c.get("uv") if c.get("uv") is not None else "",
              ("forecast %s" % datetime.fromtimestamp(c["forecast_at"] / 1000).strftime("%H:%M")) if c.get("forecast_at") else ""]
        win = min(((r["place"], r["t_us"]) for r in h.get("rows", []) if r.get("place") and r.get("t_us") is not None), default=(0, None))[1]
        for r in h.get("rows", []):
            t = r.get("t_us")
            bh = fmt_s(t - t % CS - (win - win % CS)) if (r.get("place") and t is not None and win is not None and t - t % CS > win - win % CS) else ""
            w.writerow([h.get("saved_at"), h.get("race"), h.get("event") or "", ht.get("div", ""), ht.get("round", ""),
                        ht.get("no", ""), h.get("version"), final, h.get("legs"),
                        r.get("lane"), crews.get(str(r.get("lane")), ""), r.get("place") or "", fmt_s(t), bh, r.get("status"),
                        fl.get("dq", {}).get(str(r.get("lane")), "") if r.get("status") == "DQ" else "",
                        ";".join(fmt_s(x) for x in r.get("presses_us", [])), ch, by, fl.get("note", ""), go] + cc
                       + ["on" if h.get("co") else "", h.get("co_event", "") if h.get("co_event") != "single" else "",
                          ";".join(fmt_s(x) for x in r.get("co_us", [])), fmt_s(r.get("early_tag_us"))])
    return out.getvalue()


# ---------------- Pico link ----------------
def find_port():
    if PICO_PORT:
        return PICO_PORT
    for p in serial.tools.list_ports.comports():
        if p.vid == PICO_VID:
            return p.device
    return None


def handle_line(line):
    log_raw(line)
    if not line.startswith("@"):
        if line.strip():
            messages.append([datetime.now().strftime("%H:%M:%S"), line])
        S["at_prompt"] = line.startswith(">>>")
        return
    try:
        d = json.loads(line[1:])
    except ValueError:
        return
    ev = d.get("ev")
    S["at_prompt"] = False
    if ev == "pin_reset":
        threading.Thread(target=pin_reset_from_box, daemon=True).start()     # takes the lock itself
        return
    if ev == "hello":
        S["fw"] = d.get("fw")
        S["lanes"] = d.get("lanes", [])
        S["race"] = d.get("race", 0)
        S["min_leg_s"] = d.get("min_leg_s", 15)
        S["app_start"] = bool(d.get("app_start"))
        S["ties"] = bool(d.get("ties"))
        S["has_test"] = bool(d.get("test"))
        S["beat"] = bool(d.get("beat"))
        S["minleg_cmd"] = bool(d.get("minleg_cmd"))
        S["lanes_max"] = int(d.get("lanes_max") or len(S["lanes"]))
        S["lanes_cmd"] = bool(d.get("lanes_cmd"))
        S["estop_cmd"] = bool(d.get("estop_cmd"))
        S["batt_cmd"] = bool(d.get("batt_cmd"))
        S["batt_on"] = bool(d.get("batt"))
        if not S["batt_on"]:
            S["batt"] = None
        S["estop_fitted"] = bool(d.get("estop_fitted"))
        S["estop_req"] = bool(d.get("estop_req"))       # timing box v3.12+: the E-stop is required to race
        if not S["estop_cmd"]:
            S["estop"] = False
        if d.get("clock") and ser:
            try:                    # give the Pico the real date and time for its history file
                ser.write(("clock %s\r\n" % datetime.now().strftime("%Y %m %d %H %M %S")).encode())
            except (serial.SerialException, OSError):
                pass
        S["co_cmd"] = bool(d.get("co_cmd"))
        BOXDOG["hello"] = True
        S["order_cmd"] = bool(d.get("order_cmd"))       # timing box v3.14+: lane order set from the beach
        S["order"] = [int(x) for x in d.get("order") or []] or None
        lg = d.get("learning")                          # v3.15: still setting the lane order after a reconnect
        S["learn"] = [int(x) for x in lg] if isinstance(lg, list) else None
        pico_minleg()
        pico_lanes()
        if S["co_cmd"] and bool(d.get("co")) != S["co"]:
            pico_co()                       # only if the box disagrees with the app's switch
    elif ev == "co_state":
        S["co"] = bool(d.get("on"))
        if d.get("msg"):
            note_held("Changeovers not switched - " + str(d["msg"]))
    elif ev == "lanes":
        S["lanes"] = [int(x) for x in d.get("lanes") or []]
        S["lanes_max"] = int(d.get("max") or S["lanes_max"])
        if d.get("refused"):
            note_held("Lanes not changed - the timing box was in a race or the button test. Try again between races.")
    elif ev == "minleg":
        S["min_leg_s"] = d.get("s", 15)
    elif ev == "order_learn":
        S["learn"] = [int(x) for x in d.get("order") or []]
    elif ev == "order":
        was = S["learn"]
        S["order"] = [int(x) for x in d.get("order") or []] or None
        S["learn"] = None if d.get("learning") is None else [int(x) for x in d["learning"]]
        S["lanes"] = list(range(1, int(d.get("lanes") or len(S["lanes"])) + 1))
        if d.get("refused"):
            note_held("Lane order not changed - set it between races (and with the emergency stop off).")
        elif was is not None and S["learn"] is None and LANES["use"] != len(S["lanes"]):
            LANES["use"] = len(S["lanes"])          # the buttons pressed are the lanes racing
            save_settings()
    elif ev == "state":
        new = d.get("state")
        if new == "RACING" and S["state"] != "RACING":
            S["go_at"] = time.time()
            S["live"] = {}
            S["race_event"] = find_event(S["event"])   # the event is fixed at GO
            S["race_heat"] = S["heat"] if MODE["v"] != "basic" else None    # and so is the heat (Basic has none)
            S["race_go_wall"] = S["go_at"]
        if new == "DONE" and S["state"] == "RACING" and draw:
            threading.Thread(target=auto_reload, daemon=True).start()
        if new in ("ARMED", "IDLE"):
            S["live"] = {}
        if new == "ARMED":
            S["results"] = None
            S["estop_stopped"] = None
        S["state"] = new
        S["race"] = d.get("race", S["race"])
    elif ev == "running":
        S["go_at"] = time.time() - d.get("elapsed_us", 0) / 1e6
        S["race_go_wall"] = S["race_go_wall"] or S["go_at"]
        S["live"] = {k: list(v) for k, v in d.get("hits", {}).items()}
    elif ev == "hit":
        S["live"].setdefault(str(d["lane"]), []).append(d["t_us"])
    elif ev == "faults":
        S["faults"] = d.get("list", [])
        S["faults_racing"] = bool(d.get("racing"))
    elif ev == "test":
        on = bool(d.get("on"))
        if on and not S["test"]:
            S["test_seen"] = []
            S["test_count"] = {}
            S["test_last"] = None
            S["test_clash"] = []
        if S["test"] and not on and S["learn"] is not None:
            S["test_seen"] = []                     # that was setting the lane order, not a button test
        elif S["test"] and not on:
            # the lanes pressed in the test say which lanes are racing today: the top one pressed is the count.
            # Lanes in use above it aren't "missing" - the desk is asked whether they're racing (lanes_ask).
            pressed = [int(x[5:]) for x in S["test_seen"] if x.startswith("Lane ") and x[5:].isdigit()]
            top = max(pressed) if pressed else 0
            upto = top or max(S["lanes"] or [0])
            need = ["Lane %d" % l for l in range(1, upto + 1)] + ["SET", "GO", "FINISH"] + (["E-STOP"] if S["estop_req"] else [])
            S["last_test"] = {"date": datetime.now().strftime("%Y-%m-%d"), "at": datetime.now().strftime("%H:%M"),
                              "top": top, "lanes_was": len(S["lanes"]),
                              "seen": list(S["test_seen"]), "missing": [x for x in need if x not in S["test_seen"]],
                              "clash": ["%s + %s%s" % (c["a"], c["b"], "" if c["status"] == "fault" else " (not re-checked)")
                                        for c in S["test_clash"]]}
            save_settings()
        S["test"] = on
    elif ev == "input":
        if S["test"]:
            name = d.get("name")
            if name not in S["test_seen"]:
                S["test_seen"].append(name)
            S["test_count"][name] = S["test_count"].get(name, 0) + 1
            S["test_last"] = name
            if clash_skip[0] == name and time.time() - clash_skip[1] < 1:
                clash_skip[0] = None          # this press was the second half of a together-press
            else:
                # a press on its own: a "suspect" pair clears once both its buttons have worked alone
                for c in S["test_clash"]:
                    if c["status"] == "suspect" and name in (c["a"], c["b"]) and name not in c["clean"]:
                        c["clean"].append(name)
                S["test_clash"] = [c for c in S["test_clash"]
                                   if not (c["status"] == "suspect" and len(c["clean"]) == 2)]
    elif ev == "clash":
        if S["test"]:
            a, b = d.get("a"), d.get("b")
            clash_skip[0], clash_skip[1] = b, time.time()
            c = next((x for x in S["test_clash"] if {x["a"], x["b"]} == {a, b}), None)
            if c:
                c["status"] = "fault"         # together again: real wiring fault, stays for this test
                c["times"] += 1
                c["ms"] = d.get("ms")
            else:
                S["test_clash"] = (S["test_clash"] + [{"a": a, "b": b, "ms": d.get("ms"), "times": 1,
                                                       "status": "suspect", "clean": []}])[-10:]
    elif ev == "batt":
        S["batt"] = d.get("v")
        S["batt_at"] = time.time()
        batt_log(S["batt"])
    elif ev == "box_temp":
        c = d.get("c")
        if isinstance(c, (int, float)) and -20 < c < 110:
            S["box_temp"], S["box_temp_at"] = round(c, 1), time.time()
            if S["box_max"] is None or c > S["box_max"] or S.get("box_day") != datetime.now().strftime("%Y-%m-%d"):
                S["box_max"], S["box_max_at"], S["box_day"] = round(c, 1), datetime.now().strftime("%H:%M"), datetime.now().strftime("%Y-%m-%d")
    elif ev == "batt_cfg":
        S["batt_on"] = bool(d.get("on"))
        if not S["batt_on"]:
            S["batt"] = None
    elif ev == "estop":
        on = bool(d.get("on"))
        S["estop_fitted"] = bool(d.get("fitted", S["estop_fitted"]))
        if on and not S["estop"]:
            S["estop_at"] = time.time()
            S["estop_stopped"] = d.get("stopped")
            S["live"] = {}
            messages.append([datetime.now().strftime("%H:%M:%S"), "EMERGENCY STOP pressed" +
                             (" - race %s stopped, re-run the heat" % d["stopped"] if d.get("stopped") else "")])
        elif not on and S["estop"]:
            messages.append([datetime.now().strftime("%H:%M:%S"), "Emergency stop released"])
        S["estop"] = on
        if d.get("refused"):
            note_held("E-stop setting not changed - the timing box was in a race. Try again between races.")
    elif ev == "recall":
        messages.append([datetime.now().strftime("%H:%M:%S"), "Recall - race cancelled"])
    elif ev == "results":
        to_hundredths(d)
        ev_info = S["race_event"] or find_event(S["event"])
        if ev_info and ev_info["legs"]:
            d["event"] = ev_info["name"]          # just the name - legs come from the presses
        heat = (S["race_heat"] or S["heat"]) if MODE["v"] != "basic" else None
        if heat:
            d["heat"] = heat
        if S["race_go_wall"]:
            d["go_wall"] = round(S["race_go_wall"], 3)
        if S["practice"]:
            d["practice"] = True               # practice: shown, never saved or queued
            S["results"] = d
            h = d.get("heat") or {}
            if h.get("heat_id") and h["heat_id"] not in raced:
                raced[h["heat_id"]] = "P%s" % d.get("race")     # the program moves on, as on the day
                practice_raced.add(h["heat_id"])
            return
        o = S["order"] or []
        if o and o != sorted(o):
            d["order"] = o[:len(d.get("rows") or o)]   # lane -> socket on the box, kept with the race
        S["results"] = d
        save_result(d)
        note_raced(d)
        threading.Thread(target=backup, daemon=True).start()


def safe_handle(line):
    # A bad line or a full disk must never stop the link to the Pico.
    global last_rx
    last_rx = BOXDOG["rx"] = time.time()
    if BOXDOG["step"]:
        note("Timing box answering again")
        BOXDOG.update(step=0, told=False)
        S["box_stuck"] = False
    try:
        with lock:
            handle_line(line)
    except Exception as e:
        print("Problem handling a Pico message:", e)


def note(text):
    print(text)
    with lock:
        messages.append([datetime.now().strftime("%H:%M:%S"), text])


def note_held(text):
    """note() for code that already holds the lock (the Pico line handler) - taking it again would hang"""
    print(text)
    messages.append([datetime.now().strftime("%H:%M:%S"), text])


STOPPING = threading.Event()      # set before a restart: the Pico link closes its own port, then says so
PORT_FREE = threading.Event()


def serial_loop():
    # never stops for good: anything unexpected is noted and the link starts again
    while not STOPPING.is_set():
        try:
            serial_loop_once()
        except Exception as e:
            with lock:
                S["connected"] = False
            note("Timing box link restarted after an error: %s" % str(e)[:120])
            time.sleep(2)
    PORT_FREE.set()


def box_dog(s):
    """keep the link to the timing box alive (called every 0.2 s from the serial loop)"""
    if PICO_UPD["busy"] or PICO_UPD["wait"] or PICO_UPD["job"]:
        BOXDOG["rx"] = time.time()                     # an update is talking to the box itself
        return
    now = time.time()
    if not BOXDOG["hello"] and now - BOXDOG["asked"] > 4:
        if BOXDOG["tries"] < 6:
            s.write(b"\r\nj\r\n")                    # no hello yet: ask again
            BOXDOG.update(asked=now, tries=BOXDOG["tries"] + 1)
            if BOXDOG["tries"] == 2:
                note("Timing box didn't say hello - asking again")
        elif BOXDOG["tries"] == 6:
            BOXDOG["tries"] = 7
            note("Timing box isn't introducing itself - unplug its USB cable, wait 3 seconds and plug it back in")
    q = now - (BOXDOG["rx"] or now)
    st = BOXDOG["step"]
    if st == 4 and now - BOXDOG["cycle"] > 120:
        BOXDOG.update(step=0)                          # still stuck: go round again every 2 minutes, quietly
        st = 0
        q = max(q, DOG_ASK + 0.1)
    say = (lambda m: note(m)) if not BOXDOG["told"] else (lambda m: None)
    if q > DOG_ASK and st < 1:
        BOXDOG["step"] = 1
        say("Timing box quiet for %d s - asking it to report in" % q)
        s.write(b"\r\nj\r\n")
    elif q > DOG_REOPEN and st < 2:
        BOXDOG["step"] = 2
        say("Timing box still quiet - reopening its USB link")
        raise serial.SerialException("timing box quiet")
    elif q > DOG_RESET and st < 3:
        BOXDOG["step"] = 3
        if racing_now():
            say("Timing box quiet during a race - not restarting it; check its USB cable")
        else:
            say("Timing box still quiet - restarting its program")
            s.write(b"\r\x03")
            time.sleep(0.1)
            s.write(b"\x03")
            time.sleep(0.3)
            s.write(b"\x04")                          # soft reboot: main.py starts again
            BOXDOG.update(hello=False, asked=now, tries=1)
    elif q > DOG_STUCK and st < 4:
        BOXDOG.update(step=4, cycle=now)
        S["box_stuck"] = True
        say("Timing box not answering - unplug its USB cable, wait 3 seconds and plug it back in")
        BOXDOG["told"] = True


def serial_loop_once():
    global ser, last_rx
    told = None               # last problem printed, so it isn't repeated every 2 s
    busy_since = None
    while not STOPPING.is_set():
        port = find_port()
        if not port:
            with lock:
                S["connected"] = False
                S["port"] = None
            if told != "none":
                note("Waiting for the timing box - plug its USB cable into the Pi.")
                told = "none"
            time.sleep(2)
            continue
        s = None
        opened = False
        try:
            s = serial.Serial(port, 115200, timeout=0.2, write_timeout=1)
            opened = True
            with lock:
                ser = s
                S["connected"] = True
                S["port"] = port
            note("Timing box connected on %s" % port)
            last_rx = time.time()
            told = None
            busy_since = None
            s.write(b"\r\n")           # end any half line left in the box's input (it would spoil the j)
            time.sleep(0.15)
            s.write(b"j\r\n")           # ask for full status
            BOXDOG.update(hello=False, asked=time.time(), tries=1)
            BOXDOG["rx"] = BOXDOG["rx"] or time.time()
            buf = b""
            while not STOPPING.is_set():
                if PICO_UPD["job"]:             # timing box update: this thread owns the port meanwhile
                    job, PICO_UPD["job"] = PICO_UPD["job"], None
                    with lock:
                        ser = None
                    try:
                        pico_flash(s, job)
                    finally:
                        buf = b""
                        with lock:
                            ser = s
                pico_wait_check()
                box_dog(s)
                chunk = s.read(512)
                if chunk:
                    buf += chunk
                    while b"\n" in buf:
                        ln, buf = buf.split(b"\n", 1)
                        safe_handle(ln.decode("utf-8", "ignore").rstrip("\r"))
                elif buf.startswith(b">>>"):
                    safe_handle(buf.decode("utf-8", "ignore"))
                    buf = b""
        except (serial.SerialException, OSError) as e:
            msg = str(e)
            with lock:
                S["connected"] = False
                S["estop"] = False
                ser = None
            if opened:
                # it was working, so the cable was pulled or the Pico reset
                note("Timing box unplugged or reset - reconnecting...")
                told = "lost"
            elif "Access is denied" in msg or "busy" in msg.lower() or "PermissionError" in msg:
                # also said for a moment while the timing box is being plugged in
                busy_since = busy_since or time.time()
                if told not in ("busy", "lost", "stuck"):
                    note("Timing box port is in use by another program.")
                    told = "busy"
                elif told == "busy" and time.time() - busy_since > 10:
                    note("Timing box port still in use - unplug its USB cable, wait 3 seconds and plug it back in.")
                    told = "stuck"
            elif told != "other":
                note("Can't open the timing box port: %s" % msg)
                told = "other"
        finally:
            # a port stays locked until it is closed, so always let go of it.
            if s is not None:
                with lock:
                    if ser is s:
                        ser = None
                try:
                    s.close()
                except Exception:
                    pass
        if not STOPPING.is_set():
            time.sleep(2)


ADJUST = re.compile(r"^(ok|place|dq|dnf|clear|legs|tie)\b")
CMD_OK = re.compile(r"^(f|j|p|set|go|test on|test off|order learn|order undo|order done|order cancel|order reset|tie \d+|ok \d+|place \d+ \d+|dq \d+|dnf \d+|clear|clear \d+|legs \d+)$")


def pico_lanes():
    # tell the timing box how many lanes are in use (v3.6 or later); the rest are ignored
    n = LANES["use"]
    if ser and S.get("lanes_cmd") and n and n != len(S["lanes"]):
        try:
            ser.write(("lanes %d\r\n" % min(n, S["lanes_max"] or n)).encode())
        except (serial.SerialException, OSError):
            pass


def lanes_action(d):
    if d.get("keep"):                       # the test suggested a different number - keep what's set
        if S.get("last_test"):
            S["last_test"]["lanes_ok"] = True
            save_settings()
        return "ok"
    try:
        n = int(d.get("n"))
    except (TypeError, ValueError):
        return "Pick a number of lanes"
    top = S["lanes_max"] or 10
    if not 1 <= n <= top:
        return "Pick 1 to %d lanes" % top
    if S["state"] in ("ARMED", "RACING") or S.get("test"):
        return "Change the lanes between races"
    LANES["use"] = n
    save_settings()
    if ser and S.get("lanes_cmd"):
        pico_lanes()
        return "ok"
    if ser:
        return "Saved - the timing box needs program v3.6 or newer to switch lanes off (System › Kit owner › Updates)"
    return "ok"


def pico_co():
    # the changeovers switch lives in the app (off at power-up); the timing box follows it (v3.13 or later)
    if ser and S.get("co_cmd"):
        try:
            ser.write(("co %s\r\n" % ("on" if S["co"] else "off")).encode())
        except (serial.SerialException, OSError):
            pass


def co_set(on):
    if S["state"] in ("ARMED", "RACING"):
        return "Switch changeovers between races"
    if S["test"]:
        return "Not during the button test"
    if ser and not S.get("co_cmd"):
        return "The timing box needs program v3.13 or newer for changeovers (System › Kit owner › Updates)"
    S["co"] = bool(on)
    pico_co()
    return "ok"


CO_EVENTS = {"H": "single", "HH": "Mass Rescue", "HOH": "Teams Rescue", "HOHHOHOHOH": "IRB Relay"}
CO_LEGS = {"Mass Rescue": ["Out", "Back"], "Teams Rescue": ["Crew 1", "Crew 2"],
           "IRB Relay": ["Tube", "Mass – out", "Mass – back", "Teams – crew 1", "Teams – crew 2", "Rescue"]}


def co_review(d):
    """changeovers on: each lane's changeover times, an early press followed by more racing (= early tag-out),
    and which event the presses look like - only named when most lanes agree"""
    rows = d.get("rows") or []
    sigs = {}
    for r in rows:
        hs, outs, early = r.get("presses_us") or [], r.get("outs_us") or [], r.get("early_us") or []
        ev = sorted([(t, "H") for t in hs] + [(t, "O") for t in outs])
        sig = "".join(k for _, k in ev)
        if hs:
            sigs[sig] = sigs.get(sig, 0) + 1
        co = []
        for o in outs:                       # changeover = next driver's press minus the arrival before it
            arr = max([h for h in hs if h <= o], default=None)
            if arr is not None:
                co.append(o - arr)
        r["co_us"] = co
        later = sorted(hs + outs)
        tag = next((e for e in early if any(t > e for t in later)), None)
        if tag is not None:
            r["early_tag_us"] = tag
        else:
            r.pop("early_tag_us", None)
    n = sum(sigs.values())
    if sigs:
        sig, k = max(sigs.items(), key=lambda kv: kv[1])
        name = CO_EVENTS.get(sig)
        if name and (k >= 0.75 * n):
            d["co_event"] = name
            d["co_legs"] = CO_LEGS.get(name, [])
            return d
    d.pop("co_event", None)
    d.pop("co_legs", None)
    return d


def pico_minleg():
    # practice: crews can press again after 1 s; racing: 15 s (timing box v3.0 or later)
    if ser and S.get("minleg_cmd"):
        try:
            ser.write(("minleg %s\r\n" % ("1" if S["practice"] else "race")).encode())
        except (serial.SerialException, OSError):
            pass


def send_cmd(cmd, expect=None, who="", code=""):
    cmd = cmd.strip().lower()
    with lock:
        s = ser
        state = S["state"]
    if not s:
        return "Timing box not connected"
    global last_go_sent
    # A hold started on "Cancel" must not end a race that has since started, and a
    # SET or GO tapped on an out-of-date screen must not do the wrong thing.
    if expect and state not in str(expect).split("|"):
        return "Race state changed - nothing was sent"
    if cmd in ("set", "go") and not expect:
        return "not allowed"
    with lock:
        res = S["results"]
        locked = bool(res and is_confirmed(res.get("race")))
    if locked and ADJUST.match(cmd):
        return "Results are confirmed - press Reopen to change them"
    if cmd == "go" and expect == "ARMED":
        # a second tap (or a slow Wi-Fi retry) must never become a recall
        if time.time() - last_go_sent < 6:
            return "GO already sent"
        last_go_sent = time.time()
    try:
        if cmd == "restart":
            for b in (b"\x03", b"\x03", b"\x04"):    # stop, then soft reboot -> main.py runs again
                s.write(b)
                time.sleep(0.2)
            return "ok"
        if not CMD_OK.match(cmd):
            return "not allowed"
        s.write((cmd + "\r\n").encode())
    except (serial.SerialException, OSError):
        return "Timing box not connected"
    if ADJUST.match(cmd):
        with lock:
            res = S["results"]
            if res:
                f = flags.setdefault(str(res.get("race")), {})
                code = str(code or "").strip()[:60]
                w = cmd.split()
                codes = f.setdefault("dq", {})
                if w[0] == "clear" and len(w) == 1:
                    codes.clear()                     # undo all -> no DQ codes left
                elif w[0] == "dq" and code:
                    codes[w[1]] = code
                elif len(w) > 1 and w[0] in ("dq", "ok", "dnf", "place", "clear"):
                    codes.pop(w[1], None)             # lane changed again -> old code no longer applies
                f.setdefault("log", []).append([datetime.now().strftime("%H:%M:%S"), str(who or "?")[:30],
                                                cmd + (" (%s)" % code if cmd.startswith("dq ") and code else "")])
                save_flags()
    return "ok"


# ---------------- web server ----------------
def snapshot(role="master", local=True, tok=None):
    official = role in ("master", "admin")
    # built into text while locked, so the Pico thread can't change it half way through
    with lock:
        program_sync()
        d = {k: S[k] for k in ("connected", "port", "fw", "lanes", "lanes_max", "lanes_cmd", "state", "race", "faults", "live",
                               "results", "at_prompt", "min_leg_s", "event", "race_event", "app_start",
                               "heat", "race_heat", "co", "co_cmd", "order", "order_cmd", "learn")}
        d["draw"] = draw_info()
        for k in ("ties", "has_test", "test", "test_seen", "last_test", "faults_racing"):
            d[k] = S[k]
        d["raced"] = raced
        d["estop"] = {"on": S["estop"], "fitted": S["estop_fitted"], "cmd": S["estop_cmd"], "req": S["estop_req"],
                      "since": int(time.time() - S["estop_at"]) if S["estop"] and S["estop_at"] else None,
                      "stopped": S["estop_stopped"]}
        d["confirmed"] = bool(S["results"] and is_confirmed(S["results"].get("race")))
        d["queue_n"] = len([1 for r in history_summary() if to_enter(r.get("race"))])
        cur_race = (S["results"] or {}).get("race") if S["state"] == "DONE" else None
        d["unconfirmed"] = [r.get("race") for r in history_summary()
                            if r.get("race") != cur_race and not flags.get(str(r.get("race")), {}).get("confirmed")
                            and not flags.get(str(r.get("race")), {}).get("entered")
                            and not flags.get(str(r.get("race")), {}).get("basic")][-30:]
        d["today"] = datetime.now().strftime("%Y-%m-%d")
        d["mode"] = MODE["v"]
        d["loc"] = loc_view() if role in ("master", "admin") else None
        d["strip"] = board_strip()
        d["prev"] = prev_race(cur_race) if MODE["v"] == "basic" else None
        for k in ("test_count", "test_last", "test_clash", "beat", "batt", "practice", "backup"):
            d[k] = S[k]
        d["silent"] = bool(S["connected"] and S["beat"] and time.time() - (BOXDOG["rx"] or last_rx) > 7)
        d["box_stuck"] = bool(S.get("box_stuck"))
        d["batt_old"] = bool(S["batt_at"] and time.time() - S["batt_at"] > 60)
        d["batt_cfg"] = {"cmd": S["batt_cmd"], "on": S["batt_on"]}
        d["storage"] = storage_view()
        d["resil"] = dict(RESIL)
        d["box"] = {"temp": S["box_temp"], "max": S["box_max"], "max_at": S["box_max_at"],
                    "old": bool(S["box_temp_at"] and time.time() - S["box_temp_at"] > 60)} if S["box_temp"] is not None else None
        d["batt_use"] = batt_usage()
        d["phones"] = {"wifi": STATIONS["n"], "app": app_devices()}
        d["now_ms"] = int(time.time() * 1000)
        res = S["results"]
        d["res_flags"] = flags.get(str(res.get("race")), {}) if res else {}
        now, nxt = upcoming()
        d["now_heat"], d["next_heats"] = now, nxt
        d["program"] = program_summary()
        d["official"] = official
        d["role"] = role
        d["can_start"] = role in ("master", "starter")
        d["local"] = local
        d["claimable"] = can_claim() and not local
        d["lanes_use"] = LANES["use"]
        d["hs_ip"] = WIFI["hs_ip"] if WIFI["on"] else ""
        d["kit_id"] = kit_id()
        d["addrs"] = kit_addrs(official)
        d["coach"] = (COACHES.get(tok or "") or {}).get("club", "")
        if official:
            d["clubs"] = clubs_view()
            d["role_log"] = ROLE_LOG[-40:]
        d.update(access_view(role, tok))
        d["role_fix"] = role_fix
        d["brand"] = dict(BRAND, logo=int(os.path.getmtime(LOGO_FILE)) if os.path.exists(LOGO_FILE) else 0)
        if role == "master":
            d["update"] = update_view()
            d["pico_upd"] = pico_update_view()
            d["past_events"] = past_events()
            d["setup_done"] = SETUP["done"]
            d["owner"] = {"set": bool(OWNER["pin"]), "open": bool(OWNER["pin"]) and owner_ok(),
                          "mins": max(0, int((OWNER["open_until"] - time.time()) // 60) + 1) if OWNER["pin"] and owner_ok() else 0}
            d["kit"] = KIT["text"]
            d["remote"] = remote_view()
            d["sat_key"] = LOC["keys"].get("arcgis") or ""
            d["upd_key"] = bool(UPD_KEY["v"])
            mail_day()
            d["report"] = {"to": REPORT["to"], "from": REPORT["from"], "last": REPORT["last"], "queued": report_queued(), "err": REPORT.get("err", ""),
                           "web": bool(REPORT.get("web")), "kit": REPORT.get("kit", ""), "cap": mail_cap(), "sent": MAIL["sent"],
                           "held": MAIL["held"] if report_queued() else "", "key": REPORT.get("key", "") if owner_ok() else "",
                           "ready": report_ready()}
            d["wifi"] = {k: WIFI[k] for k in ("on", "mode", "name", "ip", "hotspot", "hs_ssid", "hs_ip", "saved", "busy", "msg")}
            d["inet"] = inet_view()
            d["power"] = {"on": IS_LINUX, "pi": IS_PI}
        hs = [x for x in (S["heat"], S["race_heat"], (S["results"] or {}).get("heat")) + tuple(nxt) if x]
        d["checkin"] = {x["heat_id"]: checkin.get(x["heat_id"], {}) for x in hs if x.get("heat_id")}
        d["sent"] = {x["heat_id"]: sent[x["heat_id"]] for x in hs if x.get("heat_id") in sent}
        d["next_break"] = next_break()
        d["marsh"] = marsh_status()
        d["pi_temp"] = pi_temp_view() if official or role in ("starter",) else None
        d["pwr"] = power_view() if official or role in ("starter",) else None
        d["poweroff"] = poweroff_view()
        d["elapsed"] = (time.time() - S["go_at"]) if (S["state"] == "RACING" and S["go_at"]) else None
        d["messages"] = list(messages)[-20:]
        d["app"] = APP_VERSION
        d["events"] = EVENTS
        return json.dumps(d)


def basic_order(rec, f=None):
    """finish order for the Basic screens: place + lane, or DNF / DQ / Checking. No times."""
    f = f if f is not None else flags.get(str(rec.get("race")), {})
    legs, ch, calls = rec.get("legs") or 0, rec.get("changes") or {}, f.get("calls") or {}
    out = []
    for x in rec.get("rows") or []:
        lane, n = x.get("lane"), len(x.get("presses_us") or [])
        c = calls.get(str(lane))
        if c in ("dnf", "dq"):
            lab = c.upper()
        elif x.get("status") in ("DQ", "DNF"):
            lab = x["status"]
        elif x.get("early_tag_us") is not None and str(lane) not in ch and not c:
            lab = "Checking"
        elif x.get("place"):
            lab = ""
        elif n and n != legs and str(lane) not in ch and not c:
            lab = "Checking"
        else:
            lab = "DNF"
        out.append({"lane": lane, "place": x.get("place") if not lab else None, "label": lab, "n": n,
                    "t": x.get("t_us") if not lab else None})
    out.sort(key=lambda o: (o["place"] is None, o["place"] or 0, {"Checking": 0, "DQ": 1, "DNF": 2}.get(o["label"], 3), o["lane"]))
    cnt = {}
    for o in out:
        if o["place"]:
            cnt[o["place"]] = cnt.get(o["place"], 0) + 1
    for o in out:
        o["eq"] = bool(o["place"]) and cnt[o["place"]] > 1      # a draw: "=" on everyone sharing the place
    return out


def prev_race(cur):
    for h in reversed(history):
        if h.get("race") != cur and not h.get("practice"):
            return {"race": h.get("race"), "order": basic_order(h)}
    return None


def history_summary():
    latest = {}
    for h in history:
        latest[h.get("race")] = h
    out = []
    for k in sorted(latest, key=lambda r: r or 0, reverse=True)[:100]:
        rec = dict(latest[k])
        rec["flags"] = flags.get(str(k), {})
        out.append(rec)
    return out


class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def is_local(self):
        ip = self.client_address[0]
        return ip in ("127.0.0.1", "::1") or ip.startswith("::ffff:127.")

    def token(self):
        m = re.search(r"irb_token=([0-9a-f]+)", self.headers.get("Cookie", ""))
        return m.group(1) if m else None

    def role(self):
        # the Pi's own screen is Master; phones by the level the Master approved them for
        if self.is_local():
            return "master"
        with lock:
            access_check()
            o = officials.get(self.token())
            if not o:
                return "viewer"
            o["seen"] = time.time()
            return o["role"]

    def is_official(self):
        return self.role() in ("master", "admin")

    def send(self, code, body, ctype="application/json", extra=None):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        if "Cache-Control" not in (extra or {}):
            self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_OPTIONS(self):                    # browser check before a phone asks another address "is this you?"
        if self.path.split("?")[0] == "/api/hi":
            self.send(204, b"", "text/plain", {"Access-Control-Allow-Origin": "*", "Access-Control-Allow-Methods": "GET",
                                                "Access-Control-Allow-Private-Network": "true", "Access-Control-Max-Age": "600"})
        else:
            self.send(404, '{"error":"not found"}')

    def do_GET(self):
        path = self.path.split("?")[0]
        if path in WEB_FILES:                  # the screens: web/ on the Pi, no internet needed
            name, ctype, keep = WEB_FILES[path]
            if name in WEB:
                self.send(200, WEB[name], ctype, {"Cache-Control": "public, max-age=31536000"} if keep else None)
            elif name == "index.html":
                self.send(200, web_missing_page(), "text/html; charset=utf-8")
            else:
                self.send(404, "missing", "text/plain")
        elif path == "/api/hi":                  # a phone that lost the kit asks each of its other addresses "is this you?"
            self.send(200, json.dumps({"kit": kit_id()}), "application/json", {"Access-Control-Allow-Origin": "*"})
        elif self.path == "/api/ping":             # the watchdog's "is the web server answering?"
            self.send(200, "ok", "text/plain")
        elif self.path.startswith("/api/state"):
            SEEN[self.client_address[0]] = time.time()
            self.send(200, snapshot(self.role(), self.is_local(), self.token()))
        elif self.path.startswith("/api/queue"):
            with lock:
                body = json.dumps(entry_queue())
            self.send(200, body)
        elif self.path.startswith("/api/program"):
            with lock:
                body = json.dumps(program_list())
            self.send(200, body)
        elif self.path.startswith("/api/upcoming"):
            with lock:
                now, nxt = upcoming(10)
                hs = [h for h in ([now] if now else []) + nxt
                      if S["state"] == "RACING" and h is now or h.get("heat_id") not in raced][:10]   # the marshal only needs heats still to race
                body = json.dumps({"heats": hs, "checkin": {h["heat_id"]: checkin.get(h["heat_id"], {}) for h in hs},
                                   "sent": {h["heat_id"]: sent[h["heat_id"]] for h in hs if h["heat_id"] in sent},
                                   "calls": {h["heat_id"]: calls[h["heat_id"]] for h in hs if calls.get(h["heat_id"])},
                                   "required": MARSH_NEED, "times": est_times()})
            self.send(200, body)
        elif self.path.startswith("/api/team"):
            q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
            with lock:
                body = json.dumps(team_view((q.get("club") or [""])[0]))
            self.send(200, body)
        elif self.path.startswith("/api/clubs"):
            with lock:
                body = json.dumps(club_list())
            self.send(200, body)
        elif self.path.startswith("/api/templates"):
            with lock:
                body = json.dumps(sorted(templates))
            self.send(200, body)
        elif self.path.startswith("/api/history"):
            with lock:
                body = json.dumps(history_summary())
            self.send(200, body)
        elif self.path.startswith("/api/draw"):
            with lock:
                d = dict(draw or {})
                d["divisions"] = all_divisions()       # typed-in heats are listed after LiveHeats ones
                d["loaded_at"] = "%s/%s" % ((draw or {}).get("loaded_at"), program["ver"])
                body = json.dumps(d)
            self.send(200, body)
        elif self.path.startswith("/logo"):
            try:
                with open(LOGO_FILE, "rb") as fh:
                    self.send(200, fh.read(), "image/png")
            except OSError:
                self.send(404, '{"error":"no logo"}')
        elif self.path.startswith("/event_pack.zip") or self.path.startswith("/diagnostics.zip"):
            if self.role() != "master":
                self.send(403, '{"error":"Timing desk only"}')
                return
            stamp = datetime.now().strftime("%Y-%m-%d_%H%M")
            if self.path.startswith("/diagnostics"):
                body, fname = diagnostics(), "IRB_problem_report_%s.zip" % stamp
            else:
                q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
                name = (q.get("e") or [""])[0]
                body = event_pack(name)
                fname = "IRB_results_%s.zip" % (re.sub(r"[^\w\-]+", "_", name) if name else "today_" + stamp)
            if body is None:
                self.send(404, '{"error":"not found"}')
            else:
                self.send(200, body, "application/zip", {"Content-Disposition": 'attachment; filename="%s"' % fname})
        elif self.path.startswith("/history.csv"):
            with lock:
                body = history_csv()
            name = "race_history_%s.csv" % datetime.now().strftime("%Y-%m-%d")
            self.send(200, body, "text/csv; charset=utf-8",
                      {"Content-Disposition": 'attachment; filename="%s"' % name})
        else:
            self.send(404, '{"error":"not found"}')

    def do_POST(self):
        try:
            n = int(self.headers.get("Content-Length", 0) or 0)
        except ValueError:
            n = -1
        if not 0 <= n <= 2_000_000:            # nothing the app sends is bigger (a logo is under 400 kB)
            self.send(413, json.dumps({"result": "Too big"}))
            return
        try:
            data = json.loads(self.rfile.read(n) or b"{}")
            if not isinstance(data, dict):
                data = {}
        except ValueError:
            data = {}
        cookie = lambda tok: {"Set-Cookie": "irb_token=%s; Max-Age=31536000; Path=/; SameSite=Strict" % tok}
        if self.path.split("?")[0] == "/api/loc":         # venue, location, weather (exact: /api/lock is log out)
            self.send(200, json.dumps({"result": loc_action(data, self.role())}))
            return
        if self.path.startswith("/api/mode"):             # Basic or Full
            m = data.get("mode")
            if self.role() != "master":
                r = "Only the timing desk can do that"
            elif m not in ("basic", "full"):
                r = "Choose Basic or Full"
            elif S["state"] in ("ARMED", "RACING"):
                r = "Change this between races"
            else:
                with lock:
                    MODE["v"] = m
                    save_settings()
                note("Mode: %s" % ("Basic" if m == "basic" else "Full"))
                r = "ok"
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/hire_reset"):       # owner: ready for the next hirer
            r = hire_reset(data) if self.role() == "master" else "Only the timing desk can do that"
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/new_event"):        # Master: put today's event away and start clean
            data["_tok"] = None if self.is_local() else self.token()
            r = new_event(data) if self.role() == "master" else "Only the timing desk can start a new event"
            self.send(200, json.dumps({"result": r}))
            return
        for route, fn in (("/api/wifi", wifi_action), ("/api/power", power_action), ("/api/inet", inet_action),
                          ("/api/hotspot", hotspot_action)):     # Pi: no lock held
            if self.path.startswith(route):
                r = fn(data) if self.role() == "master" else "Only the timing desk can do that"
                self.send(200, json.dumps({"result": r}))
                return
        for route, fn in (("/api/owner", owner_action), ("/api/brand", brand_action)):
            if self.path.startswith(route):
                if self.role() != "master":
                    r = "Only the timing desk can do that"
                else:
                    with lock:
                        r = fn(data)
                self.send(200, json.dumps({"result": r}))
                return
        if self.path.startswith("/api/report"):
            if "setup" in data:
                if self.role() != "master":
                    r = "Only the timing desk can do that"
                elif not owner_ok():
                    r = "Unlock with the owner PIN first"
                else:
                    with report_lock:
                        r = report_setup(data["setup"] if isinstance(data["setup"], dict) else {})
                self.send(200, json.dumps({"result": r}))
                return
            role, key, now = self.role(), self.token() or self.client_address[0], time.time()
            if now - REPORT["recent"].get(key, 0) < int(os.environ.get("IRB_REPORT_GAP", "600")):
                r = "One report every 10 minutes – the last one is on its way"
            else:
                REPORT["recent"][key] = now
                if role == "master":
                    who = "Timing desk"
                elif role != "viewer":
                    with lock:
                        o = officials.get(self.token()) or {}
                    who = "%s · %s" % (o.get("name") or str(data.get("name", ""))[:40] or "Official", ROLE_NAME.get(role, role))
                else:
                    who = str(data.get("who", ""))[:80] or "Someone on the results screen"
                with report_lock:
                    report_new(who, str(data.get("note", ""))[:1000])
                    r = "sent" if report_flush() else ("held" if report_ready() and MAIL["held"] and "internet" not in (REPORT.get("err") or "") and not REPORT.get("err") else "queued")
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/updkey"):
            r = key_action(data) if self.role() == "master" else "Only the timing desk can do that"
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/diagnostics"):      # problem report onto the backup stick
            if self.role() != "master":
                self.send(200, json.dumps({"result": "Only the timing desk can do that"}))
                return
            dests = backup_targets()
            if not dests:
                self.send(200, json.dumps({"result": "No USB stick with an IRB_backup folder – use Download instead"}))
                return
            body = diagnostics()
            for dst in dests:
                with open(os.path.join(dst, "IRB_problem_report_%s.zip" % datetime.now().strftime("%Y-%m-%d_%H%M")), "wb") as fh:
                    fh.write(body)
            self.send(200, json.dumps({"result": "ok"}))
            return
        if self.path.startswith("/api/pico_update"):      # Master: send a new program to the timing box
            r = pico_update_action(data) if self.role() == "master" else "Only the timing desk can update the timing box"
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/geo"):              # venue map: search / Google Maps link
            if self.role() != "master":
                self.send(200, json.dumps({"result": "Only the timing desk can do that"}))
            elif "q" in data:
                self.send(200, json.dumps(geo_search(data["q"])))
            else:
                self.send(200, json.dumps(geo_link(data.get("link"))))
            return
        if self.path.startswith("/api/remote"):           # owner: Tailscale and Pi Connect
            r = remote_action(data) if self.role() == "master" else "Only the timing desk can do that"
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/update"):           # Master: check / install / roll back
            r = update_action(data) if self.role() == "master" else "Only the timing desk can update the program"
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/role"):            # crew roles: team managers (their club, with its code) and officials
            rl, tok = self.role(), self.token()
            with lock:
                me = officials.get(tok or "", {})
                co = COACHES.get(tok or "")
                if co:
                    co["seen"] = time.time()
            official = rl in ("master", "admin")
            who = ((me.get("name") or "Timing desk") + (" (Admin)" if rl == "admin" else " (timing desk)")) if official else \
                  ("Team manager, " + co["club"] if co else "")
            self.send(200, json.dumps({"result": set_role(data, official, co["club"] if co else "", who)}))
            return
        if self.path.startswith("/api/club_unlock"):     # a team manager enters their club code
            tok = self.token() or secrets.token_hex(12)
            with lock:
                r = club_unlock(data, tok, self.client_address[0])
            if r == "ok":
                note("Team manager unlocked changes for %s" % COACHES[tok]["club"])
            self.send(200, json.dumps({"result": r}), extra=cookie(tok) if r == "ok" else None)
            return
        if self.path.startswith("/api/club_lock"):       # a team manager logs out of their club
            with lock:
                COACHES.pop(self.token() or "", None)
                save_settings()
            self.send(200, json.dumps({"result": "ok"}))
            return
        if self.path.startswith("/api/clock_set"):       # timing desk / Admin: set the Pi's clock from this phone
            r = clock_set(data.get("ms")) if self.role() in ("master", "admin") else "Only the timing desk or Admin can do that"
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/batt"):            # timing desk: battery reading on/off, calibrate to a multimeter
            if self.role() != "master":
                r = "Only the timing desk can do that"
            else:
                with lock:
                    if not (ser and S["batt_cmd"]):
                        r = "The timing box needs program v3.9 or newer (System › Kit owner › Updates)"
                    elif "cal" in data:
                        try:
                            v = float(data["cal"])
                            if not 5 <= v <= 36:
                                raise ValueError
                            ser.write(("batt cal %.2f\r\n" % v).encode())
                            r = "ok"
                        except (TypeError, ValueError):
                            r = "Type the voltage your multimeter shows, e.g. 13.28"
                    else:
                        ser.write(("batt %s\r\n" % ("on" if data.get("on") else "off")).encode())
                        r = "ok"
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/estop"):           # timing desk: is an emergency stop button fitted?
            if self.role() != "master":
                r = "Only the timing desk can do that"
            else:
                with lock:
                    if not (ser and S["estop_cmd"]):
                        r = "The timing box needs program v3.7 or newer for the emergency stop (System › Kit owner › Updates)"
                    elif S["estop_req"] and not data.get("fitted"):
                        r = "The emergency stop is always on – it can't be switched off"
                    elif S["state"] in ("ARMED", "RACING"):
                        r = "Change this between races"
                    else:
                        try:
                            ser.write(("estop %s\r\n" % ("on" if data.get("fitted") else "off")).encode())
                            r = "ok"
                        except (serial.SerialException, OSError):
                            r = "Couldn't reach the timing box"
            if r == "ok":
                note("Emergency stop %s" % ("fitted" if data.get("fitted") else "not fitted"))
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/lanes"):           # timing desk: how many lanes are in use
            if self.role() != "master":
                r = "Only the timing desk can do that"
            else:
                with lock:
                    r = lanes_action(data)
            if r == "ok":
                note("Lanes in use: %s" % data.get("n"))
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/club_codes"):      # officials: a new code for a club
            if self.role() not in ("master", "admin"):
                r = "Only the timing desk or admin can do that"
            else:
                with lock:
                    r = club_action(data)
            self.send(200, json.dumps({"result": r}))
            return
        if self.path.startswith("/api/request"):        # an official asks for access (no login needed)
            tok = self.token() or secrets.token_hex(12)
            with lock:
                access_check()
                r = ask_access(tok, data.get("name"))
                code = (requests_.get(tok) or {}).get("code")
            self.send(200, json.dumps({"result": r, "code": code}), extra=cookie(tok))
            return
        if self.path.startswith("/api/unlock"):         # backup Master phone, only if a Master PIN is set
            pin = str(data.get("pin", ""))
            now = time.time()
            with lock:
                PIN_TRIES[:] = [t for t in PIN_TRIES if now - t < 600]
                blocked = len(PIN_TRIES) >= 6
            if blocked:                                     # 6 wrong in 10 min: stop guessing for a while
                time.sleep(1)
                self.send(200, json.dumps({"result": "Too many wrong PINs - wait %d min and try again" % max(1, int((600 - (now - PIN_TRIES[0])) // 60) + 1)}))
                return
            desk = bool(PINS["master"]) and pin == PINS["master"]
            owner = bool(OWNER["pin"]) and pin == OWNER["pin"]       # the owner's PIN is a master key
            if not (desk or owner):
                if PINS["master"] or OWNER["pin"]:
                    with lock:
                        PIN_TRIES.append(now)
                time.sleep(1)
                self.send(200, json.dumps({"result": "Wrong PIN" if PINS["master"] or not can_claim() else
                                           "No timing desk PIN yet - close this and tap Set up the timing desk"}))
                return
            tok = self.token() or secrets.token_hex(12)
            with lock:
                requests_.pop(tok, None)
                officials[tok] = {"name": str(data.get("name") or ("Owner" if owner and not desk else "Timing desk phone"))[:30],
                                  "role": "master", "since": time.time(), "seen": time.time(), "pin": True}
                if owner and not desk:
                    OWNER["open_until"] = time.time() + 20 * 60    # the owner is here: unlocked for 20 min too
                access_day[0] = today()
                save_settings()
            self.send(200, json.dumps({"result": "ok", "role": "master"}), extra=cookie(tok))
            return
        if self.path.startswith("/api/claim"):          # new kit: the first phone sets the timing desk PIN
            v = str(data.get("pin", "")).strip()
            tok = self.token() or secrets.token_hex(12)
            with lock:
                if not can_claim():
                    r = "A timing desk PIN is already set - use it to log in"
                elif not re.match(r"^\d{4,8}$", v):
                    r = "Use 4 to 8 digits"
                else:
                    PINS["master"] = v
                    requests_.pop(tok, None)
                    officials[tok] = {"name": str(data.get("name") or "Timing desk")[:30], "role": "master",
                                      "since": time.time(), "seen": time.time(), "pin": True}
                    access_day[0] = today()
                    save_settings()
                    r = "ok"
            if r == "ok":
                note("Timing desk PIN set by %s" % officials[tok]["name"])
            self.send(200, json.dumps({"result": r, "role": "master" if r == "ok" else None}), extra=cookie(tok) if r == "ok" else None)
            return
        if self.path.startswith("/api/lock"):           # log out, or cancel a request
            with lock:
                officials.pop(self.token(), None)
                requests_.pop(self.token(), None)
                save_settings()
            self.send(200, json.dumps({"result": "ok"}))
            return
        if str(data.get("cmd", "")).strip().lower() == "restart" and (self.role() != "master" or not owner_ok()):
            self.send(200, json.dumps({"result": "Only the timing desk can restart the timing program" if self.role() != "master" else OWNER_MSG}))
            return
        why = allowed(self.role(), self.path, data)
        if why:
            self.send(200, json.dumps({"result": why}))
            return
        o = officials.get(self.token()) if not self.is_local() else None
        if o:
            data["who"] = o["name"]                     # changes are logged under the approved name
        if self.path.startswith("/api/officials"):
            if self.role() != "master":
                r = "Only the timing desk can do that"
            else:
                data["_tok"] = None if self.is_local() else self.token()
                with lock:
                    r = officials_action(data)
            self.send(200, json.dumps({"result": r}))
        elif self.path.startswith("/api/marshal"):
            self.send(200, json.dumps({"result": marshal_check(data)}))
        elif self.path.startswith("/api/template"):
            self.send(200, json.dumps({"result": template_action(data)}))
        elif self.path.startswith("/api/confirm"):
            self.send(200, json.dumps({"result": confirm_results(data.get("race"), bool(data.get("undo")), str(data.get("who") or "?"))}))
        elif self.path.startswith("/api/rflag"):
            self.send(200, json.dumps({"result": rflag_action(data)}))
        elif self.path.startswith("/api/note"):
            self.send(200, json.dumps({"result": save_note(data.get("race"), data.get("text"), data.get("who"))}))
        elif self.path.split("?")[0] == "/api/co":
            with lock:
                r = co_set(data.get("on"))
            self.send(200, json.dumps({"result": r}))
        elif self.path.startswith("/api/practice"):
            with lock:
                if S["state"] in ("ARMED", "RACING"):
                    self.send(200, json.dumps({"result": "Switch practice between races"}))
                    return
                S["practice"] = bool(data.get("on"))
                if not S["practice"]:               # practice over: its heats are ready to race for real
                    for hid in practice_raced:
                        if str(raced.get(hid, "")).startswith("P"):
                            raced.pop(hid, None)
                            sent.pop(hid, None)
                            checkin.pop(hid, None)
                    practice_raced.clear()
                    save_program()
                pico_minleg()
            self.send(200, json.dumps({"result": "ok"}))
        elif self.path.startswith("/api/backup"):
            backup()
            with lock:
                b = S["backup"] or {}
            self.send(200, json.dumps({"result": "ok" if b.get("ok") else b.get("msg", "Backup failed")}))
        elif self.path.startswith("/api/entered"):
            self.send(200, json.dumps({"result": mark_entered(data.get("race"), bool(data.get("undo")))}))
        elif self.path.startswith("/api/cmd"):
            self.send(200, json.dumps({"result": send_cmd(str(data.get("cmd", "")), data.get("expect"),
                                                          data.get("who"), data.get("code"))}))
        elif self.path.startswith("/api/draw/load"):
            self.send(200, json.dumps({"result": load_draw(str(data.get("url", "")))}))
        elif self.path.startswith("/api/program"):
            self.send(200, json.dumps({"result": program_action(data)}))
        elif self.path.startswith("/api/heat"):
            self.send(200, json.dumps({"result": select_heat(data)}))
        else:
            self.send(404, '{"error":"not found"}')


def kit_id():
    """the same on every address of this kit, different on every other kit (so a phone never jumps to the other kit)"""
    if not KIT_ID["v"]:
        try:
            raw = open("/etc/machine-id").read().strip()
        except OSError:
            raw = ""
        KIT_ID["v"] = hashlib.sha1((raw or socket.gethostname()).encode()).hexdigest()[:12]
    return KIT_ID["v"]


KIT_ID = {"v": os.environ.get("IRB_KIT_ID", "")}


def kit_addrs(official=False):
    """every address a phone could reach this kit on: home Wi-Fi number, hotspot, name.local, Tailscale"""
    hosts = []
    if WIFI["on"] and WIFI["mode"] == "wifi" and WIFI["ip"]:
        hosts.append(WIFI["ip"])
    if INET["two"] and INET["ip"]:
        hosts.append(INET["ip"])
    if WIFI["on"] and WIFI["hotspot"]:
        hosts.append(WIFI["hs_ip"] or "10.42.0.1")
    try:
        hn = socket.gethostname().split(".")[0]
        if hn and hn != "localhost":
            hosts.append(hn + ".local")
    except OSError:
        pass
    if official:
        t = REMOTE["ts"]
        hosts += [x for x in (t.get("dns"), t.get("ip")) if x]
    out = []
    for h in hosts:
        u = "http://%s:%d" % (("[%s]" % h) if ":" in h else h, HTTP_PORT)
        if u not in out:
            out.append(u)
    return out[:8]


def lan_ip():
    if WIFI["mode"] == "hotspot" and WIFI["ip"]:
        return WIFI["ip"]                        # the Pi's own hotspot address
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))     # no data is sent
        ip = s.getsockname()[0]
        s.close()
        return ip
    except OSError:
        return WIFI["ip"] or None            # no route out (hotspot, no internet)


# ---------- the app's screens (web/): read once at start; fetched again if a kit is missing them ----------
WEB_DIR = os.path.join(BASE, "web")
WEB_FILES = {"/": ("index.html", "text/html; charset=utf-8", False), "/index.html": ("index.html", "text/html; charset=utf-8", False),
             "/app.css": ("app.css", "text/css; charset=utf-8", False), "/app.js": ("app.js", "text/javascript; charset=utf-8", False),
             "/qrcode.js": ("qrcode.js", "text/javascript; charset=utf-8", False),
             "/leaflet.js": ("leaflet.js", "text/javascript; charset=utf-8", False),   # the venue map (leafletjs.com, BSD-2)
             "/leaflet.css": ("leaflet.css", "text/css; charset=utf-8", False),
             "/inter.woff2": ("inter.woff2", "font/woff2", True),      # the app's font, so it works with no internet
             "/awake.mp4": ("awake.mp4", "video/mp4", True)}           # 3 s of black, looped to keep a team manager's screen on
WEB = {}
WEB_MSG = {"v": ""}


def web_load():
    """read the screen files into memory; returns the names that are missing"""
    WEB.clear()
    names = sorted({v[0] for v in WEB_FILES.values()})
    for n in names:
        try:
            with open(os.path.join(WEB_DIR, n), "rb") as fh:
                WEB[n] = fh.read()
        except OSError:
            pass
    return [n for n in names if n not in WEB]


def web_heal():
    """a kit that updated from v1.36 or older only fetched the server file: fetch this version's screen files
    (each checked against its fingerprint). If a newer version is already out, install that whole set instead."""
    if not web_load():
        return
    while not STOPPING.is_set():
        try:
            info = json.loads(fetch_url("VERSION.json").decode("utf-8"))
            files = info.get("files") or {}
            if str(info.get("app")) == APP_VERSION and files:
                os.makedirs(WEB_DIR, exist_ok=True)
                for rel, sha in files.items():
                    if not (rel.startswith("web/") and SAFE_PATH.match(rel)):
                        continue
                    raw = fetch_url(rel, timeout=60)
                    if hashlib.sha256(raw).hexdigest() != sha:
                        raise ValueError("a screen file didn't match its fingerprint")
                    dst = os.path.join(BASE, rel)
                    with open(dst + ".new", "wb") as fh:
                        fh.write(raw)
                    os.replace(dst + ".new", dst)
                if not web_load():
                    WEB_MSG["v"] = ""
                    note("The app's screen files were fetched")
                    return
            else:
                with update_lock:
                    UPD["busy"] = True
                    try:
                        bad = download_set(update_check())
                        if not bad:
                            swap_set(STAGE_DIR, "updated to v%s (screen files were missing)" % UPD["latest"])
                            restart_soon()
                            return
                        raise ValueError(bad)
                    finally:
                        shutil.rmtree(STAGE_DIR, ignore_errors=True)
                        UPD["busy"] = False
            WEB_MSG["v"] = "Some screen files are still missing"
        except Exception as e:
            WEB_MSG["v"] = "The Pi needs internet once to fetch them (%s)" % str(e)[:80]
        time.sleep(float(os.environ.get("IRB_HEAL_EVERY", "30")))


def web_missing_page():
    return ("""<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="refresh" content="10"><title>IRB timing</title></head>
<body style="font-family:sans-serif;max-width:560px;margin:40px auto;padding:0 16px;line-height:1.5">
<h1 style="font-size:22px">The app is getting its screen files</h1>
<p>This version of the timing app (v%s) keeps its screens in separate files, and they aren't on the Pi yet.
It fetches them by itself as soon as the Pi has internet – this page reloads every 10 seconds.</p>
<p style="color:#8a5a00">%s</p>
<p>No internet? Connect the Pi to Wi-Fi or a phone hotspot. Or go back to the version before:</p>
<button onclick="fetch('/api/update',{method:'POST',headers:{'Content-Type':'application/json'},body:'{&quot;rollback&quot;:true}'}).then(r=>r.json()).then(j=>{document.getElementById('m').textContent=j.result==='ok'?'Going back – this page reloads in a moment':j.result})"
 style="font-size:17px;padding:10px 18px">Go back to the earlier version</button><p id="m"></p>
<p style="color:#666;font-size:14px">Timing and results carry on – nothing is lost.</p></body></html>""" % (APP_VERSION, esc_html(WEB_MSG["v"]) or "&nbsp;"))


def esc_html(t):
    return str(t).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


class Server(ThreadingHTTPServer):
    daemon_threads = True

    def handle_error(self, request, client_address):
        # a browser that hangs up early (page reloaded, phone locked) is normal - don't fill the window with errors
        if isinstance(sys.exc_info()[1], (ConnectionError, TimeoutError)):
            return
        super().handle_error(request, client_address)


# ---------- self-recovery on the Pi: the app restarts itself if it hangs, the Pi reboots itself if it freezes,
# ---------- and logs are kept across restarts so a freeze can be looked into afterwards ----------
RESIL_ROOT = os.environ.get("IRB_RESIL_ROOT", "")        # tests: write the files under here instead of /
RESIL = {"state": "", "msg": "", "app_dog": bool(os.environ.get("WATCHDOG_USEC"))}
RESIL_FILES = {
    "/etc/systemd/system/irb-timing.service.d/watchdog.conf":
        "# IRB timing: restart the app if it stops answering for 90 s\n[Service]\nWatchdogSec=90\nNotifyAccess=main\n",
    "/etc/systemd/system.conf.d/irb-watchdog.conf":
        "# IRB timing: the Pi's hardware watchdog reboots it if it freezes\n[Manager]\nRuntimeWatchdogSec=15\nRebootWatchdogSec=2min\n",
    "/etc/systemd/journald.conf.d/irb-keep-logs.conf":
        "# IRB timing: keep logs across restarts (so a freeze can be looked into), at most 100 MB\n[Journal]\nStorage=persistent\nSystemMaxUse=100M\n",
}


def resil_setup():
    if not (IS_LINUX and (IS_PI or RESIL_ROOT) and (os.environ.get("IRB_LAUNCHER") or RESIL_ROOT)):
        RESIL.update(state="n/a")
        return
    changed = []
    try:
        for path, text in RESIL_FILES.items():
            full = RESIL_ROOT + path
            try:
                with open(full) as fh:
                    if fh.read() == text:
                        continue
            except OSError:
                pass
            if RESIL_ROOT:
                os.makedirs(os.path.dirname(full), exist_ok=True)
                with open(full, "w") as fh:
                    fh.write(text)
            else:
                subprocess.run(as_root(["mkdir", "-p", os.path.dirname(full)]), capture_output=True, timeout=20, check=True)
                subprocess.run(as_root(["tee", full]), input=text, capture_output=True, text=True, timeout=20, check=True)
            changed.append(path)
        if changed and not RESIL_ROOT:
            subprocess.run(as_root(["mkdir", "-p", "/var/log/journal"]), capture_output=True, timeout=20)
            subprocess.run(as_root(["systemctl", "daemon-reload"]), capture_output=True, timeout=60)
            subprocess.run(as_root(["systemctl", "daemon-reexec"]), capture_output=True, timeout=60)     # hardware watchdog on now
            subprocess.run(as_root(["systemctl", "restart", "systemd-journald"]), capture_output=True, timeout=60)
        RESIL.update(state="on", msg=("turned on just now - the app watchdog starts with the next restart" if changed and not RESIL["app_dog"] else ""))
        if changed:
            note("Self-recovery turned on: app watchdog, Pi watchdog, logs kept")
    except (OSError, subprocess.SubprocessError) as e:
        RESIL.update(state="failed", msg="couldn't turn on self-recovery (%s)" % type(e).__name__)


def sd_notify(msg):
    addr = os.environ.get("NOTIFY_SOCKET")
    if not addr:
        return
    try:
        if addr.startswith("@"):
            addr = "\0" + addr[1:]
        sk = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
        sk.sendto(msg.encode(), addr)
        sk.close()
    except OSError:
        pass


def watchdog_loop():
    """tell systemd we're alive - only while the web server answers and the main lock isn't stuck"""
    sd_notify("READY=1")
    while not STOPPING.is_set():
        ok = lock.acquire(timeout=20)
        if ok:
            lock.release()
            try:
                with urllib.request.urlopen("http://127.0.0.1:%d/api/ping" % HTTP_PORT, timeout=15) as r:
                    ok = r.status == 200
            except (OSError, ValueError):
                ok = False
        if ok:
            sd_notify("WATCHDOG=1")
        STOPPING.wait(20)


def main():
    load_history()
    load_settings()
    load_program()
    load_roles()
    load_templates()
    srv = None
    for _ in range(20):                    # after an update the old copy may need a moment to let go
        try:
            srv = Server(("0.0.0.0", HTTP_PORT), H)
            break
        except OSError:
            time.sleep(0.5)
    if not srv:
        print("Port %d is already in use - is the app already running in another window?" % HTTP_PORT)
        if not os.environ.get("IRB_LAUNCHER"):
            input("Press Enter to close...")
        sys.exit(1)
    web_load()                                                       # the screens, read once
    threading.Thread(target=web_heal, daemon=True).start()           # screen files missing (an update from v1.36)? fetch them
    threading.Thread(target=update_check, daemon=True).start()       # quietly see if there's a newer version
    threading.Thread(target=temp_loop, daemon=True).start()          # Pi temperature (box in the sun)
    loc_load()
    mail_load()
    threading.Thread(target=report_loop, daemon=True).start()
    if IS_LINUX or remote_test():
        threading.Thread(target=remote_loop, daemon=True).start()   # Tailscale / Pi Connect status        # problem reports waiting for internet
    threading.Thread(target=loc_loop, daemon=True).start()           # venue, GPS, weather and tides
    threading.Thread(target=resil_setup, daemon=True).start()        # Pi: watchdogs + logs kept (once)
    threading.Thread(target=watchdog_loop, daemon=True).start()      # Pi: "still alive" to systemd
    if IS_LINUX:
        wifi_refresh()                                                 # Pi: which Wi-Fi / hotspot is it on?
        threading.Thread(target=wifi_loop, daemon=True).start()
    ip = lan_ip()
    print("IRB officials' app v%s" % APP_VERSION)
    print("  On the Pi:  http://localhost:%d" % HTTP_PORT)
    if ip:
        print("  On a tablet/phone on the same Wi-Fi:  http://%s:%d" % (ip, HTTP_PORT))
    print("  Results are saved in:", DATA)
    print("  Press Ctrl+C here to stop the app.")
    threading.Thread(target=serial_loop, daemon=True).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("Stopped.")


if __name__ == "__main__":
    main()
