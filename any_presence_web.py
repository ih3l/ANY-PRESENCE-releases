import base64
import gc
from collections import deque
import hashlib
import html as htmllib
import inspect
import io
import json
import math
import os
import re
import random
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, asdict
from email.utils import parsedate_to_datetime
from pathlib import Path
from urllib.parse import quote, urlparse

import psutil
import requests
from PIL import Image, ImageChops, ImageDraw, ImageOps, ImageStat
from pypresence import Presence
from pypresence.types import ActivityType, StatusDisplayType

IconExtractor = None
_ICON_IMPORT_TRIED = False
_ICON_IMPORT_LOCK = threading.Lock()

try:
    import pystray  # system tray icon
except Exception:
    pystray = None

try:
    import winreg  # start with Windows
except ImportError:
    winreg = None

import socket
import urllib3.util.connection as _urllib3_connection

_AUTO_FAMILY = _urllib3_connection.allowed_gai_family


def apply_network(mode):
    """auto / ipv4 / ipv6. Some networks stall for 20-40 s on IPv6 before falling back, so it can be forced."""
    _urllib3_connection.allowed_gai_family = {
        "ipv4": lambda: socket.AF_INET, "ipv6": lambda: socket.AF_INET6}.get(mode, _AUTO_FAMILY)


APP_NAME = "ANY-PRESENCE"
WINDOW_SIZE = (960, 635)  # the normal size; the maximize button fills the screen's work area
APP_VERSION = "1.6.1" # app version @_@
DEFAULT_APP_ID = "1557320467474292756"  # used unless the person adds their own in Settings
UPDATE_REPO = "ih3l/ANY-PRESENCE-releases"  # public repo used to check for the updates
UPDATE_ASSET = "ANY-PRESENCE.exe"
START_HIDDEN = "--startup" in sys.argv  # set by the "start with Windows" entry
UPDATER = "--updater" in sys.argv  # this copy of the .exe only runs the update window (see run_updater)
UPDATER_EVENT = "Local\\ANY-PRESENCE-updater"

# ---------------------------------------------------------------- engine (shared with the desktop version)
HEADERS = {"User-Agent": f"ANY-PRESENCE/{APP_VERSION} (Discord Rich Presence tool)"}


_BASE = Path(os.environ.get("APPDATA") or Path.home() / ".config")


CONFIG_PATH = _BASE / APP_NAME / "config.json"


OLD_CONFIG_PATH = _BASE / "GamePresence" / "config.json"  # earlier prototype, in case somebody uses and early version off the app before updating @_@
BANNER_DIR = _BASE / APP_NAME / "banners"  # small copies of the Recent banners, so they show at once


DISCORD_CLIENTS = ("discord", "vesktop", "vencord", "legcord", "armcord", "DiscordDevelopment")  # process names of Discord and its mods


DETECTABLE_URL = "https://discord.com/api/v9/applications/detectable"  # Discord's public list of the games it recognises
DETECTABLE_FILE = _BASE / APP_NAME / "detectable.json"
DETECTABLE_DAYS = 7
_DETECTABLE = {"apps": None, "at": 0.0}
_DETECTABLE_LOCK = threading.Lock()


def clean_discord_id(v):
    s = str(v or "").strip()
    return s if s.isdigit() and 15 <= len(s) <= 21 else None


def _name_key(s):
    return re.sub(r"[^a-z0-9]+", "", str(s or "").lower())


def _slim_detectable(raw):
    out = []
    for a in raw if isinstance(raw, list) else []:
        if not isinstance(a, dict) or not clean_discord_id(a.get("id")) or not a.get("name"):
            continue
        exes = [str(e.get("name") or "").lower().replace("\\", "/").split("/")[-1] for e in (a.get("executables") or [])
                if isinstance(e, dict) and e.get("os") in (None, "win32") and not e.get("is_launcher")]
        out.append({"id": str(a["id"]), "name": str(a["name"]), "aliases": [str(x) for x in (a.get("aliases") or []) if isinstance(x, str)][:6],
                    "exes": [e for e in exes if e][:12], "icon": a.get("icon") or a.get("icon_hash") or None})
    return out


def detectable_apps():
    """Discord's list of recognised games, kept on disk for a week. Raises only if there is no list at all."""
    with _DETECTABLE_LOCK:
        now = time.time()
        if _DETECTABLE["apps"] is not None and now - _DETECTABLE["at"] < dv("detectable_days", DETECTABLE_DAYS) * 86400:
            return _DETECTABLE["apps"]
        stale = None
        try:
            data = json.loads(DETECTABLE_FILE.read_text(encoding="utf-8"))
            stale = data.get("apps") if isinstance(data, dict) else None
            at = float(data.get("at") or 0) if isinstance(data, dict) else 0.0
            if stale and now - at < dv("detectable_days", DETECTABLE_DAYS) * 86400:
                _DETECTABLE.update(apps=stale, at=at)
                return stale
        except Exception:
            pass
        try:
            apps = _slim_detectable(http_get(DETECTABLE_URL, timeout=25).json())
            if not apps:
                raise ValueError("empty list")
            try:
                DETECTABLE_FILE.parent.mkdir(parents=True, exist_ok=True)
                DETECTABLE_FILE.write_text(json.dumps({"at": now, "apps": apps}), encoding="utf-8")
            except OSError:
                pass
            _DETECTABLE.update(apps=apps, at=now)
            return apps
        except Exception:
            if stale:  # offline: an old list still beats none
                _DETECTABLE.update(apps=stale, at=now - dv("detectable_days", DETECTABLE_DAYS) * 86400 + 3600)
                return stale
            raise


def discord_game_match(title, proc=None, apps=None):
    """The game Discord knows under this title (or program), as {id, name, icon}, or None."""
    apps = detectable_apps() if apps is None else apps
    key, exe = _name_key(title), str(proc or "").lower().split("/")[-1].split("\\")[-1]
    def out(a):
        icon = f"https://cdn.discordapp.com/app-icons/{a['id']}/{a['icon']}.png?size=128" if a.get("icon") else None
        return {"id": a["id"], "name": a["name"], "icon": icon}
    named = [a for a in apps if key and (_name_key(a["name"]) == key or key in {_name_key(x) for x in a["aliases"]})]
    if named:
        return out(next((a for a in named if exe and exe in a["exes"]), named[0]))
    if exe:  # same program, a slightly different title ("Hades" / "Hades (Early Access)")
        same = [a for a in apps if exe in a["exes"]]
        close = [a for a in same if key and len(key) >= 4 and (_name_key(a["name"]) in key or key in _name_key(a["name"]))]
        if len(close) == 1:
            return out(close[0])
    return None


def clean_buttons(raw):
    """Discord allows two buttons, each with a label (up to 32 characters) and an http(s) link."""
    out = []
    for b in (raw if isinstance(raw, list) else [])[:6]:
        if not isinstance(b, dict) or len(out) == 2:
            continue
        label, url = str(b.get("label") or "").strip()[:32], str(b.get("url") or "").strip()
        if label and url.lower().startswith(("http://", "https://")) and len(url) <= 512:
            out.append({"label": label, "url": url})
    return out


def clean_env():
    """The environment for programs this app starts: without PyInstaller's own variables."""
    env = {k: v for k, v in os.environ.items() if not k.startswith(("_MEI", "_PYI"))}
    env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
    return env


DEV_TABS = (("presence", "Presence"), ("music", "Music"), ("glow", "Glow"), ("games", "My Games"), ("app", "App"), ("debug", "Debug"))


def _dev(tab, group, key, label, default, lo=None, hi=None, step=None, unit="", hint=""):
    kind = "bool" if isinstance(default, bool) else "int" if isinstance(default, int) else "float"
    return {"key": key, "tab": tab, "group": group, "label": label, "kind": kind, "default": default,
            "min": lo, "max": hi, "step": step, "unit": unit, "hint": hint}


# Every developer setting is one line here: the Developer window builds itself from this list, clean_dev() checks values
# against it, and the code reads a value with dv("key", the_normal_value). The default written here is the normal value.
DEV_SPECS = (
    # ---- Presence: how updates reach Discord
    _dev("presence", "Discord limits", "discord_min_gap_s", "Min gap between updates", 1.0, 0.25, 5, 0.05, "s", "MusicPresence.MIN_GAP"),
    _dev("presence", "Discord limits", "rate_max", "Updates per window", 5, 1, 15, 1, "", "MusicPresence.RATE_MAX. Discord allows 5"),
    _dev("presence", "Discord limits", "rate_window_s", "Window length", 20.0, 5, 60, 1, "s", "MusicPresence.RATE_WINDOW. Discord uses 20 s"),
    _dev("presence", "Discord limits", "rate_guard_s", "Window safety margin", 0.25, 0, 2, 0.05, "s", "MusicPresence.RATE_GUARD"),
    _dev("presence", "Discord limits", "discord_retry_s", "Retry after a Discord error", 10, 1, 60, 1, "s", "wait before the next try when Discord is closed or not ready"),
    _dev("presence", "Window title and media", "title_poll_s", "Look at the window title and media every", 2.0, 0.5, 10, 0.5, "s", "how often a presence that follows its program is checked"),
    _dev("presence", "Window title and media", "title_min_gap_s", "Min gap between these updates", 5.0, 1, 30, 0.5, "s", "Discord allows 5 updates in 20 s"),
    _dev("presence", "Window title and media", "lyric_min_gap_s", "A lyric line stays up at least", 4.0, 2, 15, 0.5, "s", "lines of a lyrics loop (and {lyric} in a layout) closer than this are shown together. Discord allows 5 updates in 20 s"),
    _dev("presence", "Window title and media", "media_thumb_wait_s", "Wait for a thumbnail up to", 10, 0, 30, 1, "s", "a new title waits this long for its picture to be uploaded"),
    _dev("presence", "Lyrics timing", "lyrics_lead_s", "Lyric lead time", 1.0, -2, 3, 0.05, "s", "MusicPresence.LEAD. Lines are sent this early"),
    _dev("presence", "Lyrics timing", "lyrics_in_presence", "Lyrics in the presence", True, hint="off: the presence never shows a lyric line"),
    _dev("presence", "Lyrics timing", "seek_threshold_s", "Seek threshold", 1.25, 0.25, 10, 0.25, "s", "MusicPresence.SEEK_RESET_THRESHOLD"),
    _dev("presence", "Song changes", "debounce_web_s", "Track debounce (browser)", 1.0, 0, 5, 0.05, "s", "MusicPresence.TRACK_DEBOUNCE"),
    _dev("presence", "Song changes", "debounce_local_s", "Track debounce (Spotify app)", 0.35, 0, 3, 0.05, "s", "MusicPresence.LOCAL_TRACK_DEBOUNCE"),
    _dev("presence", "Song changes", "pause_clear_s", "Clear after pause", 300, 10, 1800, 10, "s", "MusicPresence.PAUSE_CLEAR"),
    _dev("presence", "Song changes", "stale_s", "Browser silence timeout", 75, 10, 300, 5, "s", "MusicPresence.STALE"),
    _dev("presence", "Scheduler", "tick_s", "Tick while lyrics play", 0.2, 0.05, 1, 0.05, "s", "MusicPresence.TICK_INTERVAL"),
    _dev("presence", "Scheduler", "tick_active_s", "Tick while a song is shown", 0.8, 0.1, 3, 0.05, "s", "MusicPresence.ACTIVE_IDLE_INTERVAL"),
    _dev("presence", "Scheduler", "tick_idle_s", "Tick while nothing plays", 1.5, 0.2, 5, 0.1, "s", "MusicPresence.IDLE_INTERVAL"),
    # ---- Music: the tab, Spotify app, extension, lyrics
    _dev("music", "Music tab", "music_poll_ms", "Poll interval", 1000, 250, 3000, 50, "ms", "how often the tab asks for the current song"),
    _dev("music", "Music tab", "lyrics_tick_ms", "Lyric highlight tick", 250, 50, 1000, 25, "ms"),
    _dev("music", "Music tab", "smooth_scroll", "Smooth lyric scrolling", True),
    _dev("music", "Spotify app", "smtc_poll_play_s", "Poll while playing", 0.25, 0.05, 2, 0.05, "s", "SpotifyDesktop.POLL_PLAYING"),
    _dev("music", "Spotify app", "smtc_poll_pause_s", "Poll while paused", 0.75, 0.1, 5, 0.05, "s", "SpotifyDesktop.POLL_PAUSED"),
    _dev("music", "Spotify app", "smtc_poll_idle_s", "Poll while closed", 0.75, 0.1, 5, 0.05, "s", "SpotifyDesktop.POLL_IDLE"),
    _dev("music", "Spotify app", "cover_retry_s", "Cover lookup retry", 45, 5, 300, 5, "s", "SpotifyDesktop.COVER_RETRY"),
    _dev("music", "Spotify app", "cover_tasks", "Cover lookups at once", 3, 1, 8, 1, "", "SpotifyDesktop.MAX_COVER_TASKS"),
    _dev("music", "Extension", "cmd_fresh_s", "Control timeout", 8.0, 2, 30, 1, "s", "MusicPresence.CMD_POLL_FRESH"),
    _dev("music", "Extension", "cmd_ttl_s", "Button press expiry", 8.0, 1, 30, 1, "s", "MusicPresence.CMD_TTL"),
    _dev("music", "Lyrics", "lrclib_timeout_s", "Request timeout", 6, 2, 30, 1, "s"),
    _dev("music", "Lyrics", "lrclib_min_gap_s", "Gap between requests", 0.3, 0, 5, 0.05, "s", "_LRCLIB_MIN_GAP"),
    _dev("music", "Lyrics", "lrclib_rate_max", "Requests per window", 60, 5, 200, 5, "", "_LRCLIB_RATE_MAX"),
    _dev("music", "Lyrics", "lrclib_rate_window_s", "Request window", 60.0, 10, 300, 5, "s", "_LRCLIB_RATE_WINDOW"),
    _dev("music", "Lyrics", "lyric_miss_ttl_s", "Remember “no lyrics”", 1800, 60, 7200, 60, "s"),
    _dev("music", "Lyrics", "lyric_retry_ttl_s", "Retry a failed lookup", 60, 5, 600, 5, "s"),
    _dev("music", "Lyrics", "max_songs", "Songs kept", 32, 4, 128, 4, "", "LyricsCache.MAX_SONGS"),
    _dev("music", "Lyrics", "max_parsed", "Parsed lyrics kept", 32, 4, 128, 4, "", "LyricsCache.MAX_PARSED"),
    # ---- Glow: the lyrics border and the floating orbs
    _dev("glow", "Glow", "glow_poll_ms", "Audio poll rate", 60, 20, 250, 10, "ms"),
    _dev("glow", "Glow", "glow_sensitivity", "Sensitivity", 1.0, 0.2, 2.5, 0.05, "×"),
    _dev("glow", "Glow", "glow_cap", "Maximum level", 1.5, 0.5, 3, 0.1, "×"),
    _dev("glow", "Glow", "glow_attack", "Rise speed", 0.5, 0.05, 1, 0.05),
    _dev("glow", "Glow", "glow_release", "Fall speed", 0.1, 0.01, 1, 0.01),
    _dev("glow", "Glow", "flare_gain", "Flare gain", 2.4, 0, 6, 0.1),
    _dev("glow", "Glow", "pulse_decay", "Beat pulse decay", 0.86, 0.5, 0.98, 0.01, "", "per frame; higher lasts longer"),
    _dev("glow", "Orbs", "orb_sensitivity", "Sensitivity", 1.0, 0.2, 2.5, 0.05, "×"),
    _dev("glow", "Orbs", "orb_max", "Max orbs", 40, 5, 120, 5),
    _dev("glow", "Orbs", "orb_rate", "Spawn rate", 2.2, 0.2, 10, 0.1, "/s"),
    _dev("glow", "Orbs", "orb_speed", "Rise speed", 1.0, 0.2, 3, 0.05, "×"),
    _dev("glow", "Orbs", "orb_size", "Size", 1.0, 0.3, 3, 0.05, "×"),
    _dev("glow", "Orbs", "orb_alpha", "Opacity", 0.5, 0.05, 1, 0.05),
    _dev("glow", "Orbs", "orb_sway", "Sway", 1.0, 0, 3, 0.05, "×"),
    _dev("glow", "Audio analysis", "glow_idle_s", "Stop listening after", 3.0, 1, 30, 1, "s", "AudioGlow.IDLE"),
    _dev("glow", "Audio analysis", "beat_level", "Beat level", 0.45, 0.1, 0.95, 0.01),
    _dev("glow", "Audio analysis", "beat_ratio", "Beat vs average", 1.35, 1, 3, 0.05, "×"),
    _dev("glow", "Audio analysis", "beat_gap_s", "Min gap between beats", 0.18, 0.05, 1, 0.01, "s"),
    _dev("glow", "Audio analysis", "glow_memory_s", "Loudness memory", 15.0, 2, 60, 1, "s", "what counts as loud forgets itself over this long"),
    _dev("glow", "Audio analysis", "bass_max_hz", "Bass up to", 150, 60, 400, 10, "Hz"),
    _dev("glow", "Audio analysis", "treble_min_hz", "Treble from", 2000, 800, 6000, 100, "Hz"),
    # ---- My Games: detection, notification, watchers
    _dev("games", "Detection", "detect_loop_s", "Look for new programs every", 1.5, 0.5, 30, 0.5, "s"),
    _dev("games", "Detection", "detect_min_age_s", "Program must be open for", 0, 0, 60, 1, "s", "DETECT_MIN_AGE"),
    _dev("games", "Detection", "detect_settled_s", "Treat a window as settled after", 45, 0, 300, 5, "s", "DETECT_SETTLED"),
    _dev("games", "Detection", "detect_no_days", "Remember “not a game” for", 14, 0, 90, 1, "days", "DETECT_NO_DAYS"),
    _dev("games", "Detection", "detectable_days", "Discord game list kept for", 7, 1, 30, 1, "days", "DETECTABLE_DAYS"),
    _dev("games", "Notification", "toast_s", "Question stays", 10, 3, 60, 1, "s", "TOAST_SECONDS"),
    _dev("games", "Notification", "toast_done_s", "Confirmation stays", 6, 2, 30, 1, "s", "TOAST_DONE_SECONDS"),
    _dev("games", "Watchers", "watcher_s", "Auto-start and playtime check", 5.0, 1, 60, 1, "s"),
    _dev("games", "Watchers", "monitor_s", "Presence monitor check", 5.0, 1, 60, 1, "s"),
    _dev("games", "Watchers", "running_poll_ms", "Running programs list", 3000, 500, 10000, 250, "ms"),
    _dev("games", "Game info", "info_cache_min", "Keep a game's info", 60, 1, 600, 1, "min"),
    _dev("games", "Game info", "info_cache_max", "Games kept", 16, 1, 100, 1),
    # ---- App
    _dev("app", "Look", "reduce_motion", "Turn off animations", False),
    _dev("app", "Memory", "ram_trim", "Trim memory when idle", True),
    _dev("app", "Memory", "ui_idle_s", "Window counts as in use for", 75, 10, 600, 5, "s"),
    _dev("app", "Memory", "ui_ping_s", "Activity ping throttle", 6.0, 1, 60, 1, "s"),
    _dev("app", "Network", "http_timeout_scale", "Request timeouts", 1.0, 0.25, 5, 0.05, "×", "multiplies the timeout of every web request"),
    _dev("app", "Network", "search_pause_s", "Pause between search tries", 0.25, 0, 2, 0.05, "s"),
    # ---- Debug
    _dev("debug", "Log", "log_events", "Keep an event log", False, hint="Discord updates, clears, errors and lyric lookups"),
)
DEV_DEFAULTS = {"enabled": False, **{s["key"]: s["default"] for s in DEV_SPECS}}
_DEV_BY_KEY = {s["key"]: s for s in DEV_SPECS}
_DEV_LIVE = dict(DEV_DEFAULTS)  # what the code reads (see dv); replaced as a whole when the settings change
DEV_LOG = deque(maxlen=200)


def clean_dev(raw):
    out = dict(DEV_DEFAULTS)
    if not isinstance(raw, dict):
        return out
    out["enabled"] = bool(raw.get("enabled", False))
    for s in DEV_SPECS:
        v = raw.get(s["key"])
        if s["kind"] == "bool":
            if isinstance(v, bool):
                out[s["key"]] = v
        elif isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v):
            v = max(s["min"], min(s["max"], v))
            out[s["key"]] = int(round(v)) if s["kind"] == "int" else round(float(v), 4)
    return out


def set_dev_live(dev):
    global _DEV_LIVE
    _DEV_LIVE = clean_dev(dev)


def dv(key, normal):
    """A developer setting, or `normal` while the Developer switch is off."""
    live = _DEV_LIVE
    return live.get(key, normal) if live.get("enabled") else normal


def dlog(text):
    if dv("log_events", False):
        DEV_LOG.append((time.time(), str(text)[:240]))


def tmo(seconds):
    """A web request's timeout, scaled by the Developer setting."""
    k = dv("http_timeout_scale", 1.0)
    return tuple(x * k for x in seconds) if isinstance(seconds, tuple) else seconds * k


def default_config():
    return {
        "app_id": "",
        "show_timer": True,
        "auto_stop": True,
        "nsfw": False,
        "close_action": "quit",  # "quit" or "background"
        "auto_detect": True,  # start the presence automatically when a saved app is running
        "theme": "rose",
        "custom_theme": None,  # {"name": ..., "colors": [background, surface, accent]} made in Settings
        "check_updates": True,
        "update_later": "",  # version the person chose "Later" for: its window doesn't open by itself again
        "network": "auto",  # auto / ipv4 / ipv6
        "imgbb_key": "",  # free API key from api.imgbb.com: icons are hosted there
        "icon_cache": {},  # source -> hosted URL, so the same image is only uploaded once
        "recent": [],  # games the presence was started for (newest first)
        "playtime": {},  # program name -> seconds played. Kept even if the game leaves Recent
        "apps": [],  # saved apps (see save_current_app)
        "ext_on": False,  # lets the browser extension talk to the app (a local server)
        "ext": None,  # the extension's settings (see clean_ext)
        "spotify_id": "", "spotify_secret": "",  # optional: a free Spotify developer app, for the exact cover of a song at once
        "music_glow": False,  # the border of the lyrics glows with the music (the PC's sound is analysed while the Music tab is open)
        "dev": dict(DEV_DEFAULTS),
        "desktop_spotify": False,  # also read the Spotify desktop app (from Windows' media controls)
        "lyric_pick": {},  # song -> the id of the LRCLIB lyrics chosen for it in the extension (-1: none)
        "loop": None,  # the lyrics loop (see clean_loop)
        "intro_seen": False,  # the intro was finished or skipped: it doesn't open by itself again
        "intro_use": "",  # what it was last used for: "game", "music" or "both"
        "keep_exe_icon": False,  # picking a store game keeps the program's own icon (the title, banner and links still come from the store)
        "detect_games": False,  # a notification offers to add a game found running to My Games (off until the person turns it on)
        "detect_default_off": True,  # set once the one-time switch-off of that notification has been applied
        "detect_ignored": [],  # programs the person chose "Never for this program" for (lower case names)
        "detect_no": {},  # program path -> when it was found not to be a game, so it isn't looked up again for a while
        "toast_look": None,  # the colors of the theme in use, for the notification (see clean_look)
        "sources": {},  # filled in below once SOURCES exists
    }


THEME_IDS = ("rose", "violet", "graphite", "paper", "blush", "custom")


def clean_custom_theme(ct):
    """The custom theme if it is well formed ({"name", "colors": three #RRGGBB}), else None."""
    if not isinstance(ct, dict) or not isinstance(ct.get("colors"), list) or len(ct["colors"]) != 3:
        return None
    colors = [str(c).strip().upper() for c in ct["colors"]]
    if not all(re.fullmatch(r"#[0-9A-F]{6}", c) for c in colors):
        return None
    return {"name": str(ct.get("name") or "").strip()[:16] or "Custom", "colors": colors}


def load_config():
    cfg = default_config()
    cfg["sources"] = {k: k not in DEFAULT_OFF for k in SOURCES}
    migrated = False
    for path in (CONFIG_PATH, OLD_CONFIG_PATH):
        if not path.exists():
            continue
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            try:  # unreadable file: keep a copy instead of silently overwriting it with an empty one
                path.replace(path.with_name(path.stem + ".broken.json"))
            except OSError:
                pass
            continue
        for key in ("app_id", "show_timer", "auto_stop", "nsfw", "close_action", "auto_detect", "theme", "network", "check_updates", "update_later"):
            if key in data:
                cfg[key] = data[key]
        if cfg["close_action"] not in ("quit", "background"):
            cfg["close_action"] = "quit"
        if cfg["network"] not in ("auto", "ipv4", "ipv6"):
            cfg["network"] = "auto"
        if isinstance(data.get("imgbb_key"), str):
            cfg["imgbb_key"] = data["imgbb_key"].strip()
        if isinstance(data.get("icon_cache"), dict):
            cfg["icon_cache"] = {k: v for k, v in data["icon_cache"].items() if isinstance(k, str) and isinstance(v, str)}
        if isinstance(data.get("recent"), list):
            cfg["recent"] = [r for r in data["recent"] if isinstance(r, dict) and isinstance(r.get("key"), str)
                             and isinstance(r.get("title"), str) and r.get("proc")]
        if isinstance(data.get("playtime"), dict):
            cfg["playtime"] = {k.lower(): float(v) for k, v in data["playtime"].items()
                               if isinstance(k, str) and isinstance(v, (int, float)) and v > 0}
        for r in cfg["recent"] + [a for a in data.get("apps", []) if isinstance(a, dict)]:  # saved by file name only: now by full path, so two Game.exe don't mix
            proc, exe = str(r.get("proc") or ""), str(r.get("exe") or "")
            if proc and proc == prog_name(proc) and prog_id(proc, exe) != proc and prog_name(exe).lower() == proc.lower():
                r["proc"] = exe
        for r in cfg["recent"]:  # games from before the playtime list existed
            if not isinstance(r.get("added"), (int, float)) or r["added"] <= 0:  # games from before "added" was stored: last played is the best guess
                r["added"] = int(r.get("last") or 0) or int(time.time())
            proc, played = str(r.get("proc") or "").lower(), r.get("played") or 0
            if proc and isinstance(played, (int, float)) and played > cfg["playtime"].get(proc, 0):
                cfg["playtime"][proc] = float(played)
        ct = clean_custom_theme(data.get("custom_theme"))
        if ct:
            cfg["custom_theme"] = ct
        if cfg["theme"] not in THEME_IDS or (cfg["theme"] == "custom" and not cfg["custom_theme"]):
            cfg["theme"] = "rose"  # a theme that was removed, or a custom one that is missing C_C
        apps = data.get("apps", [])
        if isinstance(apps, list):
            cfg["apps"] = [a for a in apps if isinstance(a, dict)
                           and isinstance(a.get("proc"), str) and isinstance(a.get("title"), str)]
        for key, value in data.get("sources", {}).items():
            if key in cfg["sources"]:
                cfg["sources"][key] = bool(value)
        cfg["ext_on"] = bool(data.get("ext_on"))
        cfg["ext"] = data.get("ext")
        cfg["desktop_spotify"] = bool(data.get("desktop_spotify"))
        for k in ("spotify_id", "spotify_secret"):
            if isinstance(data.get(k), str):
                cfg[k] = data[k].strip()[:100]
        if isinstance(data.get("keep_exe_icon"), bool):
            cfg["keep_exe_icon"] = data["keep_exe_icon"]
        if isinstance(data.get("intro_seen"), bool):
            cfg["intro_seen"] = data["intro_seen"]
        if data.get("intro_use") in ("game", "music", "both"):
            cfg["intro_use"] = data["intro_use"]
        if isinstance(data.get("detect_games"), bool):
            cfg["detect_games"] = data["detect_games"]
        if isinstance(data.get("music_glow"), bool):
            cfg["music_glow"] = data["music_glow"]
        cfg["dev"] = clean_dev(data.get("dev"))
        if data.get("detect_default_off") is not True:  # first start after the update that made the notification opt-in: switch it off once
            cfg["detect_games"] = False
            migrated = True
        if isinstance(data.get("detect_ignored"), list):
            cfg["detect_ignored"] = [str(n).lower()[:120] for n in data["detect_ignored"] if isinstance(n, str) and n][-200:]
        if isinstance(data.get("detect_no"), dict):
            cfg["detect_no"] = {k[:300]: int(v) for k, v in list(data["detect_no"].items())[-400:]
                                if isinstance(k, str) and isinstance(v, (int, float)) and not isinstance(v, bool)}
        cfg["toast_look"] = clean_look(data.get("toast_look"))
        cfg["loop"] = clean_loop(data.get("loop"))
        if isinstance(data.get("lyric_pick"), dict):
            cfg["lyric_pick"] = {k[:300]: v for k, v in list(data["lyric_pick"].items())[-500:]
                                 if isinstance(k, str) and isinstance(v, int) and not isinstance(v, bool)}
        break
    cfg["ext"] = clean_ext(cfg.get("ext"))
    if not isinstance(cfg.get("loop"), dict):
        cfg["loop"] = clean_loop(None)
    if migrated:
        save_config(cfg)  # remember it was done, so turning the notification back on sticks
    return cfg


_SAVE_LOCK = threading.Lock()


def save_config(cfg):
    with _SAVE_LOCK:  # several threads save (searches, uploads, the monitor): one at a time
        for attempt in range(2):
            try:
                CONFIG_PATH.parent.mkdir(parents=True, exist_ok=True)
                tmp = CONFIG_PATH.with_suffix(".tmp")
                tmp.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
                tmp.replace(CONFIG_PATH)
                return
            except Exception:  # e.g. another thread changed the data mid-write: try once more
                time.sleep(0.05)


@dataclass
class Result:
    title: str
    icon: str | None  # URL sent to Discord
    source: str
    thumb: str | None = None  # URL used for the small preview in the list
    url: str | None = None  # the game's page (for the presence buttons)
    launch: str | None = None  # how the app can start it ("steam:<id>")
    banner: str | None = None  # wide picture for the Recent tab
    ref: dict | None = None  # which store page this is ({"s": "steam", "id": ...}), for the game info window


def http_get(url, **kw):
    headers = {**HEADERS, **kw.pop("headers", {})}
    timeout = tmo(kw.pop("timeout", 8))
    r = requests.get(url, headers=headers, timeout=timeout, **kw)
    r.raise_for_status()
    return r


def banner_file(url):
    return BANNER_DIR / (hashlib.sha1(url.encode("utf-8")).hexdigest()[:20] + ".jpg")


def banner_data(path):
    return "data:image/jpeg;base64," + base64.b64encode(path.read_bytes()).decode()


def fetch_banner(url):
    """Downloads a banner and keeps a small copy on disk.""" # this use almost no memory, if you have 500 games it could add up to like 20-40MB maybe, I don't know, not good at maths
    r = http_get(url, timeout=15)
    if len(r.content) > 12_000_000:
        raise ValueError("too big")
    img = Image.open(io.BytesIO(r.content))
    if img.mode in ("RGBA", "LA", "P"):
        img = img.convert("RGBA")
        bg = Image.new("RGB", img.size, (24, 18, 22))
        bg.paste(img, mask=img.split()[-1])
        img = bg
    else:
        img = img.convert("RGB")
    img.thumbnail((640, 640))
    path = banner_file(url)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    img.save(tmp, "JPEG", quality=82, optimize=True)
    tmp.replace(path)
    return path


def clip_text(text, limit=128):
    """Discord rejects texts longer than 128 characters (window titles can be long)."""
    text = " ".join((text or "").split())
    return text if len(text) <= limit else text[:limit - 1].rstrip() + "\u2026"


def pad2(text):
    """Discord rejects a details/state line shorter than 2 characters: add an invisible one."""
    return text + "\u200b" if text and len(text) < 2 else text


STOPWORDS = {"the", "of", "a", "an", "and", "or", "to", "in", "on", "for"}


def normalize_query(term: str) -> str:
    """Drop punctuation/symbols that trip up store searches (colons, dashes, (tm) ...)."""
    s = re.sub(r"['\u2019`]", "", term)
    s = re.sub(r"[^\w\s]|_", " ", s)
    return re.sub(r"\s+", " ", s).strip()


def squash(text: str) -> str:
    """Lower case without spaces or symbols: "SiNiSistar 2" and "SiNiSistar2" come out the same.""" # peak R-18 game imo but not for everyone for sure
    return re.sub(r"[\W_]+", "", (text or "").lower())


def significant_tokens(term: str):
    words = normalize_query(term).lower().split()
    tokens = [t for t in words if len(t) >= 3 and t not in STOPWORDS]
    whole = squash(term)
    if len(words) > 1 and len(whole) >= 5 and whole not in tokens:  # the query written as one word
        tokens.append(whole)
    return tokens


def title_matches(title: str, tokens) -> bool:
    """True if a word of the title starts with a query word, or the title contains a long query word
    (so "SiNiSistar2" finds "SiNiSistar 2" and the other way round)."""
    if not tokens:
        return True
    words = normalize_query(title).lower().split()
    if any(w.startswith(t) for w in words for t in tokens):
        return True
    flat = squash(title)
    return any(len(t) >= 5 and t in flat for t in tokens)


def closeness(title: str, term: str) -> int:
    """0 = same title, 1 = one starts with the other, 2 = one contains the other, 3 = anything else."""
    a, b = squash(title), squash(term)
    if not a or not b:
        return 3
    if a == b:
        return 0
    if a.startswith(b) or b.startswith(a):
        return 1
    return 2 if (b in a or (len(a) >= 4 and a in b)) else 3


def query_variants(term: str):
    """The cleaned full query first, then shorter versions (used if nothing is found)."""
    base = normalize_query(term)
    if not base:
        return []
    words = base.split()
    head = normalize_query(re.split(r"\s[-\u2013\u2014~]\s|:\s", term, maxsplit=1)[0])  # main title before ": subtitle"
    spaced = re.sub(r"(?<=[^\W\d_])(?=\d)|(?<=\d)(?=[^\W\d_])", " ", base)  # "Game1" -> "Game 1"
    joined = re.sub(r"(?<=[^\W\d_])\s+(?=\d{1,2}\b)", "", base)  # "Game 1" -> "Game1"
    sw = spaced.split()
    first_word = sw[0] if len(sw) > 1 and len(sw[0]) >= 4 and sw[0].lower() not in STOPWORDS else ""  # just the name, no number
    candidates = [base, spaced, joined, head] + [" ".join(words[:n]) for n in (6, 4, 2) if len(words) > n] + [first_word]
    unique = [normalize_query(q) for q in candidates if q]
    unique = [q for q in dict.fromkeys(unique) if q]
    unique.sort(key=lambda q: -len(q.split()))  # stable: most specific first
    return unique[:7]


def run_source(fn, term, nsfw):
    """Search one source; if the full query finds nothing, retry with shorter queries.
    Returns (results, hidden, query_used_if_it_was_shortened)."""
    last_error, answered = None, False
    for i, query in enumerate(query_variants(term) or [term]):
        if i:
            time.sleep(dv("search_pause_s", 0.25))  # a pause between tries, so a store doesn't take them for a flood
        try:
            results, hidden = fn(query, nsfw)
        except Exception as e:  # one failed try doesn't end the search: the next version may work 0_0
            last_error = e
            continue
        answered = True
        if results or hidden:
            results = sorted(results, key=lambda r: closeness(r.title, term))  # best matches first
            return results, hidden, (query if i else None)
    if last_error is not None and not answered:
        raise last_error
    return [], 0, None


def why(e):
    """A few words for why a store couldn't be reached."""
    code = getattr(getattr(e, "response", None), "status_code", None)
    return f"HTTP {code}" if code else (str(e) if isinstance(e, RuntimeError) else type(e).__name__)


STEAM_SEARCH = "https://store.steampowered.com/api/storesearch/"


STEAM_DETAILS = "https://store.steampowered.com/api/appdetails"


STEAM_POSTER = "https://cdn.cloudflare.steamstatic.com/steam/apps/{}/library_600x900.jpg"


def url_exists(url):
    try:
        headers = dict(HEADERS, Referer="https://www.dlsite.com/") if "dlsite" in url else HEADERS
        return requests.head(url, headers=headers, timeout=5, allow_redirects=True).status_code == 200
    except Exception:
        return False


STEAM_IMG = "https://cdn.cloudflare.steamstatic.com/steam/apps/{}/header.jpg"


STEAM_ADULT_DESCRIPTORS = {3, 4}  # adult-only sexual content / frequent nudity C_C


def steam_is_adult(appid) -> bool:
    """True if Steam flags the app as adult - or if we can't tell (fail closed)."""
    try:
        d = http_get(STEAM_DETAILS, params={"appids": appid, "filters": "content_descriptors"}).json()
        entry = d.get(str(appid), {})
        if not entry.get("success"):
            return True
        data = entry.get("data")
        ids = data.get("content_descriptors", {}).get("ids", []) if isinstance(data, dict) else []
        return bool(set(ids) & STEAM_ADULT_DESCRIPTORS)
    except Exception:
        return True


STEAM_FALLBACKS = (STEAM_POSTER, STEAM_IMG,
                   "https://cdn.cloudflare.steamstatic.com/steam/apps/{}/capsule_616x353.jpg",
                   "https://cdn.cloudflare.steamstatic.com/steam/apps/{}/capsule_231x87.jpg")


def steam_icon(item):
    """The best picture that exists for this game: poster, header, then the capsule banners."""
    for pattern in STEAM_FALLBACKS:
        url = pattern.format(item["id"])
        if url_exists(url):
            return url
    return None


def steam_banner_options(appid):
    """Wide pictures Steam has for a game: hero, header, capsule and the store screenshots."""
    base = f"https://cdn.cloudflare.steamstatic.com/steam/apps/{appid}/"
    fixed = [base + n for n in ("library_hero.jpg", "header.jpg", "capsule_616x353.jpg")]
    with ThreadPoolExecutor(max_workers=3) as ex:
        urls = [u for u, ok in zip(fixed, ex.map(url_exists, fixed)) if ok]
    try:
        data = http_get("https://store.steampowered.com/api/appdetails",
                        params={"appids": appid, "filters": "screenshots"}).json()
        shots = (data.get(str(appid)) or {}).get("data", {}).get("screenshots", [])
        urls += [x["path_full"] for x in shots[:6] if x.get("path_full")]
    except Exception:
        pass
    return urls


def dlsite_banner_options(icon):
    """The product's other pictures (_img_smp1, _img_smp2, ...) next to its main one."""
    if not icon or "_img_main" not in icon:
        return [icon] if icon else []
    cands = [icon.replace("_img_main", f"_img_smp{n}") for n in range(1, 7)]
    with ThreadPoolExecutor(max_workers=6) as ex:
        found = [u for u, ok in zip(cands, ex.map(url_exists, cands)) if ok]
    return found + [icon]


def _closest(items, title, key=lambda x: x, fallback=False):
    """The item whose title is closest to the wanted one (None if nothing is close, unless fallback)."""
    tokens = significant_tokens(title)
    ranked = sorted(items, key=lambda it: closeness(key(it), title))
    for it in ranked:
        if closeness(key(it), title) < 3 or title_matches(key(it), tokens):
            return it
    return ranked[0] if (fallback and ranked) else None


def _steam_urls(title, launch):
    appid = launch[6:] if str(launch or "").startswith("steam:") and launch[6:].isdigit() else None
    for query in ([] if appid else query_variants(title)):  # only the store search, none of the slow extras
        items = http_get(STEAM_SEARCH, params={"term": query, "cc": "us", "l": "en"}).json().get("items", [])[:6]
        hit = _closest(items, title, key=lambda i: i.get("name", ""))
        if hit:
            appid = str(hit["id"])
            break
    return steam_banner_options(appid) if appid else []


def _gog_urls(title, nsfw):
    res, _, _ = run_source(search_gog, title, nsfw)
    hit = _closest(res, title, key=lambda r: r.title)
    return [hit.banner or hit.thumb] if hit and (hit.banner or hit.thumb) else []


def _dlsite_hit(title, nsfw):
    """The DLsite product closest to a title: (product id, title, picture, site), or None."""
    sites = ["home", "soft"] + (["maniax", "pro"] if nsfw else [])

    def fetch(args):
        site, query = args
        try:
            r = http_get(f"https://www.dlsite.com/{site}/fsr/ajax/=/language/jp/keyword/{quote(query, safe='')}/per_page/30/page/1",
                         headers={"Accept-Language": "ja,en;q=0.8"}, cookies={"adultchecked": "1"} if nsfw else None)
            try:
                markup = r.json().get("search_result", "")
            except ValueError:
                markup = r.text
            return [(*it, site) for it in parse_dlsite(markup)]
        except Exception:
            return []

    for query in query_variants(title):
        with ThreadPoolExecutor(max_workers=len(sites)) as ex:
            items = [it for found in ex.map(fetch, [(site, query) for site in sites]) for it in found if it[2]]
        hit = _closest(items, title, key=lambda it: it[1], fallback=True)  # DLsite's own ranking decides when titles differ
        if hit:
            return hit
    return None


def _dlsite_urls(title, nsfw):
    hit = _dlsite_hit(title, nsfw)
    if not hit:
        return []
    plain = re.sub(r"_\d+x\d+(?=\.\w+$)", "", hit[2]).replace("/resize/", "/modpub/")
    return dlsite_banner_options(re.sub(r"\.\w+$", ".jpg", plain))


REF_LABELS = {"steam": "Steam", "gog": "GOG", "dlsite": "DLsite", "vndb": "VNDB", "appstore": "App Store"}


def _ref_urls(ref, nsfw, title):
    """The pictures of the very store page a game was picked from (found by its id, so no title guess is involved)."""
    if ref["s"] == "steam":
        return steam_banner_options(ref["id"])
    info = INFO_LOADERS[ref["s"]](ref, nsfw, title)
    if info.get("hidden") and not nsfw:  # adult pictures stay hidden while NSFW is off
        return []
    urls = [m.get("url") for m in info.get("media") or [] if m.get("type") == "image"]
    cover = info.get("cover")
    if ref["s"] == "dlsite" and cover:
        urls = dlsite_banner_options(re.sub(r"\.\w+$", ".jpg", re.sub(r"_\d+x\d+(?=\.\w+$)", "", cover).replace("/resize/", "/modpub/"))) + urls
    elif cover:
        urls = [cover] + urls
    seen, out = set(), []
    for u in urls:
        if u and u not in seen:
            seen.add(u)
            out.append(u)
    return out[:12]


def banner_sources(title, launch, nsfw, ref=None):
    """What to look up for a game's banners: (label, function) pairs, one per store.
    A game that came from a store page starts with that page's own pictures; the title search covers the other stores."""
    jobs = {"steam": ("Steam", lambda: _steam_urls(title, launch)), "gog": ("GOG", lambda: _gog_urls(title, nsfw)),
            "dlsite": ("DLsite", lambda: _dlsite_urls(title, nsfw))}
    if ref and ref.get("s") in INFO_LOADERS:
        jobs.pop(ref["s"], None)
        return [(REF_LABELS.get(ref["s"], "Store"), lambda: _ref_urls(ref, nsfw, title))] + list(jobs.values())
    return list(jobs.values())


def search_steam(term, nsfw):
    items = http_get(STEAM_SEARCH, params={"term": term, "cc": "us", "l": "en"}).json().get("items", [])[:6]
    flags = {}
    if not nsfw and items:
        with ThreadPoolExecutor(max_workers=len(items)) as ex:
            for item, adult in zip(items, ex.map(lambda i: steam_is_adult(i["id"]), items)):
                flags[item["id"]] = adult
    shown = [i for i in items if not flags.get(i["id"])]
    icons = {}
    if shown:  # the portrait cover crops to a square best; older games may only have a header or a capsule
        with ThreadPoolExecutor(max_workers=len(shown)) as ex:
            for item, icon in zip(shown, ex.map(steam_icon, shown)):
                icons[item["id"]] = icon
    out = []
    for item in shown:
        out.append(Result(item["name"], icons.get(item["id"]) or item.get("tiny_image"), "Steam", item.get("tiny_image"),
                          f"https://store.steampowered.com/app/{item['id']}/", f"steam:{item['id']}",
                          f"https://cdn.cloudflare.steamstatic.com/steam/apps/{item['id']}/header.jpg",
                          {"s": "steam", "id": str(item["id"])}))
    return out, len(items) - len(shown)


GOG_CATALOG = "https://catalog.gog.com/v1/catalog"


def search_gog(term, nsfw):
    params = {
        "query": f"like:{term}",
        "limit": 10,
        "order": "desc:score",
        "productType": "in:game,pack",
        "countryCode": "US",
        "locale": "en-US",
        "currencyCode": "USD",
    }
    products = http_get(GOG_CATALOG, params=params).json().get("products", [])
    wanted = significant_tokens(term)
    out = []
    for p in products:
        title = p.get("title", "?")
        if not title_matches(title, wanted):  # GOG's fuzzy search also returns unrelated games 0n0
            continue
        cover = p.get("coverHorizontal") or p.get("coverVertical")
        wide = p.get("coverHorizontal") or p.get("coverVertical")
        tall = p.get("coverVertical") or p.get("coverHorizontal")
        link = p.get("storeLink") or (f"https://www.gog.com/game/{p['slug']}" if p.get("slug") else None)
        ref = {"s": "gog", "id": str(p["id"]), "name": title} if p.get("id") else None
        out.append(Result(title, tall, "GOG", wide, link, None, p.get("coverHorizontal"), ref))
        if len(out) == 6:
            break
    return out, 0


APPSTORE_SEARCH = "https://itunes.apple.com/search"
APPSTORE_LOOKUP = "https://itunes.apple.com/lookup"


def appstore_name(name):
    """The game's name without the store's tagline: "Brown Dust 2 - Idle RPG" -> "Brown Dust 2"."""
    head = re.split(r"\s[-\u2013\u2014]\s", str(name or "").strip(), maxsplit=1)[0].strip()
    return head if len(head) >= 3 else str(name or "?").strip()


def search_appstore(term, nsfw):
    """Mobile games from Apple's App Store (free search, no key). Many have a PC version that isn't on any PC store."""
    items = http_get(APPSTORE_SEARCH, params={"term": term, "entity": "software", "country": "us", "limit": 15}).json().get("results", [])
    wanted = significant_tokens(term)
    out = []
    for it in items:
        name = it.get("trackName") or ""
        if "Games" not in (it.get("genres") or []) or not it.get("trackId"):
            continue
        title = appstore_name(name)
        if not title_matches(name, wanted) and not title_matches(title, wanted):
            continue
        icon = it.get("artworkUrl512") or it.get("artworkUrl100")
        link = (it.get("trackViewUrl") or "").split("?")[0] or None
        out.append(Result(title, icon, "App Store", it.get("artworkUrl100") or icon, link, None, None,
                          {"s": "appstore", "id": str(it["trackId"]), "name": title}))
        if len(out) == 6:
            break
    return out, 0


VNDB_API = "https://api.vndb.org/kana/vn"


def search_vndb(term, nsfw):
    body = {
        "filters": ["search", "=", term],
        "fields": "id, title, image.url, image.thumbnail, image.sexual, image.violence",
        "results": 6,
    }
    r = requests.post(VNDB_API, json=body, headers=HEADERS, timeout=tmo(8))
    r.raise_for_status()
    out, hidden = [], 0
    for vn in r.json().get("results", []):
        img = vn.get("image") or {}
        if not nsfw and (img.get("sexual", 0) > 0.5 or img.get("violence", 0) > 0.5):
            hidden += 1
            continue
        out.append(Result(vn.get("title", "?"), img.get("url"), "VNDB", img.get("thumbnail") or img.get("url"),
                          f"https://vndb.org/{vn['id']}" if vn.get("id") else None, None, None,
                          {"s": "vndb", "id": vn["id"]} if vn.get("id") else None))
    return out, hidden


def parse_dlsite(markup: str):
    items = []
    for block in markup.split("search_result_img_box_inner")[1:]:
        pid = re.search(r"product_id/([A-Z]{2}\d+)", block)
        title = re.search(r'title="([^"]+)"', block) or re.search(r'alt="([^"]+)"', block)
        if not (pid and title):
            continue
        img = re.search(r'(?:https?:)?//img\.dlsite\.jp/[^"\']+', block)
        url = img.group(0) if img else None
        if url and url.startswith("//"):
            url = "https:" + url
        items.append((pid.group(1), htmllib.unescape(title.group(1)), url))
    return items


def dlsite_variants(url):
    """DLsite search shows resized .webp thumbnails (240x240), which the image service refuses to crop UnU.
    The same picture exists full size under /modpub/ without the size suffix."""
    if not url:
        return []
    plain = re.sub(r"_\d+x\d+(?=\.\w+$)", "", url)
    full = plain.replace("/resize/", "/modpub/")
    stem = re.sub(r"\.\w+$", "", full)
    stem_small = re.sub(r"\.\w+$", "", url)
    out = []
    for candidate in (stem + ".jpg", full, stem_small + ".jpg", url):
        if candidate not in out:
            out.append(candidate)
    return out


def best_dlsite_image(url):
    variants = dlsite_variants(url)
    for candidate in variants[:-1]:
        if url_exists(candidate):
            return candidate
    return url


def dlsite_banner(url):
    """A second picture of the product (same size as the main one, but not the cover itself), if it has one."""
    if url and "_img_main" in url:
        other = url.replace("_img_main", "_img_smp1")
        if url_exists(other):
            return other
    return url


def search_dlsite(term, nsfw):
    sites = ["home", "soft"] + (["maniax", "pro"] if nsfw else [])
    adult_sites = {"maniax", "pro"}

    def fetch(site):
        url = f"https://www.dlsite.com/{site}/fsr/ajax/=/language/jp/keyword/{quote(term, safe='')}/per_page/30/page/1"
        try:
            r = http_get(
                url,
                headers={"Accept-Language": "ja,en;q=0.8"},
                cookies={"adultchecked": "1"} if nsfw else None,
            )
            try:
                markup = r.json().get("search_result", "")
            except ValueError:
                markup = r.text
            return site, [(*it, site) for it in parse_dlsite(markup)[:4]], False
        except Exception:
            return site, [], True

    out, seen, failed = [], set(), 0
    with ThreadPoolExecutor(max_workers=len(sites)) as ex:
        for site, items, error in ex.map(fetch, sites):
            failed += error
            for pid, title, img, _site in items:
                if pid in seen:
                    continue
                seen.add(pid)
                label = "DLsite (adult)" if site in adult_sites else "DLsite"
                out.append(Result(title, img, label, img, f"https://www.dlsite.com/{site}/work/=/product_id/{pid}.html",
                                  None, None, {"s": "dlsite", "id": pid, "site": site}))
    if failed == len(sites):
        raise RuntimeError("DLsite unreachable")
    if out:  # swap the tiny 240px thumbnail for a full-size version the image service can handle
        with ThreadPoolExecutor(max_workers=min(8, len(out))) as ex:
            best = list(ex.map(lambda r: best_dlsite_image(r.icon), out))
        for r, url in zip(out, best):
            r.icon = url
        with ThreadPoolExecutor(max_workers=min(8, len(out))) as ex:
            for r, banner in zip(out, ex.map(lambda r: dlsite_banner(r.icon), out)):
                r.banner = banner
    return out, 0


WIKI_API = "https://en.wikipedia.org/w/api.php"


def search_wikipedia(term, nsfw):
    params = {
        "action": "query", "format": "json", "generator": "search", "gsrsearch": term,
        "gsrlimit": 6, "gsrnamespace": 0, "prop": "pageimages", "piprop": "thumbnail", "pithumbsize": 512,
    }
    pages = http_get(WIKI_API, params=params).json().get("query", {}).get("pages", {})
    out = []
    for page in sorted(pages.values(), key=lambda p: p.get("index", 99)):
        thumb = (page.get("thumbnail") or {}).get("source")
        if thumb:
            out.append(Result(page["title"], thumb, "Wikipedia", thumb))
    return out, 0


LUTRIS_API = "https://lutris.net/api/games"


def absolute(url, base="https://lutris.net"):
    if not url:
        return None
    return url if url.startswith("http") else (("https:" + url) if url.startswith("//") else base + url)


def search_lutris(term, nsfw):
    """Lutris' open game catalogue: PC games from every era, including many old and niche ones."""
    data = http_get(LUTRIS_API, params={"search": term, "page_size": 12}).json()
    wanted = significant_tokens(term)
    out, seen = [], set()
    for g in data.get("results", []):
        name = (g.get("name") or "").strip()
        if not name or name.lower() in seen or not title_matches(name, wanted):
            continue
        cover = absolute(g.get("coverart") or g.get("banner_url") or g.get("banner") or g.get("icon_url") or g.get("icon"))
        if not cover:
            continue
        seen.add(name.lower())
        banner = absolute(g.get("banner_url") or g.get("banner"))
        out.append(Result(name, cover, "Lutris", banner or cover, None, None, banner or None))
        if len(out) == 6:
            break
    return out, 0


ARCHIVE_SEARCH = "https://archive.org/advancedsearch.php"
ARCHIVE_ADULT = ("adult", "hentai", "erotic", "porn", "nsfw", "xxx", "18+")


def search_archive(term, nsfw):
    """Internet Archive's software library: abandonware, old shareware and games that exist nowhere else."""
    words = normalize_query(term).split()
    if not words:
        return [], 0
    params = {"q": "title:(" + " AND ".join(words) + ") AND mediatype:software",
              "fl[]": ["identifier", "title", "subject"], "sort[]": "downloads desc", "rows": 12, "output": "json"}
    docs = http_get(ARCHIVE_SEARCH, params=params).json().get("response", {}).get("docs", [])
    out, hidden = [], 0
    for d in docs:
        ident = d.get("identifier")
        if not ident:
            continue
        title = d.get("title") or ident
        if isinstance(title, list):
            title = title[0] if title else ident
        title = str(title)
        subject = d.get("subject") or ""
        text = (title + " " + (" ".join(subject) if isinstance(subject, list) else str(subject))).lower()
        if not nsfw and any(w in text for w in ARCHIVE_ADULT):
            hidden += 1
            continue
        thumb = f"https://archive.org/download/{ident}/__ia_thumb.jpg"
        out.append(Result(str(title), thumb, "Internet Archive", thumb))
        if len(out) == 6:
            break
    return out, hidden


DEFAULT_OFF = set()  # sources that start switched off


SOURCES = {
    "steam": ("Steam", search_steam),
    "gog": ("GOG", search_gog),
    "appstore": ("App Store", search_appstore),
    "vndb": ("VNDB", search_vndb),
    "dlsite": ("DLsite (beta)", search_dlsite),
    "wikipedia": ("Wikipedia", search_wikipedia),
    "lutris": ("Lutris", search_lutris),
    "archive": ("Internet Archive (abandonware)", search_archive),
}

# ---- this is to hide them when clicking "Choose" so it can actually show and prioritize the game(s) you're running at the time 
# ---- you can still pick these as your presence with the "browse" button tho @_@
IGNORE = {
    "system", "registry", "explorer.exe", "svchost.exe", "steamwebhelper.exe",
    "searchhost.exe", "taskmgr.exe", "cmd.exe",
    "powershell.exe", "windowsterminal.exe", "spotify.exe", "slack.exe",
}


# ---- game info window (Steam, GOG, DLsite, VNDB)
INFO_SOURCES = ("steam", "gog", "dlsite", "vndb", "appstore")
INFO_HOSTS = ("store.steampowered.com", "www.gog.com", "www.dlsite.com", "vndb.org", "apps.apple.com", "www.youtube.com", "youtu.be")
GOG_PRODUCT = "https://api.gog.com/products/{}"


def clean_ref(raw):
    """A store page reference ({"s": store, "id": ...}) if it is well formed, else None."""
    if not isinstance(raw, dict) or raw.get("s") not in INFO_SOURCES:
        return None
    rid = str(raw.get("id") or "").strip()
    if not re.fullmatch(r"[A-Za-z0-9_-]{1,60}", rid):
        return None
    ref = {"s": raw["s"], "id": rid}
    site = str(raw.get("site") or "")
    if re.fullmatch(r"[a-z]{2,12}", site):
        ref["site"] = site
    name = str(raw.get("name") or "").strip()[:120]
    if name:
        ref["name"] = name
    return ref


def ref_from_entry(e):
    """Which store page a recent game belongs to: saved with it, or worked out from its Steam id or button links.""" # recent game now referred to as "My games" in the app
    ref = clean_ref(e.get("ref"))
    if ref:
        return ref
    m = re.fullmatch(r"steam:(\d+)", str(e.get("launch") or ""))
    if m:
        return {"s": "steam", "id": m.group(1)}
    for b in e.get("buttons") or []:
        ref = ref_from_url(str((b or {}).get("url") or ""))
        if ref:
            return ref
    return None


def ref_from_url(url):
    """The store page a pasted link points to (Steam, GOG, VNDB, DLsite or the App Store), else None."""
    url = str(url or "")
    if m := re.search(r"store\.steampowered\.com/app/(\d+)", url):
        return {"s": "steam", "id": m.group(1)}
    if m := re.search(r"gog\.com/(?:[a-z]{2}/)?game/([\w-]+)", url):
        return {"s": "gog", "id": m.group(1)}
    if m := re.search(r"vndb\.org/(v\d+)", url):
        return {"s": "vndb", "id": m.group(1)}
    if m := re.search(r"dlsite\.com/([a-z]+)/work/=/product_id/([A-Z]{2}\d+)", url):
        return {"s": "dlsite", "id": m.group(2), "site": m.group(1)}
    if m := re.search(r"apps\.apple\.com/.*?/id(\d+)", url):
        return {"s": "appstore", "id": m.group(1)}
    return None


def find_ref(title, nsfw):
    """Looks a game up by its title when nothing says which store page it is: Steam, then GOG, then DLsite."""
    try:
        for query in query_variants(title):
            items = http_get(STEAM_SEARCH, params={"term": query, "cc": "us", "l": "en"}).json().get("items", [])[:6]
            hit = _closest(items, title, key=lambda i: i.get("name", ""))
            if hit:
                return {"s": "steam", "id": str(hit["id"])}
    except Exception:
        pass
    try:
        res, _, _ = run_source(search_gog, title, nsfw)
        hit = _closest(res, title, key=lambda r: r.title)
        if hit and hit.ref:
            return hit.ref
    except Exception:
        pass
    try:
        res, _, _ = run_source(search_appstore, title, nsfw)
        hit = _closest(res, title, key=lambda r: r.title)
        if hit and hit.ref:
            return hit.ref
    except Exception:
        pass
    try:
        hit = _dlsite_hit(title, nsfw)
        if hit and _closest([hit], title, key=lambda it: it[1]):  # a DLsite guess has to be a real match here
            return {"s": "dlsite", "id": hit[0], "site": hit[3]}
    except Exception:
        pass
    return None


def plain_text(markup, limit=3000):
    """Page markup as readable text: paragraphs kept, pictures and tags dropped."""
    t = re.sub(r"(?is)<(script|style).*?</\1>", "", markup or "")
    t = re.sub(r"(?i)<br\s*/?>|</p>|</li>|</h\d>|</div>|</tr>", "\n", t)
    t = re.sub(r"(?i)<li[^>]*>", "• ", t)
    t = htmllib.unescape(re.sub(r"<[^>]+>", "", t))
    t = re.sub(r"[ \t\r\f\v ]+", " ", t)
    t = re.sub(r" ?\n ?", "\n", t)
    t = re.sub(r"\n{3,}", "\n\n", t).strip()
    return t[:limit].rstrip() + ("…" if len(t) > limit else "")


def first_paragraph(text, limit=320):
    para = (text or "").split("\n\n")[0].replace("\n", " ").strip()
    return para if len(para) <= limit else para[:limit].rsplit(" ", 1)[0] + "…"


def rows(*pairs):
    """Detail rows, leaving out the ones without a value."""
    return [[k, v] for k, v in pairs if v]


def join(items, limit=6):
    return ", ".join(str(i) for i in (items or [])[:limit] if i)


def info_steam(ref, nsfw, title):
    appid = ref["id"]
    page = f"https://store.steampowered.com/app/{appid}/"
    raw = http_get(STEAM_DETAILS, params={"appids": appid, "cc": "us", "l": "english"}).json()
    entry = raw.get(str(appid)) or {}
    d = entry.get("data")
    if not entry.get("success") or not isinstance(d, dict):
        return None
    adult = bool(set((d.get("content_descriptors") or {}).get("ids") or []) & STEAM_ADULT_DESCRIPTORS)
    media = []
    if nsfw or not adult:
        for m in (d.get("movies") or [])[:6]:
            mp4 = (m.get("mp4") or {}).get("max") or (m.get("webm") or {}).get("max")  # older entries still have a plain file
            media.append({"type": "video", "name": m.get("name") or "Trailer", "thumb": m.get("thumbnail"),
                          "src": mp4, "hls": m.get("hls_h264"), "page": page})
        for sh in (d.get("screenshots") or [])[:20]:
            if sh.get("path_full"):
                media.append({"type": "image", "thumb": sh.get("path_thumbnail") or sh["path_full"], "url": sh["path_full"]})
    platforms = d.get("platforms") or {}
    meta = d.get("metacritic") or {}
    return {
        "source": "Steam", "title": d.get("name") or title, "url": page, "cover": d.get("header_image"),
        "tagline": plain_text(d.get("short_description"), 400), "about": plain_text(d.get("about_the_game"), 3500),
        "reviews": [],
        "scores": [{"name": "Metacritic", "value": str(meta["score"]), "url": None}] if meta.get("score") else [],
        "details": rows(("Genres", join([g.get("description") for g in d.get("genres") or []])),
                        ("Developer", join(d.get("developers"))), ("Publisher", join(d.get("publishers"))),
                        ("Release date", (d.get("release_date") or {}).get("date")),
                        ("Platforms", join([n for k, n in (("windows", "Windows"), ("mac", "macOS"), ("linux", "Linux")) if platforms.get(k)]))),
        "tags": [c.get("description") for c in (d.get("categories") or [])[:8] if c.get("description")],
        "media": media, "adult": adult, "hidden": bool(adult and not nsfw and (d.get("movies") or d.get("screenshots"))),
    }



# ---- info box
def gog_shot(template, formatter):
    return str(template).replace("{formatter}", formatter)


def info_gog(ref, nsfw, title):
    name = ref.get("name") or title
    prods = http_get(GOG_CATALOG, params={"query": f"like:{name}", "limit": 10, "order": "desc:score", "productType": "in:game,pack",
                                          "countryCode": "US", "locale": "en-US", "currencyCode": "USD"}).json().get("products", [])
    p = next((x for x in prods if str(x.get("id")) == ref["id"] or x.get("slug") == ref["id"]), None) \
        or _closest(prods, name, key=lambda x: x.get("title", ""))
    gid = str(p["id"]) if p and p.get("id") else (ref["id"] if ref["id"].isdigit() else None)
    extra = {}
    if gid:
        try:
            extra = http_get(GOG_PRODUCT.format(gid), params={"expand": "description,screenshots,videos", "locale": "en-US"}).json()
        except Exception:
            extra = {}
    if not p and not extra:
        return None
    p = p or {}
    desc = extra.get("description") or {}
    lead, full = plain_text(desc.get("lead"), 1200), plain_text(desc.get("full"), 3500)
    media = []
    for v in (extra.get("videos") or [])[:4]:
        url = v.get("video_url") or ""
        if url.startswith("https://") and v.get("thumbnail_url"):
            media.append({"type": "video", "name": "Trailer", "thumb": v["thumbnail_url"], "src": None, "hls": None, "page": url})
    shots = [t for t in (p.get("screenshots") or []) if "{formatter}" in str(t)]
    if not shots:
        shots = [s.get("formatter_template_url") for s in (extra.get("screenshots") or []) if "{formatter}" in str(s.get("formatter_template_url"))]
    for t in shots[:20]:
        media.append({"type": "image", "thumb": gog_shot(t, "product_card_v2_mobile_slider_639"), "url": gog_shot(t, "ggvgl_2x")})
    rating = None
    try:
        r = float(p.get("reviewsRating") or 0)
        r = r / 10 if r > 5 else r
        if r > 0:
            rating = {"label": "GOG", "text": f"{r:.1f} / 5", "pct": round(r * 20), "count": int(p.get("reviewsCount") or 0)}
    except (TypeError, ValueError):
        pass
    released = str(p.get("releaseDate") or (extra.get("release_date") or "")[:10]).replace(".", "-")
    oses = [n for k, n in (("windows", "Windows"), ("osx", "macOS"), ("linux", "Linux")) if k in (p.get("operatingSystems") or [])]
    link = p.get("storeLink") or (f"https://www.gog.com/game/{p['slug']}" if p.get("slug") else None) \
        or ((extra.get("links") or {}).get("product_card"))
    return {
        "source": "GOG", "title": p.get("title") or extra.get("title") or title, "url": link,
        "cover": p.get("coverHorizontal") or p.get("coverVertical"),
        "tagline": first_paragraph(lead), "about": (lead + "\n\n" + full).strip() if full and full != lead else (lead or full),
        "reviews": [rating] if rating else [], "scores": [],
        "details": rows(("Genres", join([g.get("name") for g in p.get("genres") or []])),
                        ("Developer", join(p.get("developers"))), ("Publisher", join(p.get("publishers"))),
                        ("Release date", released), ("Platforms", join(oses))),
        "tags": [f.get("name") for f in (p.get("features") or [])[:8] if f.get("name")],
        "media": media, "adult": False, "hidden": False,
    }


def info_dlsite(ref, nsfw, title):
    site, pid = ref.get("site") or "maniax", ref["id"]
    adult = site in ("maniax", "pro")
    page = f"https://www.dlsite.com/{site}/work/=/product_id/{pid}.html"
    cookies = {"adultchecked": "1"} if adult else None
    html = http_get(page, params={"locale": "en_US"}, cookies=cookies, headers={"Accept-Language": "en,ja;q=0.8"}, timeout=12).text

    def meta(prop):
        m = re.search(r'<meta[^>]+property="%s"[^>]+content="([^"]*)"' % prop, html) or \
            re.search(r'<meta[^>]+content="([^"]*)"[^>]+property="%s"' % prop, html)
        return htmllib.unescape(m.group(1)).strip() if m else ""

    name = plain_text((re.search(r'id="work_name"[^>]*>(.*?)</h1>', html, re.S) or [None, ""])[1], 300) or \
        re.sub(r"\s*\[[^\]]*\]\s*$", "", meta("og:title")) or title
    maker = plain_text((re.search(r'class="maker_name"[^>]*>\s*<a[^>]*>(.*?)</a>', html, re.S) or [None, ""])[1], 120)
    outline = []
    block = re.search(r'id="work_outline".*?</table>', html, re.S)
    for th, td in re.findall(r"<th[^>]*>(.*?)</th>\s*<td[^>]*>(.*?)</td>", block.group(0) if block else "", re.S):
        k, v = plain_text(th, 40), plain_text(re.sub(r"</a>\s*<a", "</a>, <a", td), 160).replace("\n", ", ")
        if k and v and k.lower() not in ("rating", "tags", "bonus"):
            outline.append([k, v])
    desc = ""
    for pat in (r'itemprop="description"[^>]*>', r'class="work_parts_container"[^>]*>'):
        m = re.search(pat, html)
        if m:
            desc = plain_text(html[m.end():m.end() + 9000], 3000)
            break
    tagline = meta("og:description")
    cover = meta("og:image")
    cover = ("https:" + cover) if cover.startswith("//") else cover
    reviews, sales = [], None
    try:
        info = http_get("https://www.dlsite.com/%s/product/info/ajax" % site, params={"product_id": pid, "cdn_cache_min": 1},
                        cookies=cookies).json()
        rec = info.get(pid) if isinstance(info, dict) else None
        if isinstance(rec, dict):
            avg, n = float(rec.get("rate_average_2dp") or rec.get("rate_average") or 0), int(rec.get("rate_count") or 0)
            if avg > 0 and n:
                reviews.append({"label": "DLsite", "text": f"{avg:.1f} / 5", "pct": round(avg * 20), "count": n})
            sales = int(rec.get("dl_count") or 0) or None
    except Exception:
        pass
    shots = []
    if nsfw or not adult:
        for u in re.findall(r'(?:data-src|src)="((?:https?:)?//img\.dlsite\.jp/[^"]*_img_smp\d*(?:_\d+x\d+)?\.\w+)"', html):
            u = ("https:" + u) if u.startswith("//") else u
            u = re.sub(r"_\d+x\d+(?=\.\w+$)", "", u).replace("/resize/", "/modpub/")
            if u not in shots:
                shots.append(u)
        if not shots and cover:
            shots = [cover]
    return {
        "source": "DLsite", "title": name, "url": page, "cover": cover or None,
        "tagline": tagline[:400], "about": desc if len(desc) > len(tagline) else tagline, "reviews": reviews, "scores": [],
        "details": rows(("Circle", maker), ("Sales", f"{sales:,}" if sales else "")) + outline[:8], "tags": [],
        "media": [{"type": "image", "thumb": u, "url": u} for u in shots[:20]], "adult": adult,
        "hidden": bool(adult and not nsfw),
    }


def info_vndb(ref, nsfw, title):
    body = {"filters": ["id", "=", ref["id"]],
            "fields": "title, alttitle, description, released, rating, votecount, length_minutes, languages, platforms, "
                      "image.url, image.sexual, image.violence, screenshots.url, screenshots.thumbnail, screenshots.sexual, "
                      "screenshots.violence, developers.name"}
    r = requests.post(VNDB_API, json=body, headers=HEADERS, timeout=tmo(10))
    r.raise_for_status()
    results = r.json().get("results") or []
    if not results:
        return None
    vn = results[0]
    text = re.sub(r"\[spoiler\].*?\[/spoiler\]", "", vn.get("description") or "", flags=re.S | re.I)
    text = re.sub(r"\[url=[^\]]*\](.*?)\[/url\]", r"\1", text, flags=re.S | re.I)
    text = re.sub(r"\[/?[a-z]+\]", "", text, flags=re.I).strip()
    img = vn.get("image") or {}
    shots = [x for x in vn.get("screenshots") or [] if nsfw or (x.get("sexual", 0) <= 0.5 and x.get("violence", 0) <= 0.5)]
    hidden = len(shots) < len(vn.get("screenshots") or [])
    rating = None
    if vn.get("rating") and vn.get("votecount"):
        rating = {"label": "VNDB", "text": f"{vn['rating'] / 10:.1f} / 10", "pct": round(vn["rating"]), "count": int(vn["votecount"])}
    mins = vn.get("length_minutes")
    return {
        "source": "VNDB", "title": vn.get("title") or title, "url": f"https://vndb.org/{ref['id']}",
        "cover": img.get("url") if (nsfw or img.get("sexual", 0) <= 0.5) else None,
        "tagline": first_paragraph(plain_text(text, 1200)), "about": plain_text(text, 3500),
        "reviews": [rating] if rating else [], "scores": [],
        "details": rows(("Developer", join([d.get("name") for d in vn.get("developers") or []])),
                        ("Release date", vn.get("released")), ("Length", f"about {round(mins / 60)} hours" if mins else ""),
                        ("Languages", join([str(x).upper() for x in vn.get("languages") or []], 8))),
        "tags": [], "media": [{"type": "image", "thumb": x.get("thumbnail") or x["url"], "url": x["url"]} for x in shots[:20]],
        "adult": False, "hidden": hidden,
    }


def info_appstore(ref, nsfw, title):
    items = http_get(APPSTORE_LOOKUP, params={"id": ref["id"], "country": "us"}).json().get("results", [])
    d = next((i for i in items if str(i.get("trackId")) == ref["id"]), None)
    if not d:
        return None
    text = plain_text(d.get("description"), 3500)
    rating, votes = d.get("averageUserRating"), d.get("userRatingCount") or 0
    reviews = [{"label": "App Store", "text": f"{rating:.1f} / 5", "pct": round(rating / 5 * 100), "count": int(votes)}] if rating and votes else []
    devices = "iPhone, iPad" if d.get("ipadScreenshotUrls") else "iPhone"
    media = [{"type": "image", "thumb": u, "url": u} for u in (d.get("screenshotUrls") or d.get("ipadScreenshotUrls") or [])[:12]]
    return {
        "source": "App Store", "title": appstore_name(d.get("trackName")) or title, "url": (d.get("trackViewUrl") or "").split("?")[0] or None,
        "cover": d.get("artworkUrl512"), "tagline": first_paragraph(text), "about": text,
        "reviews": reviews, "scores": [],
        "details": rows(("Genres", join([g for g in d.get("genres") or [] if g != "Games"])), ("Developer", d.get("sellerName")),
                        ("Release date", str(d.get("releaseDate") or "")[:10]), ("Price", d.get("formattedPrice")),
                        ("Age rating", d.get("contentAdvisoryRating")), ("Platforms", f"iOS ({devices})")),
        "tags": [], "media": media, "adult": False, "hidden": False,
    }


INFO_LOADERS = {"steam": info_steam, "gog": info_gog, "dlsite": info_dlsite, "vndb": info_vndb, "appstore": info_appstore}


def parse_version(tag):
    nums = re.findall(r"\d+", tag or "")
    return tuple(int(n) for n in nums[:4]) or (0,)


def parse_release_notes(body):
    """Release notes may contain 'Priority: recommended|required' and 'Why: ...' lines; the rest is the change list."""
    priority, why, lines = "normal", "", []
    for line in (body or "").splitlines():
        m = re.match(r"\s*(priority|why)\s*:\s*(.+)", line, re.I)
        if not m:
            lines.append(line)
        elif m.group(1).lower() == "priority":
            value = m.group(2).strip().lower()
            priority = value if value in ("recommended", "required") else "normal"
        else:
            why = m.group(2).strip()
    return priority, why, "\n".join(lines).strip()


def prog_id(name, exe):
    """What tells two programs apart: the full path of the .exe when it's known, else just its name
    (several games can all be called Game.exe)."""
    exe = str(exe or "").strip()
    if exe and (re.match(r"^[A-Za-z]:[\\/]", exe) or exe.startswith("\\\\")):
        return exe
    return str(name or "").strip()


def prog_name(proc):
    """The file name of a program id (its path, or already just a name)."""
    return re.split(r"[\\/]", str(proc or ""))[-1]


def clean_name(stem: str) -> str:
    s = re.sub(r"[-_.]+", " ", stem)
    s = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", s)
    s = re.sub(r"\b(win ?64|win ?32|x64|x86|shipping|launcher|client)\b", "", s, flags=re.I)
    return re.sub(r"\s+", " ", s).strip()


def window_titles_by_pid():
    """pid -> title of its visible top-level window. Windows only (None elsewhere)."""
    if os.name != "nt":
        return None
    import ctypes
    from ctypes import wintypes

    user32 = ctypes.windll.user32
    dwm = ctypes.windll.dwmapi
    titles = {}
    EnumProc = ctypes.WINFUNCTYPE(ctypes.c_bool, wintypes.HWND, wintypes.LPARAM)

    def callback(hwnd, _lparam):
        try:
            if not user32.IsWindowVisible(hwnd):
                return True
            length = user32.GetWindowTextLengthW(hwnd)
            if length <= 0:
                return True
            if user32.GetWindowLongW(hwnd, -20) & 0x80:  # tool window (tooltips, helpers…)
                return True
            cloaked = wintypes.DWORD()
            dwm.DwmGetWindowAttribute(hwnd, 14, ctypes.byref(cloaked), ctypes.sizeof(cloaked))
            if cloaked.value:  # hidden UWP windows
                return True
            buf = ctypes.create_unicode_buffer(length + 1)
            user32.GetWindowTextW(hwnd, buf, length + 1)
            pid = wintypes.DWORD()
            user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            titles.setdefault(pid.value, buf.value)
        except Exception:
            pass
        return True

    user32.EnumWindows(EnumProc(callback), 0)
    return titles


def program_window_title(proc):
    """The window title of a running program (its file name, or its full path), or '' when it has none to show."""
    proc = str(proc or "").strip().lower()
    titles = window_titles_by_pid() if proc else None
    if not titles:
        return ""
    name = prog_name(proc)
    for pid, title in titles.items():  # front window first
        try:
            ps = psutil.Process(pid)
            if ps.name().lower() != name or (name != proc and (ps.exe() or "").lower() != proc):
                continue
            return title
        except Exception:
            continue
    return ""


def list_programs(show_all=False):
    """Running programs as [{'name', 'exe', 'title'}].
    By default only programs that have a visible window (like Task Manager's "Apps")."""
    try:
        titles = window_titles_by_pid()
    except Exception:
        titles = None
    me = os.getpid()
    win_dir = os.environ.get("SystemRoot", "").lower()
    found = {}
    for p in psutil.process_iter(["pid", "name", "exe"]):
        pid, name, exe = p.info["pid"], p.info["name"], p.info["exe"] or ""
        if pid == me or not name or name.lower() in IGNORE:
            continue
        if exe and win_dir and exe.lower().startswith(win_dir):
            continue
        title = (titles or {}).get(pid, "")
        if titles is not None and not show_all and not title:
            continue
        entry = found.setdefault(name, {"name": name, "exe": exe, "title": ""})
        if exe and not entry["exe"]:
            entry["exe"] = exe
        if title and not entry["title"]:
            entry["title"] = title
    return sorted(found.values(), key=lambda e: (e["title"] or e["name"]).lower())


def extract_icon(exe_path, size=40):
    """The program's own icon as a PIL image, or None if it can't be read."""
    global IconExtractor, _ICON_IMPORT_TRIED
    if not exe_path:
        return None
    if not _ICON_IMPORT_TRIED:
        with _ICON_IMPORT_LOCK:
            if not _ICON_IMPORT_TRIED:
                try:
                    import importlib
                    IconExtractor = importlib.import_module("icoextract").IconExtractor
                except Exception:
                    IconExtractor = None
                finally:
                    _ICON_IMPORT_TRIED = True
    if IconExtractor is None:
        return None
    try:
        data = IconExtractor(exe_path).get_icon()
        data.seek(0)
        img = Image.open(data).convert("RGBA")
        return img.resize((size, size), getattr(Image, "Resampling", Image).LANCZOS)
    except Exception:
        return None


PROXY = "https://wsrv.nl/"


ICON_SIZE = 512


def float_box(size, state):
    """(x0, y0, side) of the square crop in the source image; state = {x, y, zoom, rot}."""
    W, H = size
    s = max(1.0, min(W, H) / max(1.0, state["zoom"]))
    cx = min(max(state["x"] * W, s / 2), W - s / 2)
    cy = min(max(state["y"] * H, s / 2), H - s / 2)
    return cx - s / 2, cy - s / 2, s


def crop_square(size, state):
    """Same square as float_box, as whole pixels inside the image."""
    W, H = size
    x0, y0, s = float_box(size, state)
    s = max(1, min(int(round(s)), W, H))
    return max(0, min(int(round(x0)), W - s)), max(0, min(int(round(y0)), H - s)), s


def rotate_box(box, size, rot):
    """The same square, located in the image after rotating the image clockwise by rot degrees."""
    x0, y0, s = box
    W, H = size
    if rot == 90:
        return H - y0 - s, x0, s
    if rot == 180:
        return W - x0 - s, H - y0 - s, s
    if rot == 270:
        return y0, W - x0 - s, s
    return box


def render_crop(img, box, rot, size):
    """What the icon looks like: crop the square, scale it, rotate it clockwise by rot."""
    x0, y0, s = box
    view = img.resize((size, size), getattr(Image, "Resampling", Image).BICUBIC, box=(x0, y0, x0 + s, y0 + s))
    return view.rotate(-rot) if rot else view


def proxy_url(src, box, ro):
    x0, y0, s = box
    params = (f"url={quote(src, safe='')}&cx={int(x0)}&cy={int(y0)}&cw={int(s)}&ch={int(s)}&precrop"
              f"&w={ICON_SIZE}&h={ICON_SIZE}&fit=cover")
    if ro:
        params += f"&ro={ro}"
    return f"{PROXY}?{params}"


def url_candidates(src, size, state, preferred=None):
    """[(order, direction, url)]. The proxy docs don't say whether it rotates before or after cropping,
    or which way 'ro' turns, so for rotated icons we try the combinations (see verify_icon_url)."""
    box, rot = crop_square(size, state), state["rot"] % 360
    if rot == 0:
        return [("A", 1, proxy_url(src, box, 0))]
    out = []
    for order in ("A", "B"):  # A: crop, then rotate   B: rotate, then crop
        use_box = box if order == "A" else rotate_box(box, size, rot)
        for direction in (1, -1):  # 1: ro turns clockwise   -1: counter-clockwise
            out.append((order, direction, proxy_url(src, use_box, rot if direction == 1 else (360 - rot) % 360)))
    if preferred:
        out.sort(key=lambda c: (c[0], c[1]) != tuple(preferred))
    return out


def flatten(img):
    img = img.convert("RGBA")
    bg = Image.new("RGBA", img.size, (255, 255, 255, 255))
    bg.alpha_composite(img)
    return bg.convert("RGB")


def image_distance(a, b, size=32):
    """How different two pictures look (0 = identical, ~60+ = unrelated), compared at a small size."""
    diff = ImageChops.difference(flatten(a).resize((size, size)), flatten(b).resize((size, size)))
    return sum(ImageStat.Stat(diff).mean) / 3


class ProxyRefused(RuntimeError):
    """The image service answered with an HTTP error for every attempt (e.g. the source site blocks it)."""


IMGBB_API = "https://api.imgbb.com/1/upload"
NEED_KEY = "Your own images need an ImgBB API key. Add it in Settings."
CENTER = {"x": 0.5, "y": 0.5, "zoom": 1.0, "rot": 0}
# sites Discord loads reliably on its own; anything else is re-hosted when an ImgBB key is set
SAFE_HOSTS = ("sndcdn.com", "steamstatic.com", "gog-statics.com", "vndb.org", "wikimedia.org", "dlsite.jp",
              "archive.org", "lutris.net", "ibb.co", "wsrv.nl", "catbox.moe")


def load_source(src):
    """The picture behind a URL or a data: URI, as an RGBA image."""
    if src.startswith("data:"):
        raw = base64.b64decode(src.partition(",")[2])
    else:
        raw = http_get(src, timeout=15).content
    return ImageOps.exif_transpose(Image.open(io.BytesIO(raw))).convert("RGBA")


def to_png(img):
    buf = io.BytesIO()
    img.save(buf, "PNG")
    return buf.getvalue()


def imgbb_upload(png, key):
    """Upload to ImgBB; returns the direct image URL."""
    try:
        r = requests.post(IMGBB_API, data={"key": key, "image": base64.b64encode(png).decode()},
                          headers=HEADERS, timeout=40)
    except requests.exceptions.RequestException:
        raise RuntimeError("Couldn't reach ImgBB. Check your connection and try again.")
    try:
        body = r.json()
    except ValueError:
        body = {}
    if not r.ok or not body.get("success"):
        msg = (body.get("error") or {}).get("message") if isinstance(body.get("error"), dict) else None
        if r.status_code in (400, 403) and msg and "key" in msg.lower():
            raise RuntimeError("ImgBB rejected the API key. Check it in Settings.")
        raise RuntimeError(f"ImgBB upload failed: {msg or r.status_code}")
    return body["data"]["url"]


def verify_icon_url(src, img, state, preferred=None, fetch=None):
    """Build the proxy URL for this edit and check - by really fetching it - that it matches the preview.
    Returns (url, (order, direction))."""
    fetch = fetch or (lambda url: http_get(url, timeout=20))
    local = render_crop(img, crop_square(img.size, state), state["rot"] % 360, 64)
    why = "no usable image came back"
    best = None  # (distance, url, variant): the closest match so far
    tried = http_errors = 0
    for order, direction, url in url_candidates(src, img.size, state, preferred):
        tried += 1
        try:
            remote = Image.open(io.BytesIO(fetch(url).content))
            remote.load()
        except (requests.exceptions.ConnectionError, requests.exceptions.Timeout):
            raise RuntimeError("Couldn't reach the image service (wsrv.nl). Check your connection and try again.")
        except Exception as e:
            why = str(e)
            if isinstance(e, requests.exceptions.HTTPError):
                http_errors += 1
            continue
        if state["rot"] % 360 == 0:
            return url, (order, direction)
        score = image_distance(local, remote)
        if score <= 6:  # a clear match: stop here
            return url, (order, direction)
        if best is None or score < best[0]:
            best = (score, url, (order, direction))
        why = "it came back rotated or cropped differently than the preview"
    if best and best[0] <= 14:  # not perfect (e.g. heavy compression) but clearly the closest
        return best[1], best[2]
    if best is None and tried and http_errors == tried:
        raise ProxyRefused(why)
    raise RuntimeError(f"Couldn't reproduce this edit through the image service ({why}). Try again without rotating.")


# ---------------------------------------------------------------- backend for the interface
def resource_path(name):
    base = Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent))
    return base / name


def png_data_uri(img):
    buf = io.BytesIO()
    img.save(buf, "PNG")
    return "data:image/png;base64," + base64.b64encode(buf.getvalue()).decode()



# ---------------------------------------------------------------- start with Windows, tray icon, single instance
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"


def startup_command():
    if getattr(sys, "frozen", False):  # packaged .exe
        return f'"{sys.executable}" --startup'
    pyw = Path(sys.executable).with_name("pythonw.exe")
    interpreter = pyw if pyw.exists() else Path(sys.executable)
    return f'"{interpreter}" "{Path(__file__).resolve()}" --startup'


def get_startup_value():
    if winreg is None:
        return None
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY) as key:
            return winreg.QueryValueEx(key, APP_NAME)[0]
    except OSError:
        return None


def set_startup(enabled: bool):
    with winreg.CreateKeyEx(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_SET_VALUE) as key:
        if enabled:
            winreg.SetValueEx(key, APP_NAME, 0, winreg.REG_SZ, startup_command())
        else:
            try:
                winreg.DeleteValue(key, APP_NAME)
            except FileNotFoundError:
                pass


def make_app_icon(size=64):
    """The tray icon: tray.png shipped next to the program (a plain tile if it's missing)."""
    try:
        return Image.open(resource_path("tray.png")).convert("RGBA").resize((size, size), Image.LANCZOS)
    except Exception:
        img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
        ImageDraw.Draw(img).rounded_rectangle([2, 2, size - 3, size - 3], radius=size // 4, fill=(244, 154, 194, 255))
        return img



def trim_memory(include_self=True, include_children=True):
    """Make selected Windows process pages pageable; this reduces resident RAM, not committed memory."""
    if os.name != "nt":
        return False
    try:
        import ctypes
        from ctypes import wintypes

        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        psapi = ctypes.WinDLL("psapi", use_last_error=True)
        kernel32.OpenProcess.argtypes = (wintypes.DWORD, wintypes.BOOL, wintypes.DWORD)
        kernel32.OpenProcess.restype = wintypes.HANDLE
        kernel32.CloseHandle.argtypes = (wintypes.HANDLE,)
        kernel32.CloseHandle.restype = wintypes.BOOL
        psapi.EmptyWorkingSet.argtypes = (wintypes.HANDLE,)
        psapi.EmptyWorkingSet.restype = wintypes.BOOL

        me = psutil.Process()
        processes = me.children(recursive=True) if include_children else []
        if include_self:
            processes.insert(0, me)
        trimmed = False
        for proc in processes:
            try:
                handle = kernel32.OpenProcess(0x0100 | 0x0400, False, proc.pid)  # SET_QUOTA | QUERY_INFORMATION
                if handle:
                    try:
                        trimmed = bool(psapi.EmptyWorkingSet(handle)) or trimmed
                    finally:
                        kernel32.CloseHandle(handle)
            except (psutil.Error, OSError):
                continue
        return trimmed
    except Exception:
        return False


def process_tree_rss():
    """Approximate resident size of this app and its WebView2 children."""
    try:
        me = psutil.Process()
        total = me.memory_info().rss
        for child in me.children(recursive=True):
            try:
                total += child.memory_info().rss
            except (psutil.Error, OSError):
                pass
        return total
    except (psutil.Error, OSError):
        return 0


def process_self_rss():
    """Resident RAM for the Python process alone (not its WebView2 children)."""
    try:
        return psutil.Process().memory_info().rss
    except psutil.Error:
        return 0


def trim_webview_memory(min_rss=24 * 1024 * 1024):
    """Trim only WebView2 children that have grown beyond a useful resident threshold."""
    try:
        me = psutil.Process()
        for child in me.children(recursive=True):
            try:
                if child.is_running() and child.memory_info().rss >= min_rss:
                    return trim_memory(include_self=False)
            except (psutil.Error, OSError):
                continue
    except (psutil.Error, OSError):
        return False
    return False


UPDATER_HTML = """<!doctype html><meta charset=utf-8><style>
*{box-sizing:border-box;margin:0;padding:0}
html,body{height:100%;background:__FRAME__;color:__TEXT__;font:13px/1.4 "Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;overflow:hidden;user-select:none;-webkit-user-select:none}
body{border:1px solid __BORDER__;border-radius:14px;padding:18px;display:flex;flex-direction:column;-webkit-app-region:drag}
h2{font-size:15px;font-weight:600;margin-bottom:6px}
#msg{color:__SOFT__;min-height:36px}
.bar{height:5px;border-radius:3px;background:__BORDER__;overflow:hidden;margin-top:auto}
.bar i{display:block;width:40%;height:100%;border-radius:3px;background:__ACCENT__;animation:s 1.1s ease-in-out infinite}
@keyframes s{0%{margin-left:-40%}100%{margin-left:100%}}
.bar.stop{display:none}
button{display:none;margin:auto 0 0 auto;height:34px;padding:0 16px;border:0;border-radius:10px;background:__ACCENT__;color:__ONACCENT__;font:inherit;font-weight:500;cursor:pointer;-webkit-app-region:no-drag}
body.err button{display:block}body.err #msg{color:#f08a7a}
</style><h2 id=t>Updating ANY-PRESENCE</h2><p id=msg>Starting…</p><div class=bar id=b><i></i></div>
<button onclick="pywebview.api.close()">Close</button>
<script>function say(m){document.getElementById('msg').textContent=m}
function fail(m){say(m);document.body.classList.add('err');document.getElementById('b').classList.add('stop');document.getElementById('t').textContent='Update problem'}</script>"""


def run_updater():
    """Runs from a temporary copy of the .exe, in its own window. It waits for the app to close, swaps in the new
    .exe, starts it, and closes itself once the new window is on screen. Nothing here depends on the new version."""
    import ctypes
    import re
    import subprocess
    import webview

    args = {a[2:].split("=", 1)[0]: a.split("=", 1)[1] for a in sys.argv if a.startswith("--") and "=" in a}
    exe, new = Path(args.get("exe", "")), Path(args.get("new", ""))
    pid = int(args.get("pid", "0") or 0)
    col = re.compile(r"^(#[0-9a-fA-F]{3,8}|rgba?\([0-9., %]+\))$")
    c = {k: (args.get(k) if col.match(args.get(k, "")) else d) for k, d in
         (("frame", "#1c1217"), ("border", "#3a2a33"), ("text", "#f4e9ee"), ("soft", "#a8939d"), ("accent", "#f49ac1"), ("onaccent", "#1c1217"))}
    html = UPDATER_HTML
    for k, v in (("FRAME", c["frame"]), ("BORDER", c["border"]), ("TEXT", c["text"]), ("SOFT", c["soft"]),
                 ("ACCENT", c["accent"]), ("ONACCENT", c["onaccent"])):
        html = html.replace(f"__{k}__", v)
    w, h = 340, 130
    try:
        x, y = int(args["cx"]) - w // 2, int(args["cy"]) - h // 2
        pos = {"x": x, "y": y}
    except (KeyError, ValueError):
        pos = {}

    class UpApi:
        def close(self):
            window.destroy()

    window = webview.create_window(APP_NAME + " updater", html=html, js_api=UpApi(), width=w, height=h, frameless=True,
                                   resizable=False, easy_drag=False, background_color=c["frame"], **pos)

    def say(msg):
        try:
            window.evaluate_js(f"say({json.dumps(msg)})")
        except Exception:
            pass

    def fail(msg):
        try:
            window.evaluate_js(f"fail({json.dumps(msg)})")
        except Exception:
            pass

    def start_app():
        subprocess.Popen([str(exe)], cwd=str(exe.parent), env=clean_env(), close_fds=True, creationflags=0x00000008 | 0x00000200,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def work():
        time.sleep(0.8)  # let the window paint, then tell the app it can close
        try:
            k = _kernel32()
            ev = k.OpenEventW(0x0002, False, UPDATER_EVENT)
            if ev:
                k.SetEvent(ev)
                k.CloseHandle(ev)
        except Exception:
            pass
        say("Closing ANY-PRESENCE…")
        try:
            proc = psutil.Process(pid) if pid else None
            if proc:
                try:
                    proc.wait(15)
                except psutil.TimeoutExpired:
                    proc.kill()  # it didn't close by itself
        except psutil.Error:
            pass
        say("Installing…")
        for _ in range(60):  # the file frees up a moment after the app is gone
            try:
                os.replace(new, exe)
                break
            except OSError:
                time.sleep(0.5)
        else:
            try:
                start_app()  # still the old version, but at least the app is back
            except Exception:
                pass
            fail("Couldn't replace the app. The old version was opened again, and you can try the update later.")
            return
        say("Opening the new version…")
        try:
            start_app()
        except Exception as e:
            fail(f"The new version couldn't start: {e}")
            return
        user32 = ctypes.windll.user32
        for _ in range(160):  # up to 40 seconds
            hwnd = user32.FindWindowW(None, APP_NAME)
            if hwnd and user32.IsWindowVisible(hwnd):
                time.sleep(0.4)
                window.destroy()
                return
            time.sleep(0.25)
        fail("The new version didn't open. Open ANY-PRESENCE again from its file.")

    def finish():
        if getattr(sys, "frozen", False):  # remove this temporary copy once it has closed
            try:
                subprocess.Popen(["cmd", "/c", f'ping 127.0.0.1 -n 3 >nul & del "{sys.executable}"'], creationflags=0x08000000,
                                 stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=clean_env())
            except Exception:
                pass

    webview.start(work)
    finish()


def _kernel32():
    import ctypes

    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.CreateEventW.restype = ctypes.c_void_p
    k.OpenEventW.restype = ctypes.c_void_p
    k.SetEvent.argtypes = [ctypes.c_void_p]
    k.CloseHandle.argtypes = [ctypes.c_void_p]
    k.WaitForSingleObject.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    k.WaitForSingleObject.restype = ctypes.c_uint32
    return k


class SingleInstance:
    """Only one ANY-PRESENCE at a time (Windows). A second launch just asks the running one to show its window."""
    MUTEX = "Local\\ANY-PRESENCE-mutex"
    EVENT = "Local\\ANY-PRESENCE-show"

    def __init__(self):
        self.is_primary = True
        self._event = None
        self._k32 = None
        if os.name != "nt":
            return
        try:
            import ctypes

            k32 = ctypes.WinDLL("kernel32", use_last_error=True)
            for fn in (k32.CreateMutexW, k32.CreateEventW, k32.OpenEventW):
                fn.restype = ctypes.c_void_p
            k32.SetEvent.argtypes = [ctypes.c_void_p]
            k32.CloseHandle.argtypes = [ctypes.c_void_p]
            k32.WaitForSingleObject.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
            k32.WaitForSingleObject.restype = ctypes.c_uint32
            self._k32 = k32
            self._mutex = k32.CreateMutexW(None, False, self.MUTEX)
            if ctypes.get_last_error() == 183:  # ERROR_ALREADY_EXISTS
                self.is_primary = False
                handle = k32.OpenEventW(0x0002, False, self.EVENT)  # EVENT_MODIFY_STATE
                if handle:
                    k32.SetEvent(handle)
                    k32.CloseHandle(handle)
            else:
                self._event = k32.CreateEventW(None, False, False, self.EVENT)  # auto-reset
        except Exception:
            self.is_primary = True  # if anything goes wrong, just run normally

    def listen(self, callback):
        """Call callback() (from a background thread) whenever a second launch happens."""
        if not self._event or not self._k32:
            return

        def loop():
            while True:
                if self._k32.WaitForSingleObject(self._event, 1000) == 0:  # WAIT_OBJECT_0
                    callback()

        threading.Thread(target=loop, daemon=True).start()


# ---------------------------------------------------------------- browser extension (music and video from websites)
EXT_PORTS = range(47615, 47626)  # the extension looks for the app on these local ports
EXT_GENERIC_APP_ID = "1568750532292513945"  # "ANY-PRESENCE Web", for sites without their own application
EXT_SITES = {  # one Discord application per site: its name is what Discord shows after "Listening to"
    "soundcloud": {"name": "SoundCloud", "app_id": "1568750628241416274", "kind": "listening", "hosts": ("soundcloud.com",),
                   "images": ("sndcdn.com",), "button": "Listen on SoundCloud"},
    # Dedicated Spotify application ID supplied for Spotify Web Rich Presence.
    "spotify": {"name": "Spotify", "app_id": "1569051949674795209", "kind": "listening", "hosts": ("spotify.com",),
                "images": ("scdn.co", "spotifycdn.com", "mzstatic.com", "ibb.co"), "button": "Listen on Spotify"},
}
EXT_SITE_DEFAULTS = {"on": True, "icon": "song", "status": "title", "nolyrics": "notes", "kind": "listening", "button": True, "clean": False, "icon_url": "", "layout": None}
EXT_GLOBAL_DEFAULTS = {"enabled": True, "with_game": True, "pause_hidden": False, "private": False}
EXT_ORIGINS = (
    "chrome-extension://idilmdckbbbpfnjogenimldcjgfciemn",  # the copy loaded from a folder: its ID is fixed by the "key" in its manifest
    "chrome-extension://gfoikkdnehlllimnmmjbpbigngoamnlp",  # the Chrome Web Store copy
)


def ext_defaults():
    return {**EXT_GLOBAL_DEFAULTS, "sites": {k: dict(EXT_SITE_DEFAULTS, kind=v["kind"]) for k, v in EXT_SITES.items()}}


def clean_ext(raw):
    """The extension settings from the config file, with anything unexpected dropped."""
    out = ext_defaults()
    if not isinstance(raw, dict):
        return out
    for k in EXT_GLOBAL_DEFAULTS:
        if isinstance(raw.get(k), bool):
            out[k] = raw[k]
    for sid, cur in out["sites"].items():
        got = (raw.get("sites") or {}).get(sid) if isinstance(raw.get("sites"), dict) else None
        if isinstance(got, dict):
            clean_ext_site(cur, got, EXT_SITES[sid].get("music", True))
    return out


def clean_ext_site(cur, patch, music=True):
    """Apply the allowed fields of a site's settings change to `cur`. A site that isn't music has no lyrics or playlists."""
    if music and ((patch.get("lyrics") is True and "status" not in patch) or cur.get("lyrics") is True):  # the old Lyrics switch is now a choice of Status shows
        cur["status"] = "lyrics"
    cur.pop("lyrics", None)
    for k in ("on", "button", "clean"):
        if isinstance(patch.get(k), bool):
            cur[k] = patch[k]
    for k, allowed in (("icon", ("song", "playlist", "custom") if music else ("song", "custom")),
                       ("status", ("title", "artist", "lyrics", "name") if music else ("title", "artist", "name")),
                       ("nolyrics", ("notes", "title", "name")), ("kind", ("listening", "watching"))):
        if patch.get(k) in allowed:
            cur[k] = patch[k]
    if not music:
        cur["status"] = "title" if cur.get("status") == "lyrics" else cur.get("status", "title")
        cur["icon"] = "song" if cur.get("icon") == "playlist" else cur.get("icon", "song")
    if isinstance(patch.get("icon_url"), str) and (patch["icon_url"] == "" or patch["icon_url"].startswith("https://")):
        cur["icon_url"] = patch["icon_url"][:512]
    if "layout" in patch:  # how the person laid the presence out (Advanced options); None: the settings above decide
        lay = clean_layout(patch["layout"], "music", cur)
        cur["layout"] = None if lay is None or lay == layout_default("music", cur) else lay
    elif not isinstance(cur.get("layout"), dict):
        cur["layout"] = None


def host_matches(url, hosts):
    try:
        u = urlparse(str(url))
        h = (u.hostname or "").lower()
    except ValueError:
        return False
    return u.scheme == "https" and any(h == x or h.endswith("." + x) for x in hosts)


LRCLIB = "https://lrclib.net/api"
# LRCLIB asks clients to identify themselves and serialize requests with a short gap.
LRCLIB_HEADERS = {"User-Agent": f"ANY-PRESENCE/{APP_VERSION} (https://github.com/ih3l/ANY-PRESENCE-releases)"}
_LRCLIB_LOCK = threading.Lock()
_LRCLIB_SESSION = requests.Session()
_LRCLIB_MIN_GAP = 0.30
_LRCLIB_RATE_WINDOW = 60.0
_LRCLIB_RATE_MAX = 60  # leave headroom below LRCLIB's approximate identified-client allowance
_LRCLIB_REQUEST_TIMES = deque()
_LRCLIB_NEXT_REQUEST = 0.0
_LRCLIB_BLOCKED_UNTIL = 0.0


def _lrclib_request(path, params=None):
    """Make one serialized LRCLIB request, respecting its spacing and Retry-After instructions."""
    global _LRCLIB_NEXT_REQUEST, _LRCLIB_BLOCKED_UNTIL
    with _LRCLIB_LOCK:
        now = time.monotonic()
        if now < _LRCLIB_BLOCKED_UNTIL:
            return None  # don't queue a burst behind a server-mandated cooldown
        wait = _LRCLIB_NEXT_REQUEST - now
        if wait > 0:
            time.sleep(wait)
        now = time.monotonic()
        while _LRCLIB_REQUEST_TIMES and now - _LRCLIB_REQUEST_TIMES[0] >= dv("lrclib_rate_window_s", _LRCLIB_RATE_WINDOW):
            _LRCLIB_REQUEST_TIMES.popleft()
        if len(_LRCLIB_REQUEST_TIMES) >= dv("lrclib_rate_max", _LRCLIB_RATE_MAX):
            _LRCLIB_BLOCKED_UNTIL = _LRCLIB_REQUEST_TIMES[0] + dv("lrclib_rate_window_s", _LRCLIB_RATE_WINDOW)
            return None  # keep a margin below the public per-IP allowance
        _LRCLIB_REQUEST_TIMES.append(now)
        try:
            response = _LRCLIB_SESSION.get(
                f"{LRCLIB}/{str(path).lstrip('/')}", params=params,
                headers=LRCLIB_HEADERS, timeout=dv("lrclib_timeout_s", 6)
            )
        except requests.RequestException:
            _LRCLIB_NEXT_REQUEST = time.monotonic() + dv("lrclib_min_gap_s", _LRCLIB_MIN_GAP)
            return None

        completed = time.monotonic()
        _LRCLIB_NEXT_REQUEST = completed + dv("lrclib_min_gap_s", _LRCLIB_MIN_GAP)
        if response.status_code in (429, 503):
            raw_delay = response.headers.get("Retry-After", "")
            try:
                delay = float(raw_delay)
            except (TypeError, ValueError):
                try:
                    delay = max(0.0, parsedate_to_datetime(raw_delay).timestamp() - time.time())
                except Exception:
                    delay = 5.0 if response.status_code == 429 else 1.0
            delay = min(3600.0, max(1.0, delay))
            jitter = random.uniform(0.0, min(5.0, delay * 0.30))
            _LRCLIB_BLOCKED_UNTIL = max(_LRCLIB_BLOCKED_UNTIL, completed + delay + jitter)
        return response


def _lrclib_is_cooling_down():
    with _LRCLIB_LOCK:
        return time.monotonic() < _LRCLIB_BLOCKED_UNTIL


LYRICS_NOISE = re.compile(
    r"[\(\[][^)\]]*\b(official|audio|video|lyrics?|lyric video|visuali[sz]er|prod\.?|free( download)?|download|hd|4k|"
    r"music video|out now|premiere)\b[^)\]]*[\)\]]", re.I)


def lrc_lines(text):
    """Timed lyrics in the .lrc format ("[01:23.45] words") as a sorted list of (seconds, words)."""
    out = []
    for raw in str(text or "").splitlines():
        stamps = re.findall(r"\[(\d+):(\d+(?:\.\d+)?)\]", raw)
        words = re.sub(r"\[[^\]]*\]", "", raw).strip()
        words = re.sub(r"<\d+:\d+(?:\.\d+)?>", "", words).strip()  # per-word stamps in the enhanced format
        for m, s in stamps:
            out.append((int(m) * 60 + float(s), words))
    return sorted(out, key=lambda x: x[0])


def lyric_chunks(lines, limit=128, min_span=6.0, sep=" / "):
    """Join consecutive lines so each piece fits in one Discord line and stays up for at least `min_span` seconds
    (Discord limits how often a presence can change). Returns a list of (start seconds, text), text "" for a break."""
    chunks, i, n = [], 0, len(lines)
    while i < n:
        start, text = lines[i]
        if not text:
            chunks.append((start, ""))
            i += 1
            continue
        cur, j = clip_text(text, limit), i
        while j + 1 < n and lines[j + 1][1] and lines[j + 1][0] - start < min_span:
            joined = cur + sep + lines[j + 1][1]
            if len(joined) > limit:
                break
            cur, j = joined, j + 1
        chunks.append((start, cur))
        i = j + 1
    return chunks


def lyric_at(chunks, seconds):
    """The text that belongs at this point of the song, or None before the first line and in breaks."""
    import bisect
    if not chunks:
        return None
    k = bisect.bisect_right([c[0] for c in chunks], seconds) - 1
    return (chunks[k][1] or None) if k >= 0 else None


def clean_track(title, uploader):
    """A tidier title and artist for the presence: "Artist - Song (Official Audio)" by some uploader becomes the song
    "Song" by "Artist". Only used when the user turns it on, because titles are written in many different ways."""
    t = " ".join(LYRICS_NOISE.sub("", title or "").split()).strip(" -\u2013\u2014")
    artist = uploader
    m = re.match(r"^(.+?)\s+[-\u2013\u2014]\s+(.+)$", t)
    if m and m.group(1).strip() and m.group(2).strip():
        artist, t = m.group(1).strip(), m.group(2).strip()
    return (t or title), (artist or uploader)


def lyric_queries(title, artist):
    """SoundCloud titles are messy ("Artist - Song (Official Audio)") and the uploader isn't always the artist."""
    t = " ".join(LYRICS_NOISE.sub("", title or "").split())
    out = []
    if " - " in t:
        a, b = (x.strip() for x in t.split(" - ", 1))
        if a and b:
            out.append((a, b))
    if t and artist:
        out.append((artist, t))
    if t:
        out.append(("", t))
    base = out[0][1] if out else t
    bare = " ".join(re.sub(r"[\(\[][^\)\]]*[\)\]]", " ", base).split())  # "(all plats) song" -> "song"
    short = " ".join(re.split(r"\s+(?:w/|with|feat\.?|ft\.?|featuring|x|vs\.?|&)\s+|\s*[\(\[,]", bare, 1, flags=re.I)[0].split())
    for v in (bare, short):  # the same song without the extras: the database rarely has them
        if v and v != t:
            out.append((artist or "", v))
            out.append(("", v))
    seen, uniq = set(), []
    for q in out:
        if q not in seen:
            seen.add(q)
            uniq.append(q)
    return uniq[:6]


def _words(text):
    """Lowercase words without accents, punctuation or filler, for comparing names loosely."""
    import unicodedata
    t = unicodedata.normalize("NFKD", str(text or "").lower())
    t = "".join(c for c in t if not unicodedata.combining(c)).replace("'", "").replace("\u2019", "")
    skip = {"the", "a", "an", "and", "feat", "ft", "featuring", "with", "x", "vs", "remix", "version", "official", "audio"}
    return {w for w in re.findall(r"[^\W_]+", t) if w not in skip and (len(w) > 1 or not w.isascii())}


def lyric_match(found, title, artist, duration):
    """How well a LRCLIB result fits the song, or None when it doesn't. Loose on purpose: some artist in common and some
    of the title in common is enough; the length of the song only helps to choose between several."""
    raw = lambda s: str(s or "").replace("\ufe0f", "").replace("\u200d", "").strip().casefold()
    if not _words(title) and raw(title):  # a title with no letters at all (only emojis or symbols): it has to be the same text
        if raw(found.get("trackName")) != raw(title):
            return None
        artist_hit = bool(_words(found.get("artistName")) & _words(artist))
        diff = abs((found.get("duration") or 0) - duration) if duration else None
        return 2 + (1 if artist_hit else 0) - (min(diff, 60) / 30 if diff is not None else 0)
    mine_title = _words(title)
    for _, q in lyric_queries(title, artist):
        mine_title |= _words(q)
    mine_all = mine_title | _words(artist)
    their_title, their_artist = _words(found.get("trackName")), _words(found.get("artistName"))
    if not their_title:
        return None

    def common(a, b):  # words of a that are in b, also as part of a longer word ("skeleton" in "wifiskeleton")
        return sum(1 for w in a if w in b or any(len(w) >= 4 and (w in x or x in w) and len(x) >= 4 for x in b))

    # how much of one title is in the other; the artist counts too, as it is often written inside the title: "Song (Artist)"
    title_hit = max(common(their_title, mine_all) / len(their_title), common(mine_title, their_title) / len(mine_title) if mine_title else 0)
    artist_hit = common(their_artist, mine_all) > 0
    diff = abs((found.get("duration") or 0) - duration) if duration else None
    # the artist has to be (at least 70%) the same too: the same title by someone else is another song. It can be the
    # uploader's name, or written in the title ("Artist - Song", "Song (Artist)"), and either side may list more names.
    mine_artist = _words(artist)
    for a, _ in lyric_queries(title, artist):
        mine_artist |= _words(a)
    if mine_artist and their_artist:
        similar = max(common(their_artist, mine_all) / len(their_artist),
                      common(mine_artist, their_artist | their_title) / len(mine_artist))
        if similar < 0.7:
            return None
    if not (title_hit >= 0.8 or (artist_hit and common(their_title, mine_title))):
        return None
    return title_hit * 2 + (1 if artist_hit else 0) - (min(diff, 60) / 30 if diff is not None else 0)


def _lrclib_search(params):
    """Search LRCLIB. None means a temporary/request failure; [] means a valid empty result."""
    r = _lrclib_request("search", params)
    if r is None or r.status_code >= 500 or r.status_code in (429, 503):
        return None
    if not r.ok:
        return []
    try:
        res = r.json()
    except ValueError:
        return None
    return res if isinstance(res, list) else None


def _lyric_entry(x, matched):
    lines = [w for _, w in lrc_lines(x["syncedLyrics"])][:2]
    return {"id": x.get("id"), "title": str(x.get("trackName") or "")[:80], "artist": str(x.get("artistName") or "")[:60],
            "duration": x.get("duration") or 0, "synced": x["syncedLyrics"], "matched": matched, "preview": " / ".join(lines)[:90]}


def lyric_search(text):
    """What the user searched for by hand: LRCLIB results with timed lyrics, none of them chosen automatically."""
    text = " ".join(str(text or "").split())[:100]
    out, seen = [], set()
    if text:
        results = _lrclib_search({"q": text})
        for x in results or []:
            if isinstance(x, dict) and isinstance(x.get("id"), int) and x.get("syncedLyrics") and x["id"] not in seen:
                seen.add(x["id"])
                out.append(_lyric_entry(x, False))
    return out[:10]


def lyric_by_id(i):
    """Return (entry, temporary_failure) for a previously selected LRCLIB result."""
    r = _lrclib_request(f"get/{int(i)}")
    if r is None or r.status_code >= 500 or r.status_code in (429, 503):
        return None, True
    if not r.ok:
        return None, False
    try:
        x = r.json()
    except ValueError:
        return None, True
    entry = _lyric_entry(x, False) if isinstance(x, dict) and x.get("syncedLyrics") else None
    return entry, False


def lyric_options(title, artist, duration):
    """Find timed LRCLIB matches with a small, sequential set of queries.

    Returns None only when every attempted request failed temporarily; [] is a valid no-match result.
    """
    found, seen = [], set()
    # no symbols: "AK4:20" -> "AK4 20", but "Don't" stays (a text with no letters at all is kept as it is)
    plain = lambda s: " ".join(re.findall(r"[^\W_]+(?:['\u2019][^\W_]+)*", s or "")) or (s or "").strip()
    tries = []
    for raw_art, raw_name in lyric_queries(title, artist):
        art, name = plain(raw_art), plain(raw_name)
        # Prefer the structured title/artist query. It is generally the most useful first
        # request for Spotify metadata, while parsed SoundCloud "Artist - Track" still works.
        if art and name:
            tries.append({"track_name": name, "artist_name": art})
        tries += [{"q": f"{art} {name}".strip()}, {"q": name}]
        if name:
            tries.append({"track_name": name})
        # Keep looser/raw variants for upload titles and unusual punctuation.
        tries += [{"q": f"{raw_art} {raw_name}".strip()}, {"track_name": raw_name, "artist_name": raw_art}]
    tries = [dict(t) for t in {tuple(sorted(t.items())): t for t in tries}.values() if all(t.values())]

    successful = 0
    request_failed = False
    matched_well = False
    # LRCLIB explicitly asks clients to send requests sequentially, 200–500 ms apart.
    # The process-wide request helper enforces that for automatic, manual and ID lookups alike.
    for stage in (tries[:3], tries[3:]):
        if not stage or matched_well or request_failed or _lrclib_is_cooling_down():
            break
        for params in stage:
            results = _lrclib_search(params)
            if results is None:
                # A transport/server failure is not a reason to fire more fallback queries.
                # The cache will retry this track later; a 429/503 cooldown is shared globally.
                request_failed = True
                break
            successful += 1
            for x in results:
                if not isinstance(x, dict) or x.get("id") in seen or not x.get("syncedLyrics"):
                    continue
                seen.add(x.get("id"))
                score = lyric_match(x, title, artist, duration)
                diff = abs((x.get("duration") or 0) - duration) if duration else 0
                e = _lyric_entry(x, score is not None)
                e["_rank"] = (score is None, -(score or 0), diff)
                found.append(e)
            if any(o["matched"] and o["_rank"][1] <= -2.5 for o in found):
                matched_well = True
                break

    if tries and (successful == 0 or (request_failed and not any(o["matched"] for o in found))):
        return None  # temporary failure: Lyrics will retry later instead of caching "no lyrics"
    found.sort(key=lambda o: o["_rank"])
    for o in found:
        del o["_rank"]
    return found[:12]


def fetch_lyrics(title, artist, duration):
    """The chunks of the best matching lyrics of a song. [] when there are none."""
    for o in lyric_options(title, artist, duration):
        if o["matched"]:
            return lyric_chunks(lrc_lines(o["synced"]))
    return []


class Lyrics:
    """Looks lyrics up in the background and keeps a bounded cache of recently played songs."""

    MAX_SONGS = 32
    MAX_PARSED = 32

    def __init__(self, fetch=lyric_options):
        self._fetch = fetch
        self._cache = {}  # key -> options (timed results; [] when no match was found)
        self._cache_expiry = {}  # empty results expire so newly published lyrics or network recovery can be picked up
        self._chunks = {}  # (key, id) -> chunks
        self._busy = set()
        self._asking = set()  # (key, id) being fetched
        self._missing = set()  # (key, id) definitively unavailable
        self._retry_id_after = {}  # transient failures for manually selected IDs
        self._lock = threading.Lock()

    def add(self, key, extra):
        """Put results found by hand first in a song's options."""
        with self._lock:
            have = self._cache.get(key)
            if have is None:
                return
            self._cache.pop(key, None)
            ids = {o["id"] for o in extra}
            self._cache[key] = (extra + [o for o in have if o["id"] not in ids])[:24]

    def ensure(self, key, pick):
        """True while lyrics chosen earlier (by id) are still being fetched, because they aren't among the results."""
        if not isinstance(pick, int) or pick <= 0:
            return False
        with self._lock:
            have = self._cache.get(key)
            if have is None or any(o["id"] == pick for o in have) or (key, pick) in self._missing:
                return False
            if self._retry_id_after.get((key, pick), 0.0) > time.monotonic():
                return False
            self._retry_id_after.pop((key, pick), None)
            if (key, pick) in self._asking:
                return True
            self._asking.add((key, pick))
        threading.Thread(target=self._run_id, args=(key, pick), daemon=True).start()
        return True

    def _run_id(self, key, pick):
        e, temporary_failure = lyric_by_id(pick)
        with self._lock:
            if e and key in self._cache:
                self._cache[key] = [e] + self._cache[key]
            elif temporary_failure and key in self._cache:
                self._retry_id_after[(key, pick)] = time.monotonic() + 60.0
            elif key in self._cache:
                self._missing.add((key, pick))
            self._asking.discard((key, pick))

    def synced(self, key, lid):
        """The timed lines [(seconds, words)] of lyrics already found for a song ([] when unknown)."""
        with self._lock:
            have = self._cache.get(key)
            if have is not None:
                self._cache.pop(key, None)
                self._cache[key] = have
            o = next((o for o in have or [] if o["id"] == lid), None)
        return lrc_lines(o["synced"]) if o else []

    def options(self, key, title, artist, duration):
        """The options if known; None while they are still being looked for (which starts it)."""
        with self._lock:
            if key in self._cache:
                expires = self._cache_expiry.get(key, 0.0)
                if not expires or time.monotonic() < expires:
                    cached = self._cache.pop(key)
                    self._cache[key] = cached  # recently used songs stay at the warm end of the cache
                    return cached
                self._cache.pop(key, None)
                self._cache_expiry.pop(key, None)
                for chunk_key in [ck for ck in self._chunks if ck[0] == key]:
                    self._chunks.pop(chunk_key, None)
                self._missing = {entry for entry in self._missing if entry[0] != key}
                self._retry_id_after = {entry: at for entry, at in self._retry_id_after.items() if entry[0] != key}
            if key in self._busy or len(self._busy) >= 2:
                return None
            self._busy.add(key)
        threading.Thread(target=self._run, args=(key, title, artist, duration), daemon=True).start()
        return None

    def get(self, key, title, artist, duration, pick=None):
        """The chunks of the chosen lyrics (the best match when none is chosen; pick -1 means no lyrics); None while looking."""
        opts = self.options(key, title, artist, duration)
        if opts is None or pick == -1:
            return None if opts is None else []
        if self.ensure(key, pick):
            return None  # the lyrics chosen for this song are being fetched: not the automatic ones meanwhile
        chosen = next((o for o in opts if o["id"] == pick), None) or next((o for o in opts if o["matched"]), None)
        if not chosen:
            return []
        with self._lock:
            ck = (key, chosen["id"])
            if ck in self._chunks:
                cached = self._chunks.pop(ck)
                self._chunks[ck] = cached
                return cached
            self._chunks[ck] = lyric_chunks(lrc_lines(chosen["synced"]))
            while len(self._chunks) > dv("max_parsed", self.MAX_PARSED):
                self._chunks.pop(next(iter(self._chunks)), None)
            return self._chunks[ck]

    def _run(self, key, title, artist, duration):
        try:
            opts = self._fetch(title, artist, duration)
        except Exception:
            opts = None
        # Positive results stay cached for the session. A confirmed miss expires after 30 minutes;
        # a network/API failure retries after 60 seconds instead of poisoning the song's cache.
        transient = opts is None
        opts = opts if isinstance(opts, list) else []
        dlog(f"lyrics: {title} – {artist}: " + ("lookup failed" if transient else f"{len(opts)} option(s)"))
        ttl = float(dv("lyric_retry_ttl_s", 60)) if transient else (float(dv("lyric_miss_ttl_s", 1800)) if not opts else 0.0)
        with self._lock:
            if key not in self._cache and len(self._cache) >= dv("max_songs", self.MAX_SONGS):
                # A pending lookup must not evict itself; the active track is naturally kept
                # recent because MusicPresence asks for its options on every lyric tick.
                oldest = next((k for k in self._cache if k not in self._busy), next(iter(self._cache)))
                self._cache.pop(oldest, None)
                self._cache_expiry.pop(oldest, None)
                for chunk_key in [ck for ck in self._chunks if ck[0] == oldest]:
                    self._chunks.pop(chunk_key, None)
                self._missing = {entry for entry in self._missing if entry[0] != oldest}
                self._retry_id_after = {entry: at for entry, at in self._retry_id_after.items() if entry[0] != oldest}
            self._cache.pop(key, None)
            self._cache[key] = opts
            self._cache_expiry[key] = time.monotonic() + ttl if ttl else 0.0
            self._busy.discard(key)


class MusicPresence:
    """The presence made from what the browser extension reports. It has its own Discord connection (one per site
    application), so it can run next to a game's presence."""

    TRACK_DEBOUNCE = 1.0  # browser reports keep the original protection against rapid skips
    LOCAL_TRACK_DEBOUNCE = 0.35  # SMTC is polled locally and is much less noisy than browser metadata
    MIN_GAP = 1.0  # small spacing between RPC updates; the rolling budget below enforces Discord's actual limit
    RATE_WINDOW = 20.0
    RATE_MAX = 5  # Discord clients may update game status 5 times per 20 seconds
    RATE_GUARD = 0.25  # small margin for scheduling/IPC timing at the edge of the window
    SEEK_RESET_THRESHOLD = 1.25  # position jitter is tolerated, but small user seeks must resync lyrics
    TICK_INTERVAL = 0.2  # retain 5 Hz timing while synchronized lyrics are actively playing
    ACTIVE_IDLE_INTERVAL = 0.8  # no lyric line needs sub-second updates
    IDLE_INTERVAL = 1.5  # no presence is active; incoming reports wake the scheduler immediately
    STALE = 75  # the extension reports every few seconds; silence for this long means the page or browser is gone
    PAUSE_CLEAR = 300
    LEAD = 1.0  # seconds: Discord shows an update a moment late, so lyrics are sent a little early

    def __init__(self, api):
        self.api = api
        self._lock = threading.RLock()
        self._rpc, self._rpc_id = None, None
        self._want = None  # committed activity: (key, kwargs, site, kind)
        self._pending = None  # candidate waiting for the track debounce to settle
        self._pending_since = 0.0  # monotonic time
        self._pending_debounce = dv("debounce_web_s", self.TRACK_DEBOUNCE)
        self._sent = None  # what Discord is showing now: the same tuple as _want
        self._sent_at = 0.0  # monotonic time of the last successful SET_ACTIVITY
        self._update_times = deque()  # successful SET_ACTIVITY times, shared across this class's site app IDs
        self._seen = 0.0
        self._now = None  # what is playing, for the app's Music tab (even when nothing is shown on Discord)
        self._remote_at = {}  # site -> when the extension last reported it (the desktop app steps aside for it)
        self._cmds = deque(maxlen=5)  # track controls waiting for the extension to pick them up
        self._cmd_poll_at = 0.0  # when the extension last asked for them
        self._paused_since = None
        self._backoff = 0.0
        self._last_err = ""
        self._start_ts = None
        self._track = None  # what lyrics need: the committed song and where it started playing
        self.lyrics = Lyrics()
        self._stop = threading.Event()
        self._wake = threading.Event()
        threading.Thread(target=self._loop, daemon=True).start()

    # -- what the extension reports
    def report(self, data, local=False):
        site = EXT_SITES.get(data.get("site"))
        if not site:
            return
        cfg = self.api._cfg["ext"]
        sc = cfg["sites"][data["site"]]
        now = time.time()
        mono = time.monotonic()
        with self._lock:
            if local:  # from the desktop app: the extension, when it is reporting the same site, goes first
                if now - self._remote_at.get(data["site"], 0) < 15:
                    return
            else:
                self._remote_at[data["site"]] = now
            self._seen = now
            if data.get("title"):
                p0, d0 = data.get("position"), data.get("duration")
                p0 = float(p0) if isinstance(p0, (int, float)) and 0 <= p0 < 86400 else None
                d0 = float(d0) if isinstance(d0, (int, float)) and 0 < d0 < 86400 else None
                img0 = data.get("image")
                self._now = {"site": data["site"], "local": bool(local), "title": clip_text(str(data["title"])), "artist": clip_text(str(data.get("artist") or "")),
                             "artist_id": clip_text(str(data.get("artist_main") or data.get("artist") or "")),
                             "image": spotify_hires(img0) if host_matches(img0, site["images"]) else None, "playing": bool(data.get("playing")),
                             "start": (now - p0) if data.get("playing") and p0 is not None else None, "duration": d0, "at": now}
            if not cfg["enabled"] or not sc["on"] or not data.get("title") or (self.api._running and not cfg["with_game"]):
                self._wake.set()
                self._want = None
                self._pending = None
                self._pending_since = 0.0
                self._pending_debounce = dv("debounce_web_s", self.TRACK_DEBOUNCE)
                self._track = None
                self._start_ts = None
                self._paused_since = None
                return

            playing = bool(data.get("playing"))
            title, artist = str(data["title"]), str(data.get("artist") or "")
            ident = str(data.get("artist_main") or artist)  # the song is told apart by this, even when the app's list of artists grows
            music = site.get("music", True)
            if sc.get("clean") and music:
                title, artist = clean_track(title, artist)
            title, artist = clip_text(title), clip_text(artist) or None
            hires = lambda u: re.sub(r"(/image/ab67616d0000)[0-9a-f]{4}", r"\g<1>b273", re.sub(r"(/image/ab6765630000)[0-9a-f]{4}", r"\g<1>ba8a", u)) if isinstance(u, str) else u  # Spotify's 640 px cover
            song_img = hires(data.get("image")) if host_matches(data.get("image"), site["images"]) else None
            list_img = data.get("playlist_image") if host_matches(data.get("playlist_image"), site["images"]) else None
            icon = {"song": song_img, "playlist": list_img or song_img, "custom": sc.get("icon_url") or song_img}[sc["icon"]]
            pos, dur = data.get("position"), data.get("duration")
            pos = float(pos) if isinstance(pos, (int, float)) and 0 <= pos < 86400 else None
            dur = float(dur) if isinstance(dur, (int, float)) and 0 < dur < 86400 else None
            # with lyrics on, the line shows notes whenever there is no lyric to show (none found, an intro, a break);
            # the artist is on the line that appears when the cover is hovered
            state = "\u266a\u266a\u266a" if sc["status"] == "lyrics" else pad2(artist)
            kw = {"details": pad2(title), "state": state if playing else "Paused", "large_image": icon or None,
                  "large_text": f"{artist} \U0001F399" if music and artist and sc["status"] != "artist" else None,  # not twice
                  "status_display_type": {"name": StatusDisplayType.NAME, "artist": StatusDisplayType.STATE, "lyrics": StatusDisplayType.STATE, "title": StatusDisplayType.DETAILS}[sc["status"]]}
            if sc["status"] == "artist" and not artist:
                kw["status_display_type"] = StatusDisplayType.DETAILS
            if sc["status"] == "lyrics":  # what the status shows while there is no lyric: the notes, the title or the name
                kw["status_display_type"] = {"notes": StatusDisplayType.STATE, "title": StatusDisplayType.DETAILS, "name": StatusDisplayType.NAME}[sc["nolyrics"]]
            url = data.get("url")
            if sc["button"] and host_matches(url, site["hosts"]) and len(str(url)) <= 512:
                kw["buttons"] = [{"label": site["button"], "url": str(url)}]
            start = None
            if playing and pos is not None:
                # Keep the precise wall-clock start for Discord's timestamp, and a monotonic
                # equivalent below for lyric synchronization (immune to system-clock changes).
                start = now - pos
                kw["start"] = int(start * 1000)
                if dur:
                    kw["end"] = int((start + dur) * 1000)

            lay, ctx, kind_out = sc.get("layout"), None, sc["kind"]
            if lay:  # laid out by the person: their texts, picture and type instead of the settings above
                ctx = {"song": title, "artist": artist or "", "site": site["name"], "cover": icon or "", "icon": icon or "", "name": title,
                       "notes": NOTES, "lyric": "", "next": ""}
                r = layout_fields(lay, ctx, icon)
                kw.update({k: r[k] for k in LAYOUT_KW})
                if not playing:
                    kw["state"] = "Paused"
                if not r["timer"]:
                    kw.pop("start", None)
                    kw.pop("end", None)
                kind_out = lay["type"]
            lyrics_on = layout_uses({"music": lay}, "lyric", "next") if lay else sc["status"] == "lyrics"
            same = (clip_text(ident) or None) if data.get("artist_main") else artist
            key = (data["site"], title, same, playing, icon, sc["status"], sc["nolyrics"], sc["kind"], bool(kw.get("buttons")), bool(dur),
                   json.dumps(lay, sort_keys=True) if lay else None, artist)
            track = {"on": lyrics_on and playing, "mode": lyrics_on, "layout": lay, "ctx": ctx, "site": data["site"],
                     "title": str(data["title"]), "artist": ident,
                     "song": f"{data['site']}|{str(data['title']).lower()}|{ident.lower()}"[:300],
                     "dur": dur, "start_mono": (mono - pos) if (playing and pos is not None) else None,
                     "artist_line": artist}

            # The same song as the committed one is not a skip: a late cover, a pause or a seek is applied at once, and
            # any uncommitted skip is cancelled. (The wait is only there to ignore songs that are skipped quickly.)
            if self._want and self._want[0][:3] == key[:3]:
                self._pending = None
                self._pending_since = 0.0
                if (self._want[0] == key and playing and start is not None and self._start_ts is not None
                        and abs(start - self._start_ts) <= dv("seek_threshold_s", self.SEEK_RESET_THRESHOLD)):
                    return  # normal heartbeat; larger start-time shifts are treated as seeks and resync lyrics
                self._wake.set()  # pause, seek, or metadata change: process without waiting for the next idle tick
                self._start_ts = start if playing else None
                self._track = track
                self._want = (key, kw, data["site"], kind_out)
                if not playing:
                    self._paused_since = self._paused_since or now
                else:
                    self._paused_since = None
                return

            candidate = (key, kw, data["site"], kind_out, track, start, playing)
            if self._pending and self._pending[0][:3] == key[:3]:
                # The same new song: keep the first-seen time (a cover that loads a moment later must not restart the
                # wait), but use the latest details.
                self._pending = candidate
            else:
                self._pending = candidate
                self._pending_since = mono
                self._pending_debounce = dv("debounce_local_s", self.LOCAL_TRACK_DEBOUNCE) if local else dv("debounce_web_s", self.TRACK_DEBOUNCE)
            self._wake.set()  # a new/updated candidate needs the debounce scheduler now

            # Start LRCLIB in parallel with the track debounce. When the lookup is quick enough,
            # the very first Discord update already contains the current lyric line.
            if track["on"]:
                lyric_key = (track["title"], track["artist"], round(track["dur"] or 0))
                self.lyrics.options(lyric_key, track["title"], track["artist"], track["dur"])

    def now(self):
        """What is playing (None when nothing has been reported for a while)."""
        with self._lock:
            n = self._now
            return dict(n) if n and time.time() - n["at"] <= dv("stale_s", self.STALE) else None

    # -- track controls: the desktop app is pressed through Windows, a web page through the extension
    CMD_POLL_FRESH = 8.0  # the extension asks every half second while a page plays: silence means it can't be reached
    CMD_TTL = 8.0

    def can_control(self):
        n = self.now()
        if not n:
            return False
        if n.get("local"):
            sp = self.api._spotify
            return bool(sp and sp.can_control())
        return time.time() - self._cmd_poll_at < dv("cmd_fresh_s", self.CMD_POLL_FRESH)

    def control(self, cmd):
        if cmd not in ("prev", "play", "next") or not self.can_control():
            return False
        n = self.now()
        if n.get("local"):
            return self.api._spotify.control(cmd)
        with self._lock:
            self._cmds.append({"site": n["site"], "do": cmd, "at": time.time()})
        return True

    def take_commands(self):
        """What the extension should press now (and note that it is there to be asked)."""
        now = time.time()
        with self._lock:
            self._cmd_poll_at = now
            out = [{"site": c["site"], "do": c["do"]} for c in self._cmds if now - c["at"] <= dv("cmd_ttl_s", self.CMD_TTL)]
            self._cmds.clear()
        return out

    def clear(self):
        with self._lock:
            self._wake.set()
            self._now = None
            self._want = None
            self._pending = None
            self._pending_since = 0.0
            self._pending_debounce = dv("debounce_web_s", self.TRACK_DEBOUNCE)
            self._track = None
            self._start_ts = None
            self._paused_since = None
            self._seen = 0.0

    def clear_site(self, site):
        """Take down what is shown for one site (it was switched off: the extension stops reporting it)."""
        with self._lock:
            self._wake.set()
            if self._now and self._now["site"] == site:
                self._now = None
            if (self._want and self._want[2] == site) or (self._pending and self._pending[2] == site):
                self.clear()

    def shutdown(self):
        self._stop.set()
        self._wake.set()
        with self._lock:
            self._want = None
            self._pending = None
            self._pending_since = 0.0
            self._pending_debounce = dv("debounce_web_s", self.TRACK_DEBOUNCE)
            self._drop()

    def showing(self):
        return self._sent is not None

    def _view_track(self, always=False):
        """The song the lyrics are looked up for: the one shown (or about to be shown) on Discord. With `always` (the app's
        own Music tab) it is whatever is playing, even when Lyrics or Show on Discord is off."""
        with self._lock:
            t = self._pending[4] if self._pending else self._track  # a song still waiting to be shown counts already
            n = self._now
            n = n if n and time.time() - n["at"] <= dv("stale_s", self.STALE) else None
        if not always:
            return t
        if t:
            return {**t, "mode": True}
        if n:
            who = n.get("artist_id", n["artist"])
            return {"title": n["title"], "artist": who, "dur": n["duration"], "mode": True, "site": n["site"],
                    "song": f"{n['site']}|{n['title'].lower()}|{who.lower()}"[:300]}
        return None

    def lyric_lines(self, lid):
        """The timed lines [[seconds, words], ...] of the lyrics `lid` found for the song that is playing."""
        t = self._view_track(True)
        if not t:
            return []
        key = (t["title"], t["artist"], round(t["dur"] or 0))
        return [[round(s, 2), w] for s, w in self.lyrics.synced(key, lid)]

    def lyric_view(self, data, always=False):
        """The lyrics found for the song that is playing, for the extension to choose from. A choice sent in `pick`
        (an id, or -1 for no lyrics, or None to go back to the automatic one) is remembered for that song."""
        t = self._view_track(always)
        if not t:
            return {"song": None, "options": [], "loading": True}  # nothing is playing yet: ask again in a moment
        if not t["mode"]:
            return {"song": None, "options": [], "loading": False}
        key = (t["title"], t["artist"], round(t["dur"] or 0))
        opts = self.lyrics.options(key, t["title"], t["artist"], t["dur"])
        if opts is None:
            return {"song": t["title"], "options": [], "loading": True}
        picks = self.api._cfg.setdefault("lyric_pick", {})
        if isinstance(data.get("search"), str):  # looked up by hand: the results are added to the options
            self.lyrics.add(key, lyric_search(data["search"]))
            opts = self.lyrics.options(key, t["title"], t["artist"], t["dur"]) or opts
        if self.lyrics.ensure(key, picks.get(t["song"])):
            return {"song": t["title"], "options": [], "loading": True}
        opts = self.lyrics.options(key, t["title"], t["artist"], t["dur"]) or opts
        if "pick" in data:
            pick = data["pick"]
            if pick is None:
                picks.pop(t["song"], None)
            elif pick == -1 or any(o["id"] == pick for o in opts):
                picks.pop(t["song"], None)
                picks[t["song"]] = pick
                while len(picks) > 500:
                    picks.pop(next(iter(picks)))
            save_config(self.api._cfg)
        pick = picks.get(t["song"])
        using = -1 if pick == -1 else (pick if any(o["id"] == pick for o in opts) else next((o["id"] for o in opts if o["matched"]), -1))
        return {"song": t["title"], "loading": False, "using": using, "chosen": pick is not None, "options": [
            {k: o[k] for k in ("id", "title", "artist", "duration", "matched", "preview")} for o in opts]}

    # -- sending
    def _drop(self, clear=True):
        rpc, self._rpc, self._rpc_id = self._rpc, None, None
        self._sent = None
        if rpc:
            if clear:
                try:
                    # Clearing is also an activity change, so include it in the same conservative budget.
                    rpc.clear()
                    dlog("clear")
                    cleared_at = time.monotonic()
                    self._sent_at = cleared_at
                    self._update_times.append(cleared_at)
                except Exception:
                    pass
            try:
                rpc.close()
            except Exception:
                pass

    def dev_snapshot(self):
        mono = time.monotonic()
        with self._lock:
            span = self._rate_span()
            used = sum(1 for t in self._update_times if mono - t < span)
            nxt = max(0.0, self._next_update_at(mono) - mono)
            return {"used": used, "cap": dv("rate_max", self.RATE_MAX), "next": round(nxt, 2), "site": self._rpc_id and next(
                (k for k, v in EXT_SITES.items() if v["app_id"] == self._rpc_id), None), "sent_ago": round(mono - self._sent_at, 1) if self._sent_at else None}

    def external_update(self, operation):
        """Run another ANY-PRESENCE RPC update/clear inside the shared rate-limit lock.

        Holding the lock across the actual IPC call prevents the music scheduler from slipping
        another SET_ACTIVITY between an external update and its accounting. Attempts are counted
        even if the RPC call raises, which is intentionally conservative.
        """
        with self._lock:
            try:
                return operation()
            finally:
                sent_at = time.monotonic()
                self._sent_at = sent_at
                self._update_times.append(sent_at)
                while self._update_times and sent_at - self._update_times[0] >= self._rate_span():
                    self._update_times.popleft()
                self._wake.set()

    def _loop(self):
        while not self._stop.is_set():
            self._wake.clear()
            try:
                self._tick()
            except Exception:
                pass
            if self._stop.is_set():
                break
            self._wake.wait(self._next_tick_interval())

    def _next_tick_interval(self):
        """Use fine timing for lyric lines/debounces, but sleep longer when music is idle."""
        mono = time.monotonic()
        with self._lock:
            if self._pending:
                remaining = self._pending_debounce - (mono - self._pending_since)
                return min(dv("tick_s", self.TICK_INTERVAL), max(0.05, remaining))
            if self._track and self._track.get("on"):
                return dv("tick_s", self.TICK_INTERVAL)
            if self._want is not None or self._sent is not None or self._rpc is not None:
                return dv("tick_active_s", self.ACTIVE_IDLE_INTERVAL)
            return dv("tick_idle_s", self.IDLE_INTERVAL)

    def _tick(self):
        now = time.time()
        mono = time.monotonic()
        with self._lock:
            self._tick_locked(now, mono)

    def _with_lyrics(self, want, mono):
        """The wanted presence, with the line of lyrics that is being sung now in place of the artist."""
        t = self._track
        if not want or not t or not t["on"] or t["start_mono"] is None or not dv("lyrics_in_presence", True):
            return want
        key = (t["title"], t["artist"], round(t["dur"] or 0))
        pick = (self.api._cfg.get("lyric_pick") or {}).get(t["song"])
        chunks = self.lyrics.get(key, t["title"], t["artist"], t["dur"], pick)
        text = lyric_at(chunks, mono - t["start_mono"] + dv("lyrics_lead_s", self.LEAD)) if chunks else None
        if not text:
            return want
        k, kw, site, kind = want
        if t.get("layout"):  # the person's layout, with this line as {lyric} (and the one after it as {next})
            r = layout_fields(t["layout"], {**t["ctx"], "lyric": text, "next": lyric_next(chunks, mono - t["start_mono"] + dv("lyrics_lead_s", self.LEAD)) or ""},
                              t["ctx"]["icon"] or None)
            return (k, {**kw, **{f: r[f] for f in LAYOUT_KW}}, site, kind)
        return (k, {**kw, "state": pad2(text), "status_display_type": StatusDisplayType.STATE}, site, kind)

    def _rate_span(self):
        return dv("rate_window_s", self.RATE_WINDOW) + dv("rate_guard_s", self.RATE_GUARD)

    def _next_update_at(self, now, reserve=0):
        """Return the next safe monotonic time for SET_ACTIVITY under Discord's rolling update budget. `reserve` keeps
        that many of the updates free for something more important."""
        while self._update_times and now - self._update_times[0] >= self._rate_span():
            self._update_times.popleft()
        min_gap = dv("discord_min_gap_s", self.MIN_GAP)
        next_at = self._sent_at + min_gap if self._sent_at else 0.0
        cap = max(1, dv("rate_max", self.RATE_MAX) - reserve)
        if len(self._update_times) >= cap:
            next_at = max(next_at, self._update_times[len(self._update_times) - cap] + self._rate_span())
        return next_at

    def _only_lyric_changed(self, want):
        """True when Discord already shows this song and only the lyric line differs."""
        sent = self._sent
        if not sent or sent[0] != want[0] or sent[2:] != want[2:]:
            return False
        skip = ("state", "status_display_type", "details", "name", "large_text", "small_text")  # these change with the lyric line, in the same update
        return {k: v for k, v in want[1].items() if k not in skip} == {k: v for k, v in sent[1].items() if k not in skip}

    def _tick_locked(self, now, mono=None):
        mono = time.monotonic() if mono is None else mono

        if self._seen and now - self._seen > dv("stale_s", self.STALE):
            self._want = None
            self._pending = None
            self._pending_since = 0.0
            self._pending_debounce = dv("debounce_web_s", self.TRACK_DEBOUNCE)
            self._track = None
            self._start_ts = None
            self._paused_since = None

        # Don't spend Discord update slots continuing old lyric lines while a new track is being debounced.
        if self._pending:
            if mono - self._pending_since < self._pending_debounce:
                return
            key, kw, site, kind, track, start, playing = self._pending
            self._want = (key, kw, site, kind)
            self._track = track
            self._start_ts = start if playing else None
            self._pending = None
            self._pending_since = 0.0
            self._pending_debounce = dv("debounce_web_s", self.TRACK_DEBOUNCE)
            if playing:
                self._paused_since = None
            else:
                self._paused_since = self._paused_since or now

        if self._want and self._paused_since and now - self._paused_since > dv("pause_clear_s", self.PAUSE_CLEAR):
            self._want = None
            self._track = None
            self._start_ts = None
            self._paused_since = None

        # Lyrics use monotonic time so NTP/manual clock corrections cannot shift the timeline.
        want = self._with_lyrics(self._want, mono)
        if want is None:
            if self._sent is not None or self._rpc is not None:
                if mono < self._next_update_at(mono):
                    return
                self._drop()
            return
        if want == self._sent or now < self._backoff:
            return
        # a new lyric line may use all but one of the updates Discord allows, so a song change is never held up by lyrics
        if mono < self._next_update_at(mono, 1 if self._only_lyric_changed(want) else 0):
            return

        key, kw, site, kind = want
        app_id = EXT_SITES[site]["app_id"]
        try:
            if self._rpc is not None and self._rpc_id != app_id:
                # Clear the old site's activity first. It consumes one update slot; the next
                # scheduler pass will connect/send the new site's activity when budget allows.
                self._drop()
                return
            if self._rpc is None:
                rpc = Presence(app_id)
                rpc.connect()
                self._rpc, self._rpc_id = rpc, app_id
            out = {k: v for k, v in kw.items() if v is not None}
            out["activity_type"] = layout_activity(kind)
            if "name" not in inspect.signature(self._rpc.update).parameters:
                out.pop("name", None)
            self._rpc.update(**out)
            sent_at = time.monotonic()
            self._sent, self._sent_at = want, sent_at
            self._update_times.append(sent_at)
            self._last_err = ""
            dlog(f"set {site}: {out.get('details') or ''} | {str(out.get('state') or '').strip()}")
        except Exception as e:
            # The failed SET_ACTIVITY may already have consumed the available slot. Close without
            # immediately issuing a second (clear) activity update.
            self._drop(clear=False)
            self._backoff = now + dv("discord_retry_s", 10)  # Discord closed or not ready: try again in a moment
            dlog(f"error: {e}")
            msg = f"Music presence: {e}"[:200]
            if msg != self._last_err:  # say it once, so a problem isn't silent
                self._last_err = msg
                self.api._push("info", msg)


# Spotify API credentials are shared by all background cover lookups. Protect token refreshes
# and honour Spotify's Retry-After response so a burst of skipped tracks cannot invalidate the cache.
_SPOTIFY_TOKEN = {"key": None, "token": "", "until": 0.0, "retry_at": 0.0}
_SPOTIFY_TOKEN_LOCK = threading.Lock()
_SPOTIFY_API_COOLDOWN = {"until": 0.0}
_SPOTIFY_API_COOLDOWN_LOCK = threading.Lock()


def _spotify_retry_seconds(response, default=15.0):
    try:
        return max(1.0, min(300.0, float(response.headers.get("Retry-After", default))))
    except (TypeError, ValueError):
        return default


def _spotify_set_cooldown(seconds):
    until = time.monotonic() + max(1.0, min(300.0, float(seconds)))
    with _SPOTIFY_API_COOLDOWN_LOCK:
        _SPOTIFY_API_COOLDOWN["until"] = max(_SPOTIFY_API_COOLDOWN["until"], until)


def _spotify_access_token(client_id, secret, force=False, rejected_token=None):
    """Get a cached Client Credentials token, with serialized refresh and failure backoff."""
    key = (str(client_id or "").strip(), str(secret or "").strip())
    if not all(key):
        return ""
    now = time.monotonic()
    with _SPOTIFY_TOKEN_LOCK:
        cached = _SPOTIFY_TOKEN
        # Another worker may already have refreshed a token after our request received 401.
        if rejected_token and cached["key"] == key and cached["token"] and cached["token"] != rejected_token and now < cached["until"]:
            return cached["token"]
        if not force and cached["key"] == key and cached["token"] and now < cached["until"]:
            return cached["token"]
        if cached["key"] == key and now < cached["retry_at"]:
            return ""
        try:
            response = requests.post(
                "https://accounts.spotify.com/api/token",
                data={"grant_type": "client_credentials"},
                auth=key,
                timeout=(3, 6),
            )
        except requests.RequestException:
            cached.update(key=key, token="", until=0.0, retry_at=now + 15.0)
            return ""
        if response.status_code == 429:
            delay = _spotify_retry_seconds(response)
            cached.update(key=key, token="", until=0.0, retry_at=now + delay)
            _spotify_set_cooldown(delay)
            return ""
        if not response.ok:
            # Bad credentials should not be retried for every song; changed credentials bypass this cache.
            cached.update(key=key, token="", until=0.0, retry_at=now + (60.0 if response.status_code in (400, 401, 403) else 15.0))
            return ""
        try:
            body = response.json()
            token = str(body.get("access_token") or "")
            expires = max(60, int(body.get("expires_in", 3600)))
        except (ValueError, TypeError, AttributeError):
            cached.update(key=key, token="", until=0.0, retry_at=now + 15.0)
            return ""
        if not token:
            cached.update(key=key, token="", until=0.0, retry_at=now + 15.0)
            return ""
        cached.update(key=key, token=token, until=now + expires - 60, retry_at=0.0)
        return token


def _artists_fit(artist, names):
    """Are these the artists of the song the app reported? The app gives the first one, so most of its words are in the list."""
    mine = _words(artist)
    if not mine:  # a name with no letters at all: it has to be one of them as it is
        low = str(artist or "").casefold().strip()
        return bool(low) and any(low == n.casefold().strip() for n in names)
    theirs = set()
    for n in names:
        theirs |= _words(n)
    return len(mine & theirs) / len(mine) >= 0.7


def spotify_track(client_id, secret, title, artist, duration=None):
    """Spotify's own entry for the song, from its official Search API and Client Credentials:
    {"cover": its 640 px cover ("" when there is none), "artists": every artist's name (the desktop app names only the
    first), "ok": Spotify answered, so an empty result is a final "no such song" and False is worth asking again later}.

    Failures remain retryable. 401 refreshes the cached token once; 429 respects Retry-After.
    """
    res = {"cover": "", "artists": [], "ok": False}
    try:
        if not client_id or not secret or not title or not artist:
            return res
        now = time.monotonic()
        with _SPOTIFY_API_COOLDOWN_LOCK:
            if now < _SPOTIFY_API_COOLDOWN["until"]:
                return res
        token = _spotify_access_token(client_id, secret)
        if not token:
            return res

        best_score = None
        for q in (f'track:"{title}" artist:"{artist}"', f"{title} {artist}"):
            # A single 401 can happen if the token expired just before the request reached Spotify.
            for attempt in range(2):
                response = requests.get(
                    "https://api.spotify.com/v1/search",
                    params={"q": q[:200], "type": "track", "limit": 10},
                    headers={"Authorization": "Bearer " + token},
                    timeout=(3, 6),
                )
                if response.status_code == 401 and attempt == 0:
                    token = _spotify_access_token(client_id, secret, force=True, rejected_token=token)
                    if token:
                        continue
                    return res
                break
            if response.status_code == 401:
                # The single refresh attempt did not restore authorization; don't hammer the API
                # with the same invalid token for the broader fallback query.
                return res
            if response.status_code == 429:
                _spotify_set_cooldown(_spotify_retry_seconds(response))
                return res
            if response.status_code >= 500:
                _spotify_set_cooldown(15.0)
                return res
            if not response.ok:
                continue
            try:
                items = (response.json().get("tracks") or {}).get("items") or []
            except (ValueError, AttributeError, TypeError):
                continue
            for item in items:
                images = (item.get("album") or {}).get("images") or []
                image_url = str(images[0].get("url") or "") if images else ""
                if not host_matches(image_url, ("scdn.co",)):
                    continue
                names = []
                for a in item.get("artists") or []:
                    n = a.get("name") if isinstance(a, dict) else None
                    n = n.strip() if isinstance(n, str) else ""
                    if n and n.casefold() not in [x.casefold() for x in names]:
                        names.append(n)
                found = {
                    "trackName": item.get("name"),
                    "artistName": ", ".join(names),
                    "duration": (item.get("duration_ms") or 0) / 1000,
                }
                score = lyric_match(found, title, artist, duration)
                if score is not None and (best_score is None or score > best_score):
                    best_score = score
                    res["cover"] = spotify_hires(image_url)
                    res["artists"] = names if _artists_fit(artist, names) else []
            if res["cover"]:
                break
        res["ok"] = True  # every search it needed was answered
        return res
    except Exception:
        return res


def spotify_cover(client_id, secret, title, artist, duration=None):
    """Only the cover of spotify_track."""
    return spotify_track(client_id, secret, title, artist, duration)["cover"]


def spotify_hires(u):
    """Spotify's 640 px cover instead of the small one."""
    return re.sub(r"(/image/ab67616d0000)[0-9a-f]{4}", r"\g<1>b273", re.sub(r"(/image/ab6765630000)[0-9a-f]{4}", r"\g<1>ba8a", u)) if isinstance(u, str) else u


def itunes_cover(title, artist, duration=None):
    """A cover for a song the desktop app reports (it has no picture to give): the best matching result of Apple's
    public search, or "" when nothing fits."""
    try:
        r = requests.get("https://itunes.apple.com/search", params={"term": f"{artist} {title}"[:200], "entity": "song", "limit": 8}, timeout=tmo(6))
        best, best_score = "", None
        for x in r.json().get("results", []):
            url = str(x.get("artworkUrl100") or "")
            if not host_matches(url, ("mzstatic.com",)):
                continue
            found = {"trackName": x.get("trackName"), "artistName": x.get("artistName"), "duration": (x.get("trackTimeMillis") or 0) / 1000}
            score = lyric_match(found, title, artist, duration)
            if score is not None and (best_score is None or score > best_score):
                best, best_score = re.sub(r"/\d+x\d+(bb)?\.", "/600x600bb.", url), score
        return best
    except Exception:
        return ""


class SpotifyDesktop:
    """Reads Spotify desktop through Windows media controls and reports it through MusicPresence.

    Metadata is reported immediately; thumbnail reading and artwork lookup happen independently so a slow
    image stream or upload never delays the title/artist update.
    """

    POLL_PLAYING = 0.25  # responsive track switches and playback changes
    POLL_PAUSED = 0.75   # paused metadata changes are less time-critical
    POLL_IDLE = 0.75     # detect a newly opened/playing Spotify session within 750 ms, with fewer idle wakes
    COVER_RETRY = 45.0  # retry a failed/temporarily unavailable lookup, but never on every poll
    MAX_COVER_TASKS = 3  # album-art lookup is best-effort and must not pile up during rapid skips
    PLAYING = 4  # GlobalSystemMediaTransportControlsSessionPlaybackStatus.PLAYING

    def __init__(self, api):
        self.api = api
        self._stop = threading.Event()
        self._shown = False
        self._covers = {}  # (title, artist, duration) -> successfully resolved public URL
        self._artists = {}  # the same key -> every artist Spotify lists for it ([] = Spotify answered, no such song)
        self._asked = {}  # key -> monotonic time of last attempt; failed lookups expire and retry
        self._cover_pending = set()  # prevents duplicate lookups while a request/upload is in flight
        self._cover_lock = threading.Lock()
        self._cover_tasks = set()  # retain async thumbnail tasks until they finish
        self._aloop = None  # the loop that owns the Windows session: track controls are handed to it
        self._manager = None
        threading.Thread(target=self._run, daemon=True).start()

    @staticmethod
    def available():
        try:
            from winrt.windows.media.control import GlobalSystemMediaTransportControlsSessionManager  # noqa: F401
            return True
        except Exception:
            return False

    def stop(self):
        self._stop.set()
        if self._shown and self.api._music:
            self.api._music.clear_site("spotify")
        self._shown = False

    def _run(self):
        import asyncio
        try:
            asyncio.run(self._loop())
        except Exception as e:
            self.api._push("info", f"Spotify app: {e}"[:200])

    async def _loop(self):
        import asyncio
        from winrt.windows.media.control import GlobalSystemMediaTransportControlsSessionManager as Manager
        manager = await Manager.request_async()
        loop = asyncio.get_running_loop()
        self._manager, self._aloop = manager, loop
        while not self._stop.is_set():
            poll_started = loop.time()
            try:
                data = await self._read(manager)
            except Exception:
                data = None
            music = self.api._music
            if music and not self._stop.is_set():
                if data:
                    self._shown = True
                    music.report(data, local=True)
                elif self._shown:
                    self._shown = False
                    music.clear_site("spotify")

            interval = (dv("smtc_poll_play_s", self.POLL_PLAYING) if data and data.get("playing") else
                        dv("smtc_poll_pause_s", self.POLL_PAUSED) if data else dv("smtc_poll_idle_s", self.POLL_IDLE))
            delay = max(0.0, interval - (loop.time() - poll_started))
            if delay:
                await asyncio.sleep(delay)

    @staticmethod
    def all_artists(main, names):
        """What the app names (its first artist) with the others Spotify lists, written like the web page does."""
        low = str(main or "").casefold()
        if not names or all(n.casefold() in low for n in names):  # nothing more to add (or the app already names them all)
            return main
        return ", ".join(names)

    @staticmethod
    def _session(manager):
        return next((s for s in manager.get_sessions() if "spotify" in str(s.source_app_user_model_id or "").lower()), None)

    # -- track controls: Windows' own media buttons, pressed for the Spotify session
    CONTROLS = {"prev": "try_skip_previous_async", "play": "try_toggle_play_pause_async", "next": "try_skip_next_async"}

    def can_control(self):
        return self._shown and self._aloop is not None and not self._stop.is_set()

    async def _press(self, cmd):
        session = self._session(self._manager)
        return session is not None and bool(await getattr(session, self.CONTROLS[cmd])())

    def control(self, cmd):
        """Press previous / play-pause / next on the Spotify app. True when Windows accepted it."""
        import asyncio
        if cmd not in self.CONTROLS or not self.can_control():
            return False
        try:
            return asyncio.run_coroutine_threadsafe(self._press(cmd), self._aloop).result(timeout=3)
        except Exception:
            return False

    @staticmethod
    async def _thumbnail(props):
        """The picture Spotify gives Windows for the song, as bytes (None when there is none)."""
        try:
            from winrt.windows.storage.streams import Buffer, DataReader, InputStreamOptions
            stream = await props.thumbnail.open_read_async()
            size = int(stream.size)
            if not 0 < size < 8 * 1024 * 1024:
                return None
            buf = Buffer(size)
            await stream.read_async(buf, size, InputStreamOptions.READ_AHEAD)
            out = bytearray(buf.length)
            DataReader.from_buffer(buf).read_bytes(out)
            return bytes(out)
        except Exception:
            return None

    async def _resolve_cover(self, key, props, title, artist, duration, cover=True):
        """Resolve catalogue artwork and read the exact SMTC thumbnail concurrently.

        A temporary Spotify/Apple/ImgBB failure is not cached as a permanent empty cover.
        """
        import asyncio
        loop = asyncio.get_running_loop()
        raw_task = None
        try:
            imgbb_key = bool(self.api._cfg.get("imgbb_key"))
            if imgbb_key and cover:
                raw_task = asyncio.create_task(self._thumbnail(props))

            sid, secret = self.api._cfg.get("spotify_id"), self.api._cfg.get("spotify_secret")
            url = ""
            if sid and secret:
                # Run the Spotify request while Windows reads SMTC's thumbnail stream.
                found = await loop.run_in_executor(None, spotify_track, sid, secret, title, artist, duration)
                url = found["cover"]
                if found["ok"]:  # Spotify answered: its artists are used from now on
                    with self._cover_lock:
                        self._artists[key] = found["artists"]
                        if len(self._artists) > 250:
                            self._artists.pop(next(iter(self._artists)), None)
            if not cover:  # only the artists were missing: the picture is already there
                return

            if url:
                with self._cover_lock:
                    self._covers[key] = url
                    if len(self._covers) > 250:
                        self._covers.pop(next(iter(self._covers)), None)
                return

            raw = await raw_task if raw_task is not None else None
            if raw and imgbb_key:
                def upload_exact_thumbnail():
                    img = ImageOps.exif_transpose(Image.open(io.BytesIO(raw))).convert("RGB")
                    img.thumbnail((320, 320))
                    out = io.BytesIO()
                    img.save(out, "JPEG", quality=85)
                    return self.api._host_png(out.getvalue(), "sp:" + hashlib.sha256(raw).hexdigest())
                try:
                    url = await loop.run_in_executor(None, upload_exact_thumbnail)
                except Exception:
                    url = ""

            if not url:
                url = await loop.run_in_executor(None, itunes_cover, title, artist, duration)

            if url:
                with self._cover_lock:
                    self._covers[key] = url
                    if len(self._covers) > 250:
                        self._covers.pop(next(iter(self._covers)), None)
        except asyncio.CancelledError:
            if raw_task is not None:
                raw_task.cancel()
            raise
        except Exception:
            pass
        finally:
            if raw_task is not None and not raw_task.done():
                raw_task.cancel()
            with self._cover_lock:
                self._cover_pending.discard(key)

    async def _read(self, manager):
        import asyncio
        session = self._session(manager)
        if session is None:
            return None
        props = await session.try_get_media_properties_async()
        title, artist = str(props.title or "").strip(), str(props.artist or "").strip()
        if not title or title == "Advertisement":
            return None

        secs = lambda t: t.total_seconds() if hasattr(t, "total_seconds") else float(t or 0) / 1e7
        tl = session.get_timeline_properties()
        start, end, pos = secs(tl.start_time), secs(tl.end_time), secs(tl.position)
        dur = end - start if end - start > 0 else None
        playing = int(session.get_playback_info().playback_status) == self.PLAYING
        if playing:  # position is only written when it changes: add the time that has passed since
            upd = tl.last_updated_time
            if hasattr(upd, "timestamp"):
                if upd.tzinfo is None:
                    from datetime import timezone
                    upd = upd.replace(tzinfo=timezone.utc)
                pos += max(0.0, min(time.time() - upd.timestamp(), 6 * 3600))
        pos = max(0.0, pos - start)
        if dur:
            pos = min(pos, dur)

        # Duration distinguishes same-title/same-artist alternate recordings (live, remaster, radio edit).
        key = (title.casefold().strip(), artist.casefold().strip(), round(dur or 0))
        mono = time.monotonic()
        creds = bool(self.api._cfg.get("spotify_id") and self.api._cfg.get("spotify_secret"))
        with self._cover_lock:
            image = self._covers.get(key) or None
            names = self._artists.get(key)  # None: not asked yet, or Spotify didn't answer
            last_attempt = self._asked.get(key)
            retry_due = last_attempt is None or mono - last_attempt >= dv("cover_retry_s", self.COVER_RETRY)
            need_cover = not image
            should_lookup = ((need_cover or (creds and names is None)) and key not in self._cover_pending and retry_due
                             and len(self._cover_tasks) < dv("cover_tasks", self.MAX_COVER_TASKS))
            if should_lookup:
                self._asked[key] = mono
                self._cover_pending.add(key)
                if len(self._asked) > 400:
                    oldest = next(iter(self._asked))
                    self._asked.pop(oldest, None)
                    self._covers.pop(oldest, None)
                    self._artists.pop(oldest, None)
        if should_lookup:
            task = asyncio.create_task(self._resolve_cover(key, props, title, artist, dur, need_cover))
            self._cover_tasks.add(task)
            task.add_done_callback(self._cover_tasks.discard)

        # Never hold the activity waiting for artwork. A finished lookup is picked up on the next poll.
        return {"site": "spotify", "title": title, "artist": self.all_artists(artist, names), "artist_main": artist, "playing": playing,
                "position": pos, "duration": dur, "image": image,
                "url": "https://open.spotify.com/search/" + quote(f"{artist} {title}"[:200])}


MEDIA_ALIASES = {"firefox": ("firefox", "308046b0af4a39cb"), "msedge": ("msedge", "microsoftedge", "microsoft.edge")}


def media_app_matches(proc, aumid):
    """Does this Windows media session (its app id, like 'chrome.exe' or 'Chrome') belong to that program?"""
    name = prog_name(str(proc or "")).lower()
    stem = name[:-4] if name.endswith(".exe") else name
    aumid = str(aumid or "").lower()
    return bool(stem) and any(k in aumid for k in MEDIA_ALIASES.get(stem, (stem,)))


class MediaReader:
    """What any program plays, read through Windows' media controls: title, artist, thumbnail, position.
    The thumbnail is uploaded once it has stopped changing (a page sets it a moment after the title)."""

    SETTLE = 2.0  # a thumbnail is uploaded after it has been the same for this long
    WATCH = 8.0   # its picture is read again for this long after a title appears
    RETRY = 45.0  # a failed upload is tried again after this long
    PLAYING = 4

    def __init__(self, api):
        self.api = api
        self._lock = threading.Lock()
        self._loop = None
        self._manager = None
        self._failed = False
        self._thumbs = {}  # (title, artist) -> picture state

    def _start(self):
        with self._lock:
            if self._loop is not None or self._failed:
                return self._loop is not None
            try:
                import asyncio
                from winrt.windows.media.control import GlobalSystemMediaTransportControlsSessionManager  # noqa: F401
            except Exception:
                self._failed = True
                return False
            loop = asyncio.new_event_loop()

            def run():
                asyncio.set_event_loop(loop)
                loop.run_forever()
            threading.Thread(target=run, daemon=True).start()
            self._loop = loop
            return True

    def info(self, proc, have=None):
        """The media session of a program, or None: {title, artist, playing, position, duration, thumb (a public URL once
        uploaded), wait (its picture is still on the way), sig, preview (a small picture, when it differs from `have`)}."""
        if not self._start():
            return None
        import asyncio
        fut = asyncio.run_coroutine_threadsafe(self._read(proc, have), self._loop)
        try:
            return fut.result(timeout=4)
        except Exception:
            fut.cancel()
            return None

    async def _read(self, proc, have):
        if self._manager is None:
            from winrt.windows.media.control import GlobalSystemMediaTransportControlsSessionManager as Manager
            self._manager = await Manager.request_async()
        manager = self._manager
        mine = [s for s in manager.get_sessions() if media_app_matches(proc, s.source_app_user_model_id)]
        if not mine:
            return None
        cur = manager.get_current_session()
        is_playing = lambda s: int(s.get_playback_info().playback_status) == self.PLAYING
        session = (next((s for s in mine if is_playing(s)), None)
                   or next((s for s in mine if cur is not None and s.source_app_user_model_id == cur.source_app_user_model_id), None)
                   or mine[0])
        props = await session.try_get_media_properties_async()
        title, artist = str(props.title or "").strip(), str(props.artist or "").strip()
        if not title:
            return None
        playing = is_playing(session)
        try:  # the player says whether it is music (a song is "listening", anything else "watching")
            music = int(session.get_playback_info().playback_type) == 1
        except Exception:
            music = False
        pos, dur = self._timeline(session, playing)
        e = await self._picture((title.casefold(), artist.casefold()), props)
        sig = f"{title}|{artist}|{e['hash'] or ''}"
        return {"title": title, "artist": artist, "music": music, "playing": playing, "position": pos, "duration": dur,
                "thumb": e["url"], "wait": self._waiting(e), "sig": sig,
                "preview": e["prev"] if sig != have else None}

    @staticmethod
    def _timeline(session, playing):
        secs = lambda t: t.total_seconds() if hasattr(t, "total_seconds") else float(t or 0) / 1e7
        tl = session.get_timeline_properties()
        start, end, pos = secs(tl.start_time), secs(tl.end_time), secs(tl.position)
        dur = end - start if end - start > 0 else None
        if playing:  # the position is only written when it changes: add the time that has passed since
            upd = tl.last_updated_time
            if hasattr(upd, "timestamp"):
                if upd.tzinfo is None:
                    from datetime import timezone
                    upd = upd.replace(tzinfo=timezone.utc)
                pos += max(0.0, min(time.time() - upd.timestamp(), 6 * 3600))
        pos = max(0.0, pos - start)
        return (min(pos, dur) if dur else pos), dur

    def _waiting(self, e):
        if not self.api._cfg.get("imgbb_key") or e["url"]:
            return False
        age = time.monotonic() - e["t0"]
        return age < dv("media_thumb_wait_s", 10) and (bool(e["jpeg"]) or age < 3)

    async def _picture(self, key, props):
        now = time.monotonic()
        with self._lock:
            e = self._thumbs.get(key)
            if e is None:
                e = self._thumbs[key] = {"t0": now, "hash": None, "jpeg": None, "prev": None, "url": None,
                                         "changed": now, "tried": -1e9, "busy": False}
                while len(self._thumbs) > 40:
                    self._thumbs.pop(next(iter(self._thumbs)))
        age = now - e["t0"]
        if age < self.WATCH or (e["jpeg"] is None and age < 30):
            raw = await SpotifyDesktop._thumbnail(props)
            if raw:
                h = hashlib.sha256(raw).hexdigest()
                if h != e["hash"]:
                    try:
                        img = ImageOps.exif_transpose(Image.open(io.BytesIO(raw))).convert("RGBA")

                        def square(side):  # the whole picture on a square with empty space around it (Discord crops to a square)
                            k = side / max(img.size)  # as big as fits: a small thumbnail is enlarged too
                            pic = img.resize((max(1, round(img.width * k)), max(1, round(img.height * k))), Image.LANCZOS)
                            sq = Image.new("RGBA", (side, side), (0, 0, 0, 0))
                            sq.paste(pic, ((side - pic.width) // 2, (side - pic.height) // 2))
                            buf = io.BytesIO()
                            sq.save(buf, "PNG", optimize=True)
                            return buf.getvalue()
                        e.update(hash=h, jpeg=square(320), url=None, changed=now, tried=-1e9,
                                 prev="data:image/png;base64," + base64.b64encode(square(192)).decode())
                    except Exception:
                        pass
        key_set = self.api._cfg.get("imgbb_key")
        if (key_set and e["jpeg"] and not e["url"] and not e["busy"]
                and now - e["changed"] >= self.SETTLE and now - e["tried"] >= self.RETRY):
            e["busy"], e["tried"] = True, now
            threading.Thread(target=self._upload, args=(e, e["hash"], e["jpeg"], key_set), daemon=True).start()
        return e

    @staticmethod
    def _upload(e, h, jpeg, key):
        try:
            url = imgbb_upload(jpeg, key)
            if e["hash"] == h:
                e["url"] = url
        except Exception:
            pass
        finally:
            e["busy"] = False


# ---------------------------------------------------------------- advanced options: how a presence is laid out on Discord
LAYOUT_TOKENS = {  # what a text can contain, as {token}: {a|b} is a, or b when a is empty
    "game": ("name", "status", "window", "program", "lyric", "next"),
    "watch": ("media", "channel", "name", "window", "program", "lyric", "next"),
    "music": ("song", "artist", "site", "lyric", "next", "notes"),
    "loop": ("song", "artist", "lyric", "next", "notes"),
}
LAYOUT_TYPES = ("playing", "listening", "watching", "competing")
LAYOUT_SHOW = ("name", "state", "details")  # the line the member list shows next to "Playing" / "Listening to"
LAYOUT_TEXTS = ("name", "details", "state", "image_text", "small_text")
NOTES = "♪♪♪"
TOKEN_RE = re.compile(r"\{([a-z_]+(?:\|[a-z_]+)*)\}")


def layout_activity(name):
    return {"playing": getattr(ActivityType, "PLAYING", 0), "listening": ActivityType.LISTENING, "watching": ActivityType.WATCHING,
            "competing": getattr(ActivityType, "COMPETING", 5)}.get(name, ActivityType.LISTENING)


def layout_default(kind, sc=None):
    """The layout a kind of presence has when nothing was changed: "game", "watch" (a program that is playing media),
    "music" (a site's song; `sc` are its settings) and "loop" (the lyrics loop)."""
    base = {"image": "", "small_image": "", "small_text": "", "time": "auto"}
    if kind == "watch":
        return {**base, "type": "watching", "name": "{channel|name}", "details": "{media}", "state": "{name}", "image_text": "{media}", "show": "name"}
    if kind == "music":
        sc = sc or {}
        st = sc.get("status", "title")
        return {**base, "type": sc.get("kind") if sc.get("kind") in ("listening", "watching") else "listening", "name": "{site}", "details": "{song}",
                "state": "{lyric|notes}" if st == "lyrics" else "{artist}", "image_text": "{artist}",
                "show": {"title": "details", "artist": "state", "lyrics": "state", "name": "name"}.get(st, "details")}
    if kind == "loop":
        return {**base, "type": "listening", "name": "{artist|song}", "details": "{song}", "state": "{lyric|notes}", "image_text": "{artist|song}", "show": "state"}
    return {**base, "type": "playing", "name": "{name}", "details": "", "state": "{status}", "image_text": "{name}", "show": "name"}


def clean_layout(raw, kind, sc=None):
    """A layout from the page or the config file with anything unexpected put back to the default. None if it isn't one."""
    if not isinstance(raw, dict):
        return None
    out = layout_default(kind, sc)
    for k in LAYOUT_TEXTS:
        if isinstance(raw.get(k), str):
            out[k] = raw[k][:200]
    for k in ("image", "small_image"):
        v = raw.get(k)
        if isinstance(v, str) and (v in ("", "none", "icon", "cover") or v.startswith("https://")):
            out[k] = v[:512]
    for k, allowed in (("type", LAYOUT_TYPES), ("show", LAYOUT_SHOW), ("time", ("auto", "none"))):
        if raw.get(k) in allowed:
            out[k] = raw[k]
    return out


def clean_layouts(raw):
    """The layouts a presence carries ({"game", "watch", "loop"}), those that differ from the default. None if there are none."""
    if not isinstance(raw, dict):
        return None
    out = {}
    for kind in ("game", "watch", "loop"):
        lay = clean_layout(raw.get(kind), kind)
        if lay and lay != layout_default(kind):
            out[kind] = lay
    return out or None


def layout_uses(lays, *keys):
    """True when a text of one of the layouts ({kind: layout}) contains one of these tokens."""
    for lay in (lays or {}).values():
        for f in LAYOUT_TEXTS:
            for m in TOKEN_RE.finditer(str((lay or {}).get(f) or "")):
                if any(k in keys for k in m.group(1).split("|")):
                    return True
    return False


def fill_tokens(text, ctx):
    """A text with its {tokens} replaced (the first one of {a|b} that has something). Unknown or empty ones disappear."""
    def one(m):
        for name in m.group(1).split("|"):
            if ctx.get(name):
                return str(ctx[name])
        return ""
    return " ".join(TOKEN_RE.sub(one, str(text or "")).split())


def layout_image(v, ctx, default):
    v = (v or "").strip()
    if not v:
        return default
    if v == "none":
        return None
    if v in ("icon", "cover"):
        return ctx.get(v) or default
    return v if v.startswith("https://") else default


def layout_fields(lay, ctx, default_image=None):
    """What a layout makes of what is known right now: the fields of the presence."""
    f = lambda k: fill_tokens(lay.get(k), ctx)
    name, details, state = clip_text(f("name")), clip_text(f("details")), clip_text(f("state"))
    small = layout_image(lay.get("small_image"), ctx, None)
    show = lay.get("show") if lay.get("show") in LAYOUT_SHOW else "name"
    if not {"name": name, "state": state, "details": details}[show]:
        show = "name"  # nothing on that line: the name
    return {"name": name or None, "details": pad2(details) or None, "state": pad2(state) or None,
            "large_image": layout_image(lay.get("image"), ctx, default_image),
            "large_text": pad2(clip_text(f("image_text"))) or None, "small_image": small,
            "small_text": (pad2(clip_text(f("small_text"))) or None) if small else None,
            "status_display_type": {"name": StatusDisplayType.NAME, "state": StatusDisplayType.STATE, "details": StatusDisplayType.DETAILS}[show],
            "activity_type": layout_activity(lay.get("type")), "timer": lay.get("time") != "none"}


LAYOUT_KW = ("name", "details", "state", "large_image", "large_text", "small_image", "small_text", "status_display_type")


def lyric_next(chunks, seconds):
    """The first line after the one that is sung at this point of the song."""
    import bisect
    if not chunks:
        return None
    k = bisect.bisect_right([c[0] for c in chunks], seconds) - 1
    return next((c[1] for c in chunks[k + 1:] if c[1]), None)


# ---- the lyrics loop: a song's lyrics (or lines of your own) repeated as a presence
LOOP_DEFAULTS = {"source": "song", "id": 0, "title": "", "artist": "", "duration": 0.0, "lines": [], "own": [], "mode": "song",
                 "every": 6.0, "icon": "", "layout": None}


def _num(x):
    return isinstance(x, (int, float)) and not isinstance(x, bool) and x == x and abs(x) != float("inf")


def own_rows(raw):
    """The loop's own lyrics as [[text, seconds]]. seconds 0 = the loop's default (Every). A plain text is one line per row."""
    if isinstance(raw, str):
        raw = [[x, 0] for x in raw.splitlines()]
    rows = []
    for x in (raw if isinstance(raw, list) else [])[:400]:
        if isinstance(x, str):
            x = [x, 0]
        if not (isinstance(x, (list, tuple)) and len(x) == 2 and isinstance(x[0], str)):
            continue
        secs = float(min(max(x[1], 2), 120)) if _num(x[1]) and x[1] > 0 else 0.0
        rows.append([" ".join(x[0].split())[:200], round(secs, 1)])
    return rows


def clean_loop(raw, base=None):
    """The loop settings: `base` (already clean) with the allowed fields of `raw` applied."""
    out = {**LOOP_DEFAULTS, "lines": [], "own": []}
    out.update(base or {})
    if not isinstance(raw, dict):
        return out
    if raw.get("source") in ("song", "own"):
        out["source"] = raw["source"]
    if isinstance(raw.get("id"), int) and not isinstance(raw["id"], bool):
        out["id"] = max(0, raw["id"])
    for k, n in (("title", 80), ("artist", 60)):
        if isinstance(raw.get(k), str):
            out[k] = " ".join(raw[k].split())[:n]
    if _num(raw.get("duration")):
        out["duration"] = float(min(max(raw["duration"], 0), 86400))
    if isinstance(raw.get("lines"), list):
        out["lines"] = [[round(float(x[0]), 2), clip_text(x[1])] for x in raw["lines"][:400]
                        if isinstance(x, (list, tuple)) and len(x) == 2 and _num(x[0]) and isinstance(x[1], str)]
    if isinstance(raw.get("own"), (str, list)):
        out["own"] = own_rows(raw["own"])
    if raw.get("mode") in ("song", "fixed"):
        out["mode"] = raw["mode"]
    if _num(raw.get("every")):
        out["every"] = float(min(max(raw["every"], 2), 120))
    if isinstance(raw.get("icon"), str) and (raw["icon"] == "" or raw["icon"].startswith("https://")):
        out["icon"] = raw["icon"][:512]
    if "layout" in raw:
        lay = clean_layout(raw["layout"], "loop")
        out["layout"] = None if lay is None or lay == layout_default("loop") else lay
    return out


def loop_timeline(lp, min_span=4.0):
    """The lines a loop shows and when: ([(seconds, text)], how long the loop is)."""
    own = lp.get("source") == "own"
    if own or lp.get("mode") == "fixed":
        rows = ([(clip_text(t), s) for t, s in own_rows(lp.get("own")) if t.strip()] if own
                else [(w, 0) for _, w in lp.get("lines") or [] if w])
        floor = max(2.0, float(min_span))  # Discord takes an update every few seconds: closer lines would be skipped
        every = max(float(lp.get("every") or 6), floor)
        out, t = [], 0.0
        for text, secs in rows:  # a line with its own time keeps that long, the others the default
            out.append((t, text))
            t += max(float(secs), floor) if secs else every
        return out, t
    chunks = lyric_chunks([(float(t), w) for t, w in lp.get("lines") or []], min_span=min_span)
    while chunks and not chunks[0][1]:  # starts at the first sung line
        chunks.pop(0)
    if not chunks:
        return [], 0.0
    t0 = chunks[0][0]
    chunks = [(t - t0, w) for t, w in chunks]
    return chunks, max(chunks[-1][0] + 5.0, float(lp.get("duration") or 0) - t0)


class LyricClock:
    """Where a lyrics loop is right now. It starts when it is made and goes round and round."""

    def __init__(self, lp):
        self.t0 = time.monotonic()
        self.chunks, self.total = loop_timeline(lp or {}, dv("lyric_min_gap_s", 4.0))

    def at(self, now=None):
        """(the line now, the line after it, seconds until the line changes, the number of the line)."""
        import bisect
        if not self.chunks:
            return "", "", 3600.0, -1
        el = ((time.monotonic() if now is None else now) - self.t0) % self.total
        starts = [c[0] for c in self.chunks]
        k = max(0, bisect.bisect_right(starts, el) - 1)
        until = (starts[k + 1] if k + 1 < len(starts) else self.total) - el
        n = len(self.chunks)
        nxt = next((self.chunks[(k + j) % n][1] for j in range(1, n + 1) if self.chunks[(k + j) % n][1]), "")
        return self.chunks[k][1], nxt, max(0.0, until), k


def ext_state(api, music=None):
    cfg = api._cfg["ext"]
    sites = {k: {**cfg["sites"][k], "name": v["name"], "music": v.get("music", True)} for k, v in EXT_SITES.items()}
    return {"version": APP_VERSION, **{k: cfg[k] for k in EXT_GLOBAL_DEFAULTS}, "sites": sites,
            "showing": bool(music and music.showing()), "game": api._running}


def ext_apply(api, data):
    """Apply a change to the extension's settings (from the extension's popup or the app's Music tab)."""
    cfg = api._cfg["ext"]
    music = api._music
    for k in EXT_GLOBAL_DEFAULTS:
        if isinstance(data.get(k), bool):
            cfg[k] = data[k]
    site = data.get("site")
    err = None
    if site in cfg["sites"] and isinstance(data.get("set"), dict):
        patch = dict(data["set"])
        if isinstance(patch.get("icon_data"), str):  # an image picked in the extension: host it like the app does
            data_url = patch.pop("icon_data")
            try:
                img = load_source(data_url)
                patch["icon_url"] = api._host_png(to_png(render_crop(img, crop_square(img.size, CENTER), 0, ICON_SIZE)))
            except Exception as e:
                err = str(e)
                patch.pop("icon", None)  # no picture was saved: don't switch to a custom icon that doesn't exist
        clean_ext_site(cfg["sites"][site], patch, EXT_SITES[site].get("music", True))
    save_config(api._cfg)
    if music and (not cfg["enabled"]):
        music.clear()
    elif music and site in cfg["sites"] and not cfg["sites"][site]["on"]:
        music.clear_site(site)
    return {**ext_state(api, music), "error": err} if err else ext_state(api, music)


class ExtService:
    """A small web server on 127.0.0.1 that the browser extension talks to. It only answers requests that come from the
    extension itself (its fixed origin): a web page can't use that origin, and another extension has a different one."""

    MAX_BODY = 4 * 1024 * 1024

    def __init__(self, api):
        self.api = api
        self.port = None
        self._server = None
        self.music = None

    # -- life cycle
    def start(self):
        if self._server:
            return True
        import http.server
        svc = self

        class Handler(http.server.BaseHTTPRequestHandler):
            server_version = "ANY-PRESENCE"
            protocol_version = "HTTP/1.1"

            def log_message(self, *a):
                pass

            def do_OPTIONS(self):
                svc._handle(self, "OPTIONS")

            def do_GET(self):
                svc._handle(self, "GET")

            def do_POST(self):
                svc._handle(self, "POST")

        for port in EXT_PORTS:
            try:
                srv = http.server.ThreadingHTTPServer(("127.0.0.1", port), Handler)
            except OSError:
                continue
            srv.daemon_threads = True
            self._server, self.port = srv, port
            threading.Thread(target=srv.serve_forever, daemon=True).start()
            break
        else:
            return False
        if self.music is None:
            self.music = self.api._ensure_music()
        return True

    def stop(self):
        if self._server:
            try:
                self._server.shutdown()
                self._server.server_close()
            except Exception:
                pass
            self._server, self.port = None, None
        self.music = None
        self.api._release_music()

    # -- requests
    def _reply(self, h, status, obj, origin=None):
        body = json.dumps(obj).encode()
        h.send_response(status)
        h.send_header("Content-Type", "application/json")
        h.send_header("Content-Length", str(len(body)))
        h.send_header("Cache-Control", "no-store")
        h.send_header("X-Content-Type-Options", "nosniff")
        if origin:
            h.send_header("Access-Control-Allow-Origin", origin)
            h.send_header("Vary", "Origin")
        h.end_headers()
        h.wfile.write(body)

    def _handle(self, h, method):
        origin = h.headers.get("Origin")
        host = (h.headers.get("Host") or "").lower()
        # web pages can reach 127.0.0.1 too: only the extension is let in, and the Host must be this server's own
        # address (which also stops DNS rebinding)
        if host not in (f"127.0.0.1:{self.port}", f"localhost:{self.port}"):
            return self._reply(h, 403, {"error": "forbidden"})
        if origin not in EXT_ORIGINS:
            return self._reply(h, 403, {"error": "forbidden"})
        if method == "OPTIONS":
            h.send_response(204)
            if origin:
                h.send_header("Access-Control-Allow-Origin", origin)
                h.send_header("Access-Control-Allow-Headers", "Authorization, Content-Type")
                h.send_header("Access-Control-Allow-Methods", "POST, OPTIONS")
                h.send_header("Access-Control-Max-Age", "600")
            h.send_header("Content-Length", "0")
            h.end_headers()
            return
        path = h.path.split("?", 1)[0]
        data = {}
        if method == "POST":
            try:
                n = int(h.headers.get("Content-Length") or 0)
            except ValueError:
                n = -1
            if n < 0 or n > self.MAX_BODY:
                h.close_connection = True  # the body is never read
                return self._reply(h, 413, {"error": "too large"}, origin)
            try:
                data = json.loads(h.rfile.read(n) or b"{}")
                if not isinstance(data, dict):
                    raise ValueError
            except ValueError:
                return self._reply(h, 400, {"error": "bad request"}, origin)
        try:
            if method == "POST" and path == "/ping":
                return self._reply(h, 200, {"app": APP_NAME, "version": APP_VERSION}, origin)
            if method == "POST" and path == "/state":
                return self._reply(h, 200, self._state(), origin)
            if method == "POST" and path == "/media":
                if self.music:
                    self.music.report(data)
                return self._reply(h, 200, {"ok": True}, origin)
            if method == "POST" and path == "/clear":
                if self.music:
                    self.music.clear()
                return self._reply(h, 200, {"ok": True}, origin)
            if method == "POST" and path == "/cmd":
                return self._reply(h, 200, {"cmds": self.music.take_commands() if self.music else []}, origin)
            if method == "POST" and path == "/lyrics":
                req = {}
                if "pick" in data and (data["pick"] is None or (isinstance(data["pick"], int) and not isinstance(data["pick"], bool))):
                    req["pick"] = data["pick"]
                if isinstance(data.get("search"), str):
                    req["search"] = data["search"][:100]
                return self._reply(h, 200, self.music.lyric_view(req) if self.music else {"options": []}, origin)
            if method == "POST" and path == "/settings":
                return self._reply(h, 200, self._settings(data), origin)
            return self._reply(h, 404, {"error": "not found"}, origin)
        except Exception:
            return self._reply(h, 500, {"error": "failed"}, origin)

    def _state(self):
        return ext_state(self.api, self.music)

    def _settings(self, data):
        return ext_apply(self.api, data)


# ---- "Add this game to My Games?" notification: a small window of its own, in the app's look
GAME_SOURCES = ("steam", "gog", "vndb", "dlsite")  # App Store apps would match everyday programs (Telegram...), so they aren't used here
DETECT_MIN_AGE = 0  # a program is looked up as soon as it has a window
DETECT_SETTLED = 45  # a program open this long has shown its real window: only then is "not a game" remembered
TOAST_SECONDS = 10  # how long the notification stays once it is on screen
TOAST_DONE_SECONDS = 6  # and the "added" confirmation
DETECT_NO_DAYS = 14  # a program that wasn't a game isn't looked up again for this long
TOAST_SIZE = (380, 266)
TOAST_DONE_SIZE = (320, 76)
DETECT_SKIP = {"applicationframehost.exe", "textinputhost.exe", "msedgewebview2.exe", "ctfmon.exe", "shellexperiencehost.exe",
               "startmenuexperiencehost.exe", "systemsettings.exe", "lockapp.exe", "widgets.exe", "searchapp.exe", "dwm.exe"}
HELPER_NAME = re.compile(r"(?:^|[-_. ])(helper|updater|update|setup|install|installer|crash|service|agent|webview|host|bootstrap)(64|32)?\.exe$|^unins", re.I)
GENERIC_TITLES = {"settings", "program manager", "microsoft store", "calculator", "task manager", "setup", "installer", "launcher"}
BUTTON_LABELS = {"Steam": "Get on Steam", "GOG": "Get on GOG", "VNDB": "View on VNDB", "DLsite": "View on DLsite",
                 "DLsite (adult)": "View on DLsite", "App Store": "Get on the App Store"}
LOOK_KEYS = ("frame", "input", "border", "text", "muted", "accent", "onaccent", "lead")
LOOK_DEFAULT = {"frame": "#1c1218", "input": "#21151c", "border": "#302029", "text": "#f7e9ef", "muted": "#a58593",
                "accent": "#f49ac2", "onaccent": "#3a0e22", "lead": "#43202f"}
COLOR_RE = re.compile(r"#[0-9a-fA-F]{3,8}|rgba?\([0-9., %]+\)")
_STEAM_LIBS = {}  # steamapps folder -> (time read, {install folder: (appid, name)})


def steam_library_game(exe):
    """(appid, name) of the Steam game an .exe belongs to, read from the library's appmanifest files. None if it isn't one."""
    try:
        parts = Path(exe).parts
        low = [p.lower() for p in parts]
        i = next((j for j in range(1, len(parts) - 1) if low[j] == "common" and low[j - 1] == "steamapps"), None)
        if i is None:
            return None
        lib, folder = Path(*parts[:i]), parts[i + 1].lower()
        cached = _STEAM_LIBS.get(str(lib).lower())
        if not cached or (folder not in cached[1] and time.time() - cached[0] > 300):
            games = {}
            for f in lib.glob("appmanifest_*.acf"):
                try:
                    text = f.read_text(encoding="utf-8", errors="ignore")
                except OSError:
                    continue
                appid, name, folder_name = (re.search(r'"%s"\s+"([^"]*)"' % k, text) for k in ("appid", "name", "installdir"))
                if appid and name and folder_name and appid.group(1).isdigit():
                    games[folder_name.group(1).lower()] = (appid.group(1), name.group(1))
            cached = _STEAM_LIBS[str(lib).lower()] = (time.time(), games)
        return cached[1].get(folder)
    except (ValueError, OSError):
        return None


def notifications_blocked():
    """True while a full-screen game or video, a presentation, quiet hours or a locked screen would hide a notification."""
    if os.name != "nt":
        return False
    try:
        import ctypes
        state = ctypes.c_int(0)
        if ctypes.windll.shell32.SHQueryUserNotificationState(ctypes.byref(state)) != 0:
            return False
        return state.value in (1, 2, 3, 4, 6)  # not present, busy, D3D full screen, presentation, quiet time
    except Exception:
        return False


def visible_candidates(known):
    """Programs with a window that have been open a while and aren't known yet: [{'key', 'name', 'exe', 'title'}]."""
    titles = window_titles_by_pid() or {}
    me, now = os.getpid(), time.time()
    win_dir = os.environ.get("SystemRoot", "").lower()
    out = []
    for pid, title in titles.items():
        if pid == me:
            continue
        try:
            p = psutil.Process(pid)
            name, exe, age = p.name(), p.exe(), now - p.create_time()
        except (psutil.Error, OSError):
            continue
        short = (name or "").lower()
        key = prog_id(name, exe).lower()
        if not short or short in IGNORE or short in DETECT_SKIP or key in known or short in known or age < dv("detect_min_age_s", DETECT_MIN_AGE) or HELPER_NAME.search(short):
            continue
        if exe and win_dir and exe.lower().startswith(win_dir):
            continue
        out.append({"key": key, "name": name, "exe": exe, "title": title, "age": age})
    return out


def detect_queries(title, name):
    """The names a running program may be listed under: its window title, that title before a " - ...", its file name."""
    out, seen = [], set()
    for q in (title, re.split(r"\s[-\u2013\u2014|]\s", title or "")[0], clean_name(Path(name or "").stem)):
        q = " ".join((q or "").split())[:80]
        if len(squash(q)) >= 3 and q.lower() not in GENERIC_TITLES and squash(q) not in seen:
            seen.add(squash(q))
            out.append(q)
    return out


def steam_result(appid, name, nsfw, tiny=None):
    with ThreadPoolExecutor(max_workers=2) as ex:
        adult = ex.submit(steam_is_adult, appid) if not nsfw else None
        icon = ex.submit(steam_icon, {"id": appid})
        if adult and adult.result():
            return None
        icon = icon.result()
    return Result(name, icon or tiny, "Steam", tiny, f"https://store.steampowered.com/app/{appid}/",
                  f"steam:{appid}", f"https://cdn.cloudflare.steamstatic.com/steam/apps/{appid}/header.jpg",
                  {"s": "steam", "id": str(appid)})


def steam_app_type(appid):
    """"game", "software", "dlc"... for a Steam app, or "" if Steam has no such entry. Raises if Steam can't be reached."""
    d = http_get(STEAM_DETAILS, params={"appids": appid, "filters": "basic"}).json().get(str(appid), {})
    return str((d.get("data") or {}).get("type") or "") if d.get("success") else ""


def exact_match(source, query, nsfw):
    """The store entry whose title is exactly the query (symbols and spacing aside), or None."""
    if source == "steam":
        items = http_get(STEAM_SEARCH, params={"term": normalize_query(query), "cc": "us", "l": "en"}).json().get("items", [])[:8]
        for it in items:
            if closeness(it.get("name", ""), query) == 0 and steam_app_type(it["id"]) == "game":  # not a tool that is also sold there
                return steam_result(str(it["id"]), it["name"], nsfw, it.get("tiny_image"))
        return None
    results = SOURCES[source][1](normalize_query(query), nsfw)[0]  # one request: the fuller search retries are for people typing
    return next((r for r in results if closeness(r.title, query) == 0), None)


def probe_game(cand, sources, nsfw):
    """Which store game a running program is, as a Result: from its Steam library, or because its name is exactly
    a game's title. None if it isn't one. Raises if every lookup failed (offline), so it is tried again later."""
    hit = steam_library_game(cand["exe"]) if "steam" in sources else None
    if hit:
        return steam_result(hit[0], hit[1], nsfw)
    errors = answered = 0
    for q in detect_queries(cand["title"], cand["name"]):
        for k in sources:
            try:
                r = exact_match(k, q, nsfw)
            except Exception:
                errors += 1
                continue
            answered += 1
            if r:
                return r
    if errors and not answered:
        raise RuntimeError("offline")
    return None


def square_icon(src, size=128):
    """A picture from the web as a small square PNG data URI, or None."""
    try:
        return png_data_uri(ImageOps.fit(load_source(src), (size, size), getattr(Image, "Resampling", Image).LANCZOS))
    except Exception:
        return None


def build_toast_data(cand, r, keep_exe=False):
    """Everything the notification shows, fetched before it opens: the banner and the icon come inside the page."""
    def get_banner():
        for attempt in range(3):
            if not r.banner:
                return None
            try:
                return banner_data(fetch_banner(r.banner))
            except Exception:
                time.sleep(1)
        return None

    def get_icon():
        if keep_exe:
            img = extract_icon(cand["exe"], 128)
            if img:
                return png_data_uri(img)
        found = next((u for u in (square_icon(x) for x in (r.icon, r.thumb) if x and x.startswith("https://")) if u), None)
        if found:
            return found
        img = extract_icon(cand["exe"], 128)
        return png_data_uri(img) if img else None

    with ThreadPoolExecutor(max_workers=2) as ex:
        fb, fi = ex.submit(get_banner), ex.submit(get_icon)
        banner, icon = fb.result(), fi.result()
    return {"key": cand["key"], "proc": prog_id(cand["name"], cand["exe"]), "exe_path": cand["exe"], "exe": cand["name"], "title": r.title,
            "source": r.source, "banner": banner, "icon": icon, "icon_url": r.icon, "banner_url": r.banner,
            "launch": r.launch, "ref": r.ref, "url": r.url}


def place_toast(title, size, first=False):
    """Puts the notification window in the bottom-right corner of the screen, on top, without taking focus.
    False if the window isn't there (yet). Windows only."""
    if os.name != "nt":
        return False
    import ctypes
    from ctypes import wintypes
    u = ctypes.WinDLL("user32", use_last_error=True)
    u.FindWindowW.argtypes, u.FindWindowW.restype = [wintypes.LPCWSTR, wintypes.LPCWSTR], wintypes.HWND
    u.GetWindowLongW.argtypes, u.GetWindowLongW.restype = [wintypes.HWND, ctypes.c_int], ctypes.c_long
    u.SetWindowLongW.argtypes, u.SetWindowLongW.restype = [wintypes.HWND, ctypes.c_int, ctypes.c_long], ctypes.c_long
    u.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, wintypes.UINT]
    u.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
    u.SystemParametersInfoW.argtypes = [wintypes.UINT, wintypes.UINT, ctypes.c_void_p, wintypes.UINT]
    hwnd = u.FindWindowW(None, title)
    if not hwnd:
        return False
    if first:  # a tool window: no taskbar button, and it never takes focus
        u.ShowWindow(hwnd, 0)
        u.SetWindowLongW(hwnd, -20, u.GetWindowLongW(hwnd, -20) | 0x08000000 | 0x00000080)
        try:  # rounded corners (Windows 11)
            ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, 33, ctypes.byref(ctypes.c_int(2)), 4)
        except Exception:
            pass
    try:
        u.GetDpiForWindow.argtypes, u.GetDpiForWindow.restype = [wintypes.HWND], wintypes.UINT
        scale = (u.GetDpiForWindow(hwnd) or 96) / 96
    except Exception:
        scale = 1.0
    area = wintypes.RECT()
    u.SystemParametersInfoW(0x30, 0, ctypes.byref(area), 0)  # the screen minus the taskbar
    w, h, gap = int(round(size[0] * scale)), int(round(size[1] * scale)), int(round(16 * scale))
    u.SetWindowPos(hwnd, wintypes.HWND(-1), area.right - w - gap, area.bottom - h - gap, w, h, 0x0010 | 0x0040 | (0x0020 if first else 0))  # topmost, no focus, shown
    return True


TOAST_HTML = """<!doctype html><meta charset=utf-8><style>
*{box-sizing:border-box;margin:0;padding:0}
html,body{height:100%;background:__FRAME__;color:__TEXT__;font:14px/1.4 Inter,"Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;overflow:hidden;user-select:none;-webkit-user-select:none;cursor:default}
body{border:1px solid __BORDER__}
button{font:inherit;color:inherit;border:0;background:none;cursor:pointer}
button:focus-visible{outline:2px solid __ACCENT__;outline-offset:2px}
svg{fill:none;stroke:currentColor;stroke-width:1.7;stroke-linecap:round;stroke-linejoin:round}
.banner{position:relative;height:124px;overflow:hidden;background:color-mix(in srgb,__ACCENT__ 26%,__FRAME__) center/cover no-repeat}
.ghost{position:absolute;left:18px;right:18px;bottom:-6px;font-size:76px;font-weight:700;letter-spacing:.04em;line-height:1;white-space:nowrap;overflow:hidden;color:__ACCENT__;opacity:.22}
.chip{position:absolute;top:12px;left:12px;display:flex;align-items:center;gap:7px;height:26px;padding:0 10px;border-radius:13px;background:rgba(10,6,8,.72);font-size:11.5px;font-weight:600;color:#fff}
.chip svg{width:12px;height:12px;stroke:__ACCENT__;stroke-width:1.6}
.x{position:absolute;top:8px;right:8px;width:32px;height:32px;border-radius:50%;background:rgba(10,6,8,.72);color:#fff;display:grid;place-items:center}
.x svg{width:14px;height:14px;stroke-width:1.8}
.body{position:relative;padding:0 18px 12px}
.head{display:flex;align-items:flex-end;gap:14px;margin-top:-28px}
.icon{width:64px;height:64px;border-radius:16px;border:3px solid __FRAME__;background:__ACCENT__;color:__ONACCENT__;display:grid;place-items:center;font-size:28px;font-weight:700;flex:none;overflow:hidden}
.icon img{width:100%;height:100%;object-fit:cover;display:block}
.meta{min-width:0;padding-bottom:2px}
.title{font-size:18px;font-weight:700;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.sub{font-size:12.5px;color:__MUTED__;margin-top:2px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.btns{display:flex;gap:8px;margin-top:16px}
.primary{flex:1;height:40px;border-radius:10px;background:__ACCENT__;color:__ONACCENT__;font-weight:600}
.primary:hover{filter:brightness(1.08)}
.alt{height:40px;padding:0 16px;border-radius:10px;border:1px solid __BORDER__;font-weight:500}
.alt:hover{background:__INPUT__}
.never{display:block;margin:8px auto 0;height:32px;padding:0 10px;color:__MUTED__;font-size:12.5px}
.never:hover{color:__TEXT__}
.bar{position:absolute;left:0;right:0;bottom:0;height:3px;background:__BORDER__}
.bar i{display:block;height:100%;width:100%;background:__ACCENT__;transition:width .1s linear}
#done{display:none;align-items:center;gap:12px;height:100%;padding:0 14px}
#done .icon{width:44px;height:44px;border-radius:11px;border:0;font-size:20px}
#done .meta{flex:1}#done .title{font-size:14px;font-weight:600}
.undo{height:36px;padding:0 12px;border-radius:8px;color:__ACCENT__;font-size:13px;font-weight:600}
.undo:hover{background:__LEAD__}
body.done #ask{display:none}body.done #done{display:flex}
</style>
<div id=ask>
 <div class=banner id=banner><div class=ghost id=ghost></div>
  <div class=chip><svg viewBox="0 0 16 16"><rect x="1.3" y="4.6" width="13.4" height="7.4" rx="3.7"/><path d="M4.7 6.8v3.1M3.15 8.35h3.1M10.8 7.7h.01M12.4 9.2h.01"/></svg>Game detected</div>
  <button class=x id=x aria-label="Close"><svg viewBox="0 0 16 16"><path d="M4 4l8 8M12 4l-8 8"/></svg></button></div>
 <div class=body>
  <div class=head><div class=icon id=icon></div><div class=meta><div class=title id=title></div><div class=sub id=sub></div></div></div>
  <div class=btns><button class=primary id=add>Add to My Games</button><button class=alt id=later>Not now</button></div>
  <button class=never id=never>Never for this program</button>
 </div>
 <div class=bar><i id=bar></i></div>
</div>
<div id=done role=status><div class=icon id=icon2></div><div class=meta><div class=title id=title2></div><div class=sub>My Games</div></div><button class=undo id=undo>Undo</button></div>
<script>
const D=__DATA__, $=id=>document.getElementById(id);
let mode="ask", total=__MS__, left=total, hover=false, timer=0, beat=0;
const api=()=>window.pywebview&&window.pywebview.api;
function art(box,letter){ box.textContent=""; if(D.icon){const i=new Image(); i.src=D.icon; i.alt=""; box.append(i)} else box.textContent=letter }
const letter=(D.title.match(/[\\p{L}\\p{N}]/u)||["?"])[0].toUpperCase();
$("title").textContent=D.title; $("sub").textContent=D.source+" \\u00b7 "+D.exe; $("title2").textContent=D.title+" added";
art($("icon"),letter); art($("icon2"),letter);
if(D.banner){ $("banner").style.backgroundImage="url("+D.banner+")"; $("ghost").remove() } else $("ghost").textContent=D.title.toUpperCase();
function answer(c){ const a=api(); return a?a.answer(c):Promise.resolve({}) }
function end(){ clearInterval(timer); mode==="ask"?answer("later"):(api()&&api().close()) }
function run(ms){ clearInterval(timer); total=left=ms; $("bar").style.width="100%";
  timer=setInterval(()=>{ if(hover){ if(++beat%10===0&&api()) api().ping(); return } left-=100; $("bar").style.width=Math.max(0,left/total*100)+"%"; if(left<=0) end() },100) }
$("add").onclick=async()=>{ mode="done"; document.body.classList.add("done"); run(__DONE_MS__);
  const r=await answer("add"); if(r&&r.ok===false) answer("later") };
$("later").onclick=$("x").onclick=()=>{ clearInterval(timer); answer("later") };
$("never").onclick=()=>{ clearInterval(timer); answer("never") };
$("undo").onclick=()=>{ clearInterval(timer); answer("undo") };
document.addEventListener("keydown",e=>{ if(e.key==="Escape"){ clearInterval(timer); answer("later") } });
document.body.onmouseenter=()=>hover=true; document.body.onmouseleave=()=>hover=false;
function go(){ if(!timer) run(total) }
window.addEventListener("load",()=>setTimeout(go,500));
</script>"""


def clean_look(raw):
    """The colors the notification is drawn with: the ones the page sent where they are valid, else the default. None if raw isn't a dict."""
    if not isinstance(raw, dict):
        return None
    return {k: (raw[k].strip() if isinstance(raw.get(k), str) and COLOR_RE.fullmatch(raw[k].strip()) else LOOK_DEFAULT[k]) for k in LOOK_KEYS}


def toast_html(data, look, ms=None):
    c = clean_look(look) or dict(LOOK_DEFAULT)
    html = TOAST_HTML
    for k, v in (("FRAME", c["frame"]), ("INPUT", c["input"]), ("BORDER", c["border"]), ("TEXT", c["text"]), ("MUTED", c["muted"]),
                 ("ACCENT", c["accent"]), ("ONACCENT", c["onaccent"]), ("LEAD", c["lead"])):
        html = html.replace(f"__{k}__", v)
    shown = {k: data.get(k) for k in ("title", "source", "exe", "banner", "icon")}
    ms = dv("toast_s", TOAST_SECONDS) * 1000 if ms is None else ms
    return html.replace("__DONE_MS__", str(int(dv("toast_done_s", TOAST_DONE_SECONDS) * 1000))).replace("__MS__", str(int(ms))).replace("__DATA__", json.dumps(shown).replace("<", "\\u003c"))


class ToastApi:
    """What the notification's page can call. Its state lives in the app: the page only reports what was pressed."""

    def __init__(self, owner, title):
        self._owner, self._title = owner, title

    def answer(self, choice):
        return self._owner._toast_answer(self._title, str(choice))

    def ping(self):
        self._owner._toast_ping(self._title)

    def close(self):
        self._owner._toast_close(self._title)


# Audio dependencies are optional at runtime and relatively expensive to import. Keep them
# out of the idle process until Music > Glow actually requests loopback audio.
_np = _pyaudio = None
_AUDIO_IMPORT_TRIED = False
_AUDIO_IMPORT_OK = False
_AUDIO_IMPORT_LOCK = threading.Lock()
_AUDIO_DEPENDENCIES_PRESENT = None


def _audio_dependencies_present():
    """Cheap cached check used to decide whether the Glow control should be available."""
    global _AUDIO_DEPENDENCIES_PRESENT
    if sys.platform != "win32":
        return False
    if _AUDIO_DEPENDENCIES_PRESENT is None:
        try:
            import importlib.util
            _AUDIO_DEPENDENCIES_PRESENT = (
                importlib.util.find_spec("numpy") is not None
                and importlib.util.find_spec("pyaudiowpatch") is not None
            )
        except (ImportError, ValueError, AttributeError):
            _AUDIO_DEPENDENCIES_PRESENT = False
    return _AUDIO_DEPENDENCIES_PRESENT


def _load_audio_dependencies():
    """Import NumPy and WASAPI loopback support on first actual Glow use."""
    global _np, _pyaudio, _AUDIO_IMPORT_TRIED, _AUDIO_IMPORT_OK, _AUDIO_DEPENDENCIES_PRESENT
    if _AUDIO_IMPORT_TRIED:
        return _AUDIO_IMPORT_OK
    with _AUDIO_IMPORT_LOCK:
        if not _AUDIO_IMPORT_TRIED:
            try:
                import importlib
                _np = importlib.import_module("numpy")
                _pyaudio = importlib.import_module("pyaudiowpatch")
                _AUDIO_IMPORT_OK = True
            except Exception:
                _np = _pyaudio = None
                _AUDIO_IMPORT_OK = False
                _AUDIO_DEPENDENCIES_PRESENT = False
            finally:
                _AUDIO_IMPORT_TRIED = True
    return _AUDIO_IMPORT_OK


class AudioGlow:
    """Listens to what the PC is playing (the speakers' loopback, Windows) and tells how strong the bass, the middle and the
    treble are, and when a beat lands. Nothing is recorded or kept: each moment is analysed and thrown away. It only runs
    while the Music tab keeps asking for it."""
    N = 2048  # samples per analysis (about 43 ms)
    IDLE = 3.0  # seconds without being asked before it stops listening

    def __init__(self):
        self._lock = threading.Lock()
        self._ask = 0.0
        self._running = False
        self._failed = 0.0
        self._v = {"e": 0.0, "b": 0.0, "m": 0.0, "h": 0.0, "a": 0.0, "beat": 0}
        self._at = 0.0

    @staticmethod
    def available():
        return _audio_dependencies_present()

    def read(self):
        """The latest levels, each 0..1 against what the song has been like lately. None: not possible on this PC."""
        if not self.available():
            return None
        now = time.monotonic()
        self._ask = now
        if not self._running and now - self._failed > 5:
            self._running = True
            threading.Thread(target=self._run, daemon=True).start()
        if not self._running:
            return {"err": 1}
        with self._lock:
            v = dict(self._v)
            fresh = now - self._at < 0.4
        if not fresh:  # nothing is playing
            v.update(e=0.0, b=0.0, m=0.0, h=0.0, a=0.0)
        return v

    def _run(self):
        pa = stream = None
        try:
            if not _load_audio_dependencies():
                raise RuntimeError("Audio Glow dependencies are unavailable")
            pa = _pyaudio.PyAudio()
            dev = pa.get_default_wasapi_loopback()
            rate, ch = int(dev["defaultSampleRate"]), max(1, int(dev["maxInputChannels"]))
            chunks = deque(maxlen=200)
            stream = pa.open(format=_pyaudio.paFloat32, channels=ch, rate=rate, input=True, frames_per_buffer=1024,
                             input_device_index=dev["index"],
                             stream_callback=lambda data, frames, t, st: (chunks.append(data), (None, _pyaudio.paContinue))[1])
            win = _np.hanning(self.N).astype(_np.float32)
            freqs = _np.fft.rfftfreq(self.N, 1.0 / rate)
            def make_bands(lo, hi):
                hi = max(hi, lo + 100)
                return {"b": (freqs >= 30) & (freqs < lo), "m": (freqs >= lo) & (freqs < hi), "h": (freqs >= hi) & (freqs < 12000)}
            cut = (dv("bass_max_hz", 150), dv("treble_min_hz", 2000))
            bands = make_bands(*cut)
            peak = {"b": 1e-6, "m": 1e-6, "h": 1e-6, "e": 1e-6}
            buf = _np.zeros(0, dtype=_np.float32)
            avg_b, last_beat, beats = 0.0, 0.0, 0
            hop = self.N // 2
            while time.monotonic() - self._ask < dv("glow_idle_s", self.IDLE):
                if not chunks:
                    time.sleep(0.008)
                    continue
                parts = []
                while chunks:
                    parts.append(_np.frombuffer(chunks.popleft(), dtype=_np.float32))
                mono = _np.concatenate(parts).reshape(-1, ch).mean(axis=1)
                buf = _np.concatenate([buf, mono])[-self.N * 4:]
                while len(buf) >= self.N:
                    seg, buf = buf[:self.N], buf[hop:]
                    now_cut = (dv("bass_max_hz", 150), dv("treble_min_hz", 2000))
                    if now_cut != cut:
                        cut = now_cut
                        bands = make_bands(*cut)
                    decay = 0.5 ** (hop / rate / dv("glow_memory_s", 15.0))  # what counts as loud forgets itself over about 15 seconds
                    rms = float(_np.sqrt(_np.mean(seg * seg)))
                    # how loud it is in absolute terms (0 = silence, 1 = clearly playing), so quiet parts aren't mistaken for silence
                    a = 0.0 if rms < 2e-4 else min(1.0, max(0.0, (math.log10(rms) + 4.0) / 2.5))
                    if rms < 1e-5:  # silence
                        raw = {"e": 0.0, "b": 0.0, "m": 0.0, "h": 0.0}
                    else:
                        spec = _np.abs(_np.fft.rfft(seg * win))
                        raw = {k: float(_np.sqrt(_np.mean(spec[m] ** 2))) for k, m in bands.items()}
                        raw["e"] = rms
                    out = {}
                    for k, x in raw.items():
                        peak[k] = max(x, peak[k] * decay, 1e-6)
                        out[k] = min(1.0, x / peak[k]) if x > 0 else 0.0
                    now = time.monotonic()
                    avg_b = avg_b * 0.92 + out["b"] * 0.08
                    if out["b"] > dv("beat_level", 0.45) and out["b"] > avg_b * dv("beat_ratio", 1.35) + 0.06 and now - last_beat > dv("beat_gap_s", 0.18):
                        last_beat, beats = now, beats + 1
                    with self._lock:
                        self._v = {**out, "a": a, "beat": beats}
                        self._at = now
        except Exception:
            self._failed = time.monotonic()
        finally:
            try:
                if stream:
                    stream.stop_stream()
                    stream.close()
                if pa:
                    pa.terminate()
            except Exception:
                pass
            self._running = False


class Api:
    """Every public method here can be called from the page as `pywebview.api.<name>(...)`."""

    def __init__(self):
        self._cfg = load_config()
        set_dev_live(self._cfg["dev"])
        apply_network(self._cfg["network"])
        self._window = None
        self._ext = None
        self._glow = AudioGlow()
        self._music = None  # the presence made from the extension and the Spotify app (see MusicPresence)
        self._spotify = None
        self._updating = False
        self._rpc = None
        self._app_in_use = None  # the application ID the connection above was made with
        self._running = False
        self._starting = False
        self._started_at = None
        self._game_proc = None
        self._seen_running = False
        self._proxy_variant = None
        self._search_id = 0
        self._tray = None
        self._tray_trim_due = 0.0
        self._tray_trim_done = False
        self._tray_caches_released = False
        self._tray_gc_pending = False
        # Activity-aware RAM policy: UI activity and live Discord presence keep the
        # working set warm; truly idle states periodically make resident pages pageable.
        self._last_user_activity = time.monotonic()
        self._memory_maintenance_due = time.monotonic() + 12.0
        self._memory_idle_since = None
        self._memory_last_gc = 0.0
        self._memory_busy_until = 0.0
        self._memory_active_trim_due = time.monotonic() + 20.0
        # Serialize direct game-presence RPC calls with active-tray memory trimming.
        # MusicPresence has its own lock; the trim path acquires music first, then this lock.
        self._rpc_operation_lock = threading.Lock()
        self._window_visible = True
        # Keep idle reclamation away from in-flight game lookups and toast creation.
        self._detect_state_lock = threading.Lock()
        self._detect_active = False
        self._current_title = ""
        self._auto_entry = None  # saved app currently driving the presence via auto-detect
        self._auto_dismissed = set()  # saved apps stopped by hand (until they close)
        self._auto_retry_at = 0.0
        self._waiting_for = None  # saved app detected while Discord isn't open yet
        self._last_payload = None  # what the presence currently shows (to restore it after Discord restarts)
        self._send_lock = threading.RLock()  # a title update and a change from the page never cross
        self._title_sent_at = 0.0
        self._live_shown = None  # what the program's title / media added to the presence last time
        self._last_window = None  # (program, its last window title): kept when the window is gone for a while
        self._media = None
        self._lost = False  # Discord closed while the presence was active
        self._stack = []  # presences a newer saved app took over (restored, newest first, when it closes)
        self._auto_known = set()  # saved apps seen running on the last check
        self._banner_cache = {}  # banner candidates already looked up
        self._banner_running = set()
        self._monitor_id = 0
        self._names_cache = None
        self._pending = None  # a game started from Recent while Discord was closed: its presence starts when Discord opens
        self._pt_last = 0.0  # playtime tracking
        self._pt_open = None  # keys of the recent games seen running at the last check
        self._pt_saved = 0.0
        self._info_cache = {}  # game info already looked up: key -> (time, info)
        self._bn_lock = threading.Lock()  # banner copies kept on disk
        self._bn_todo = []
        self._bn_tried = {}
        self._bn_worker = False
        self._detect_done = set()  # programs already looked at or asked about during this run
        self._detect_retry = {}  # program -> when to look again (a lookup that couldn't connect)
        self._toast_lock = threading.RLock()
        self._toast_queue = deque()  # games ready to be offered, waiting for a moment when a notification can be seen
        self._toast = None  # the notification on screen: {"title", "data", "window", "at", "mode", "new"}
        self._toast_n = 0
        self._toast_opening = False
        self._toast_wake = threading.Event()
        self._toast_stop = threading.Event()

    # ---- plumbing
    def _push(self, event, payload=None):
        """Tell the page something happened (presence stopped by itself, ...)."""
        if self._window is not None:
            try:
                self._window.evaluate_js(f"window.onBackend && window.onBackend({json.dumps(event)}, {json.dumps(payload)})")
            except Exception:
                pass

    def _app_id(self):
        own = str(self._cfg.get("app_id") or "").strip()
        return own if own.isdigit() else DEFAULT_APP_ID

    def dev_stats(self):
        """Live numbers and the event log, for the Debug tab of the Developer window."""
        out = {"log": [[round(t, 2), s] for t, s in list(DEV_LOG)[-60:]], "glow": bool(self._glow._running)}
        if self._music:
            out["music"] = self._music.dev_snapshot()
        with _LRCLIB_LOCK:
            now = time.monotonic()
            span = dv("lrclib_rate_window_s", _LRCLIB_RATE_WINDOW)
            out["lyrics"] = {"used": sum(1 for t in _LRCLIB_REQUEST_TIMES if now - t < span), "cap": dv("lrclib_rate_max", _LRCLIB_RATE_MAX),
                             "blocked": round(max(0.0, _LRCLIB_BLOCKED_UNTIL - now), 1)}
        return out

    def activity(self):
        """Lightweight UI activity ping, throttled in the frontend."""
        self._last_user_activity = time.monotonic()
        return True

    def state(self):
        cfg = self._cfg
        return {
            "app_id": cfg["app_id"], "nsfw": cfg["nsfw"], "show_timer": cfg["show_timer"],
            "auto_stop": cfg["auto_stop"], "imgbb_key": cfg["imgbb_key"], "version": APP_VERSION, "check_updates": cfg["check_updates"], "update_later": str(cfg.get("update_later") or ""), "network": cfg["network"], "theme": cfg.get("theme", "rose"), "custom_theme": cfg.get("custom_theme"),
            "sources": cfg["sources"], "source_labels": {k: v[0] for k, v in SOURCES.items()},
            "running": self._running, "started_at": self._started_at,
            "auto_detect": cfg["auto_detect"], "close_action": cfg["close_action"],
            "detect_games": cfg["detect_games"], "detect_ignored": cfg["detect_ignored"], "keep_exe_icon": cfg["keep_exe_icon"],
            "startup": get_startup_value() is not None, "startup_available": winreg is not None,
            "tray_available": pystray is not None, "apps": cfg["apps"],
            "recent": cfg["recent"],
            "ext_on": cfg["ext_on"], "intro_seen": cfg["intro_seen"], "intro_use": cfg["intro_use"],
            "desktop_spotify": cfg["desktop_spotify"], "spotify_id": cfg["spotify_id"], "spotify_secret": cfg["spotify_secret"],
            "spotify_lyrics": cfg["ext"]["sites"]["spotify"]["status"] == "lyrics",
            "dev": clean_dev(cfg.get("dev")), "dev_schema": {"tabs": DEV_TABS, "specs": DEV_SPECS},
        }

    def set_setting(self, key, value):
        if key == "startup":
            try:
                set_startup(bool(value))
            except Exception as e:
                return {"error": f"Couldn't change the startup setting: {e}"}
            return {"ok": True}
        if key == "close_action":
            self._cfg[key] = "background" if value == "background" and pystray is not None else "quit"
        elif key == "network":
            self._cfg[key] = value if value in ("auto", "ipv4", "ipv6") else "auto"
            apply_network(self._cfg[key])
        elif key == "imgbb_key":
            self._cfg[key] = str(value).strip()
        elif key == "theme":
            self._cfg[key] = value if value in THEME_IDS and (value != "custom" or self._cfg.get("custom_theme")) else "rose"
        elif key == "ext_on":
            self._cfg["ext_on"] = bool(value)
            if self._cfg["ext_on"]:
                if not self._start_ext():
                    self._cfg["ext_on"] = False
                    save_config(self._cfg)
                    return {"error": "Couldn't open the local connection the extension needs."}
            else:
                self._stop_ext()
        elif key == "desktop_spotify":
            self._cfg["desktop_spotify"] = bool(value)
            if self._cfg["desktop_spotify"]:
                if not self._start_spotify():
                    self._cfg["desktop_spotify"] = False
                    save_config(self._cfg)
                    return {"error": "Reading the Spotify app needs Windows 10 or later with the winrt packages installed."}
            else:
                self._stop_spotify()
        elif key in ("spotify_id", "spotify_secret"):
            self._cfg[key] = str(value).strip()[:100]
        elif key == "spotify_lyrics":
            self._cfg["ext"]["sites"]["spotify"]["status"] = "lyrics" if value else "title"
        elif key == "update_later":
            self._cfg[key] = str(value or "").strip()[:40]
        elif key == "intro_seen":
            self._cfg[key] = bool(value)
        elif key == "intro_use":
            self._cfg[key] = value if value in ("game", "music", "both") else ""
        elif key in ("app_id", "nsfw", "show_timer", "auto_stop", "auto_detect", "check_updates", "detect_games", "keep_exe_icon", "music_glow"):
            self._cfg[key] = str(value).strip() if key in ("app_id", "theme") else bool(value)
            if key == "detect_games" and not self._cfg[key]:
                self._toast_clear()
        elif key == "dev":
            self._cfg["dev"] = clean_dev(value)
            set_dev_live(self._cfg["dev"])
            if self._music:
                self._music._wake.set()  # the new timings apply at once
        elif key.startswith("source:") and key[7:] in self._cfg["sources"]:
            self._cfg["sources"][key[7:]] = bool(value)
        save_config(self._cfg)
        return True

    # ---- the "Add to My Games?" notification
    def set_look(self, look):
        """The page tells the app its colors, so the notification is drawn in the theme in use."""
        clean = clean_look(look)
        if clean and clean != self._cfg.get("toast_look"):
            self._cfg["toast_look"] = clean
            save_config(self._cfg)
        return True

    def remove_detect_ignored(self, name):
        """Takes one program off the ignored list."""
        name = str(name or "").lower()
        self._cfg["detect_ignored"] = [n for n in self._cfg["detect_ignored"] if n != name]
        save_config(self._cfg)
        return self._cfg["detect_ignored"]

    def clear_detect_ignored(self):
        self._cfg["detect_ignored"] = []
        save_config(self._cfg)
        return []

    def _detect_known(self):
        """Names of the programs that need no question: already in My Games, saved, ignored, or asked about during this run."""
        cfg = self._cfg
        known = set(self._detect_done) | set(cfg["detect_ignored"])
        for r in cfg["recent"]:
            k = str(r.get("key") or "").lower()
            if k != prog_name(k).lower():  # a key that is a path; a plain file name would stop every program with that name
                known.add(k)
            known.add(str(r.get("proc") or "").lower())
        known |= {str(a.get("proc") or "").lower() for a in cfg["apps"]}
        known.discard("")
        return known

    def _detect_have(self, r):
        """True if My Games already has this game, under another program name."""
        for e in self._cfg["recent"]:
            ref = ref_from_entry(e)
            if ref and r.ref and ref["s"] == r.ref["s"] and ref["id"] == r.ref["id"]:
                return True
            if squash(e.get("title")) == squash(r.title):
                return True
        return False

    def _detect_loop(self):
        time.sleep(4)
        while True:
            try:
                self._detect_step()
            except Exception:
                pass
            time.sleep(dv("detect_loop_s", 1.5))

    def _detect_step(self):
        """Run game detection as protected background work, so idle trimming cannot interrupt it."""
        with self._detect_state_lock:
            self._detect_active = True
        try:
            return self._detect_step_impl()
        finally:
            with self._detect_state_lock:
                self._detect_active = False

    def _detect_step_impl(self):
        """Looks at the programs that have been open a while. A game found in a store goes to the notification, ready to show."""
        cfg = self._cfg
        if not cfg.get("detect_games", False):
            return
        sources = [k for k in GAME_SOURCES if cfg["sources"].get(k)]
        if not sources:
            return
        now = time.time()
        self._detect_done &= self._running_names()  # a program asked about is asked about again once it has closed and opened again
        self._detect_retry = {k: t for k, t in self._detect_retry.items() if t > now}
        no = cfg["detect_no"]
        cands = [c for c in visible_candidates(self._detect_known()) if c["key"] not in self._detect_retry
                 and not (now - no.get((c["exe"] or c["key"]).lower(), 0) < dv("detect_no_days", DETECT_NO_DAYS) * 86400)]
        batch = cands[:3]
        if not batch:
            return
        with ThreadPoolExecutor(max_workers=len(batch)) as ex:
            for _ in ex.map(self._detect_one, batch, [sources] * len(batch), [cfg["nsfw"]] * len(batch)):
                pass

    def _detect_one(self, cand, sources, nsfw):
        cfg, now, key = self._cfg, time.time(), cand["key"]
        try:
            r = probe_game(cand, sources, nsfw)
        except Exception:  # no connection: try again in a few minutes
            self._detect_retry[key] = now + 180
            return None
        if not r:
            settled = dv("detect_settled_s", DETECT_SETTLED)
            if cand["age"] < settled:  # it may still show a splash screen: look again once it has settled
                self._detect_retry[key] = now + (settled - cand["age"]) + 1
                return None
            self._detect_done.add(key)
            no = cfg["detect_no"]
            no[(cand["exe"] or key).lower()] = int(now)  # not a game: not looked up again for a while
            for old in sorted(no, key=no.get)[:max(0, len(no) - 400)]:
                no.pop(old, None)
            save_config(cfg)
            return None
        self._detect_done.add(key)
        if self._detect_have(r):
            return None
        data = build_toast_data(cand, r, bool(cfg.get("keep_exe_icon")))  # the banner and icon are fetched now, so the notification opens complete
        data["seen"] = int(time.time())
        self._toast_enqueue(data)
        return data

    def _toast_enqueue(self, data):
        with self._toast_lock:
            if any(d["key"] == data["key"] for d in self._toast_queue) or (self._toast and self._toast["data"]["key"] == data["key"]):
                return
            self._toast_queue.append(data)
        self._toast_wake.set()

    def _toast_wait_timeout(self):
        """Wait indefinitely when idle; poll blocked notifications or a scheduled retry."""
        with self._toast_lock:
            t = self._toast
            queued = self._toast_queue[0] if self._toast_queue else None
            if t:
                lifetime = dv("toast_s", TOAST_SECONDS) if t["mode"] == "ask" else dv("toast_done_s", TOAST_DONE_SECONDS)
                return max(0.05, t["at"] + lifetime + 12 - time.time())
        if queued is None:
            return None
        if notifications_blocked():
            return 1.0
        retry_at = float(queued.get("_toast_retry_at") or 0.0)
        return max(0.05, retry_at - time.monotonic())

    def _toast_loop(self):
        while not self._toast_stop.is_set():
            # Clear before inspecting state: an enqueue/close that races with the wait either
            # remains signalled or is reflected in the next timeout calculation.
            self._toast_wake.clear()
            timeout = self._toast_wait_timeout()
            self._toast_wake.wait(timeout)
            if self._toast_stop.is_set():
                break
            try:
                self._toast_tick()
            except Exception:
                pass

    def _toast_tick(self):
        with self._toast_lock:
            t = self._toast
            if t:  # its page closes it by itself; this is for a page that didn't run
                if time.time() - t["at"] > (dv("toast_s", TOAST_SECONDS) if t["mode"] == "ask" else dv("toast_done_s", TOAST_DONE_SECONDS)) + 12:
                    self._toast_close(t["title"])
                return
            if not self._toast_queue:
                return
            if not self._cfg.get("detect_games", False):
                self._toast_queue.clear()
                return
            if notifications_blocked():  # a full-screen game, a call or quiet hours: it waits, however long that takes
                return
            data = self._toast_queue[0]
            if time.monotonic() < float(data.get("_toast_retry_at") or 0.0):
                return
            data = self._toast_queue.popleft()
            # There is a small gap between dequeueing and creating the WebView window.
            # Treat that gap as active so idle trimming cannot kill its renderer at startup.
            self._toast_opening = True
        try:
            opened = self._toast_open(data)
        except Exception:
            opened = False
        finally:
            with self._toast_lock:
                self._toast_opening = False

        if opened or not self._cfg.get("detect_games", False):
            return

        # The previous code silently discarded a valid suggestion if pywebview had not
        # created/positioned the notification window in time. Retry twice, with a delay.
        attempts = int(data.get("_toast_attempts") or 0) + 1
        if attempts > 2:
            return
        data["_toast_attempts"] = attempts
        data["_toast_retry_at"] = time.monotonic() + (3.0 * attempts)
        with self._toast_lock:
            if not any(d.get("key") == data.get("key") for d in self._toast_queue):
                self._toast_queue.appendleft(data)
        self._toast_wake.set()

    def _toast_open(self, data):
        import webview
        look = clean_look(self._cfg.get("toast_look")) or dict(LOOK_DEFAULT)
        self._toast_n += 1
        title = f"{APP_NAME} notification {self._toast_n}"
        t = {"title": title, "data": data, "window": None, "at": time.time(), "mode": "ask", "new": False}
        with self._toast_lock:
            self._toast = t
        opts = dict(js_api=ToastApi(self, title), width=TOAST_SIZE[0], height=TOAST_SIZE[1], resizable=False, frameless=True,
                    easy_drag=False, on_top=True, focus=False, min_size=(100, 50), background_color=look["frame"])
        if os.name == "nt":
            opts.update(x=-12000, y=-12000)  # out of sight until it is placed in the corner
        window = None
        for drop in ((), ("focus",), ("focus", "min_size")):  # older pywebview versions know fewer options
            try:
                window = webview.create_window(title, html=toast_html(data, look), **{k: v for k, v in opts.items() if k not in drop})
                break
            except TypeError:
                continue
            except Exception:
                break
        if window is None:
            self._toast_close(title)
            return False
        t["window"] = window
        for _ in range(80):  # wait for the page (up to 8 seconds), then put the window in place
            try:
                if window.events.loaded.is_set():
                    break
            except Exception:
                break
            time.sleep(0.1)
        placed = False
        for _ in range(30):
            try:
                placed = place_toast(title, TOAST_SIZE, first=True)
            except Exception:
                placed = False
            if placed:
                break
            time.sleep(0.1)
        if not placed:
            self._toast_close(title)
            return False
        t["at"] = time.time()
        if self._toast is not t:  # closed while it was opening
            self._destroy(window)
        return True

    @staticmethod
    def _destroy(window):
        try:
            window.destroy()
        except Exception:
            pass

    def _toast_close(self, title):
        with self._toast_lock:
            t = self._toast
            if not t or t["title"] != title:
                return
            self._toast = None
        self._toast_wake.set()
        if t.get("window") is not None:  # on its own thread: this may be called by the page that is being closed
            threading.Thread(target=self._destroy, args=(t["window"],), daemon=True).start()

    def _toast_ping(self, title):
        t = self._toast
        if t and t["title"] == title:
            t["at"] = time.time()
            self._toast_wake.set()

    def _toast_clear(self):
        """Closes the notification and forgets the ones waiting (the setting was switched off, or the app is closing)."""
        with self._toast_lock:
            self._toast_queue.clear()
            t = self._toast
        self._toast_wake.set()
        if t:
            self._toast_close(t["title"])

    def _toast_answer(self, title, choice):
        t = self._toast
        if not t or t["title"] != title:
            return {"ok": False}
        data = t["data"]
        if choice == "add":
            exists = bool(self._find_recent(data["proc"]))
            keep = bool(self._cfg.get("keep_exe_icon")) and bool(data.get("exe_path"))  # the program's own icon is used when the presence starts
            p = {"title": data["title"], "icon": None if keep else data.get("icon_url"), "extra": None, "banner": data.get("banner_url"),
                 "ref": data.get("ref"), "buttons": [{"label": BUTTON_LABELS.get(data["source"], "View page"), "url": data["url"]}] if data.get("url") else []}
            orig = {"proc": data["proc"], "exe": data["exe_path"], "launch": data.get("launch") or data["exe_path"], "ref": data.get("ref")}
            if not exists and not self._record_recent(p, orig, touch=True):
                return {"ok": False}
            t["new"], t["mode"], t["at"] = not exists, "done", time.time()
            self._toast_wake.set()
            try:
                place_toast(title, TOAST_DONE_SIZE)
            except Exception:
                pass
            return {"ok": True}
        if choice == "never":
            names = self._cfg["detect_ignored"]
            if data["proc"].lower() not in names:
                names.append(data["proc"].lower())
                del names[:-200]
            save_config(self._cfg)
            self._push("detect_ignored", names)
        elif choice == "undo" and t["new"]:
            found = self._find_recent(data["proc"])
            if found:
                self.remove_recent(found["key"])
            self._push("recent", self._cfg["recent"])
        self._toast_close(title)
        return {"ok": True}

    # ---- the Music tab
    def music_now(self, req=None):
        """What is playing, the settings of the sites and the lyrics found for the song (`req` may pick or search)."""
        m = self._music
        n = m.now() if m else None
        out = {**ext_state(self, m), "now": n, "lyrics": None, "glow": bool(self._cfg.get("music_glow")), "glow_ok": AudioGlow.available(),
               "control": bool(m and n and m.can_control())}
        if n and EXT_SITES[n["site"]].get("music", True) and isinstance(req, dict):
            r = {}
            if "pick" in req and (req["pick"] is None or (isinstance(req["pick"], int) and not isinstance(req["pick"], bool))):
                r["pick"] = req["pick"]
            if isinstance(req.get("search"), str):
                r["search"] = req["search"][:100]
            out["lyrics"] = m.lyric_view(r, always=True)
        return out

    def music_control(self, cmd):
        """Previous song, play/pause or next song ("prev", "play", "next") on what is playing now."""
        m = self._music
        return {"ok": bool(m and m.control(cmd))}

    def music_audio(self):
        """The glow: how strong the bass (b), middle (m) and treble (h) of what the PC plays are, and the overall level (e)."""
        return self._glow.read() if self._cfg.get("music_glow") else None

    def music_lines(self, lid):
        """The timed lines [[seconds, words], ...] of the lyrics shown in the Music tab."""
        m = self._music
        if not m or not isinstance(lid, int) or isinstance(lid, bool) or lid <= 0:
            return []
        return m.lyric_lines(lid)

    def music_set(self, site, patch):
        if site not in EXT_SITES or not isinstance(patch, dict):
            return False
        ext_apply(self, {"site": site, "set": {k: v for k, v in patch.items() if k in EXT_SITE_DEFAULTS}})
        return True

    def _start_ext(self):
        if self._ext is None:
            self._ext = ExtService(self)
        return self._ext.start()

    def _stop_ext(self):
        if self._ext:
            ext, self._ext = self._ext, None
            ext.stop()

    def _ensure_music(self):
        if self._music is None:
            self._music = MusicPresence(self)
        return self._music

    def _release_music(self):
        if self._music and not self._ext and not self._spotify:
            self._music.shutdown()
            self._music = None

    def _start_spotify(self):
        if self._spotify is None:
            if not SpotifyDesktop.available():
                return False
            self._ensure_music()
            self._spotify = SpotifyDesktop(self)
        return True

    def _stop_spotify(self):
        if self._spotify:
            spotify, self._spotify = self._spotify, None
            spotify.stop()
        self._release_music()

    def set_custom_theme(self, name, colors):
        ct = clean_custom_theme({"name": name, "colors": colors})
        if not ct:
            return {"error": "Those colours can't be used."}
        self._cfg["custom_theme"] = ct
        self._cfg["theme"] = "custom"
        save_config(self._cfg)
        return {"ok": True, "custom_theme": ct}

    # ---- updates 88w88
    def check_update(self, manual=True):
        if "OWNER" in UPDATE_REPO:
            return {"error": "Updates aren't set up yet."} if manual else {}
        try:
            r = http_get(f"https://api.github.com/repos/{UPDATE_REPO}/releases/latest",
                         headers={"Accept": "application/vnd.github+json"}, timeout=10).json()
        except Exception:
            return {"error": "Couldn't check for updates."} if manual else {}
        tag = str(r.get("tag_name") or "")
        if parse_version(tag) <= parse_version(APP_VERSION):
            return {"current": True, "version": APP_VERSION}
        found = {a.get("name"): a for a in r.get("assets", [])}
        base = f"https://github.com/{UPDATE_REPO}/releases/download/"
        exe = found.get(UPDATE_ASSET) or {}
        exe_url = exe.get("browser_download_url")
        digest = str(exe.get("digest") or "")  # GitHub calculates this for every uploaded file
        sha = digest[7:].lower() if digest.startswith("sha256:") else None
        sha_url = (found.get(UPDATE_ASSET + ".sha256") or {}).get("browser_download_url")
        if not (exe_url and exe_url.startswith(base) and (sha or (sha_url and sha_url.startswith(base)))):
            return {"error": "This release is missing its files."} if manual else {}
        priority, why, notes = parse_release_notes(r.get("body"))
        self._update = {"version": tag.lstrip("vV"), "url": exe_url, "sha": sha, "sha_url": sha_url}
        return {"available": True, "version": self._update["version"], "priority": priority, "why": why, "notes": notes}

    def install_update(self, look=None):
        """Download the new .exe, check its checksum, then hand over to the update window (a separate process)."""
        info = getattr(self, "_update", None)
        if not info:
            return {"error": "Check for updates first."}
        if not getattr(sys, "frozen", False):
            return {"error": "Updating works in the built .exe."}
        exe = Path(sys.executable)
        new = exe.with_name(exe.stem + ".new.exe")
        try:
            expected = info["sha"] or http_get(info["sha_url"], timeout=15).text.split()[0].strip().lower()
            digest = hashlib.sha256()
            with requests.get(info["url"], headers=HEADERS, timeout=30, stream=True) as r:
                r.raise_for_status()
                total = int(r.headers.get("Content-Length") or 0)
                done, last = 0, -1
                with open(new, "wb") as f:
                    for chunk in r.iter_content(1 << 16):
                        f.write(chunk)
                        digest.update(chunk)
                        done += len(chunk)
                        pct = int(done * 100 / total) if total else -1
                        if pct != last:
                            last = pct
                            self._push("update_progress", {"stage": "download", "pct": pct})
            self._push("update_progress", {"stage": "verify", "pct": 100})
            if digest.hexdigest() != expected:
                new.unlink(missing_ok=True)
                return {"error": "The download didn't match its checksum, so it was discarded."}
            return self._launch_updater(exe, new, look or {})
        except Exception as e:
            try:
                new.unlink(missing_ok=True)
            except Exception:
                pass
            return {"error": f"Update failed: {e}"}

    def _launch_updater(self, exe, new, look):
        """Start the update window in its own process (from a temporary copy of the .exe, so the real one can be replaced),
        and close this app once that window is showing."""
        import shutil, subprocess, tempfile
        tmp = Path(tempfile.gettempdir())
        for old in tmp.glob("ANY-PRESENCE-updater-*.exe"):
            try:
                old.unlink()
            except OSError:
                pass
        copy = tmp / f"ANY-PRESENCE-updater-{os.getpid()}.exe"
        shutil.copy2(exe, copy)
        k = _kernel32()
        ev = k.CreateEventW(None, True, False, UPDATER_EVENT)
        args = [str(copy), "--updater", f"--exe={exe}", f"--new={new}", f"--pid={os.getpid()}"]
        try:
            args += [f"--cx={int(self._window.x + self._window.width / 2)}", f"--cy={int(self._window.y + self._window.height / 2)}"]
        except Exception:
            pass
        for key in ("frame", "border", "text", "soft", "accent", "onaccent"):
            if isinstance(look, dict) and isinstance(look.get(key), str):
                args.append(f"--{key}={look[key].strip()}")
        self._updating = True
        try:
            proc = subprocess.Popen(args, cwd=str(tmp), env=clean_env(), close_fds=True, creationflags=0x00000008 | 0x00000200,
                                    stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except Exception as e:
            self._updating = False
            k.CloseHandle(ev)
            new.unlink(missing_ok=True)
            return {"error": f"Couldn't open the update window: {e}"}
        self._push("update_progress", {"stage": "restart", "pct": 100})

        def wait():
            opened = False
            for _ in range(120):  # up to 60 seconds
                if k.WaitForSingleObject(ev, 500) == 0:
                    opened = True
                    break
                if proc.poll() is not None:
                    break
            k.CloseHandle(ev)
            if opened:
                self._quit_app()  # the update window takes it from here
                return
            self._updating = False
            new.unlink(missing_ok=True)
            self._push("update_error", "The update window didn't open. Nothing changed, so you can try again.")

        threading.Thread(target=wait, daemon=True).start()
        return {"ok": True}

    def _update_check_later(self):
        time.sleep(8)
        if self._cfg["check_updates"]:
            info = self.check_update(manual=False)
            if info.get("available"):
                self._push("update_available", info)

    # ---- links
    def open_link(self, url):
        host = urlparse(str(url)).hostname if str(url).startswith("https://") else None
        if url in ("https://discord.com/developers/applications", "https://chromewebstore.google.com/detail/gfoikkdnehlllimnmmjbpbigngoamnlp", "https://api.imgbb.com/", "https://developer.spotify.com/dashboard", "https://ih3l.github.io/ANY-PRESENCE-releases/terms.html") or host in INFO_HOSTS:
            import webbrowser
            webbrowser.open(url)

    # ---- window
    _maxed = False
    _normal_rect = None

    def toggle_maximize(self):
        """Fills the work area of the screen the window is on, or goes back to the normal size."""
        if not self._window or os.name != "nt":
            return False
        try:
            return self._place_window(not self._maxed)
        except Exception:
            return self._maxed

    def drag_restore(self, rx, cy):
        """The maximized title bar was pulled: back to the normal size under the cursor, then the window follows it until the button is released."""
        if not self._window or os.name != "nt" or not self._maxed:
            return self._maxed
        try:
            self._place_window(False, (float(rx), float(cy)))
            threading.Thread(target=self._follow_cursor, daemon=True).start()
        except Exception:
            pass
        return self._maxed

    @staticmethod
    def _win32():
        # own handles: ctypes.windll is shared with the window library, and setting signatures there breaks its calls (it can't move the window anymore)
        import ctypes
        from types import SimpleNamespace
        from ctypes import wintypes as W

        class MONITORINFO(ctypes.Structure):
            _fields_ = [("cbSize", W.DWORD), ("rcMonitor", W.RECT), ("rcWork", W.RECT), ("dwFlags", W.DWORD)]

        class APPBARDATA(ctypes.Structure):
            _fields_ = [("cbSize", W.DWORD), ("hWnd", W.HWND), ("uCallbackMessage", W.UINT), ("uEdge", W.UINT), ("rc", W.RECT), ("lParam", W.LPARAM)]

        u = ctypes.WinDLL("user32", use_last_error=True)
        s = ctypes.WinDLL("shell32", use_last_error=True)
        d = ctypes.WinDLL("dwmapi", use_last_error=True)
        P, i = ctypes.POINTER, ctypes.c_int
        u.FindWindowW.argtypes, u.FindWindowW.restype = [W.LPCWSTR, W.LPCWSTR], W.HWND
        u.GetWindowRect.argtypes = [W.HWND, P(W.RECT)]
        u.GetClientRect.argtypes = [W.HWND, P(W.RECT)]
        u.ClientToScreen.argtypes = [W.HWND, P(W.POINT)]
        u.GetCursorPos.argtypes = [P(W.POINT)]
        u.MonitorFromWindow.argtypes, u.MonitorFromWindow.restype = [W.HWND, W.DWORD], W.HANDLE
        u.GetMonitorInfoW.argtypes = [W.HANDLE, P(MONITORINFO)]
        u.SetWindowPos.argtypes = [W.HWND, W.HWND, i, i, i, i, W.UINT]
        u.GetAsyncKeyState.argtypes, u.GetAsyncKeyState.restype = [i], ctypes.c_short
        u.GetSystemMetrics.argtypes = [i]
        u.GetDpiForWindow.argtypes, u.GetDpiForWindow.restype = [W.HWND], W.UINT
        s.SHAppBarMessage.argtypes, s.SHAppBarMessage.restype = [W.DWORD, P(APPBARDATA)], ctypes.c_size_t
        d.DwmGetWindowAttribute.argtypes = [W.HWND, W.DWORD, ctypes.c_void_p, W.DWORD]
        return SimpleNamespace(u=u, s=s, d=d, W=W, ct=ctypes, MONITORINFO=MONITORINFO, APPBARDATA=APPBARDATA,
                               hwnd=u.FindWindowW(None, APP_NAME))

    @staticmethod
    def _visible(w):
        """The part of the window that is actually on screen: the client area without any invisible frame."""
        ct, W = w.ct, w.W
        c, p, f = W.RECT(), W.POINT(0, 0), W.RECT()
        w.u.GetClientRect(w.hwnd, ct.byref(c))
        w.u.ClientToScreen(w.hwnd, ct.byref(p))
        box = [p.x, p.y, p.x + c.right, p.y + c.bottom]
        if w.d.DwmGetWindowAttribute(w.hwnd, 9, ct.byref(f), ct.sizeof(f)) == 0:  # DWMWA_EXTENDED_FRAME_BOUNDS
            box = [max(box[0], f.left), max(box[1], f.top), min(box[2], f.right), min(box[3], f.bottom)]
        return box

    @staticmethod
    def _work_area(w):
        """The screen area to fill: the work area, plus 2 px left free along an auto-hide taskbar so that it still comes up when the mouse touches that edge."""
        ct = w.ct
        mi = w.MONITORINFO()
        mi.cbSize = ct.sizeof(mi)
        w.u.GetMonitorInfoW(w.u.MonitorFromWindow(w.hwnd, 2), ct.byref(mi))
        box = [mi.rcWork.left, mi.rcWork.top, mi.rcWork.right, mi.rcWork.bottom]
        for edge in range(4):  # ABE_LEFT, TOP, RIGHT, BOTTOM
            ab = w.APPBARDATA()
            ab.cbSize, ab.uEdge, ab.rc = ct.sizeof(ab), edge, mi.rcMonitor
            if w.s.SHAppBarMessage(0xB, ct.byref(ab)):  # ABM_GETAUTOHIDEBAREX
                box[edge] += 2 if edge < 2 else -2
        return box

    def _place_window(self, maximize, grab=None):
        w = self._win32()
        if not w.hwnd:
            return self._maxed
        ct, W = w.ct, w.W
        if maximize:
            if not self._maxed:
                r = W.RECT()
                w.u.GetWindowRect(w.hwnd, ct.byref(r))
                self._normal_rect = (r.left, r.top, r.right - r.left, r.bottom - r.top)
            L, T, R, B = self._work_area(w)
            x, y, cw, ch = L, T, R - L, B - T
            for _ in range(3):  # the frame can leave a few pixels on the sides: grow the window by whatever is missing
                w.u.SetWindowPos(w.hwnd, None, x, y, cw, ch, 0x0004 | 0x0010)  # keep the z-order, don't take focus
                vl, vt, vr, vb = self._visible(w)
                dl, dt, dr, db = vl - L, vt - T, R - vr, B - vb
                if not (dl or dt or dr or db) or max(abs(dl), abs(dt), abs(dr), abs(db)) > 64:
                    break
                x, y, cw, ch = x - dl, y - dt, cw + dl + dr, ch + dt + db
            self._maxed = True
            return True
        if not self._normal_rect:
            return self._maxed
        x, y, cw, ch = self._normal_rect
        if grab:  # keep the cursor at the same spot of the title bar
            L, T, R, B = self._work_area(w)
            p = W.POINT()
            w.u.GetCursorPos(ct.byref(p))
            try:
                scale = (w.u.GetDpiForWindow(w.hwnd) or 96) / 96
            except Exception:
                scale = 1.0
            x = max(L, min(p.x - int(grab[0] * cw), R - cw))
            y = max(T, p.y - int(grab[1] * scale))
        w.u.SetWindowPos(w.hwnd, None, x, y, cw, ch, 0x0004 | 0x0010)
        self._maxed = False
        return False

    def _follow_cursor(self):
        w = self._win32()
        if not w.hwnd:
            return
        ct, W = w.ct, w.W
        key = 0x02 if w.u.GetSystemMetrics(23) else 0x01  # the physical button that is the primary one (SM_SWAPBUTTON)
        p, r = W.POINT(), W.RECT()
        w.u.GetCursorPos(ct.byref(p))
        w.u.GetWindowRect(w.hwnd, ct.byref(r))
        ox, oy = p.x - r.left, p.y - r.top
        end = time.monotonic() + 120
        while w.u.GetAsyncKeyState(key) & 0x8000 and time.monotonic() < end:
            w.u.GetCursorPos(ct.byref(p))
            w.u.SetWindowPos(w.hwnd, None, p.x - ox, p.y - oy, 0, 0, 0x0001 | 0x0004 | 0x0010)  # move only
            time.sleep(0.008)

    def minimize(self):
        if self._window:
            self._push("window_visibility", False)
            self._window.minimize()

    def close(self):
        if self._updating:  # the update window stays up until the updater has opened
            return
        if self._cfg["close_action"] == "background" and pystray is not None and self._window:
            self._hide_to_tray()
        else:
            self._quit_app()

    def _hide_to_tray(self):
        if pystray is None:
            self.minimize()
            return
        try:
            self._start_tray()
            self._push("window_visibility", False)
            self._window.hide()
            self._window_visible = False
            self._memory_idle_since = None
            self._tray_trim_done = False
            self._tray_caches_released = False
            self._tray_gc_pending = False
            self._tray_trim_due = time.monotonic() + 4.0
        except Exception:
            self._stop_tray()
            self.minimize()

    def _show_window(self):
        self._stop_tray()
        self._tray_trim_due = 0.0
        self._tray_gc_pending = False
        if self._window:
            try:
                self._window.show()
                self._window.restore()
                self._window_visible = True
                self._last_user_activity = time.monotonic()
                self._memory_idle_since = None
                self._push("window_visibility", True)
            except Exception:
                pass

    def _start_tray(self):
        if self._tray is not None:
            return
        menu = pystray.Menu(
            pystray.MenuItem("Open ANY-PRESENCE", lambda icon, item: self._show_window(), default=True),
            pystray.MenuItem(
                lambda item: f"Presence: {self._current_title}" if self._running and self._current_title else "Presence: off",
                None, enabled=False),
            pystray.MenuItem("Stop presence", lambda icon, item: self._tray_stop(), enabled=lambda item: self._running),
            pystray.Menu.SEPARATOR,
            pystray.MenuItem("Quit", lambda icon, item: self._quit_app()),
        )
        self._tray = pystray.Icon(APP_NAME, make_app_icon(), APP_NAME, menu)
        self._tray.run_detached()

    def _tray_stop(self):
        self.stop()
        self._push("stopped", "Presence stopped.")

    def _stop_tray(self):
        if self._tray is not None:
            try:
                self._tray.stop()
            except Exception:
                pass
            self._tray = None

    def _refresh_tray(self):
        if self._tray is not None:
            try:
                self._tray.update_menu()
            except Exception:
                pass

    def _quit_app(self):
        self._toast_stop.set()
        self._toast_wake.set()
        self._toast_clear()
        save_config(self._cfg)
        self._stop_ext()
        self._stop_spotify()
        self.stop(quiet=True, by_user=False)
        self._stop_tray()
        if self._window:
            self._window.destroy()

    # ---- icon hosting (ImgBB)
    def _host_png(self, png, cache_key=None):
        key = self._cfg.get("imgbb_key", "")
        if not key:
            raise RuntimeError(NEED_KEY)
        cache = self._cfg["icon_cache"]
        ck = cache_key or "h:" + hashlib.sha256(png).hexdigest()
        if ck in cache:
            return cache[ck]
        url = imgbb_upload(png, key)
        cache[ck] = url
        while len(cache) > 400:
            cache.pop(next(iter(cache)))
        save_config(self._cfg)
        return url

    @staticmethod
    def _needs_hosting(url):
        host = urlparse(url).netloc.lower().split(":")[0]
        if url.lower().split("?")[0].endswith(".gif"):  # keep animated pictures as they are
            return False
        return not any(host == h or host.endswith("." + h) for h in SAFE_HOSTS)

    def _prepare(self, p):
        """The payload with its icon ready for Discord: own images and program icons get hosted."""
        p = dict(p)
        p["layout"], p["loop"] = clean_layouts(p.get("layout")), bool(p.get("loop"))
        icon, exe = p.get("icon"), p.pop("exe", None)
        src, crop = p.pop("icon_src", None), p.pop("icon_crop", None)
        p["discord"] = clean_discord_id(p.get("discord"))
        if p["discord"]:  # Discord shows its own picture: nothing to host
            return p
        has_key = bool(self._cfg.get("imgbb_key"))
        if icon and icon.startswith("data:"):  # an image the person added
            img = load_source(icon)
            p["icon"] = self._host_png(to_png(render_crop(img, crop_square(img.size, CENTER), 0, ICON_SIZE)))
        elif icon and has_key and src and isinstance(crop, dict) and not urlparse(icon).netloc.endswith("ibb.co"):
            # a crop made without hosting (or before the key was added): draw it again from the original and host it
            ck = "c:" + src + "|" + json.dumps(crop, sort_keys=True)
            try:
                if ck in self._cfg["icon_cache"]:
                    p["icon"] = self._cfg["icon_cache"][ck]
                else:
                    img = load_source(src)
                    view = {"x": float(crop["x"]), "y": float(crop["y"]), "zoom": float(crop["zoom"]), "rot": int(crop["rot"]) % 360}
                    p["icon"] = self._host_png(to_png(render_crop(img, crop_square(img.size, view), view["rot"], ICON_SIZE)), ck)
            except Exception:
                pass  # keeps the link it already has
        elif icon and has_key and self._needs_hosting(icon):
            ck = "u:" + icon
            try:
                if ck in self._cfg["icon_cache"]:
                    p["icon"] = self._cfg["icon_cache"][ck]
                else:
                    img = load_source(icon)
                    p["icon"] = self._host_png(to_png(render_crop(img, crop_square(img.size, CENTER), 0, ICON_SIZE)), ck)
            except Exception:
                pass  # can't be re-hosted: Discord gets the original link
        elif not icon and exe and has_key:  # no picture chosen: use the program's own icon
            try:
                img = extract_icon(exe, 256)
                if img:
                    p["icon"] = self._host_png(to_png(img))
            except Exception:
                pass
        return p

    # ---- recent games
    def _record_recent(self, p, orig, touch=True, add=False):
        proc = str(orig.get("proc") or "").strip()
        if not proc:  # only games with a program chosen: that's how the list knows they're running
            return False
        launch = orig.get("launch") or (str(orig.get("exe") or "") or None)
        title = str(p.get("title") or "").strip()
        icon = p.get("icon")
        if icon and str(icon).startswith("data:"):
            icon = None
        old = self._find_recent(proc)
        key = old["key"] if old else (proc or str(launch or "") or title).lower()  # a game keeps the key it already has
        old_ref = (old or {}).get("ref")
        ref = clean_ref(orig.get("ref")) or clean_ref(p.get("ref")) or old_ref
        entry = {"key": key, "title": title, "icon": icon, "extra": p.get("extra") or None, "ref": ref,
                 "buttons": clean_buttons(p.get("buttons")), "banner": str(p.get("banner") or "") or None, "proc": proc or None,
                 "discord": clean_discord_id(p.get("discord")), "follow": bool(p.get("follow")), "media": bool(p.get("media")),
                 "layout": clean_layouts(p.get("layout")), "exe": str(orig.get("exe") or "") or None, "launch": launch, "last": int(time.time())}
        entry["added"] = int((old or {}).get("added") or time.time())  # when it first got into My Games
        if old and old.get("ref_pinned") and old.get("ref"):  # a page the person chose by hand stays
            entry["ref"], entry["ref_pinned"] = old["ref"], True
        # total seconds the program has been seen running: remembered even if the game was removed before
        entry["played"] = max((old or {}).get("played", 0), self._cfg["playtime"].get(proc.lower(), 0))
        if old and old.get("banner_view") and entry["banner"] == old.get("banner"):  # so does how it was adjusted
            entry["banner_view"] = old["banner_view"]
        if old and old.get("banner_custom"):  # a banner the person chose stays
            entry["banner"], entry["banner_custom"] = old.get("banner"), True
        if add:  # added by hand, never played: goes right after the game to continue, which stays on top C_C
            if old:
                return False
            entry["last"] = 0
            self._cfg["recent"].insert(min(1, len(self._cfg["recent"])), entry)
        elif touch:
            rest = [r for r in self._cfg["recent"] if r["key"] != key]
            self._cfg["recent"] = [entry] + rest
        else:  # an edit: refresh the entry where it is, only if it's already there
            for i, old in enumerate(self._cfg["recent"]):
                if old["key"] == key:
                    entry["last"] = old.get("last", entry["last"])
                    entry["launch"] = entry["launch"] or old.get("launch")
                    entry["exe"] = entry["exe"] or old.get("exe")
                    self._cfg["recent"][i] = entry
                    break
            else:
                return False
        save_config(self._cfg)
        self._push("recent", self._cfg["recent"])
        return True

    def _find_recent(self, proc):
        """The My Games entry of this program (by its full path, or by its file name for older games saved without one)."""
        p = str(proc or "").strip().lower()
        return next((r for r in self._cfg["recent"] if p and ((r.get("proc") or "").lower() == p or r["key"] == p)), None)

    def add_recent(self, payload):
        """Puts the game being edited into My Games without starting it."""
        title = str(payload.get("title") or "").strip()
        if not title:
            return {"error": "Pick a result or a program first."}
        if not str(payload.get("proc") or "").strip():
            return {"error": "Choose the running program first."}
        p = {k: payload.get(k) for k in ("title", "icon", "extra", "buttons", "banner", "ref", "discord", "follow", "media", "layout")}
        if self._find_recent(payload.get("proc")):  # already there: save the changes where it is
            if str(p.get("icon") or "").startswith("data:"):
                try:
                    p["icon"] = self._prepare({"icon": p["icon"]})["icon"]
                except Exception:
                    p["icon"] = None
            self._record_recent(p, payload, touch=False)
            return {"added": False, "recent": self._cfg["recent"]}
        added = self._record_recent(p, payload, add=True)
        return {"added": added, "recent": self._cfg["recent"]}

    @staticmethod
    def _banner_urls(recent):
        urls = []
        for e in recent:
            b = e.get("banner")
            if not b:
                m = re.fullmatch(r"steam:(\d+)", str(e.get("launch") or ""))
                b = f"https://cdn.cloudflare.steamstatic.com/steam/apps/{m.group(1)}/header.jpg" if m else None
            if isinstance(b, str) and b.startswith("https://") and b not in urls:
                urls.append(b)
        return urls

    def banner_images(self, urls):
        """The banners already kept on disk, as pictures the page can show at once. The rest are fetched in the background."""
        out, missing = {}, []
        for u in [u for u in (urls or []) if isinstance(u, str) and u.startswith("https://")][:100]:
            path = banner_file(u)
            try:
                out[u] = banner_data(path)
            except OSError:
                missing.append(u)
        if missing:
            self._queue_banners(missing, front=True)  # the page wants these now
        return out

    def _queue_banners(self, urls, front=False):
        with self._bn_lock:
            for u in reversed(urls) if front else urls:
                if u in self._bn_todo:
                    if front:  # already waiting: move it up
                        self._bn_todo.remove(u)
                        self._bn_todo.insert(0, u)
                    continue
                if time.time() - self._bn_tried.get(u, 0) < 600:  # failed a moment ago 0_0
                    continue
                self._bn_tried[u] = time.time()
                self._bn_todo.insert(0, u) if front else self._bn_todo.append(u)
            while len(self._bn_tried) > 256:
                self._bn_tried.pop(next(iter(self._bn_tried)), None)
            if self._bn_todo and not self._bn_worker:
                self._bn_worker = True
                threading.Thread(target=self._banner_loop, daemon=True).start()

    def _banner_loop(self):
        while True:
            with self._bn_lock:
                if not self._bn_todo:
                    self._bn_worker = False
                    return
                u = self._bn_todo.pop(0)
            try:
                self._push("banner_ready", {"url": u, "data": banner_data(fetch_banner(u))})
            except Exception:
                pass

    def _warm_banners(self):
        """At start-up: keep a copy of every Recent banner, and drop copies nobody uses any more."""
        urls = self._banner_urls(self._cfg["recent"])
        try:
            keep = {banner_file(u).name for u in urls}
            for f in BANNER_DIR.glob("*"):
                if f.name not in keep:
                    f.unlink(missing_ok=True)
        except OSError:
            pass
        self._queue_banners([u for u in urls if not banner_file(u).exists()])

    def game_info(self, key):
        """Everything a store knows about a game in My Games, for the info window."""
        e = next((r for r in self._cfg["recent"] if r["key"] == key), None)
        if not e:
            return {"error": "That game isn't in the list any more."}
        try:
            ref = ref_from_entry(e)
            if not ref:
                ref = find_ref(e["title"], self._cfg["nsfw"])
                if ref and ref["s"] != "dlsite":  # remembered, so the next click is quick (a DLsite guess is too shaky to keep)
                    e["ref"] = ref
                    save_config(self._cfg)
            return self._load_info(ref, e["title"])
        except requests.exceptions.RequestException:
            return {"error": "Couldn't reach the store. Check your connection and try again."}
        except Exception as ex:
            return {"error": f"Couldn't load the info: {ex}"}

    def set_game_ref(self, key, url):
        """The person says which store page a game really is, by pasting its link. Returns that page's info."""
        e = next((r for r in self._cfg["recent"] if r["key"] == key), None)
        if not e:
            return {"error": "That game isn't in the list any more."}
        ref = ref_from_url(str(url or "").strip()[:400])
        if not ref:
            return {"error": "That isn't a link to a Steam, GOG, DLsite, VNDB or App Store game."}
        try:
            info = self._load_info(ref, e["title"])
        except Exception:
            return {"error": "Couldn't open that page. Check the link and your connection."}
        if info.get("none") or info.get("error"):
            return {"error": "Couldn't read that page. Check the link."}
        e["ref"], e["ref_pinned"] = ref, True
        save_config(self._cfg)
        return info

    def game_info_ref(self, ref, title):
        """The same info window for a search result (a game that isn't in My Games)."""
        title = str(title or "").strip()[:200]
        try:
            return self._load_info(clean_ref(ref) or find_ref(title, self._cfg["nsfw"]), title)
        except requests.exceptions.RequestException:
            return {"error": "Couldn't reach the store. Check your connection and try again."}
        except Exception as ex:
            return {"error": f"Couldn't load the info: {ex}"}

    def _load_info(self, ref, title):
        if not ref:
            return {"none": True, "title": title}
        nsfw = self._cfg["nsfw"]
        ck = (ref["s"], ref["id"], ref.get("site"), nsfw)
        hit = self._info_cache.get(ck)
        if hit and time.time() - hit[0] < dv("info_cache_min", 60) * 60:
            self._info_cache.pop(ck, None)
            self._info_cache[ck] = hit  # LRU: recently opened game info stays cached
            return hit[1]
        if hit:
            self._info_cache.pop(ck, None)
        info = INFO_LOADERS[ref["s"]](ref, nsfw, title)
        if not info:
            return {"none": True, "title": title}
        partial = info.pop("partial", False)
        info["ref"] = ref
        if not partial:
            self._info_cache.pop(ck, None)
            self._info_cache[ck] = (time.time(), info)
            while len(self._info_cache) > dv("info_cache_max", 16):
                self._info_cache.pop(next(iter(self._info_cache)), None)
        return info

    def banner_options(self, key):
        """Banner candidates for a recent game. Each store's pictures are pushed as soon as they are found."""
        e = next((r for r in self._cfg["recent"] if r["key"] == key), None)
        if not e:
            return {"options": [], "done": True}
        ref = ref_from_entry(e)
        ck = f"{key}|{e['title']}|{self._cfg['nsfw']}|{(ref or {}).get('s')}{(ref or {}).get('id')}"
        cached = self._banner_cache.get(ck)
        if cached is not None:
            return {"options": cached, "done": True}
        if ck not in self._banner_running:  # a lookup for this game is already on its way
            self._banner_running.add(ck)
            threading.Thread(target=self._banner_worker, args=(key, ck, e["title"], e.get("launch"), self._cfg["nsfw"], ref),
                             daemon=True).start()
        return {"options": [], "done": False}

    def _banner_worker(self, key, ck, title, launch, nsfw, ref=None):
        got, seen, lock = [], set(), threading.Lock()

        def run(job):
            label, fn = job
            try:
                urls = fn()
            except Exception:
                urls = []
            with lock:
                fresh = [{"url": u, "source": label} for u in urls if u and u not in seen]
                seen.update(o["url"] for o in fresh)
                got.extend(fresh)
            self._push("banner_options", {"key": key, "options": fresh, "done": False})

        with ThreadPoolExecutor(max_workers=3) as ex:
            list(ex.map(run, banner_sources(title, launch, nsfw, ref)))
        self._banner_cache[ck] = got
        self._banner_running.discard(ck)
        while len(self._banner_cache) > 30:
            self._banner_cache.pop(next(iter(self._banner_cache)))
        self._push("banner_options", {"key": key, "options": [], "done": True})

    def set_banner(self, key, banner):
        """A banner picked or uploaded for a recent game (None goes back to the automatic one)."""
        banner = banner or None
        if banner is not None and not (isinstance(banner, str) and len(banner) < 600000
                                       and banner.startswith(("https://", "data:image/"))):
            return {"error": "That picture can't be used."}
        for e in self._cfg["recent"]:
            if e["key"] == key:
                e["banner"], e["banner_custom"] = banner, bool(banner)
                e.pop("banner_view", None)  # a new picture starts centered
                proc = (e.get("proc") or "").lower()
                for a in self._cfg["apps"]:
                    if proc and a["proc"].lower() == proc:
                        a["banner"] = banner
        save_config(self._cfg)
        return {"recent": self._cfg["recent"]}

    def set_banner_view(self, key, view):
        """How a game's banner is framed: the point at the middle ({x, y} as fractions of the picture) and the zoom. None resets it."""
        clean = None
        if isinstance(view, dict):
            try:
                x, y, zoom = (float(view[k]) for k in ("x", "y", "zoom"))
            except (KeyError, TypeError, ValueError):
                return {"error": "That framing can't be used."}
            if not all(v == v and abs(v) < 1e6 for v in (x, y, zoom)):  # not a number (nan, inf)
                return {"error": "That framing can't be used."}
            zoom = min(4.0, max(1.0, zoom))
            if zoom > 1.001 or abs(x - .5) > .001 or abs(y - .5) > .001:
                clean = {"x": round(min(1.0, max(0.0, x)), 4), "y": round(min(1.0, max(0.0, y)), 4), "zoom": round(zoom, 3)}
        for e in self._cfg["recent"]:
            if e["key"] == key:
                if clean:
                    e["banner_view"] = clean
                else:
                    e.pop("banner_view", None)
        save_config(self._cfg)
        return {"recent": self._cfg["recent"]}

    def rename_recent(self, key, title):
        """Gives a game in My Games another title (a saved app of the same program follows)."""
        title = " ".join(str(title or "").split())[:100]
        if not title:
            return {"error": "The title can't be empty."}
        for e in self._cfg["recent"]:
            if e["key"] == key:
                e["title"] = title
                proc = (e.get("proc") or "").lower()
                for a in self._cfg["apps"]:
                    if proc and a["proc"].lower() == proc:
                        a["title"] = title
        save_config(self._cfg)
        return {"recent": self._cfg["recent"]}

    def remove_recent(self, key):
        for r in self._cfg["recent"]:  # the hours stay: they come back if the game is played again
            if r["key"] == key and r.get("proc") and r.get("played"):
                self._cfg["playtime"][r["proc"].lower()] = max(r["played"], self._cfg["playtime"].get(r["proc"].lower(), 0))
        self._cfg["recent"] = [r for r in self._cfg["recent"] if r["key"] != key]
        save_config(self._cfg)
        return self._cfg["recent"]

    @staticmethod
    def _launch(spec):
        """Starts a game from a recent entry: a Steam game by its id, or a program by its path."""
        spec = str(spec or "")
        try:
            if spec.startswith("steam:") and spec[6:].isdigit():
                os.startfile(f"steam://rungameid/{spec[6:]}")
                return None
            path = Path(spec)
            if path.suffix.lower() != ".exe" or not path.is_file():
                return "Can't find that program any more."
            import subprocess
            subprocess.Popen([str(path)], cwd=str(path.parent), env=clean_env(), close_fds=True)
            return None
        except Exception as e:
            return f"Couldn't start it: {e}"

    @staticmethod
    def _game_started(proc):
        """When the program really started (so the timer shows how long it has been open), or None."""
        if not proc:
            return None
        times = []
        name, full = prog_name(proc).lower(), str(proc).lower()
        try:
            for p in psutil.process_iter(["name"]):
                if (p.info["name"] or "").lower() == name:
                    try:
                        if name != full and (p.exe() or "").lower() != full:  # same file name, another game
                            continue
                        times.append(p.create_time())
                    except Exception:
                        pass
        except Exception:
            return None
        return int(min(times)) if times else None

    def _promote(self, proc):
        """Puts the game with this program at the top of Recent: that's the one to continue."""
        p = str(proc or "").lower()
        recent = self._cfg["recent"]
        i = next((n for n, r in enumerate(recent) if p and (r.get("proc") or "").lower() == p), None)
        if i in (None, 0):
            return
        recent[i]["last"] = int(time.time())
        recent.insert(0, recent.pop(i))
        save_config(self._cfg)
        self._push("recent", recent)

    def _track_playtime(self):
        """Adds the time since the last check to every recent game whose program is running."""
        now, last = time.time(), self._pt_last
        self._pt_last = now
        if not self._cfg["recent"] or not last:
            return
        dt = min(now - last, 30)  # a sleeping computer doesn't count as playing
        names = self._running_names()
        changed = False
        open_now = set()
        for r in self._cfg["recent"]:
            if r.get("proc") and r["proc"].lower() in names:
                r["played"] = r.get("played", 0) + dt
                self._cfg["playtime"][r["proc"].lower()] = r["played"]
                open_now.add(r["key"])
                changed = True
        before = self._pt_open or set()
        closed, opened = before - open_now, open_now - before
        self._pt_open = open_now
        if closed or opened:
            # the page learns which games are running right away, even if it was asleep in the tray
            self._push("running", sorted(open_now))
            # a game that just opened or closed becomes the one to continue (the newest on top)
            now_i = int(now)
            by_key = {r["key"]: r for r in self._cfg["recent"]}
            moved = (closed | opened) & set(by_key)  # a game removed meanwhile is skipped

            def when(k):
                if k in opened:
                    return self._game_started(by_key[k].get("proc")) or now_i
                return now_i
            order = sorted(moved, key=when, reverse=True)
            for k in order:
                by_key[k]["last"] = now_i
            self._cfg["recent"] = [by_key[k] for k in order] + [r for r in self._cfg["recent"] if r["key"] not in moved]
            save_config(self._cfg)
            self._pt_saved = now
            self._push("recent", self._cfg["recent"])
            shown = (self._auto_entry or {}).get("proc") or self._game_proc
            if self._running and shown and shown.lower() in names:  # a game that's still open and on Discord stays on top
                self._promote(shown)
            return
        if changed and now - self._pt_saved > 60:
            self._pt_saved = now
            save_config(self._cfg)

    def _path_procs(self):
        """File names (lower-case) of the tracked programs that are known by their full path."""
        cfg, out = self._cfg, set()
        for e in list(cfg["recent"]) + list(cfg["apps"]):
            out.add(str(e.get("proc") or ""))
        out |= {str(self._game_proc or "")} | set(self._detect_done)
        return {prog_name(x).lower() for x in out if x and x != prog_name(x)}

    def _running_names(self, fresh=False):
        """Lower-case names of the running programs. Several checks need them every few seconds, so one scan is shared."""
        now = time.time()
        if not fresh and self._names_cache and now - self._names_cache[0] < 2:
            return self._names_cache[1]
        names, paths = set(), self._path_procs()
        try:
            for p in psutil.process_iter(["name"]):
                n = (p.info["name"] or "").lower()
                names.add(n)
                if n in paths:  # a program tracked by its full path: its path is looked up only for those
                    try:
                        names.add((p.exe() or "").lower())
                    except Exception:
                        pass
        except Exception:
            names = set()
        self._names_cache = (now, names)
        return names

    def running_recent(self):
        """Keys of the recent games whose program is running right now."""
        names = self._running_names()
        return [r["key"] for r in self._cfg["recent"] if r.get("proc") and r["proc"].lower() in names]

    def play_recent(self, key, launch=True):
        e = next((r for r in self._cfg["recent"] if r["key"] == key), None)
        if not e:
            return {"error": "That game isn't in the list any more."}
        if launch and e.get("launch"):
            if e.get("proc") and e["proc"].lower() in self._running_names(fresh=True):
                return {"error": "It's already running."}
            err = self._launch(e["launch"])
            if err:
                return {"error": err}
        # playing it counts even if Discord isn't open
        self._record_recent({"title": e["title"], "icon": e.get("icon"), "extra": e.get("extra"),
                             "buttons": e.get("buttons"), "banner": e.get("banner"), "discord": e.get("discord"), "follow": e.get("follow"), "media": e.get("media"), "layout": e.get("layout")},
                            {"proc": e.get("proc"), "exe": e.get("exe"), "launch": e.get("launch"), "ref": e.get("ref")})
        if launch and e.get("launch") and not any(a.get("enabled", True) and (a.get("proc") or "").lower() == (e.get("proc") or "").lower()
                                                  for a in self._cfg["apps"]):
            # Play only launches a game that isn't a saved app: its presence is for saved apps (or for Start)
            return {"launched": True, "title": e["title"], "recent": self._cfg["recent"]}
        carried, prev = [], None
        if self._running:  # what was showing goes back on the pile, to return to when this game closes
            carried = list(self._stack)
            prev = {"entry": self._auto_entry, "payload": self._last_payload, "game_proc": self._game_proc,
                    "started_at": self._started_at}
        if self._running:
            self.stop(by_user=False)
        payload = {"title": e["title"], "icon": e.get("icon"), "extra": e.get("extra"),
                   "buttons": e.get("buttons"), "banner": e.get("banner"), "exe": e.get("exe"), "proc": e.get("proc"),
                   "launch": e.get("launch"), "ref": e.get("ref"), "discord": e.get("discord"), "follow": e.get("follow"), "media": e.get("media"),
                   "layout": e.get("layout")}
        r = self.start(payload, early_record=False)  # already recorded above
        if r.get("ok"):
            r["title"] = e["title"]
            if prev and prev["payload"] and (prev["game_proc"] or "").lower() != (e.get("proc") or "").lower():
                carried.append(prev)
            self._stack = carried
        elif r.get("error") not in ("no_title",) and not self._discord_open():
            # Discord isn't open: the presence starts by itself as soon as it is
            self._pending = {"payload": payload, "proc": e.get("proc"), "since": time.time(), "retry_at": 0.0}
            r = {"waiting": True, "title": e["title"]}
        r["recent"] = self._cfg["recent"]  # the page shows the new order without waiting for anything else
        return r

    def _discord_open(self):
        return any("discord" in n.lower() for n in self._running_names())   
     
    def _check_pending(self):
        """Starts a presence that was waiting for Discord, once Discord is open."""
        p = self._pending
        if not p:
            return
        if self._running or self._starting:  # something else already has the presence
            self._pending = None
            return
        now = time.time()
        names = self._running_names()
        game_gone = p["proc"] and p["proc"].lower() not in names and now - p["since"] > 120
        if game_gone or now - p["since"] > 6 * 3600:  # the game closed (or it was forgotten...): nothing to show
            self._pending = None
            self._push("info", "The game closed before Discord opened. Nothing to show.")
            return
        if now < p["retry_at"] or not any(n.startswith(DISCORD_CLIENTS) for n in names):
            return
        r = self.start(dict(p["payload"]), early_record=False)
        if r.get("ok"):
            self._pending = None
            self._push("pending_started", self._view(p["payload"], r["started_at"], p["payload"]))
        elif r.get("error") in ("no_title",):
            self._pending = None
        else:
            p["retry_at"] = time.time() + 8  # Discord is still loading: try again shortly
            self._pending = p

    def get_recent(self):
        return self._cfg["recent"]

    def discord_match(self, title, proc=None):
        """The game Discord itself knows under this title or program, or None (also when its list can't be loaded)."""
        try:
            return discord_game_match(str(title or ""), prog_name(proc) or None)
        except Exception:
            return None

    # ---- saved apps
    def save_app(self, entry):
        proc = str(entry.get("proc") or "").strip()
        title = str(entry.get("title") or "").strip()
        if not proc or not title:
            return {"error": "Nothing to save."}
        icon = entry.get("icon") or None
        if icon:
            try:
                icon = self._prepare({"icon": icon, "icon_src": entry.get("icon_src"), "icon_crop": entry.get("icon_crop")})["icon"]
            except Exception as e:
                return {"error": str(e)}
        new = {"proc": proc, "exe": str(entry.get("exe") or ""), "title": title, "icon": icon,
               "extra": entry.get("extra") or None, "buttons": clean_buttons(entry.get("buttons")), "banner": str(entry.get("banner") or "") or None,
               "ref": clean_ref(entry.get("ref")), "discord": clean_discord_id(entry.get("discord")), "follow": bool(entry.get("follow")), "media": bool(entry.get("media")), "layout": clean_layouts(entry.get("layout")), "enabled": True}
        if entry.get("icon_src") and isinstance(entry.get("icon_crop"), dict):  # keep the crop so it can be adjusted later
            new["icon_src"] = entry["icon_src"]
            new["icon_crop"] = entry["icon_crop"]
        apps, verb = self._cfg["apps"], "Saved"
        for i, old in enumerate(apps):
            if old["proc"].lower() == proc.lower():  # same program -> update it
                new["enabled"] = old.get("enabled", True)
                apps[i] = new
                verb = "Updated"
                break
        else:
            apps.append(new)
        save_config(self._cfg)  # a saved app and its My Games entry are separate: saving one leaves the other as it was
        live = (self._auto_entry or {}).get("proc", "").lower() == proc.lower() or (self._game_proc or "").lower() == proc.lower()
        if self._running and live:  # this app's presence is on right now: show the change at once
            try:
                if self._auto_entry is not None:
                    self._auto_entry = new
                self._send(self._prepare({"title": new["title"], "icon": new["icon"], "extra": new["extra"], "proc": proc,
                                          "buttons": new["buttons"], "banner": new.get("banner"), "discord": new.get("discord"),
                                          "follow": new["follow"], "media": new["media"], "layout": new["layout"]}))
            except Exception:
                pass
        return {"verb": verb, "apps": apps}

    def toggle_app(self, proc, enabled):
        for a in self._cfg["apps"]:
            if a["proc"].lower() == str(proc).lower():
                a["enabled"] = bool(enabled)
        save_config(self._cfg)
        return True

    def delete_app(self, proc):
        self._cfg["apps"] = [a for a in self._cfg["apps"] if a["proc"].lower() != str(proc).lower()]
        save_config(self._cfg)
        return self._cfg["apps"]

    # ---- auto-detect: saved apps turn the presence on by themselves
    def _start_background(self):
        if self._cfg["ext_on"]:
            self._start_ext()
        if self._cfg["desktop_spotify"] and not self._start_spotify():
            self._cfg["desktop_spotify"] = False
        threading.Thread(target=self._auto_loop, daemon=True).start()
        threading.Thread(target=self._update_check_later, daemon=True).start()
        threading.Thread(target=self._warm_banners, daemon=True).start()
        threading.Thread(target=self._detect_loop, daemon=True).start()
        threading.Thread(target=self._toast_loop, daemon=True).start()

    def _tray_discord_active(self):
        """Keep Python pages resident while any live Discord presence or Glow capture is active."""
        if self._running or self._starting or self._rpc is not None:
            return True
        music = self._music
        if music is not None:
            try:
                with music._lock:
                    if music._pending or music._want is not None or music._sent is not None or music._rpc is not None:
                        return True
            except Exception:
                return True
        return bool(self._glow._running)

    def _trim_active_presence_memory(self):
        """Page out the Python working set between presence operations, without stopping workers."""
        if (self._starting or self._updating or self._glow._running
                or time.monotonic() < self._memory_busy_until):
            return False
        if process_self_rss() <= 25 * 1024 * 1024:
            return False

        # Hold the detection/toast state guards so new store lookups or a toast window
        # cannot begin halfway through the short trim operation.
        detect_locked = toast_locked = music_locked = rpc_locked = False
        music = self._music
        try:
            detect_locked = self._detect_state_lock.acquire(blocking=False)
            if not detect_locked or self._detect_active:
                return False
            toast_locked = self._toast_lock.acquire(blocking=False)
            if not toast_locked or self._toast is not None or self._toast_opening:
                return False
            # MusicPresence holds this lock while it processes a tick or sends a lyric/RPC
            # update. Never make those time-sensitive paths wait behind memory maintenance.
            if music is not None:
                music_locked = music._lock.acquire(blocking=False)
                if not music_locked:
                    return False
            rpc_locked = self._rpc_operation_lock.acquire(blocking=False)
            if not rpc_locked:
                return False
            if (self._starting or self._updating or self._glow._running
                    or time.monotonic() < self._memory_busy_until):
                return False
            # Recheck after acquiring every guard. This operation targets Python only.
            if process_self_rss() <= 25 * 1024 * 1024:
                return False
            return trim_memory(include_self=True, include_children=False)
        finally:
            if rpc_locked:
                self._rpc_operation_lock.release()
            if music_locked:
                music._lock.release()
            if toast_locked:
                self._toast_lock.release()
            if detect_locked:
                self._detect_state_lock.release()

    def _tray_memory_maintenance(self):
        """Keep tray RAM low both while idle and while a Discord presence is running."""
        now = time.monotonic()
        if not dv("ram_trim", True):
            self._memory_maintenance_due = now + 30.0
            return
        if self._updating:
            self._memory_idle_since = None
            self._memory_maintenance_due = now + 30.0
            self._memory_active_trim_due = now + 15.0
            return
        with self._toast_lock:
            toast_active = self._toast is not None
            toast_opening = self._toast_opening
        with self._detect_state_lock:
            detection_active = self._detect_active
        if toast_active or toast_opening or detection_active:
            # Don't EmptyWorkingSet while store requests are in flight or while a
            # notification's WebView renderer is being created/positioned.
            self._memory_idle_since = None
            self._memory_maintenance_due = now + 20.0
            self._memory_active_trim_due = now + 10.0
            return

        discord_active = self._tray_discord_active()
        ui_active = self._window_visible and (now - self._last_user_activity < dv("ui_idle_s", 75))
        # A long search is active user work even if it was launched just before hiding.
        busy_work = now < self._memory_busy_until
        idle = not discord_active and not ui_active and not busy_work
        if not idle:
            self._memory_idle_since = None
            # WebView2 is trimmed only while hidden; trimming a visible renderer would
            # make normal navigation feel sluggish.
            if self._tray is not None and now >= self._memory_maintenance_due:
                trim_webview_memory()
                self._memory_maintenance_due = now + 60.0
            elif self._tray is None:
                self._memory_maintenance_due = now + 90.0

            # Unlike the old policy, a live Discord presence no longer exempts the
            # Python process from reclamation. Once the UI is hidden/unused, reclaim
            # only its resident pages every 20s in the tray (35s when visibly idle), after checking that RPC/lyrics are idle.
            active_work_safe = discord_active and not ui_active and not busy_work and not self._glow._running
            if active_work_safe and now >= self._memory_active_trim_due:
                self._trim_active_presence_memory()
                self._memory_active_trim_due = now + (20.0 if self._tray is not None else 35.0)
            elif not active_work_safe:
                self._memory_active_trim_due = now + 15.0
            return

        if self._memory_idle_since is None:
            self._memory_idle_since = now
            # A presence just ended or the user stopped interacting: reclaim now,
            # rather than waiting out the relaxed active-state interval.
            self._memory_maintenance_due = now
            self._info_cache.clear()
            self._banner_cache.clear()
            self._tray_caches_released = True
            self._tray_gc_pending = True

        if self._tray_gc_pending or now - self._memory_last_gc >= 180.0:
            gc.collect()
            self._memory_last_gc = now
            self._tray_gc_pending = False

        # Idle mode remains more aggressive than active-presence mode.
        interval = 20.0 if self._tray is not None else 35.0
        if now >= self._memory_maintenance_due:
            if process_self_rss() > 24 * 1024 * 1024:
                trim_memory(include_self=True)
            trim_webview_memory(min_rss=20 * 1024 * 1024)
            self._memory_maintenance_due = now + interval

    def _auto_loop(self):
        time.sleep(3)
        while True:
            try:
                self._auto_check()
            except Exception:
                pass
            try:
                self._track_playtime()
            except Exception:
                pass
            try:
                self._check_pending()
            except Exception:
                pass
            try:
                self._tray_memory_maintenance()
            except Exception:
                pass
            time.sleep(dv("watcher_s", 5.0))

    def _auto_check(self):
        apps = [a for a in self._cfg["apps"] if a.get("enabled", True)]
        if not apps and self._auto_entry is None:
            self._auto_known = set()
            return
        running = self._running_names()
        self._auto_dismissed &= running  # a program stopped by hand is re-armed once it has closed
        saved = {a["proc"].lower(): a for a in apps if a["proc"].lower() in running}
        new = [p for p in saved if p not in self._auto_known and p not in self._auto_dismissed]
        self._auto_known = set(saved)

        if self._auto_entry is not None:
            if self._running and self._auto_entry["proc"].lower() not in running:
                self._auto_end(running)  # an auto-started presence ends when its program closes
            elif new and self._cfg["auto_detect"] and self._running:
                self._auto_takeover(saved[new[0]])  # a newer saved app takes over
            return

        if not self._cfg["auto_detect"] or self._starting:
            return
        if time.time() < self._auto_retry_at:
            return
        if self._running:  # a presence started by hand: only an app that just opened takes over
            if new:
                self._auto_takeover(saved[new[0]])
            return
        for proc, entry in saved.items():
            if proc not in self._auto_dismissed:
                self._auto_start(entry)
                return

    @staticmethod
    def _view(src, started_at, entry=None):
        """What the page shows for a presence it didn't start itself."""
        e = entry or src
        return {"title": src.get("title"), "icon": src.get("icon"), "extra": src.get("extra"),
                "buttons": src.get("buttons") or [], "banner": src.get("banner"), "proc": (entry or {}).get("proc"), "exe": e.get("exe"),
                "ref": src.get("ref") or e.get("ref"), "discord": src.get("discord") or e.get("discord"),
                "follow": bool(src.get("follow") or e.get("follow")), "media": bool(src.get("media") or e.get("media")),
                "layout": src.get("layout") or e.get("layout"), "loop": bool(src.get("loop")), "started_at": started_at}

    def _fall_back(self, running):
        """Shows the most recent earlier presence whose program is still running. False if there is none."""
        while self._stack:  # newest first
            frame = self._stack.pop()
            if frame["entry"] is not None:
                valid = frame["entry"]["proc"].lower() in running
            else:
                valid = bool(frame["payload"]) and (not frame["game_proc"] or frame["game_proc"].lower() in running)
            if not valid:
                continue
            try:
                self._auto_entry = frame["entry"]
                self._game_proc = frame["game_proc"]
                self._seen_running = bool(frame["game_proc"])
                self._started_at = frame["started_at"]
                self._send(frame["payload"])
                shown = frame["entry"]
                if shown is None and frame["game_proc"]:  # the page also needs to know which program this is
                    gp = frame["game_proc"].lower()
                    rec = next((r for r in self._cfg["recent"] if (r.get("proc") or "").lower() == gp), None)
                    shown = {"proc": frame["game_proc"], "exe": (rec or {}).get("exe")}
                self._push("resumed", self._view(frame["payload"], self._started_at, shown))
                self._promote((shown or {}).get("proc"))
                return True
            except Exception:
                continue
        return False

    def _auto_end(self, running):
        entry = self._auto_entry
        if self._fall_back(running):
            return
        self.stop(by_user=False)
        self._push("stopped", f"{entry['title']} closed. Presence stopped.")

    def _auto_takeover(self, entry):
        prev = {"entry": self._auto_entry, "payload": self._last_payload, "game_proc": self._game_proc,
                "started_at": self._started_at}
        try:
            payload = self._prepare({"title": entry["title"], "icon": entry.get("icon"), "extra": entry.get("extra"),
                                     "buttons": entry.get("buttons"), "banner": entry.get("banner"), "exe": entry.get("exe"),
                                     "icon_src": entry.get("icon_src"), "icon_crop": entry.get("icon_crop"), "discord": entry.get("discord"),
                                     "proc": entry.get("proc"), "follow": entry.get("follow"), "media": entry.get("media"),
                                     "layout": entry.get("layout")})
            self._started_at = self._game_started(entry.get("proc")) or int(time.time())
            self._send(payload)
        except Exception:
            self._started_at = prev["started_at"]
            self._last_payload = prev["payload"]
            self._auto_known.discard(entry["proc"].lower())
            self._auto_retry_at = time.time() + 30
            return
        self._stack.append(prev)
        self._auto_entry = entry
        self._game_proc = None
        self._seen_running = False
        self._push("auto_started", self._view(entry, self._started_at, entry))
        self._promote(entry["proc"])

    def _auto_start(self, entry):
        self._auto_entry = entry
        r = self.start({"title": entry["title"], "icon": entry.get("icon"), "extra": entry.get("extra"),
                        "buttons": entry.get("buttons"), "banner": entry.get("banner"), "exe": entry.get("exe"),
                        "proc": entry.get("proc"), "icon_src": entry.get("icon_src"), "icon_crop": entry.get("icon_crop"),
                        "ref": entry.get("ref"), "discord": entry.get("discord"), "follow": entry.get("follow"), "media": entry.get("media"),
                        "layout": entry.get("layout")}, early_record=False)
        if r.get("error"):  # most likely Discord isn't open yet: keep trying quietly
            self._auto_entry = None
            self._auto_retry_at = time.time() + 8
            if self._waiting_for != entry["proc"]:
                self._waiting_for = entry["proc"]
                self._record_recent(entry, {"proc": entry["proc"], "exe": entry.get("exe"), "ref": entry.get("ref")})  # once per detection
                self._push("info", f"{entry['title']} detected. Waiting for Discord…")
            return
        self._waiting_for = None
        self._push("auto_started", self._view(entry, r["started_at"], entry))

    # ---- search
    def search(self, term):
        # A slow store/API search is still active user work even if the mouse is idle.
        self._memory_busy_until = time.monotonic() + 180.0
        term = (term or "").strip()
        enabled = [k for k in SOURCES if self._cfg["sources"].get(k)]
        if not term:
            self._memory_busy_until = time.monotonic() + 5.0
            return {"results": [], "hidden": 0, "failed": [], "relaxed": []}
        if not enabled:
            self._memory_busy_until = time.monotonic() + 5.0
            return {"error": "Turn on at least one search source in Settings."}
        self._search_id += 1
        results, hidden, failed, relaxed = [], 0, [], []
        ex = ThreadPoolExecutor(max_workers=len(enabled))
        futures = [(k, ex.submit(run_source, SOURCES[k][1], term, self._cfg["nsfw"])) for k in enabled]
        for key, fut in futures:
            try:
                res, h, used = fut.result()
                results.extend(asdict(r) for r in res)
                hidden += h
                if used and res:
                    relaxed.append(f"{SOURCES[key][0]}: \"{used}\"")
            except Exception as e:
                failed.append(f"{SOURCES[key][0]} ({why(e)})")
        ex.shutdown()
        self._memory_busy_until = time.monotonic() + 5.0
        return {"results": results, "hidden": hidden, "failed": failed, "relaxed": relaxed}

    # ---- running programs
    def programs(self, show_all=False):
        try:
            return list_programs(bool(show_all))
        except Exception:
            return []

    def program_icon(self, exe):
        img = extract_icon(exe, 64)
        return png_data_uri(img) if img else None

    def browse(self):
        if self._window is None:
            return None
        import webview
        kind = getattr(getattr(webview, "FileDialog", None), "OPEN", None) or webview.OPEN_DIALOG
        paths = self._window.create_file_dialog(kind, file_types=("Programs (*.exe)", "All files (*.*)"))
        if not paths:
            return None
        path = paths[0] if isinstance(paths, (list, tuple)) else paths
        return {"name": Path(path).name, "exe": str(path), "title": ""}

    def live_status(self, proc, follow, media, have=""):
        """For the page: the text the status line follows ('' when there is none), and the media's picture when it changed."""
        out = {"text": "", "sig": "", "thumb": None, "who": "", "music": False}
        try:
            if media:
                m = self._media_reader().info(proc, have)
                if m:
                    out.update(text=clip_text(m["title"]), sig=m["sig"], thumb=m["preview"], who=clip_text(m["artist"]), music=m["music"])
            if follow and not out["text"]:
                out["text"] = clip_text(program_window_title(proc))
        except Exception:
            pass
        return out

    def window_title(self, proc):
        """The window title the status line follows, '' when the program has no window to read."""
        try:
            return clip_text(program_window_title(proc))
        except Exception:
            return ""

    # ---- advanced options
    def layout_defaults(self, site=None):
        """The layout each kind of presence has before it is changed, and what its texts can contain."""
        sc = (self._cfg["ext"]["sites"].get(site) or {}) if site else {}
        return {"game": layout_default("game"), "watch": layout_default("watch"), "loop": layout_default("loop"),
                "music": layout_default("music", sc), "tokens": {k: list(v) for k, v in LAYOUT_TOKENS.items()}}

    def _loop_running(self):
        return bool(self._running and (self._last_payload or {}).get("loop"))

    def _loop_payload(self):
        lp = self._cfg["loop"]
        return {"title": lp["title"] or "Lyrics", "icon": lp["icon"] or None, "extra": None, "buttons": [], "loop": True,
                "layout": {"loop": lp["layout"]} if lp["layout"] else None, "proc": None}

    def loop_get(self):
        lp = self._cfg["loop"]
        clk = LyricClock(lp)
        return {**{k: v for k, v in lp.items() if k != "lines"}, "count": len(lp["lines"]),
                "chunks": [[round(t, 1), w] for t, w in clk.chunks], "total": round(clk.total, 1), "min_every": max(2.0, float(dv("lyric_min_gap_s", 4.0))), "running": self._loop_running(),
                "default": layout_default("loop")}

    def loop_search(self, q):
        """Songs with timed lyrics for the loop to pick from."""
        try:
            found = lyric_search(q)
        except Exception:
            return {"error": "Couldn't search right now."}
        return [{"id": x["id"], "title": x["title"], "artist": x["artist"], "duration": x["duration"], "preview": x["preview"]} for x in found]

    def loop_pick(self, i):
        """Takes the timed lyrics of a search result for the loop."""
        if not isinstance(i, int) or isinstance(i, bool):
            return {"error": "Pick a song."}
        entry, temp = lyric_by_id(i)
        if not entry:
            return {"error": "Couldn't load those lyrics. Try again." if temp else "Those lyrics have no timing."}
        lines = [[t, w] for t, w in lrc_lines(entry["synced"])]
        return self.loop_set({"source": "song", "id": entry["id"], "title": entry["title"], "artist": entry["artist"],
                              "duration": entry["duration"], "lines": lines})

    def loop_clear(self):
        """Un-picks the song: its lyrics and the title and artist it brought go; the look stays."""
        if self._loop_running():
            return {"error": "Stop the loop first."}
        return self.loop_set({"id": 0, "title": "", "artist": "", "duration": 0, "lines": []})

    def loop_set(self, patch):
        if isinstance(patch, dict):
            old, new = self._cfg["loop"], clean_loop(patch, self._cfg["loop"])
            gap = dv("lyric_min_gap_s", 4.0)
            if loop_timeline(old, gap) != loop_timeline(new, gap):  # other lines or timing: from the start. A new look keeps its place
                self._clock = None
            self._cfg["loop"] = new
            save_config(self._cfg)
            if self._loop_running():  # the watcher sends it as soon as Discord allows
                try:
                    self._last_payload = self._prepare(self._loop_payload())
                    self._dirty = True
                except Exception:
                    pass
        return self.loop_get()

    def loop_start(self):
        """The loop becomes the presence, in place of the one that is up."""
        if not loop_timeline(self._cfg["loop"])[0]:
            return {"error": "Pick a song or write some lines first."}
        if self._running:
            self.stop(quiet=True)
        self._clock = None
        payload = self._loop_payload()
        r = self.start(payload, early_record=False)
        if r.get("error"):
            return r
        return {"ok": True, "view": self._view(self._last_payload or payload, self._started_at)}

    def loop_now(self):
        """Which line the running loop is on (for the list of lines)."""
        if not self._loop_running():
            return {"running": False, "k": -1}
        return {"running": True, "k": self._lyric_clock().at()[3]}

    def set_program(self, name):
        """Return the display name for a draft selection without changing the live monitor target."""
        return clean_name(Path(prog_name(name)).stem) if name else ""

    def _bind_presence_program(self, proc):
        """Commit the process that belongs to the presence currently sent to Discord."""
        proc = str(proc or "").strip() or None
        auto_proc = str((self._auto_entry or {}).get("proc") or "").strip()
        if auto_proc and proc and auto_proc.lower() == proc.lower():
            # A saved app still owns its lifecycle; _auto_check handles its close
            # and any fallback to the presence underneath it.
            self._game_proc = None
            self._seen_running = False
        else:
            # A manual change away from an auto-started saved app becomes the
            # new owner. Do not later restore an older stack frame over that edit.
            self._auto_entry = None
            self._stack = []
            self._game_proc = proc
            try:
                self._seen_running = bool(proc and proc.lower() in self._running_names(fresh=True))
            except Exception:
                self._seen_running = False

    # ---- icon editing
    def apply_icon(self, src, view):
        """Turn the crop the page shows into a URL Discord can load."""
        if src.startswith("data:") and not self._cfg.get("imgbb_key"):
            return {"error": NEED_KEY}
        try:
            img = load_source(src)
        except Exception as e:
            return {"error": f"Couldn't load the image: {e}"}
        view = {"x": float(view["x"]), "y": float(view["y"]), "zoom": float(view["zoom"]), "rot": int(view["rot"]) % 360}
        if self._cfg.get("imgbb_key"):
            try:
                return {"url": self._host_png(to_png(render_crop(img, crop_square(img.size, view), view["rot"], ICON_SIZE)))}
            except Exception as e:
                return {"error": str(e)}
        try:
            url, variant = verify_icon_url(src, img, view, self._proxy_variant)
            self._proxy_variant = variant
            return {"url": url}
        except ProxyRefused:
            return {"error": "The image service can't read this picture. Add an ImgBB API key in Settings to host it."}
        except Exception as e:
            return {"error": str(e)}
    # ---- Discord presence
    def start(self, payload, early_record=True):
        app_id = clean_discord_id(payload.get("discord")) or self._app_id()
        if not (payload.get("title") or "").strip():
            return {"error": "no_title"}
        if self._running or self._starting:
            return {"error": "already_running"}
        self._pending = None  # a new start replaces any presence that was waiting for Discord
        orig = payload
        try:
            payload = self._prepare(payload)
        except Exception as e:
            return {"error": str(e)}
        if early_record:  # a game counts as played even if Discord isn't open and the presence can't start yet C_C
            self._record_recent(payload, orig)
        self._starting = True
        try:
            with self._rpc_operation_lock:
                self._rpc = Presence(app_id)
                self._rpc.connect()
                self._app_in_use = app_id
            self._started_at = self._game_started(orig.get("proc")) or int(time.time())
            self._send(payload)
            self._bind_presence_program(orig.get("proc"))
        except Exception as e:
            self._rpc = None
            self._starting = False
            return {"error": f"Couldn't start: {e}"}
        self._starting = False
        self._running = True
        self._lost = False
        self._refresh_tray()  # the tray menu was built before this: enable "Stop presence"
        self._monitor_id += 1
        threading.Thread(target=self._monitor, args=(self._monitor_id,), daemon=True).start()
        threading.Thread(target=self._title_watch, args=(self._monitor_id,), daemon=True).start()
        if not early_record:
            self._record_recent(payload, orig)
        return {"ok": True, "started_at": self._started_at}

    def update(self, payload):
        if not self._running:
            return {"error": "not_running"}
        if self._loop_running() and not payload.get("loop"):  # the loop is changed in Advanced options; this would turn it into a plain presence
            return {"error": "The lyrics loop is running. Change it in Advanced options, or stop it first."}
        try:
            sent = self._prepare(payload)
            self._send(sent)
            self._bind_presence_program(payload.get("proc"))
            self._record_recent(sent, payload, touch=False)
            return {"ok": True}
        except Exception as e:
            return {"error": f"Update failed: {e}"}

    def stop(self, quiet=False, by_user=True):
        if by_user:
            self._pending = None  # stopping also cancels a presence that was waiting for Discord
        if by_user and self._auto_entry is not None:  # stopped by hand: don't restart until the program closes
            self._auto_dismissed.add(self._auto_entry["proc"].lower())
        self._auto_entry = None
        self._stack = []
        self._game_proc = None
        self._seen_running = False
        was = self._running
        self._running = False
        self._started_at = None
        if self._rpc:
            try:
                def clear_and_close():
                    with self._rpc_operation_lock:
                        if self._rpc:
                            self._rpc.clear()
                            self._rpc.close()
                if self._music:
                    self._music.external_update(clear_and_close)
                else:
                    clear_and_close()
            except Exception:
                pass
            self._rpc = None
        self._current_title = ""
        self._refresh_tray()
        return {"ok": True, "was_running": was}

    def _switch_app(self, app_id):
        """Connects again under another application ID (a presence that shows as one of Discord's own games)."""
        with self._rpc_operation_lock:
            old, self._rpc = self._rpc, None
            if old:
                try:
                    old.close()
                except Exception:
                    pass
            rpc = Presence(app_id)
            rpc.connect()
            self._rpc, self._app_in_use = rpc, app_id

    def _media_reader(self):
        if self._media is None:
            self._media = MediaReader(self)
        return self._media

    _dirty = False  # the presence was edited while it is up: the watcher sends it when Discord allows

    @staticmethod
    def _is_live(p):
        """True when what the presence shows changes by itself: its program's window title or media, or a lyric line."""
        if not p:
            return False
        lays = p.get("layout")
        if p.get("loop") or layout_uses(lays, "lyric", "next"):
            return True
        return bool(p.get("proc")) and bool(p.get("follow") or p.get("media") or layout_uses(lays, "window"))

    def _lyric_clock(self):
        clk = getattr(self, "_clock", None)
        if clk is None:
            clk = self._clock = LyricClock(self._cfg.get("loop"))
        return clk

    def _window_title(self, proc):
        t = clip_text(program_window_title(proc))
        if t:
            self._last_window = (proc, t)
        elif self._last_window and self._last_window[0] == proc:
            t = self._last_window[1]  # the window is gone for a while: the last title seen
        return t or None

    def _live(self, p):
        """What the program adds to this presence right now: {'extra', 'icon', 'start', 'wait', 'media', 'window', 'lyric', 'next'},
        a part None when it has nothing. What it plays comes first (title, thumbnail, and the video's position as the time
        while it plays); then its window title."""
        live = {"extra": None, "icon": None, "start": None, "wait": False, "media": None, "window": None, "lyric": None, "next": None}
        lays = p.get("layout")
        if p.get("loop") or layout_uses(lays, "lyric", "next"):
            live["lyric"], live["next"], self._lyric_in, _ = self._lyric_clock().at()
        proc = p.get("proc")
        if not proc:
            return live
        if p.get("media"):
            m = self._media_reader().info(proc)
            if m:
                live["extra"], live["icon"], live["wait"] = clip_text(m["title"]) or None, m["thumb"], m["wait"]
                live["media"] = {"title": clip_text(m["title"]), "artist": clip_text(m["artist"]), "music": m["music"]}
                if m["playing"] and m["duration"]:  # a video: the time is its position, a paused one goes back to the app's time
                    live["start"] = int(time.time() - m["position"])
        follow = p.get("follow") and not live["extra"]
        if follow or layout_uses(lays, "window"):
            t = self._window_title(proc)
            live["window"] = t
            if follow:
                live["extra"] = t
        return live

    @staticmethod
    def _live_same(a, b, lyric=True):
        a, b = a or {}, b or {}
        for k in ("extra", "icon", "media", "window") + (("lyric",) if lyric else ()):
            if a.get(k) != b.get(k):
                return False
        if (a.get("start") is None) != (b.get("start") is None):
            return False
        return a.get("start") is None or abs(a["start"] - b["start"]) <= 3

    def _send(self, p, live=None):
        with self._send_lock:
            return self._send_now(p, live)

    def _layout_ctx(self, p, live, kind, title, extra):
        """What the {tokens} of a layout stand for right now."""
        lp = self._cfg.get("loop") or {}
        media = (live or {}).get("media") or {}
        proc = p.get("proc")
        return {"name": title, "status": extra if kind != "watch" else clip_text(p.get("extra")),
                "window": (live or {}).get("window") or "", "program": clean_name(Path(prog_name(proc)).stem) if proc else "",
                "media": media.get("title") or "", "channel": media.get("artist") or "",
                "song": lp.get("title") or "", "artist": lp.get("artist") or "", "notes": NOTES,
                "lyric": (live or {}).get("lyric") or "", "next": (live or {}).get("next") or "",
                "cover": (live or {}).get("icon") or "", "icon": p.get("icon") or ""}

    def _send_now(self, p, live=None):
        if self._is_live(p):
            live = live or self._live(p)
        else:
            live = None
        self._live_shown = live
        self._title_sent_at = time.monotonic()
        self._dirty = False
        game = clean_discord_id(p.get("discord"))
        want = game or self._app_id()
        if self._rpc is not None and self._app_in_use not in (None, want):
            self._switch_app(want)
        self._last_payload = p
        title = clip_text(p["title"])
        self._current_title = title
        self._refresh_tray()
        extra = clip_text((live and live["extra"]) or p.get("extra")) or None
        started = (live and live["start"]) or self._started_at
        params = inspect.signature(self._rpc.update).parameters
        has_name = "name" in params
        kw = {
            "name": title if has_name else None,  # newer pypresence/Discord: custom activity name
            "details": None if has_name else title,
            "state": extra,
            "large_image": (live and live["icon"]) or p.get("icon") or None,
            "large_text": title,
            "start": started if self._cfg["show_timer"] else None,
            "status_display_type": None if has_name else 2,
            "buttons": clean_buttons(p.get("buttons")) or None,
        }
        media = live and live.get("media")
        if media and not game:
            # something is playing: "Watching <who made it>" (or "Listening to" for a song), its title, and the program as the status line
            who = media["artist"] or None
            kw.update({"name": (who or title) if has_name else None, "details": pad2(media["title"]),
                       "state": pad2(title) if who else None,
                       "activity_type": ActivityType.LISTENING if media["music"] else ActivityType.WATCHING})
        game_state = extra
        kind = "loop" if p.get("loop") else ("watch" if media else "game")
        lay = (p.get("layout") or {}).get(kind) or (layout_default("loop") if kind == "loop" else None)
        if lay:  # laid out by the person (Advanced options)
            r = layout_fields(lay, self._layout_ctx(p, live, kind, title, extra), kw["large_image"])
            if game:  # Discord supplies the name, the picture and the game's page: the status line is the only one that is ours
                game_state = r["state"] or extra
                if not r["timer"]:
                    kw["start"] = None
            else:
                kw.update({"name": r["name"] if has_name else None, "details": r["details"] or (None if has_name else r["name"]),
                           "state": r["state"], "large_image": r["large_image"], "large_text": r["large_text"],
                           "small_image": r["small_image"], "small_text": r["small_text"],
                           "status_display_type": r["status_display_type"], "activity_type": r["activity_type"]})
                if not r["timer"]:
                    kw["start"] = None
        if game:  # Discord supplies the name, the picture and the game's page: only the lines below it are ours
            kw = {"state": game_state, "start": kw["start"]}
        def update():
            with self._rpc_operation_lock:
                self._rpc.update(**{k: v for k, v in kw.items() if v is not None and k in params})
        if self._music:
            self._music.external_update(update)
        else:
            update()

    def _title_watch(self, my_id):
        """While the presence follows something (its window title, what it plays, a lyric): a change is sent when it has settled
        and Discord allows it. A lyric line that moves on, or an edit, doesn't need to settle."""
        seen = None  # a changed state is sent once it has been the same on two looks, so one that flickers isn't
        self._lyric_in = 3600.0
        while self._running and my_id == self._monitor_id:
            time.sleep(max(0.25, min(dv("title_poll_s", 2.0), self._lyric_in)))
            with self._send_lock:
                p = self._last_payload
                if not (self._running and my_id == self._monitor_id):
                    return
                if self._lost or not self._is_live(p):
                    seen = None
                    continue
                live = self._live(p)
                same = self._live_same(live, self._live_shown)
                if live["wait"] or (same and not self._dirty):
                    seen = None  # nothing new, or its picture is still being uploaded
                    continue
                if self._dirty or self._live_same(live, self._live_shown, lyric=False):
                    gap = dv("lyric_min_gap_s", 4.0)
                else:
                    if not self._live_same(live, seen):
                        seen = live
                        continue
                    gap = dv("title_min_gap_s", 5.0)
                if time.monotonic() - self._title_sent_at < gap:
                    continue  # Discord only takes a few updates: wait, the change is kept
                try:
                    self._send(p, live)
                    seen = None
                except Exception:
                    pass

    def _monitor(self, my_id):
        """While the presence is on: stops it when the chosen program closes, and brings it back if Discord restarts."""
        while self._running and my_id == self._monitor_id:
            time.sleep(dv("monitor_s", 5.0))
            if not self._running or my_id != self._monitor_id:  # stopped, or a newer presence has its own monitor
                return
            names = self._running_names()
            self._check_discord(any(n.startswith(DISCORD_CLIENTS) for n in names))
            if not (self._running and self._cfg["auto_stop"] and self._game_proc):
                continue
            if self._game_proc.lower() in names:
                self._seen_running = True
            elif self._seen_running:
                if self._fall_back(names):  # another game is still open: show that one
                    continue
                self.stop(by_user=False)
                self._push("stopped", "Program closed. Presence stopped.")
                return

    def _check_discord(self, discord_up):
        if not discord_up:
            if not self._lost:
                self._lost = True
                self._push("info", "Discord closed. Presence will return when it opens again.")
            return
        if not self._lost:
            return
        try:  # Discord is back: connect again and show the same thing as before
            with self._rpc_operation_lock:
                old, self._rpc = self._rpc, None
                if old:
                    try:
                        old.close()
                    except Exception:
                        pass
                use = self._app_in_use or self._app_id()
                rpc = Presence(use)
                rpc.connect()
                self._rpc, self._app_in_use = rpc, use
            if self._last_payload:
                self._send(self._last_payload)
            self._lost = False
            self._push("info", "Discord is back. Presence restored.")
        except Exception:
            self._rpc = None  # its connection isn't ready yet; try again on the next check


def main():
    import webview

    # a leaner web view: one renderer, no background services it doesn't need
    os.environ.setdefault("WEBVIEW2_ADDITIONAL_BROWSER_ARGUMENTS",
                          "--renderer-process-limit=1 --disable-background-networking --disable-extensions "
                          "--disable-sync --disable-component-update --disable-features=Translate "
                          "--js-flags=--max-old-space-size=64")

    if UPDATER:
        run_updater()
        return
    single = SingleInstance()
    if not single.is_primary:
        return
    api = Api()
    hidden = START_HIDDEN and api._cfg["close_action"] == "background" and pystray is not None
    window = webview.create_window(
        APP_NAME, str(resource_path("index.html")), js_api=api,
        width=WINDOW_SIZE[0], height=WINDOW_SIZE[1], resizable=False, frameless=True, easy_drag=False,
        background_color="#140C11", hidden=hidden, minimized=START_HIDDEN and not hidden,
    )
    api._window = window
    single.listen(api._show_window)

    def ready():
        if get_startup_value() and getattr(sys, "frozen", False) and get_startup_value() != startup_command():
            try:  # the packaged .exe was moved: keep the startup entry pointing at it
                set_startup(True)
            except OSError:
                pass
        if hidden:
            api._window_visible = False
            api._start_tray()
            api._tray_trim_due = time.monotonic() + 5.0
        api._start_background()

    webview.start(ready)


if __name__ == "__main__":
    main()