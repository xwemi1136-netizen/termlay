#!/usr/bin/env python3
"""termplay - video, music, radio and a Spotify remote inside the terminal.

Works in Termux, Linux and macOS terminals. Needs Python 3 and ffmpeg.
Sound is played through mpv (best) or ffplay.

    python termplay.py                      open the menu (touch or arrow keys)
    python termplay.py video.mp4            play one video or song
    python termplay.py ~/storage/music      play every song/video in a folder
    python termplay.py --radio rock         search internet radio by genre
    python termplay.py --spotify            remote control for the Spotify app

Keys:  space pause | left/right seek 10s | n / p next / previous
       + / - volume | f favourite station | s shuffle (Spotify) | q quit
"""

import argparse
import array
import base64
import zlib
import concurrent.futures
import functools
import hashlib
import http.client
import http.server
import json
import math
import os
import queue
import random
import re
import secrets
import select
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import unicodedata
import urllib.request
from contextlib import contextmanager

try:
    import termios
    import tty
except ImportError:  # Windows: no raw keyboard, playback still works
    termios = tty = None

CSI = "\x1b["
DEVNULL = subprocess.DEVNULL
ASCII_RAMP = " .:-=+*#%@"
BAR_CHARS = " ▁▂▃▄▅▆▇█"
VIDEO_EXT = {".mp4", ".mkv", ".webm", ".avi", ".mov", ".m4v", ".3gp", ".flv"}
AUDIO_EXT = {".mp3", ".m4a", ".aac", ".flac", ".ogg", ".opus", ".wav", ".wma"}
MEDIA_EXT = VIDEO_EXT | AUDIO_EXT
USER_AGENT = "termplay/3.0"
CONFIG_DIR = os.path.expanduser("~/.config/termplay")


# ====================================================================== settings

def load_json(name, default):
    try:
        with open(os.path.join(CONFIG_DIR, name)) as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def save_json(name, data):
    os.makedirs(CONFIG_DIR, exist_ok=True)
    path = os.path.join(CONFIG_DIR, name)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump(data, f, ensure_ascii=False)


# ====================================================================== terminal

def term_size():
    size = shutil.get_terminal_size((80, 24))
    return size.columns, size.lines


_fs_depth = 0
_fs_old = None


def _screen_enter():
    global _fs_old
    if termios and sys.stdin.isatty():
        _fs_old = termios.tcgetattr(sys.stdin)
        tty.setcbreak(sys.stdin.fileno())
    # alternate screen, hide cursor, report taps/clicks (SGR mouse mode)
    sys.stdout.write(CSI + "?1049h" + CSI + "?25l" + CSI + "?1000h" + CSI + "?1006h")
    clear_screen()
    sys.stdout.flush()


def _screen_leave():
    sys.stdout.write(CSI + "0m" + CSI + "?1000l" + CSI + "?1006l" + CSI + "?25h" + CSI + "?1049l")
    sys.stdout.flush()
    if _fs_old:
        termios.tcsetattr(sys.stdin, termios.TCSADRAIN, _fs_old)


@contextmanager
def fullscreen():
    """Raw keyboard + alternate screen + taps. Nested use is fine."""
    global _fs_depth
    _fs_depth += 1
    if _fs_depth == 1:
        _screen_enter()
    try:
        yield
    finally:
        _fs_depth -= 1
        if _fs_depth == 0:
            _screen_leave()


@contextmanager
def cooked():
    """Temporarily give the normal terminal back (for typing with input())."""
    if _fs_depth == 0:
        yield
        return
    _screen_leave()
    try:
        yield
    finally:
        _screen_enter()


def mouse_reporting(on):
    sys.stdout.write(CSI + ("?1000h" + CSI + "?1006h" if on else "?1000l" + CSI + "?1006l"))
    sys.stdout.flush()


_events = []
_MOUSE_RE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
_CSI_RE = re.compile(r"\x1b[\[O]([0-9;]*)([A-Za-z~])")


def _parse_input(text):
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == "\x1b":
            m = _MOUSE_RE.match(text, i)
            if m:
                button, x, y, kind = int(m[1]), int(m[2]), int(m[3]), m[4]
                if kind == "M":
                    if button == 64:
                        _events.append("wheelup")
                    elif button == 65:
                        _events.append("wheeldown")
                    elif button & 3 == 0 and button < 32:
                        _events.append(("tap", x, y))
                i = m.end()
                continue
            m = _CSI_RE.match(text, i)
            if m:
                name = {"A": "up", "B": "down", "C": "right", "D": "left", "H": "home", "F": "end"}.get(m[2])
                if m[2] == "~":
                    name = {"5": "pageup", "6": "pagedown", "3": "delete"}.get(m[1])
                if name:
                    _events.append(name)
                i = m.end()
                continue
            _events.append("esc")
        elif ch in "\r\n":
            _events.append("enter")
        elif ch in "\x7f\x08":
            _events.append("backspace")
        elif ch >= " ":
            _events.append(("char", ch))
        i += 1


def read_event(timeout):
    """Next input event: 'up', 'enter', 'esc', ('char', c), ('tap', x, y)… or None."""
    if _events:
        return _events.pop(0)
    if termios is None or not sys.stdin.isatty():
        if timeout:
            time.sleep(timeout)
        return None
    if not select.select([sys.stdin], [], [], timeout if timeout is None else max(0, timeout))[0]:
        return None
    fd = sys.stdin.fileno()
    data = os.read(fd, 1024)
    # escape sequences and Russian letters can arrive in pieces: wait a moment for the rest
    while select.select([sys.stdin], [], [], 0.02)[0]:
        more = os.read(fd, 1024)
        if not more:
            break
        data += more
    _parse_input(data.decode("utf-8", "ignore"))
    return _events.pop(0) if _events else None


KEYMAP = {"q": "q", "Q": "q", "й": "q", " ": " ", "n": "n", "N": "n", "т": "n",
          "p": "p", "P": "p", "з": "p", "+": "+", "=": "+", "-": "-", "_": "-",
          "s": "s", "S": "s", "ы": "s", "f": "f", "F": "f", "а": "f",
          "r": "r", "R": "r", "к": "r", "/": "search", "l": "lists", "д": "lists",
          "h": "like", "р": "like", "x": "dislike", "ч": "dislike"}


def read_key(timeout):
    """Like read_event, but letters become player commands (Russian layout works too)."""
    ev = read_event(timeout)
    if isinstance(ev, tuple) and ev[0] == "char":
        return KEYMAP.get(ev[1])
    if ev == "esc":
        return "q"
    return ev


def wait_with_keys(delay):
    """Sleep up to `delay` seconds, but keep any key pressed meanwhile."""
    if delay > 0:
        ev = read_event(delay)
        if ev is not None:
            _events.insert(0, ev)


def fmt_time(seconds):
    seconds = max(0, int(seconds))
    if seconds >= 3600:
        return f"{seconds // 3600}:{seconds % 3600 // 60:02d}:{seconds % 60:02d}"
    return f"{seconds // 60:02d}:{seconds % 60:02d}"


def disp_width(text):
    """How many terminal cells a string takes (emoji and CJK take two)."""
    return sum(0 if unicodedata.combining(c) or c == "\ufe0f" else
               2 if unicodedata.east_asian_width(c) in "WF" else 1 for c in text)


def pad(text, width):
    """Cut or pad `text` so it fills exactly `width` cells."""
    text = fit(text, width)
    while disp_width(text) > width:
        text = text[:-2] + "…"
    return text + " " * max(0, width - disp_width(text))


def fit(text, width):
    text = str(text).replace("\n", " ")
    return text if len(text) <= width else text[:max(0, width - 1)] + "…"


_lines = {}          # row -> what put() last wrote there (identical lines are skipped)
_occupied = {}       # row -> [(first_col, last_col)] cells that hold something
_SEQ_RE = re.compile(r"\x1b\[([0-9;?]*)([A-Za-z])")


def clear_screen():
    _lines.clear()
    _occupied.clear()
    if "SNOW" in globals():
        SNOW.forget()
    if "MASCOT" in globals():
        MASCOT.forget()
    sys.stdout.write(CSI + "2J")


def _text_end(text):
    """Last screen column with a visible character (cursor moves inside `text` count)."""
    col, end, i = 1, 0, 0
    while i < len(text):
        if text[i] == "\x1b":
            m = _SEQ_RE.match(text, i)
            if m:
                if m[2] == "H":
                    parts = m[1].split(";")
                    col = int(parts[1]) if len(parts) > 1 and parts[1] else 1
                i = m.end()
                continue
        w = 2 if unicodedata.east_asian_width(text[i]) in "WF" else 1
        if text[i] != " ":
            end = max(end, col + w - 1)
        col += w
        i += 1
    return end


def put(row, text, style=""):
    """Write one full line at `row` (1-based), clearing what was there.
    Skips the write when the line is already on screen: the terminal is the slow part."""
    key = style + text
    if _lines.get(row) == key:
        return
    _lines[row] = key
    end = _text_end(text)
    _occupied[row] = [(1, end)] if end else []
    sys.stdout.write(f"{CSI}{row};1H{CSI}0m{CSI}2K{style}{text}{CSI}0m")


def center(text, width):
    """Centre `text` in `width` cells (emoji-aware)."""
    text = fit(text, width)
    left = max(0, (width - disp_width(text)) // 2)
    return " " * left + text


GREY, DIM, DARK, WHITE = CSI + "38;5;250m", CSI + "38;5;245m", CSI + "38;5;239m", CSI + "1;38;5;255m"
SOFT_WHITE = (232, 232, 232)
DIM_RGB = (62, 62, 62)

# ---------- appearance: themes and everything else you can change in ⚙ → оформление
#             text colours: white (titles), grey (normal), dim (hints), dark (quiet), accent, track
THEMES = {
    "моно":           [(245, 245, 245), (190, 190, 190), (140, 140, 140), (78, 78, 78), (232, 232, 232), (62, 62, 62)],
    "неон":           [(255, 240, 255), (205, 175, 235), (160, 115, 205), (90, 60, 125), (255, 60, 200), (60, 30, 80)],
    "закат":          [(255, 240, 225), (240, 185, 145), (205, 135, 105), (115, 70, 58), (255, 125, 60), (70, 40, 35)],
    "океан":          [(232, 250, 255), (155, 205, 225), (105, 160, 190), (50, 88, 112), (40, 200, 255), (25, 55, 75)],
    "лес":            [(235, 255, 235), (165, 212, 165), (115, 168, 115), (58, 92, 58), (90, 230, 120), (30, 60, 35)],
    "киберпанк":      [(255, 255, 170), (120, 240, 255), (235, 95, 200), (95, 65, 125), (255, 230, 0), (60, 40, 80)],
    "ретро-терминал": [(140, 255, 140), (90, 215, 90), (65, 165, 65), (32, 92, 32), (90, 255, 90), (20, 60, 20)],
    "янтарь":         [(255, 210, 110), (232, 172, 72), (192, 132, 52), (102, 72, 32), (255, 182, 62), (62, 42, 16)],
}
UI_OPTIONS = [   # key, name in the menu, [(value, how it is shown)]
    ("theme", "тема", [(t, t) for t in THEMES]),
    ("accent", "цвет акцента", [("cover", "из обложки"), ("theme", "цвет темы")]),
    ("wave", "живая волна", [("fill", "плавная"), ("bars", "столбики"), ("dots", "контур"),
                             ("line", "линия"), ("off", "выключена")]),
    ("wave_h", "высота волны", [("2", "низкая"), ("3", "средняя"), ("5", "высокая")]),
    ("cover", "обложка", [("big", "большая"), ("medium", "средняя"), ("small", "маленькая"), ("off", "без обложки")]),
    ("seek", "полоса перемотки", [("wave", "волна песни"), ("line", "тонкая линия")]),
    ("marker", "значок выбора", [(m, m) for m in ("›", "▶", "●", "→", "»", "♪")]),
    ("snow_amount", "сколько снега", [("few", "мало"), ("normal", "средне"), ("many", "много"),
                                      ("blizzard", "метель")]),
    ("snow_style", "какой снег", [("dots", "точки · •"), ("stars", "звёздочки ✧ ⋆"), ("flakes", "снежинки * ✻")]),
    ("menu_wave", "волна в главном меню", [("on", "показывать"), ("off", "скрыть")]),
    ("show_next", "«далее» внизу плеера", [("on", "показывать"), ("off", "скрыть")]),
    ("show_volume", "громкость в плеере", [("on", "показывать"), ("off", "скрыть")]),
    ("mascot", "талисман-кошечка", [("on", "показывать"), ("off", "скрыть")]),
]
UI_DEFAULTS = {key: values[0][0] for key, _, values in UI_OPTIONS}
UI_DEFAULTS.update(wave_h="3", title="t e r m p l a y", name="")
UI = dict(UI_DEFAULTS)
THEME_ACCENT = [SOFT_WHITE]
SNOW_CHARS = {"dots": "··•", "stars": "✧⋆·", "flakes": "*✻·"}
SNOW_DENSITY = {"few": 120, "normal": 55, "many": 30, "blizzard": 15}


def apply_ui(saved=None):
    """Use the saved look (or the defaults): colours of every screen change at once."""
    global GREY, DIM, DARK, WHITE, SOFT_WHITE, DIM_RGB
    if saved is not None:
        UI.clear()
        UI.update(UI_DEFAULTS)
        UI.update({k: v for k, v in saved.items() if k in UI_DEFAULTS})
    white, grey, dim, dark, accent, track = THEMES.get(UI["theme"], THEMES["моно"])
    WHITE = CSI + "1m" + rgb(white)
    GREY, DIM, DARK = rgb(grey), rgb(dim), rgb(dark)
    SOFT_WHITE, DIM_RGB = accent, track
    THEME_ACCENT[0] = accent
BRAILLE_BITS = ((0x01, 0x08), (0x02, 0x10), (0x04, 0x20), (0x40, 0x80))


def rgb(c):
    return f"{CSI}38;2;{c[0]};{c[1]};{c[2]}m"


def mix(c1, c2, t):
    return tuple(int(a + (b - a) * t) for a, b in zip(c1, c2))


def accent_from(pixels):
    """The most colourful tone of a cover, made bright enough to read on black."""
    if not pixels or UI["accent"] == "theme":
        return SOFT_WHITE
    scored = []
    for i in range(0, len(pixels) - 2, 3 * 3):
        r, g, b = pixels[i], pixels[i + 1], pixels[i + 2]
        hi, lo = max(r, g, b), min(r, g, b)
        scored.append(((hi - lo) / hi * hi if hi else 0, r, g, b))
    scored.sort(reverse=True)
    top = scored[:max(1, len(scored) // 12)]
    if top[0][0] < 45:                      # black-and-white cover: stay white
        return SOFT_WHITE
    r, g, b = (sum(t[k] for t in top) / len(top) for k in (1, 2, 3))
    k = 235 / (max(r, g, b) or 1)
    return tuple(min(255, int(v * k)) for v in (r, g, b))


def smooth_sample(levels, f):
    """Value of `levels` at position f (0..1), blended softly between neighbours."""
    if not levels:
        return 0.0
    pos = max(0.0, min(1.0, f)) * (len(levels) - 1)
    i = int(pos)
    a, b = levels[i], levels[min(i + 1, len(levels) - 1)]
    t = (1 - math.cos((pos - i) * math.pi)) / 2
    return a + (b - a) * t


def braille_wave(width, height, amp, color_of, style="fill"):
    """A mirrored wave drawn with braille dots (2x4 dots in every cell).
    amp(x) gives 0..1 for each dot column x; color_of(cell_x, cell_row) gives a colour code.
    style: "fill" (solid shape), "dots" (only its outline) or "line" (one wavy line)."""
    dots_h = height * 4
    mid = (dots_h - 1) / 2
    cells = [[0] * width for _ in range(height)]
    prev = None
    for x in range(width * 2):
        a = max(0.0, min(1.0, amp(x)))
        cx, bit = x // 2, x % 2
        if style == "line":       # an oscilloscope-like line that swings with the music
            y = int(mid + a * (dots_h / 2 - 0.5) * math.sin(x * 0.45 + time.monotonic() * 6) + 0.5)
            ys = range(min(y, prev), max(y, prev) + 1) if prev is not None else (y,)
            prev = y
        else:
            half = a * dots_h / 2
            lo, hi = int(mid - half + 0.5), int(mid + half + 0.5)
            if hi <= lo:
                lo, hi = int(mid), int(mid) + 1
            ys = (lo, hi) if style == "dots" else range(lo, hi + 1)
        for y in ys:
            if 0 <= y < dots_h:
                cells[y // 4][cx] |= BRAILLE_BITS[y % 4][bit]
    lines = []
    for r in range(height):
        parts, last = [], None
        for c in range(width):
            v = cells[r][c]
            if v:
                col = color_of(c, r)
                if col != last:
                    parts.append(col)
                    last = col
                parts.append(chr(0x2800 + v))
            else:
                parts.append(" ")
        lines.append("".join(parts) + CSI + "0m")
    return lines


@functools.lru_cache(maxsize=16)
def pseudo_wave(seed, n):
    """A pretty, made-up waveform for things we cannot analyse (Spotify)."""
    rnd = random.Random(str(seed))
    raw = [rnd.random() for _ in range(n + 6)]
    out = []
    for i in range(n):
        v = sum(raw[i:i + 6]) / 6
        out.append(max(0.15, min(1.0, (v - 0.3) * 2.2)) * (0.55 + 0.45 * math.sin(i / n * math.pi)))
    return out


def time_row(t, duration, width):
    left, right = fmt_time(t), fmt_time(duration) if duration else ""
    return f"{DIM}  {left}{' ' * max(1, width - 4 - len(left) - len(right))}{right}{CSI}0m"


def waveform(path, n):
    """Loudness of the whole file squeezed into n numbers 0..1 (for the seek bar).
    Kept on the phone, so a song you played before shows its wave instantly."""
    try:
        stamp = "" if path.startswith(("http://", "https://")) else str(os.stat(path).st_mtime_ns)
    except OSError:
        stamp = ""
    cache = os.path.join(CACHE_DIR, "wave", hashlib.sha1(f"{path}|{stamp}|{n}".encode()).hexdigest())
    try:
        with open(cache) as f:
            return json.load(f)
    except (OSError, ValueError):
        pass
    wave = _compute_waveform(path, n)
    if wave:
        try:
            os.makedirs(os.path.dirname(cache), exist_ok=True)
            with open(cache, "w") as f:
                json.dump([round(v, 3) for v in wave], f)
        except OSError:
            pass
    return wave


def _low_priority():
    """For helper programs (equalizer, pictures, waves): the sound player goes first."""
    try:
        os.nice(10)
    except (OSError, AttributeError):
        pass


LOW = {"preexec_fn": _low_priority} if os.name == "posix" else {}


def _compute_waveform(path, n):
    try:
        res = subprocess.run(["ffmpeg", "-loglevel", "quiet", "-i", path, "-vn", "-ac", "1",
                              "-ar", "1000", "-f", "s16le", "-"],
                             capture_output=True, stdin=DEVNULL, timeout=120, **LOW)
    except (OSError, subprocess.TimeoutExpired):
        return None
    samples = array.array("h")
    samples.frombytes(res.stdout[:len(res.stdout) // 2 * 2])
    if len(samples) < n:
        return None
    step = len(samples) // n
    peaks = []
    for i in range(n):
        chunk = samples[i * step:(i + 1) * step]
        peaks.append(max(max(chunk), -min(chunk)))
    top = max(peaks) or 1
    return [max(0.08, (p / top) ** 0.8) for p in peaks]


def draw_seek(row, x0, width, frac, wave, accent, live=False):
    """Two-row braille waveform: the played part in the accent colour, a white playhead."""
    frac = max(0.0, min(1.0, frac))
    head = min(width - 1, int(frac * width))

    def amp(x):
        if live:
            return 0.12
        v = smooth_sample(wave, x / (2 * width - 1)) if wave else 0.18
        return 0.1 + 0.9 * v

    def color(c, r):
        if c == head and not live:
            return rgb((255, 255, 255))
        return rgb(accent) if c < head else rgb(DIM_RGB)
    for i, line in enumerate(braille_wave(width, 2, amp, color)):
        put(row + i, f"{CSI}{row + i};{x0}H{line}")


class Buttons:
    """A row of buttons drawn only with symbols. Taps hit the nearest button."""

    def __init__(self, items, gap=3):
        self.items = items          # [(label or function returning label, key)]
        self.gap = gap
        self.spans = []
        self.row = -10

    def draw(self, row, cols, active=(), dim=()):
        self.row = row
        active = {active} if isinstance(active, str) else set(active)
        labels = [label() if callable(label) else label for label, _ in self.items]
        n = len(labels)
        total = sum(disp_width(t) for t in labels)
        gap = max(1, min(self.gap * 2, (cols - total) // max(1, n + 1)))
        x = max(1, (cols - total - gap * (n - 1)) // 2 + 1)
        self.spans = []
        out = []
        for (_, key), text in zip(self.items, labels):
            style = WHITE if key in active else DARK if key in dim else GREY
            out.append(f"{CSI}{row};{x}H{style}{text}{CSI}0m")
            self.spans.append((x, x + disp_width(text) - 1, key))
            x += disp_width(text) + gap
        put(row, "".join(out))

    def hit(self, x, y):
        if abs(y - self.row) > 1 or not self.spans:
            return None

        def distance(span):
            return 0 if span[0] <= x <= span[1] else min(abs(x - span[0]), abs(x - span[1]))
        best = min(self.spans, key=distance)
        return best[2] if distance(best) <= 3 else None


def tap_to_key(ev, *button_rows, default=" "):
    """Turn a tap into a player command: a button, or `default` (pause) elsewhere."""
    if isinstance(ev, tuple) and ev[0] == "tap":
        for buttons in button_rows:
            key = buttons.hit(ev[1], ev[2])
            if key:
                return key
        return default
    return ev


class NowPlayingView:
    """The shared minimal 'now playing' screen used by songs, radio and Spotify:

        ‹            сейчас играет            2/9
              ┌──────── cover ────────┐
              │      (pixel art)      │
              └───────────────────────┘
                       title
                       artist
        ⣀⣠⣤⣶⣿ live wave in the cover's colour ⣿⣶⣤⣠⣀
        ⣿⣿⣿⣿⣿⣿⣿⣿⣿│⣀⣀⣠⣤⣀⣀⣀  waveform = seek bar (tap!)
          0:58                              2:13
              ⟲     |◀     ❚❚     ▶|     ⤮
              −   ━━━━━━━━━━────────   +
                    далее · next song
    """

    VOL_W = 18

    def __init__(self, opts, label, controls):
        self.opts, self.label = opts, label
        self.controls = Buttons(controls, gap=4)
        self.accent = SOFT_WHITE
        self.art = None
        self.side = 0

    def plan(self, want_art):
        cols, rows = term_size()
        if self.opts.width:
            cols = min(cols, self.opts.width)
        self.cols, self.rows = cols, rows
        side = 0
        wave_h = 1 if UI["wave"] == "off" else int(UI["wave_h"])
        if want_art and UI["cover"] != "off":
            side = min(cols - 4, (rows - 17 - wave_h) * 2)
            side = int(side * {"big": 1.0, "medium": 0.72, "small": 0.5}.get(UI["cover"], 1.0))
            side -= side % 2
            if side < 10:
                side = 0
        self.side = side
        y = 3 + (side // 2 + 1 if side else 0)
        self.title_y = y
        self.viz_y = y + 3
        self.viz_h = wave_h if side else max(wave_h, rows - self.viz_y - 10)
        self.seek_y = self.viz_y + self.viz_h + 1
        self.time_y = self.seek_y + 2
        self.ctrl_y = self.time_y + 2
        self.vol_y = self.ctrl_y + 2
        self.next_y = min(rows, self.vol_y + 1)
        self.bar_x, self.bar_w = 3, max(8, cols - 4)
        return side

    def set_art(self, pixels):
        self.art = pixels
        self.accent = accent_from(pixels)

    def draw_static(self, right="", buttons=None):
        """Header (‹ label right), cover. `buttons` = [(symbol, key)] shown top-right."""
        cols = self.cols
        self.header_spans = []
        if buttons:
            right = "   ".join(label for label, _ in buttons) + " "
            x = cols - disp_width(right)
            for label, key in buttons:
                self.header_spans.append((x, x + disp_width(label) - 1, key))
                x += disp_width(label) + 3
        clear_screen()
        mid = center(self.label, cols - 2)
        line = (" ‹" + mid[2:])[:cols - 1 - disp_width(right)]
        line += " " * max(0, cols - 1 - disp_width(line) - disp_width(right)) + right
        put(1, line, DIM)
        for x0, _, key in self.header_spans:
            label = next(lb for lb, k in buttons if k == key)
            sys.stdout.write(f"{CSI}1;{x0}H{GREY}{label}{CSI}0m")
        if self.side:
            left = (cols - self.side) // 2 + 1
            if self.art:
                draw_rgb(self.art, self.side, self.side, top=3, left=left, mode=self.opts.mode)
            else:            # cover not here (yet): a quiet placeholder of the same size
                for r in range(self.side // 2):
                    edge = r in (0, self.side // 2 - 1)
                    text = ("·" * self.side) if edge else ("·" + " " * (self.side - 2) + "·")
                    put(3 + r, f"{CSI}{3 + r};{left}H{DARK}{text}")
                put(3 + self.side // 4, f"{CSI}{3 + self.side // 4};{left + self.side // 2}H{DIM}♪")

    def draw_text(self, title, sub):
        put(self.title_y, center(title or "", self.cols - 1), WHITE)
        put(self.title_y + 1, center(sub or "", self.cols - 1), DIM)

    def draw_viz(self, levels, alive=True):
        """The live wave: mirrored, smooth, in the cover's colour, softly breathing."""
        w, h = self.cols - 2, self.viz_h
        phase = time.monotonic() * 2.2
        if UI["wave"] == "off":
            for i in range(h):
                put(self.viz_y + i, "")
            return
        if UI["wave"] == "bars":          # classic equalizer bars, growing from the bottom
            n = max(1, w // 2)
            for r in range(h):
                from_bottom = h - 1 - r
                cells = []
                for c in range(n):
                    v = smooth_sample(levels, c / max(1, n - 1)) * 0.95 + (0.04 if alive else 0)
                    fill = v * h - from_bottom
                    cells.append("█" if fill >= 1 else " " if fill <= 0 else BAR_CHARS[int(fill * 8)])
                colour = rgb(mix(self.accent, DIM_RGB, 0.65 * from_bottom / max(1, h - 1)))
                put(self.viz_y + r, f"{CSI}{self.viz_y + r};2H{colour}{' '.join(cells)}")
            return

        def amp(x):
            f = x / (2 * w - 1)
            v = smooth_sample(levels, f)
            breath = 0.035 * (1 + math.sin(phase + f * 9)) if alive else 0
            edge = math.sin(f * math.pi) ** 0.6          # quieter at both ends
            return (0.03 + 0.92 * v + breath) * edge

        def color(c, r):
            d = abs(r - (h - 1) / 2) / max(1, h / 2)      # brighter in the middle
            return rgb(mix(self.accent, DIM_RGB, min(0.85, d * 0.9)))
        for i, line in enumerate(braille_wave(w, h, amp, color, UI["wave"])):
            put(self.viz_y + i, f"{CSI}{self.viz_y + i};2H{line}")

    def draw_seek(self, played, duration, wave):
        frac = played / duration if duration else 0
        draw_seek(self.seek_y, self.bar_x, self.bar_w, frac, wave if UI["seek"] == "wave" else None,
                  self.accent)
        put(self.time_y, time_row(played, duration, self.cols))

    def draw_live(self, elapsed, paused):
        draw_seek(self.seek_y, self.bar_x, self.bar_w, 1.0, None, self.accent, live=True)
        plain = f"{'❚❚ пауза' if paused else '● в эфире'}  ·  {fmt_time(elapsed)}"
        dot = GREY + "❚❚" if paused else rgb(self.accent) + "●"
        pad = " " * max(0, (self.cols - 1 - disp_width(plain)) // 2)
        put(self.time_y, f"{pad}{dot}{GREY}{plain[2 if paused else 1:]}")

    def draw_controls(self, active=(), dim=()):
        self.controls.draw(self.ctrl_y, self.cols, active=active, dim=dim)

    def draw_volume(self, volume, top=100):
        self.vol_visible = UI["show_volume"] == "on"
        if not self.vol_visible:
            put(self.vol_y, "")
            return
        filled = int(round(self.VOL_W * max(0, min(1, volume / top))))
        bar = f"{rgb(self.accent)}{'━' * filled}{rgb(DIM_RGB)}{'─' * (self.VOL_W - filled)}"
        total = self.VOL_W + 8
        self.vol_x0 = max(1, (self.cols - total) // 2 + 1) + 4
        put(self.vol_y, f"{CSI}{self.vol_y};{self.vol_x0 - 4}H{GREY}−   {bar}   {GREY}+")

    def draw_footer(self, text, flash=False):
        if not flash and UI["show_next"] == "off":
            text = ""
        put(self.next_y, center(text or "", self.cols - 1), GREY if flash else DARK)

    def hit(self, x, y):
        """What a tap means: 'q', ('seek', f), ('vol', f) or a button key."""
        if y <= 2:
            for x0, x1, key in getattr(self, "header_spans", []):
                if x0 - 2 <= x <= x1 + 1:
                    return key
        if y <= 2 and x <= 8:
            return "q"
        if self.seek_y - 1 <= y <= self.seek_y + 2:
            return ("seek", max(0.0, min(1.0, (x - self.bar_x) / max(1, self.bar_w - 1))))
        if y in (self.vol_y, self.vol_y + 1) and getattr(self, "vol_visible", False) and hasattr(self, "vol_x0"):
            if x < self.vol_x0 - 1:
                return "-"
            if x > self.vol_x0 + self.VOL_W:
                return "+"
            return ("vol", max(0.0, min(1.0, (x - self.vol_x0) / max(1, self.VOL_W - 1))))
        if y in (self.ctrl_y - 1, self.ctrl_y, self.ctrl_y + 1):
            return self.controls.hit(x, self.ctrl_y)
        return None


# ---------- small pictures for lists (album covers, video frames, radio logos)

_thumbs = {}
_thumbs_pending = set()
_thumbs_queue = queue.Queue()
thumbs_ready = threading.Event()
_thumbs_threads = []
IMAGE = {"mode": "color"}
CACHE_DIR = os.path.expanduser("~/.cache/termplay")


def cached_picture(src, w, h, make):
    """Pictures are kept on the phone, so the second time they appear instantly."""
    try:
        stamp = "" if src.startswith(("http://", "https://")) else str(os.stat(src).st_mtime_ns)
    except OSError:
        stamp = ""
    name = hashlib.sha1(f"{src}|{stamp}|{w}x{h}".encode()).hexdigest()
    path = os.path.join(CACHE_DIR, name[:2], name)
    try:
        with open(path, "rb") as f:
            data = f.read()
        if len(data) == w * h * 3:
            return data
        if data == b"none":
            return None
    except OSError:
        pass
    data = make()
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(data or b"none")
    except OSError:
        pass
    return data


def fetch_picture(src, w, h):
    """A picture from a link or a media file, sized w x h (cached)."""
    def make():
        if src.startswith(("http://", "https://")):
            req = urllib.request.Request(src, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=8) as r:
                return image_from_bytes(r.read(3_000_000), w, h)
        is_video = os.path.splitext(src)[1].lower() in VIDEO_EXT
        img = load_image(w, h, path=src, seek=1.0 if is_video else None)
        if img is None and is_video:
            img = load_image(w, h, path=src)
        return img
    try:
        return cached_picture(src, w, h, make)
    except Exception:
        return None


def _thumb_worker():
    while True:
        src, w, h = _thumbs_queue.get()
        _thumbs[(src, w, h)] = fetch_picture(src, w, h) or False
        thumbs_ready.set()


def get_thumb(src, w, h):
    """The picture if it is ready, False if there is none, None while it is loading."""
    key = (src, w, h)
    if key in _thumbs:
        return _thumbs[key]
    if key not in _thumbs_pending:
        _thumbs_pending.add(key)
        while len(_thumbs_threads) < 3:
            t = threading.Thread(target=_thumb_worker, daemon=True)
            t.start()
            _thumbs_threads.append(t)
        _thumbs_queue.put(key)
    return None


# ---------- snow

class Snow:
    """Snowflakes falling through the empty parts of the screen (never over text or pictures)."""
    CHARS = "··•*"

    def __init__(self):
        self.on = False
        self.flakes = []
        self.last = 0.0

    def free(self, x, y, cols, rows):
        if not (1 <= x <= cols and 1 <= y <= rows):
            return False
        return not any(a <= x <= b for a, b in _occupied.get(y, ()))

    def tick(self):
        if not self.on:
            return
        now = time.monotonic()
        if now - self.last < 0.07:
            return
        dt = min(0.25, now - self.last) if self.last else 0.07
        self.last = now
        cols, rows = term_size()
        want = max(4, cols * rows // SNOW_DENSITY.get(UI["snow_amount"], 55))
        while len(self.flakes) < want:
            self.flakes.append({"x": random.uniform(1, cols), "y": random.uniform(-rows, rows),
                                "v": random.uniform(2.0, 5.5), "ph": random.uniform(0, 6.3),
                                "ch": random.choice(SNOW_CHARS.get(UI["snow_style"], self.CHARS)),
                                "c": random.choice((255, 252, 249, 245)),
                                "at": None})
        del self.flakes[want:]
        out = []
        for f in self.flakes:
            f["y"] += f["v"] * dt
            f["x"] += math.sin(now * 1.3 + f["ph"]) * 1.2 * dt
            if f["y"] > rows + 1:
                f["y"], f["x"] = 0.0, random.uniform(1, cols)
            pos = (int(f["x"]), int(f["y"]))
            if pos == f["at"]:
                continue
            if f["at"] and self.free(*f["at"], cols, rows):
                out.append(f"{CSI}{f['at'][1]};{f['at'][0]}H ")        # wipe the old flake
            f["at"] = None
            if self.free(*pos, cols, rows):
                out.append(f"{CSI}{pos[1]};{pos[0]}H{CSI}38;5;{f['c']}m{f['ch']}{CSI}0m")
                f["at"] = pos
        if out:
            sys.stdout.write("".join(out))
            sys.stdout.flush()

    def forget(self):
        """The screen was cleared: the flakes on it are gone."""
        for f in self.flakes:
            f["at"] = None


SNOW = Snow()


# ---------- the mascot: an original pixel cat-eared girl who lives in the corner of the menus
# (silver hair, blue scarf, navy jacket, sneakers). Rows are the left half; the right is a mirror.

MASCOT_PALETTE = {
    ".": None, "k": (30, 30, 44), "h": (218, 222, 232), "H": (168, 174, 194), "p": (238, 170, 186),
    "s": (253, 230, 216), "S": (236, 202, 190), "b": (96, 188, 242), "B": (52, 128, 206),
    "n": (42, 48, 108), "N": (28, 32, 74), "j": (226, 232, 244), "w": (255, 255, 255),
    "g": (38, 38, 48), "o": (238, 240, 246), "c": (68, 128, 226), "e": (86, 156, 238), "E": (30, 60, 140),
    "m": (200, 92, 104), "r": (246, 160, 170), "z": (160, 200, 255),
}
MASCOT_HALF = [
    "..kk......",
    ".khpk.....",
    ".khppkkkkk",
    ".khhhhhhhh",
    "khhhhhhhhh",
    "khhhhhhhhh",
    "khhhhhhhhh",
    "khhhHhhhHh",
    "khhHsHhHss",
    "khHsssHsss",
    "khHsssssss",
    "khhsssssss",
    "khhsssssss",
    "khhsssssss",
    "kHhsssssss",
    "kHhSssssss",
    ".kHkSsssss",
    "..kkkbbbbb",
    "..kbbBbbbb",
    ".knnbbBjww",
    "knnnnBjwww",
    "knjnnnjwww",
    "knnnnnjwww",
    "kskNnnnggg",
    ".kkggggggg",
    "...kgggggg",
    "....kssk..",
    "....kssk..",
    "...kcook..",
    "...kooook.",
]
MASCOT_W, MASCOT_H = 20, len(MASCOT_HALF)
MASCOT_EYES = (4, 13)          # left x of each 3x3 eye, rows 11-13


def _mascot_base():
    return [list(r + r[::-1]) for r in MASCOT_HALF]


def _mascot_face(grid, kind="open", look=0, mouth="smile"):
    for n, x0 in enumerate(MASCOT_EYES):
        mirror = n == 1
        cells = [["s"] * 3 for _ in range(3)]
        if kind == "open":
            pupil = 1 + look                       # -1 left, 0 middle, 1 right
            cells[0] = ["E", "E", "E"]
            cells[1] = ["e", "e", "e"]
            cells[2] = ["e", "e", "e"]
            cells[1][pupil] = cells[2][pupil] = "E"
            cells[1][(pupil + 1) % 3 if look <= 0 else (pupil - 1) % 3] = "w"
        elif kind == "blink":
            cells[2] = ["k", "k", "k"]
        elif kind == "happy":                       # ^ ^
            cells[1] = ["s", "k", "s"]
            cells[2] = ["k", "s", "k"]
        elif kind == "squint":                      # > <
            rows = [["k", "s", "s"], ["s", "k", "k"], ["k", "s", "s"]]
            cells = [r[::-1] for r in rows] if mirror else rows
        for r in range(3):
            for c in range(3):
                grid[11 + r][x0 + c] = cells[r][c]
    grid[14][3], grid[14][16] = "r", "r"           # blush
    if mouth == "smile":
        grid[16][9], grid[16][10] = "m", "m"
    elif mouth == "open":
        grid[15][9], grid[15][10], grid[16][9], grid[16][10] = "m", "m", "m", "m"
    elif mouth == "o":
        grid[16][9] = "m"
    return grid



# the detailed mascot: frames drawn once with shapes and shrunk (30 x 50 px), stored packed
MASCOT_HD_W, MASCOT_HD_H = 30, 50
_MASCOT_HD_PACKED = {
    "idle": (
        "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"
        "8XtX"
    ),
    "look_left": (
        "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"
        "3uZsQKKg/0f5D38PgjU="
    ),
    "look_right": (
        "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"
        "ejLS0l/mrE+ioP9H+xnPOYIP"
    ),
    "blink": (
        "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"
    ),
    "happy": (
        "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"
        "JYpsdXnZD+6qI5uSUz7UrKulQ/w/rv8CQ9OrCA=="
    ),
    "sneeze": (
        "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"
    ),
    "sneeze_pre": (
        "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"
    ),
    "sleep": (
        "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"
    ),
}
_MASCOT_HD = {}


def mascot_hd_frame(name):
    """One detailed frame as RGB bytes (unpacked once)."""
    if name not in _MASCOT_HD:
        _MASCOT_HD[name] = zlib.decompress(base64.b64decode(_MASCOT_HD_PACKED[name]))
    return _MASCOT_HD[name]


MASCOT_PHRASES = ["мяу ♪", "хорошая музыка!", "давай волну?", "я тут посижу", "ещё песенку?",
                  "люблю этот плеер", "снег бы…", "не забывай отдыхать", "♪ ♫ ♪", "ты молодец"]


class Mascot:
    """Lives in the bottom-right corner of the menus: blinks, follows your taps with her eyes,
    sways to music, sneezes, falls asleep when nothing happens, says little things."""
    ROWS = (MASCOT_H + 2) // 2          # 16 text rows (one spare pixel row for swaying)

    def __init__(self):
        self.music = False
        self.last_poke = time.monotonic()
        self.look, self.look_until = 0, 0.0
        self.mood, self.mood_until = "", 0.0       # happy / sneeze / sneeze-pre
        self.next_blink = time.monotonic() + 3
        self.next_event = time.monotonic() + random.uniform(25, 50)
        self.bubble, self.bubble_until = "", 0.0
        self.drawn = {}                  # row -> the line put() left there when we drew
        self.last_frame = None
        self.x0 = self.y0 = 0

    @property
    def on(self):
        return UI.get("mascot", "on") == "on"

    def say(self, text, seconds=3.0):
        self.bubble, self.bubble_until = text, time.monotonic() + seconds

    def poke(self):
        """Any key or tap: wake up."""
        if time.monotonic() - self.last_poke > 45:
            self.mood, self.mood_until = "happy", time.monotonic() + 1.2
            self.say("ой, привет!", 2)
        self.last_poke = time.monotonic()

    def saw_tap(self, x, y):
        self.poke()
        if self.contains(x, y):
            self.mood, self.mood_until = "happy", time.monotonic() + 1.5
            self.say(random.choice(["мяу!", "хи-хи", "щекотно!", "♥"]), 2)
            return True
        middle = self.x0 + getattr(self, "w", MASCOT_W) // 2
        self.look = -1 if x < middle - 3 else 1 if x > middle + 3 else 0
        self.look_until = time.monotonic() + 3
        return False

    def cheer(self, text="♥"):
        self.mood, self.mood_until = "happy", time.monotonic() + 1.5
        self.say(text, 2)

    def contains(self, x, y):
        return self.x0 <= x < self.x0 + getattr(self, "w", MASCOT_W) and \
            self.y0 <= y < self.y0 + getattr(self, "rows_used", self.ROWS)

    @staticmethod
    def _small_face(name):
        """The small sprite's face arguments for a face name."""
        return {"idle": ("open", 0, "smile"), "look_left": ("open", -1, "smile"),
                "look_right": ("open", 1, "smile"), "blink": ("blink", 0, "smile"),
                "happy": ("happy", 0, "open"), "sneeze": ("squint", 0, "open"),
                "sneeze_pre": ("squint", 0, "o"), "sleep": ("blink", 0, "o")}[name]

    def face_name(self, now):
        """Which face to show now (also runs her little moods and sayings)."""
        asleep = now - self.last_poke > 60
        if self.mood and now > self.mood_until:
            if self.mood == "sneeze-pre":                 # >_< … then: апчхи!
                self.mood, self.mood_until = "sneeze", now + 1.0
                self.say("апчхи!", 1.5)
            else:
                self.mood = ""
        if now > self.next_event and not asleep:
            self.next_event = now + random.uniform(35, 80)
            if random.random() < 0.35:
                self.mood, self.mood_until = "sneeze-pre", now + 0.6
            else:
                self.say(random.choice(MASCOT_PHRASES + (["❄ снежок!"] if SNOW.on else [])), 3)
        if asleep:
            if int(now) % 3 == 0 and not self.bubble:
                self.say("z z z", 1.5)
            return "sleep"
        if self.mood == "happy":
            return "happy"
        if self.mood == "sneeze":
            return "sneeze"
        if self.mood == "sneeze-pre":
            return "sneeze_pre"
        if now > self.next_blink:
            if now > self.next_blink + 0.15:
                self.next_blink = now + random.uniform(2.5, 6)
            return "blink"
        look = self.look if now < self.look_until else 0
        return {-1: "look_left", 1: "look_right"}.get(look, "idle")

    def tick(self, top_limit=1):
        """Draw her (only the rows that changed or that other drawing wiped)."""
        if not self.on:
            return
        cols, rows = term_size()
        now = time.monotonic()
        big = cols >= 70 and rows >= 44                  # room for the detailed version?
        w, h = (MASCOT_HD_W, MASCOT_HD_H) if big else (MASCOT_W, MASCOT_H)
        self.w, self.rows_used = w, (h + 2) // 2
        if not big and (cols < 44 or rows < 30):
            return
        self.x0, self.y0 = cols - w, rows - 2 - self.rows_used
        if self.y0 < top_limit:
            return
        sway = 1 if self.music and now - self.last_poke < 60 and int(now * 2.2) % 2 else 0
        blank = b"\0\0\0" * w
        if big:
            body = mascot_hd_frame(self.face_name(now))
        else:
            body = bytearray()
            for row in _mascot_face(_mascot_base(), *self._small_face(self.face_name(now))):
                for ch in row:
                    body += bytes(MASCOT_PALETTE.get(ch) or (0, 0, 0))
            body = bytes(body)
        rgb = blank * (1 + sway) + body + blank * (1 - sway)
        lines = rgb_rows(rgb, w, h + 2, "color")
        frame_changed = lines != self.last_frame
        self.last_frame = lines
        out = []
        for i, line in enumerate(lines):
            r = self.y0 + i
            if frame_changed or self.drawn.get(r) != _lines.get(r):
                out.append(f"{CSI}{r};{self.x0}H{line}")
                self.drawn[r] = _lines.get(r)
            spans = _occupied.setdefault(r, [])
            if (self.x0, cols) not in spans:
                spans.append((self.x0, cols))
        for r in list(self.drawn):                      # rows she left (she got smaller or moved)
            if isinstance(r, int) and not (self.y0 - 1 <= r < self.y0 + len(lines)):
                self.drawn.pop(r, None)
        # the speech bubble, just above her head
        br = self.y0 - 1
        text = f"« {self.bubble} »" if self.bubble and now < self.bubble_until else ""
        key = ("bubble", text)
        if self.drawn.get(br) != (key, _lines.get(br)):
            width = disp_width(text)
            out.append(f"{CSI}{br};{max(1, cols - 22)}H{CSI}0m{' ' * 22}")
            if text:
                out.append(f"{CSI}{br};{max(1, cols - width - 1)}H{CSI}38;5;189m{text}{CSI}0m")
            self.drawn[br] = (key, _lines.get(br))
        if out:
            sys.stdout.write("".join(out))
            sys.stdout.flush()

    def forget(self):
        self.drawn.clear()
        self.last_frame = None


MASCOT = Mascot()


# ====================================================================== pictures

def _rgb_rows(buf, w, h, mode="color"):
    """An RGB24 picture as text rows of half blocks (one cell = 2 vertical pixels)."""
    rows = []
    row_bytes = w * 3
    for y in range(0, h - 1, 2):
        top_px = buf[y * row_bytes:(y + 1) * row_bytes]
        bot_px = buf[(y + 1) * row_bytes:(y + 2) * row_bytes]
        line = []
        last = None
        for x in range(0, row_bytes, 3):
            if mode == "color":
                key = top_px[x:x + 3] + bot_px[x:x + 3]
                if key != last:   # only send colour codes when they change
                    line.append(f"{CSI}38;2;{key[0]};{key[1]};{key[2]};"
                                f"48;2;{key[3]};{key[4]};{key[5]}m")
                    last = key
                line.append("▀")
            else:
                a = sum(top_px[x:x + 3]) // 3
                b = sum(bot_px[x:x + 3]) // 3
                if mode == "gray":
                    key = (232 + a * 23 // 255, 232 + b * 23 // 255)
                    if key != last:
                        line.append(f"{CSI}38;5;{key[0]};48;5;{key[1]}m")
                        last = key
                    line.append("▀")
                else:
                    line.append(ASCII_RAMP[(a + b) // 2 * (len(ASCII_RAMP) - 1) // 255])
        line.append(CSI + "0m")
        rows.append("".join(line))
    return tuple(rows)


rgb_rows = functools.lru_cache(maxsize=256)(_rgb_rows)    # covers: turned into text only once


def draw_rgb(buf, w, h, top=1, left=1, mode="color", cache=True):
    """Draw an RGB24 image at (top, left). Video frames pass cache=False."""
    out = []
    for i, line in enumerate((rgb_rows if cache else _rgb_rows)(bytes(buf), w, h, mode)):
        r = top + i
        out.append(f"{CSI}{r};{left}H{line}")
        _lines.pop(r, None)
        spans = _occupied.setdefault(r, [])
        if (left, left + w - 1) not in spans:
            spans.append((left, left + w - 1))
    sys.stdout.write("".join(out))


def thumb_rows(pic, mark="♪"):
    """Three text rows for a little list picture, or a quiet placeholder while it loads."""
    img = get_thumb(pic, THUMB_W, THUMB_H) if pic else False
    if img:
        return rgb_rows(img, THUMB_W, THUMB_H, IMAGE["mode"])
    return (f"{DARK}· ·· ·{CSI}0m", f"{DIM}  {mark}   {CSI}0m", f"{DARK}· ·· ·{CSI}0m")


def load_image(w, h, path=None, data=None, seek=None):
    """Decode a picture (file, or bytes like a JPEG) into RGB24 of size w x h."""
    cmd = ["ffmpeg", "-loglevel", "quiet"]
    if seek:
        cmd += ["-ss", str(seek)]
    if path:
        cmd += ["-i", path, "-map", "0:v:0"]
    else:
        cmd += ["-i", "-"]
    cmd += ["-frames:v", "1", "-vf",
            f"scale={w}:{h}:force_original_aspect_ratio=increase:flags=lanczos,crop={w}:{h},"
            f"unsharp=3:3:0.6",
            "-f", "rawvideo", "-pix_fmt", "rgb24", "-"]
    try:
        res = subprocess.run(cmd, input=data, capture_output=True, timeout=15,
                             stdin=None if data is not None else DEVNULL, **LOW)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return res.stdout if len(res.stdout) == w * h * 3 else None


# ====================================================================== sound output

class AudioOut:
    """Plays sound through mpv (preferred, controllable) or ffplay.

    mpv stays open between songs (it just loads the next one), seeks inside the song it
    is already playing, and can load the next song in advance — so switching is quick and
    seeking never interrupts the sound."""

    def __init__(self, enabled=True):
        self.kind = None
        if enabled:
            self.kind = "mpv" if shutil.which("mpv") else "ffplay" if shutil.which("ffplay") else None
        self.proc = None
        self.sock = os.path.join(tempfile.gettempdir(), f"termplay-{os.getpid()}.sock")
        self.volume = 100
        self.paused = False
        self.preloaded = None
        self.started_at = 0.0

    def _spawn_mpv(self):
        try:
            os.remove(self.sock)
        except OSError:
            pass
        cmd = ["mpv", "--no-video", "--really-quiet", "--no-terminal", "--idle=yes",
               "--keep-open=always",                    # stop at the end of a song (termplay picks the next)
               "--prefetch-playlist=yes",               # load the song that comes next in advance
               f"--volume={self.volume}", f"--input-ipc-server={self.sock}",
               "--cache=yes", "--cache-secs=60", "--demuxer-readahead-secs=30", "--audio-buffer=0.5"]
        self.proc = subprocess.Popen(cmd, stdin=DEVNULL, stdout=DEVNULL, stderr=DEVNULL)
        deadline = time.monotonic() + 4
        while time.monotonic() < deadline and not os.path.exists(self.sock):
            time.sleep(0.02)

    def start(self, src, t=0.0):
        self.paused = False
        self.started_at = time.monotonic()
        if not self.kind:
            return
        if self.kind == "ffplay":
            self.stop()
            cmd = ["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet", "-volume", str(min(100, self.volume))]
            if t > 0:
                cmd += ["-ss", f"{t:.2f}"]
            self.proc = subprocess.Popen(cmd + [src], stdin=DEVNULL, stdout=DEVNULL, stderr=DEVNULL)
            return
        if not self.alive():
            self._spawn_mpv()
        self._ipc("set_property", "start", f"{t:.2f}" if t > 0 else "none")
        if self.preloaded == src and t <= 0 and self._ipc("playlist-next", "force"):
            self._ipc("playlist-clear")             # it was loaded in advance: starts at once
        else:
            self._ipc("loadfile", src, "replace")
        self.preloaded = None
        self._ipc("set_property", "pause", False)

    def preload(self, src):
        """Start loading the next song in the background (mpv only)."""
        if self.kind == "mpv" and src and self.alive() and self.preloaded != src:
            self._ipc("playlist-clear")
            if self._ipc("loadfile", src, "append"):
                self.preloaded = src

    def seek(self, t):
        """Jump inside the song that is playing. Returns False if that is not possible."""
        if self.kind == "mpv" and self.alive():
            msg = self._ipc("seek", max(0.0, t), "absolute")
            return bool(msg) and msg.get("error") == "success"
        return False

    def ended(self):
        """The song has finished (mpv keeps the end of the song open)."""
        if self.kind != "mpv":
            return self.kind is not None and not self.alive()
        if not self.alive():
            return True
        if time.monotonic() - self.started_at < 3:
            return False
        msg = self._ipc("get_property", "eof-reached")
        if msg and msg.get("data") is True:
            return True
        msg = self._ipc("get_property", "idle-active")
        return bool(msg) and msg.get("data") is True

    def alive(self):
        return self.proc is not None and self.proc.poll() is None

    def _ipc(self, *command):
        """Send a command to mpv's control socket; returns the reply or None."""
        if self.kind != "mpv" or not self.alive() or not hasattr(socket, "AF_UNIX"):
            return None
        try:
            with socket.socket(socket.AF_UNIX) as s:
                s.settimeout(0.5)
                s.connect(self.sock)
                s.sendall((json.dumps({"command": list(command), "request_id": 7}) + "\n").encode())
                data = b""
                while True:
                    chunk = s.recv(4096)
                    if not chunk:
                        return None
                    data += chunk
                    for line in data.split(b"\n"):
                        try:
                            msg = json.loads(line)
                        except ValueError:
                            continue
                        if msg.get("request_id") == 7:
                            return msg
        except OSError:
            return None

    def set_pause(self, paused):
        self.paused = paused
        if not self.alive():
            return
        if self._ipc("set_property", "pause", paused) is None and hasattr(signal, "SIGSTOP"):
            self.proc.send_signal(signal.SIGSTOP if paused else signal.SIGCONT)

    def set_volume(self, volume):
        self.volume = max(0, min(100, volume))
        self._ipc("set_property", "volume", self.volume)

    def change_volume(self, delta):
        self.volume = max(0, min(130, self.volume + delta))
        self._ipc("set_property", "volume", self.volume)

    def media_title(self):
        msg = self._ipc("get_property", "media-title")
        data = msg.get("data") if msg else None
        return data if isinstance(data, str) and data.strip() else None

    def stop(self):
        """Silence. mpv stays open (ready for the next song); ffplay is closed."""
        if self.kind == "mpv" and self.alive():
            if self._ipc("stop") is not None:
                self.preloaded = None
                return
        self.close()

    def close(self):
        """Close the sound player completely (when leaving the player)."""
        if self.alive():
            try:
                if hasattr(signal, "SIGCONT"):
                    self.proc.send_signal(signal.SIGCONT)
                self.proc.kill()
                self.proc.wait(timeout=2)
            except Exception:
                pass
        self.proc = None
        self.preloaded = None


# ====================================================================== media info

def probe(path):
    """Return a dict with size, fps, duration, title, artist, has_video/audio/cover."""
    out = subprocess.run(
        ["ffprobe", "-v", "error", "-print_format", "json", "-show_streams", "-show_format", path],
        capture_output=True, text=True, timeout=30,
    )
    if out.returncode != 0:
        raise ValueError("не удалось прочитать файл")
    data = json.loads(out.stdout)
    fmt = data.get("format", {})
    tags = {k.lower(): v for k, v in fmt.get("tags", {}).items()}
    info = {"has_video": False, "has_audio": False, "has_cover": False,
            "duration": float(fmt.get("duration", 0) or 0),
            "title": tags.get("title") or os.path.splitext(os.path.basename(path))[0],
            "artist": tags.get("artist", ""), "album": tags.get("album", "")}
    for s in data.get("streams", []):
        if s.get("codec_type") == "audio":
            info["has_audio"] = True
            for k, v in s.get("tags", {}).items():   # some formats keep tags here
                if k.lower() in ("title", "artist", "album") and not tags.get(k.lower()):
                    info[k.lower()] = v
        elif s.get("codec_type") == "video":
            if s.get("disposition", {}).get("attached_pic"):
                info["has_cover"] = True              # album art inside an mp3
            elif not info["has_video"]:
                info["has_video"] = True
                info["width"], info["height"] = int(s["width"]), int(s["height"])
                num, den = (s.get("avg_frame_rate") or "25/1").split("/")
                fps = float(num) / float(den) if float(den) else 25.0
                info["fps"] = fps if 1 <= fps <= 120 else 25.0
    return info


# ====================================================================== video

class VideoPlayer:
    def __init__(self, path, info, opts, audio, ctx):
        self.path, self.info, self.opts, self.audio = path, info, opts, audio
        self.header = (ctx.get("index", "") + "  ") if ctx.get("index") else ""
        self.mode = opts.mode
        self.fps = info["fps"]
        self.duration = info["duration"]
        cols, rows = term_size()
        self.cols, self.rows = cols, rows
        if opts.width:
            cols = min(cols, opts.width)
        vw, vh = info["width"], info["height"]
        scale = min(cols / vw, max(2, rows - 8) * 2 / vh)
        self.w = max(2, int(vw * scale))
        self.h = max(2, int(vh * scale))
        if self.mode == "ascii":
            self.h //= 2                          # one char per pixel, cells are tall
        self.h -= self.h % 2
        self.left = max(1, (self.cols - self.w) // 2 + 1)
        self.buttons = Buttons([("|◀", "p"), ("◀◀", "left"),
                                (lambda: " ▶ " if self.paused else "❚❚", " "),
                                ("▶▶", "right"), ("▶|", "n"), ("−", "-"), ("+", "+"), ("✕", "q")], gap=2)
        self.wave = None
        self.video = None
        self.paused = False
        self.bar_x, self.bar_w = 3, max(4, self.cols - 4)
        if info["has_audio"]:
            threading.Thread(target=self._load_wave, daemon=True).start()

    def _load_wave(self):
        self.wave = waveform(self.path, self.bar_w * 2)

    def start(self, t):
        self.stop()
        self.position = max(0.0, min(t, max(0.0, self.duration - 0.5)))
        pix_fmt = "rgb24" if self.mode == "color" else "gray"
        self.video = subprocess.Popen(
            ["ffmpeg", "-loglevel", "quiet", "-ss", f"{self.position:.2f}", "-i", self.path,
             "-an", "-vf", f"scale={self.w}:{self.h}:flags=area", "-r", f"{self.fps}",
             "-f", "rawvideo", "-pix_fmt", pix_fmt, "-"],
            stdout=subprocess.PIPE, stdin=DEVNULL, bufsize=self.w * self.h * 3 * 4)
        if self.info["has_audio"]:
            self.audio.start(self.path, self.position)
        self.clock_start = time.monotonic()
        self.frame_index = 0
        self.paused = False
        clear_screen()

    def stop(self):
        if self.video and self.video.poll() is None:
            self.video.kill()
            self.video.wait()
        self.video = None
        self.audio.stop()

    def render(self, buf):
        w, h = self.w, self.h
        if self.mode == "color":
            draw_rgb(buf, w, h, left=self.left, cache=False)
            return
        out = []
        if self.mode == "gray":
            for y in range(0, h, 2):
                top, bot = buf[y * w:(y + 1) * w], buf[(y + 1) * w:(y + 2) * w]
                line, last = [f"{CSI}{y // 2 + 1};{self.left}H"], None
                for x in range(w):
                    key = (232 + top[x] * 23 // 255, 232 + bot[x] * 23 // 255)
                    if key != last:
                        line.append(f"{CSI}38;5;{key[0]};48;5;{key[1]}m")
                        last = key
                    line.append("▀")
                out.append("".join(line) + CSI + "0m")
        else:
            n = len(ASCII_RAMP) - 1
            for y in range(h):
                out.append(f"{CSI}{y + 1};{self.left}H" +
                           "".join(ASCII_RAMP[v * n // 255] for v in buf[y * w:(y + 1) * w]))
        sys.stdout.write("".join(out))

    def status(self, t):
        cols, rows = self.cols, self.rows
        put(rows - 6, center(self.header + self.info["title"], cols - 1), WHITE)
        frac = t / self.duration if self.duration else 0
        draw_seek(rows - 5, self.bar_x, self.bar_w, frac, self.wave, SOFT_WHITE)
        put(rows - 3, time_row(t, self.duration, cols))
        self.buttons.draw(rows - 1, cols, active=" ")
        sys.stdout.flush()

    def seek_from_tap(self, x):
        frac = (x - self.bar_x) / max(1, self.bar_w - 1)
        self.start(max(0.0, min(1.0, frac)) * self.duration)

    def run(self):
        """Play until the end or a key; returns 'end', 'next', 'prev' or 'quit'."""
        frame_size = self.w * self.h * (3 if self.mode == "color" else 1)
        frame_time = 1.0 / self.fps
        self.start(0.0)
        try:
            while True:
                ev = read_key(0.1 if self.paused else 0)
                now = self.position + self.frame_index * frame_time
                if isinstance(ev, tuple) and ev[0] == "tap" and self.rows - 6 <= ev[2] <= self.rows - 3 \
                        and self.duration:
                    self.seek_from_tap(ev[1])        # tap on the bar = jump there
                    continue
                key = tap_to_key(ev, self.buttons)
                if key in ("q", "n", "p"):
                    return {"q": "quit", "n": "next", "p": "prev"}[key]
                if key == " ":
                    self.paused = not self.paused
                    self.audio.set_pause(self.paused)
                    if self.paused:
                        self.pause_started = time.monotonic()
                    else:     # shift the clock so the video does not try to "catch up"
                        self.clock_start += time.monotonic() - self.pause_started
                if key in ("+", "up", "-", "down"):
                    self.audio.change_volume(10 if key in ("+", "up") else -10)
                if key in ("left", "right"):
                    self.start(now + (-10 if key == "left" else 10))
                    continue
                if self.paused:
                    self.status(now)
                    continue

                # drop frames if the terminal is too slow to keep up with the sound
                target = int((time.monotonic() - self.clock_start) / frame_time)
                while self.frame_index < target - 1:
                    if len(self.video.stdout.read(frame_size)) < frame_size:
                        return "end"
                    self.frame_index += 1
                buf = self.video.stdout.read(frame_size)
                if len(buf) < frame_size:
                    return "end"
                self.frame_index += 1
                self.render(buf)
                self.status(self.position + self.frame_index * frame_time)
                wait_with_keys(self.frame_index * frame_time - (time.monotonic() - self.clock_start))
        finally:
            self.stop()


# ====================================================================== music + radio

class Spectrum:
    """Tiny pure-Python spectrum analyser (Goertzel filters, no numpy needed)."""

    def __init__(self, bands, rate):
        lo, hi = 60.0, rate * 0.45
        self.coeffs = [2 * math.cos(2 * math.pi * lo * (hi / lo) ** (i / max(1, bands - 1)) / rate)
                       for i in range(bands)]
        self.levels = [0.0] * bands
        self.ref = 1.0

    def update(self, samples):
        powers = []
        for c in self.coeffs:
            s1 = s2 = 0.0
            for x in samples:
                s1, s2 = x + c * s1 - s2, s1
            powers.append(math.log10(1 + max(0.0, s1 * s1 + s2 * s2 - c * s1 * s2)))
        self.ref = max(self.ref * 0.997, max(powers), 1.0)   # automatic gain
        for i, p in enumerate(powers):
            v = p / self.ref
            self.levels[i] = v if v > self.levels[i] else self.levels[i] * 0.75 + v * 0.25
        return self.levels

    def fall(self):
        self.levels = [v * 0.8 for v in self.levels]
        return self.levels


def bar_color(t, mode):
    if mode != "color":
        return ""
    return f"{CSI}38;5;{243 + int(t * 12)}m"      # grey at the bottom, white on top


def draw_bars(levels, top, height, cols, mode):
    n = len(levels)
    bw = max(1, cols // n)
    pad = " " * ((cols - bw * n) // 2)
    out = []
    for r in range(height):
        from_bottom = height - 1 - r
        cells = []
        for lv in levels:
            fill = lv * height - from_bottom
            if mode == "ascii":
                ch = "#" if fill >= 0.5 else " "
            else:
                ch = "█" if fill >= 1 else " " if fill <= 0 else BAR_CHARS[int(fill * 8)]
            cells.append(ch * (bw - 1) + " " if bw > 1 else ch)
        out.append(f"{CSI}{top + r};1H{CSI}2K{pad}{bar_color(from_bottom / max(1, height - 1), mode)}"
                   f"{''.join(cells)}{CSI}0m")
    sys.stdout.write("".join(out))


REPEAT_NAMES = {"off": "повтор выключен", "all": "повтор: весь список", "one": "повтор: эта песня"}


class MusicPlayer:
    """'Now playing' for a song file or a radio stream."""
    RATE = 8000
    FPS = 20
    WINDOW = 256

    def __init__(self, src, opts, audio, ctx, title, subtitle="",
                 duration=0.0, live=False, cover=False, station=None, art=None):
        self.src, self.opts, self.audio, self.ctx = src, opts, audio, ctx
        self.title, self.subtitle, self.duration, self.live = title, subtitle, duration, live
        self.station = station
        self.stream = src.startswith(("http://", "https://")) and not live
        self.art_src = src if cover else art or (station or {}).get("favicon") or None
        self.art_pending = None
        self.viz = None
        self.paused = False
        self.window = [0.0] * self.WINDOW
        self.now_playing = None
        self.last_title = 0.0
        self.flash = ("", 0.0)
        self.wave = None
        play = (lambda: " ▶ " if self.paused else "❚❚", " ")
        if live:
            controls = [("|◀", "p"), play, ("▶|", "n")]
            if station:
                controls.append((lambda: "★" if is_favorite(self.station) else "☆", "f"))
        else:
            controls = [(lambda: "⟲¹" if ctx.get("repeat") == "one" else "⟲", "r"),
                        ("|◀", "p"), play, ("▶|", "n"), ("⤮", "s")]
        label = "◎ моя волна" if ctx.get("wave") else "радио" if live else "сейчас играет"
        self.view = NowPlayingView(opts, label, controls)

    def start(self, t=0.0):
        """Start the song (sound + equalizer) at t seconds."""
        self.start_viz(t)
        self.audio.start(self.src, self.position)
        self.clock_start = time.monotonic()
        self.preloaded_next = False

    def start_viz(self, t):
        """(Re)start only the equalizer's copy of the sound at t seconds."""
        if self.viz and self.viz.poll() is None:
            self.viz.kill()
            self.viz.wait()
        self.position = max(0.0, min(t, self.duration - 1)) if self.duration else 0.0
        cmd = ["ffmpeg", "-loglevel", "quiet"]
        if self.position:
            cmd += ["-ss", f"{self.position:.2f}"]
        if self.stream:
            cmd += ["-re"]      # the equalizer reads at listening speed: no second full download
        cmd += ["-i", self.src, "-vn", "-ac", "1", "-ar", str(self.RATE), "-f", "s16le", "-"]
        self.viz = subprocess.Popen(cmd, stdout=subprocess.PIPE, stdin=DEVNULL, stderr=DEVNULL, **LOW)
        self.clock_start = time.monotonic()
        self.last_sync = time.monotonic()
        self.frames = 0
        self.paused = False
        self.buffer = b""

    def jump(self, t):
        """Seek: the sound jumps inside the song that is already playing (no break, no
        new download); only the equalizer is restarted."""
        if self.audio.seek(max(0.0, min(t, self.duration - 1))):
            self.start_viz(t)
            self.audio.set_pause(False)
        else:
            self.start(t)

    def stop(self):
        if self.viz and self.viz.poll() is None:
            self.viz.kill()
            self.viz.wait()
        self.viz = None
        self.audio.stop()

    def _load_wave(self):
        self.wave = waveform(self.src, self.view.bar_w * 2)

    def layout(self):
        side = self.view.plan(bool(self.art_src))
        pixels = None
        if side:
            if self.art_src.startswith(("http://", "https://")):
                pixels = get_thumb(self.art_src, side, side)     # never wait: it appears when loaded
                if pixels is None:
                    self.art_pending = (self.art_src, side)
            else:
                pixels = fetch_picture(self.art_src, side, side)
            if not pixels and not self.art_pending:
                self.view.plan(False)
        self.view.set_art(pixels or None)
        self.draw_header()
        self.spectrum = Spectrum(28, self.RATE)
        if not self.live and not self.stream and self.duration and self.wave is None:
            threading.Thread(target=self._load_wave, daemon=True).start()

    def draw_header(self):
        if self.ctx.get("wave"):
            self.view.draw_static(buttons=[("♥", "like"), ("✕", "dislike")])
        else:
            self.view.draw_static(self.ctx.get("index", ""))

    def check_art(self):
        """A cover from the internet arrived: show it (the screen kept a place for it)."""
        if self.art_pending:
            pixels = get_thumb(*self.art_pending, self.art_pending[1])
            if pixels is not None:
                self.art_pending = None
                if pixels:
                    self.view.set_art(pixels)
                    self.draw_header()

    def played(self):
        if self.stream:          # streams: by the clock, corrected by the sound player itself
            if self.paused:
                return self.pause_pos
            now = time.monotonic()
            if now - getattr(self, "last_sync", 0) > 1.0:
                self.last_sync = now
                msg = self.audio._ipc("get_property", "time-pos")
                pos = (msg or {}).get("data")
                if isinstance(pos, (int, float)) and pos > 0:
                    self.clock_start = now - (pos - self.position)
            return self.position + (now - self.clock_start)
        return self.position + self.frames / self.FPS

    def draw(self, levels):
        v = self.view
        if self.live and time.monotonic() - self.last_title > 2:
            self.last_title = time.monotonic()
            live_title = self.audio.media_title()
            if live_title and live_title != self.src:
                self.now_playing = live_title
        v.draw_text(self.title, self.now_playing or self.subtitle)
        v.draw_viz(levels, alive=not self.paused)
        if self.live:
            v.draw_live(time.monotonic() - self.clock_start, self.paused)
            v.draw_controls(active=" ")
        else:
            v.draw_seek(self.played(), self.duration, self.wave)
            on = {k for k, flag in (("r", self.ctx.get("repeat", "off") != "off"),
                                    ("s", self.ctx.get("shuffle"))) if flag}
            v.draw_controls(active=on | {" "}, dim={"r", "s"} - on)
        v.draw_volume(self.audio.volume)
        if time.monotonic() < self.flash[1]:
            v.draw_footer(self.flash[0], flash=True)
        else:
            nxt = self.ctx.get("next")
            v.draw_footer(f"далее · {nxt}" if nxt else "")
        sys.stdout.flush()
        SNOW.tick()

    def feed(self, chunk):
        n = len(chunk) // 2
        samples = [int.from_bytes(chunk[i * 2:i * 2 + 2], "little", signed=True) / 32768.0
                   for i in range(n)]
        self.window = (self.window + samples)[-self.WINDOW:]

    def say(self, text):
        self.flash = (text, time.monotonic() + 2)

    def handle(self, key):
        """Returns 'quit'/'next'/'prev' to leave, True if the sound restarted, else None."""
        if isinstance(key, tuple) and key[0] == "seek":
            if not self.live and self.duration:
                self.jump(key[1] * self.duration)
                return True
            return None
        if isinstance(key, tuple) and key[0] == "vol":
            self.audio.set_volume(int(key[1] * 100))
            return None
        if key in ("q", "n", "p"):
            return {"q": "quit", "n": "next", "p": "prev"}[key]
        if key in ("like", "dislike") and self.ctx.get("wave") and self.subtitle:
            if key == "like":
                self.ctx["wave"].like(self.subtitle)
                self.say(f"♥ волна запомнила: {self.subtitle}")
            else:
                self.ctx["wave"].ban(self.subtitle)
                return "next"
        elif key == "f" and self.station:
            self.say("★ в избранном" if toggle_favorite(self.station) else "убрано из избранного")
        elif key == "r" and not self.live:
            order = ["off", "all", "one"]
            self.ctx["repeat"] = order[(order.index(self.ctx.get("repeat", "off")) + 1) % 3]
            self.say(REPEAT_NAMES[self.ctx["repeat"]])
        elif key == "s" and not self.live:
            self.ctx["shuffle"] = not self.ctx.get("shuffle")
            self.say("вперемешку" if self.ctx["shuffle"] else "по порядку")
        elif key == " ":
            self.paused = not self.paused
            if self.paused:
                self.pause_pos = self.played() if self.stream else 0
                self.audio.set_pause(True)
                self.pause_started = time.monotonic()
            elif self.live:     # live radio: reconnect instead of lagging behind
                self.start(0.0)
                return True
            else:
                self.audio.set_pause(False)
                self.clock_start += time.monotonic() - self.pause_started
        elif key in ("+", "up", "-", "down"):
            self.audio.change_volume(10 if key in ("+", "up") else -10)
        elif key in ("left", "right") and not self.live and self.duration:
            self.jump(self.played() + (-10 if key == "left" else 10))
            return True
        return None

    def run(self):
        """Returns 'end', 'next', 'prev' or 'quit'."""
        frame_bytes = self.RATE // self.FPS * 2
        frame_time = 1.0 / self.FPS
        self.layout()
        self.start(0.0)
        try:
            while True:
                ev = read_key(0)
                if isinstance(ev, tuple) and ev[0] == "tap":
                    ev = self.view.hit(ev[1], ev[2]) or " "
                result = self.handle(ev)
                if isinstance(result, str):
                    return result
                if result:
                    continue
                if self.paused:
                    self.draw(self.spectrum.fall())
                    wait_with_keys(0.1)
                    continue

                if self.live:
                    # radio arrives in real time: take whatever is there
                    fd = self.viz.stdout.fileno()
                    if select.select([fd], [], [], 0)[0]:
                        data = os.read(fd, 65536)
                        if not data and not self.audio.alive():
                            return "end"
                        self.buffer = (self.buffer + data)[-frame_bytes * 4:]
                    if len(self.buffer) >= frame_bytes:
                        self.feed(self.buffer[-frame_bytes:])
                        self.buffer = b""
                        levels = self.spectrum.update(self.window)
                    else:
                        levels = self.spectrum.fall()
                    self.draw(levels)
                    wait_with_keys(frame_time)
                    continue

                if self.stream:
                    self.check_art()
                    fd = self.viz.stdout.fileno()
                    if select.select([fd], [], [], 0)[0]:
                        data = os.read(fd, 65536)
                        self.buffer = (self.buffer + data)[-frame_bytes * 4:]
                    if len(self.buffer) >= frame_bytes:
                        self.feed(self.buffer[-frame_bytes:])
                        self.buffer = b""
                        levels = self.spectrum.update(self.window)
                    else:
                        levels = self.spectrum.fall()
                    self.draw(levels)
                    if time.monotonic() - getattr(self, "last_end_check", 0) > 0.5:
                        self.last_end_check = time.monotonic()
                        if self.audio.ended():
                            return "end"
                        # a few seconds in: start loading the next song in the background
                        if not self.preloaded_next and self.played() > 4 and self.ctx.get("next_src"):
                            self.preloaded_next = True
                            self.audio.preload(self.ctx["next_src"])
                    if not self.audio.kind and self.duration and self.played() > self.duration + 1.5:
                        return "end"
                    wait_with_keys(1 / 12)
                    continue

                # song file: decode in step with the clock so the wave matches the sound
                target = int((time.monotonic() - self.clock_start) / frame_time)
                while self.frames < target - 1:
                    if len(self.viz.stdout.read(frame_bytes)) < frame_bytes:
                        return "end"
                    self.frames += 1
                chunk = self.viz.stdout.read(frame_bytes)
                if len(chunk) < frame_bytes:
                    return "end"
                self.frames += 1
                self.feed(chunk)
                self.draw(self.spectrum.update(self.window))
                wait_with_keys(self.frames * frame_time - (time.monotonic() - self.clock_start))
        finally:
            self.stop()


# ====================================================================== playlists

def collect_files(path, shuffle):
    if os.path.isdir(path):
        files = []
        for root, _, names in os.walk(path):
            files += [os.path.join(root, n) for n in names
                      if os.path.splitext(n)[1].lower() in MEDIA_EXT]
        files.sort(key=str.lower)
    else:
        files = [path]
    if shuffle:
        random.shuffle(files)
    return files


def play_list(items, opts, make_player, start=0, name=None, more=None, ctx=None, source=None):
    """Play items; n/p move around, q quits. Handles repeat (off/all/one) and shuffle,
    which the player screen can switch through the shared `ctx` dictionary.
    `more()` (optional) returns new items when the list is about to end: an endless stream."""
    audio = AudioOut(not opts.no_audio)
    name = name or (lambda it: os.path.splitext(os.path.basename(str(it)))[0])
    n = len(items)
    order = list(range(n))
    pos = max(0, min(start, n - 1))
    ctx = dict(ctx or {}, repeat="off", shuffle=False)
    fetching = {"busy": False, "new": []}
    shuffled = False
    errors = 0
    direction = 1
    with fullscreen():
        try:
            while 0 <= pos < n:
                if more:                               # endless: the next songs come in the background
                    if pos >= n - 5 and not fetching["busy"] and not fetching["new"]:
                        fetching["busy"] = True

                        def fetch():
                            try:
                                fetching["new"] = [it for it in more() if it]
                            except Exception:
                                fetching["new"] = []
                            fetching["busy"] = False
                        threading.Thread(target=fetch, daemon=True).start()
                    waited = time.monotonic()
                    while pos >= n - 1 and fetching["busy"] and time.monotonic() - waited < 20:
                        put(2, " " + DIM + "◎ подбираю следующие песни…")
                        sys.stdout.flush()
                        time.sleep(0.2)
                    if fetching["new"]:
                        items = list(items) + fetching["new"]
                        fetching["new"] = []
                        order += list(range(n, len(items)))
                        n = len(items)
                if ctx["shuffle"] != shuffled:          # the shuffle button was pressed
                    current = order[pos]
                    if ctx["shuffle"]:
                        rest = [j for j in range(n) if j != current]
                        random.shuffle(rest)
                        order, pos = [current] + rest, 0
                    else:
                        order, pos = list(range(n)), current
                    shuffled = ctx["shuffle"]
                i = order[pos]
                if pos + 1 < n:
                    ctx["next"] = name(items[order[pos + 1]])
                else:
                    ctx["next"] = name(items[order[0]]) if ctx["repeat"] == "all" and n > 1 else ""
                ctx["index"] = f"{pos + 1}/{n}" if n > 1 else ""
                ctx["next_src"] = source(items[order[pos + 1]]) if source and pos + 1 < n else None
                try:
                    player = make_player(items[i], audio, ctx)
                    errors = 0
                except Exception as e:   # broken file: show it and skip
                    errors += 1
                    clear_screen()
                    put(2, " " + fit(f"пропускаю {name(items[i])}: {e}", term_size()[0] - 2), DIM)
                    sys.stdout.flush()
                    time.sleep(1)
                    if errors >= n:
                        break
                    pos += direction
                    continue
                action = player.run()
                if action == "quit":
                    break
                if ctx["shuffle"] != shuffled:
                    continue_from = order[pos]
                    if ctx["shuffle"]:
                        rest = [j for j in range(n) if j != continue_from]
                        random.shuffle(rest)
                        order, pos = [continue_from] + rest, 0
                    else:
                        order, pos = list(range(n)), continue_from
                    shuffled = ctx["shuffle"]
                if action == "end" and ctx["repeat"] == "one":
                    continue
                direction = -1 if action == "prev" else 1
                pos = max(0, pos - 1) if action == "prev" else pos + 1
                if pos >= n and ctx["repeat"] == "all":
                    pos = 0
        except KeyboardInterrupt:
            pass
        finally:
            audio.close()


def make_file_player(opts):
    def make(path, audio, ctx):
        info = probe(path)
        if info["has_video"]:
            return VideoPlayer(path, info, opts, audio, ctx)
        if not info["has_audio"]:
            raise ValueError("нет ни видео, ни звука")
        sub = " — ".join(x for x in (info["artist"], info["album"]) if x)
        return MusicPlayer(path, opts, audio, ctx, info["title"], sub,
                           duration=info["duration"], cover=info["has_cover"])
    return make


# ====================================================================== radio

RADIO_HOSTS = ["de1.api.radio-browser.info", "de2.api.radio-browser.info",
               "fi1.api.radio-browser.info", "all.api.radio-browser.info"]


class RadioError(Exception):
    pass


def radio_search(words="", country=""):
    """Find popular working stations by genre tag (then by name), optionally in one country."""
    last_error = None
    fields = ("tag", "name") if words else (None,)
    for field in fields:
        for host in RADIO_HOSTS:
            params = {"limit": 60, "order": "clickcount", "reverse": "true", "hidebroken": "true"}
            if field:
                params[field] = words
            if country:
                params["countrycode"] = country
            url = f"https://{host}/json/stations/search?" + urllib.parse.urlencode(params)
            try:
                req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
                with urllib.request.urlopen(req, timeout=10) as r:
                    found = json.load(r)
            except Exception as e:
                last_error = e
                continue
            last_error = None
            stations = [s for s in found if s.get("url_resolved")]
            if stations:
                return stations
            break       # this host answered, just no results: try the other field
    if last_error:
        raise RadioError(f"Не получилось найти радио (нет интернета?)\n{last_error}")
    return []


def _radio_cache_path(tag, cc):
    return os.path.join(CACHE_DIR, "radio", hashlib.sha1(f"{tag}|{cc}".encode()).hexdigest() + ".json")


def cached_radio(tag, cc, max_age=12 * 3600):
    """Station lists found before (less than 12 hours ago) open instantly."""
    try:
        path = _radio_cache_path(tag, cc)
        if time.time() - os.path.getmtime(path) < max_age:
            with open(path) as f:
                stations = json.load(f)
            return stations or None
    except (OSError, ValueError):
        pass
    return None


def remember_radio(tag, cc, stations):
    if not stations:
        return
    try:
        path = _radio_cache_path(tag, cc)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            json.dump(stations, f, ensure_ascii=False)
    except OSError:
        pass


def refresh_radio(tag, cc):
    try:
        remember_radio(tag, cc, radio_search(tag, cc))
    except Exception:
        pass


def station_info(s):
    parts = [s.get("country") or "", (s.get("tags") or "").replace(",", ", ")[:40]]
    if s.get("bitrate"):
        parts.append(f"{s['bitrate']} kbps")
    return " · ".join(p for p in parts if p)


def favorites():
    return load_json("favorites.json", [])


def is_favorite(station):
    return any(f.get("url_resolved") == station.get("url_resolved") for f in favorites())


def toggle_favorite(station):
    """Add or remove a station; returns True if it was added."""
    favs = favorites()
    rest = [f for f in favs if f.get("url_resolved") != station.get("url_resolved")]
    added = len(rest) == len(favs)
    if added:
        rest.append({k: station.get(k, "") for k in
                     ("name", "url_resolved", "country", "tags", "bitrate", "favicon")})
    save_json("favorites.json", rest)
    return added


def remember_last(entry):
    try:
        save_json("last.json", entry)
    except OSError:
        pass


def resume_last(opts, settings):
    last = load_json("last.json", None)
    if not isinstance(last, dict):
        return
    kind = last.get("kind")
    if kind == "radio" and last.get("stations"):
        play_stations(last["stations"], opts)
    elif kind == "files":
        paths = [p for p in last.get("paths") or [] if os.path.exists(p)]
        if paths:
            play_list(paths, opts, make_file_player(opts), start=min(last.get("start", 0), len(paths) - 1))
        else:
            show_message("этих файлов больше нет на телефоне")
    elif kind == "audius" and last.get("tracks"):
        play_list(last["tracks"], opts, make_audius_player(opts), name=lambda t: t.get("title", ""),
                  source=audius_stream)
    elif kind == "wave":
        start_wave(opts, settings)


def play_stations(stations, opts, start=0):
    if stations:
        remember_last({"kind": "radio", "title": (stations[start].get("name") or "радио").strip(),
                       "stations": stations[start:start + 30]})
    def make(station, audio, ctx):
        return MusicPlayer(station["url_resolved"], opts, audio, ctx,
                           (station.get("name") or "радио").strip(), station_info(station),
                           live=True, station=station)
    play_list(stations, opts, make, start, name=lambda s: (s.get("name") or "").strip())


def run_radio(opts):
    """Command line mode: --radio GENRE or --radio URL."""
    query = opts.radio
    if query.startswith(("http://", "https://")):
        play_stations([{"name": query, "url_resolved": query}], opts)
        return
    print(f"Ищу радио: {query} …")
    try:
        stations = radio_search(query)
    except RadioError as e:
        sys.exit(str(e))
    if not stations:
        sys.exit("Ничего не нашлось. Попробуй другое слово: pop, rock, jazz, lofi, dance, russian")
    with fullscreen():
        choice = menu(f"📻 Радио: {query}", [((s.get("name") or "?").strip(), station_info(s))
                                            for s in stations])
        if choice is not None:
            play_stations(stations, opts, choice)


# ====================================================================== Spotify

SPOTIFY_CFG = os.path.join(CONFIG_DIR, "spotify.json")
SPOTIFY_REDIRECT = "http://127.0.0.1:8888/callback"
SPOTIFY_SCOPES = ("user-read-playback-state user-modify-playback-state user-read-currently-playing "
                  "playlist-read-private playlist-read-collaborative user-library-read "
                  "user-read-recently-played user-top-read")


def open_url(url):
    for cmd in ("termux-open-url", "xdg-open", "open"):
        if shutil.which(cmd):
            subprocess.Popen([cmd, url], stdout=DEVNULL, stderr=DEVNULL)
            return True
    return False


class Spotify:
    """Talks to the Spotify Web API (official). Login uses PKCE: no secret key needed."""

    def __init__(self):
        self.cfg = load_json("spotify.json", {})
        self._pool = queue.LifoQueue()        # open connections, shared by all screens

    def save(self):
        save_json("spotify.json", self.cfg)

    def login(self):
        if not self.cfg.get("client_id"):
            print("Первый запуск: нужен Client ID твоего Spotify-приложения.")
            print("Как его получить, написано в README.md (раздел Spotify).\n")
            print("Это 32 буквы и цифры, например: a1b2c3d4e5f6a7b8c9d0e1f2a3b4c5d6")
            print("(пустой Enter — отмена)\n")
            while True:
                try:
                    cid = input("Вставь Client ID и нажми Enter: ").strip()
                except (EOFError, KeyboardInterrupt):
                    sys.exit("Отменено.")
                if not cid:
                    sys.exit("Отменено: Client ID не введён.")
                if re.fullmatch(r"[0-9a-fA-F]{32}", cid):
                    break
                print(f"\n❌ «{cid[:40]}» — это не Client ID. Нужны ровно 32 буквы (a-f) и цифры.")
                print("   Скопируй его на developer.spotify.com/dashboard → твоё приложение → Settings.\n")
            self.cfg["client_id"] = cid.lower()
        verifier = secrets.token_urlsafe(64)
        challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
        state = secrets.token_urlsafe(16)
        url = "https://accounts.spotify.com/authorize?" + urllib.parse.urlencode({
            "client_id": self.cfg["client_id"], "response_type": "code",
            "redirect_uri": SPOTIFY_REDIRECT, "scope": SPOTIFY_SCOPES, "state": state,
            "code_challenge_method": "S256", "code_challenge": challenge})

        result = {}

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
                if q.get("state", [""])[0] == state:
                    result["code"] = q.get("code", [None])[0]
                    result["error"] = q.get("error", [None])[0]
                ok = bool(result.get("code"))
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.end_headers()
                msg = "Готово! Вернись в Termux." if ok else "Вход не удался. Вернись в Termux."
                self.wfile.write(f"<h1 style='font-family:sans-serif'>{msg}</h1>".encode())

            def log_message(self, *args):
                pass

        try:
            server = http.server.HTTPServer(("127.0.0.1", 8888), Handler)
        except OSError:
            sys.exit("Порт 8888 занят. Закрой другие копии termplay и попробуй снова.")
        server.timeout = 1
        print("\nСейчас откроется браузер: войди в Spotify и нажми «Agree / Принять».")
        print("Если браузер не открылся, скопируй эту ссылку в браузер:\n")
        print(url + "\n")
        open_url(url)
        print("⏳ Жду ответа от Spotify из браузера…")
        print("   Отменить: нажми CTRL, потом C.")
        print("   Если Spotify пишет INVALID_CLIENT — неверный Client ID, отмени и вставь заново.")
        print("   Если пишет про redirect_uri — проверь Redirect URI в настройках приложения.")
        try:
            while "code" not in result:
                server.handle_request()
        except KeyboardInterrupt:
            self.cfg.pop("client_id", None)
            sys.exit("Отменено.")
        finally:
            server.server_close()
        if not result.get("code"):
            self.cfg.pop("client_id", None)
            sys.exit(f"Spotify не разрешил вход: {result.get('error')}")
        try:
            self._token_request({"grant_type": "authorization_code", "code": result["code"],
                                 "redirect_uri": SPOTIFY_REDIRECT, "client_id": self.cfg["client_id"],
                                 "code_verifier": verifier})
        except urllib.error.HTTPError as e:
            sys.exit(f"Spotify не принял вход ({e.code}). Проверь Client ID и Redirect URI.")
        print("Вход выполнен! ✔")

    def _token_request(self, form):
        req = urllib.request.Request("https://accounts.spotify.com/api/token",
                                     data=urllib.parse.urlencode(form).encode(),
                                     headers={"Content-Type": "application/x-www-form-urlencoded"})
        with urllib.request.urlopen(req, timeout=15) as r:
            tok = json.load(r)
        self.cfg["access_token"] = tok["access_token"]
        self.cfg["expires_at"] = time.time() + tok.get("expires_in", 3600) - 60
        if tok.get("refresh_token"):
            self.cfg["refresh_token"] = tok["refresh_token"]
        if tok.get("scope"):
            self.cfg["scope"] = tok["scope"]
        self.save()

    def token(self):
        if time.time() > self.cfg.get("expires_at", 0):
            self._token_request({"grant_type": "refresh_token", "client_id": self.cfg["client_id"],
                                 "refresh_token": self.cfg["refresh_token"]})
        return self.cfg["access_token"]

    def _send(self, method, path, headers, data):
        """One HTTPS request. Re-uses an open connection: on a phone a new secure
        connection costs about a second, so this makes everything much snappier."""
        if os.environ.get("HTTPS_PROXY") or os.environ.get("https_proxy"):
            req = urllib.request.Request("https://api.spotify.com" + path, method=method,
                                         headers=headers, data=data)
            try:
                with urllib.request.urlopen(req, timeout=10) as r:
                    return r.status, r.read()
            except urllib.error.HTTPError as e:
                return e.code, e.read()
        for attempt in (1, 2):
            try:
                conn = self._pool.get_nowait()
            except queue.Empty:
                conn = http.client.HTTPSConnection("api.spotify.com", timeout=10)
            try:
                conn.request(method, path, body=data, headers=headers)
                r = conn.getresponse()
                result = r.status, r.read()
            except (OSError, http.client.HTTPException):
                conn.close()                 # a stale connection: try once more with a new one
                if attempt == 2:
                    raise
                continue
            self._pool.put(conn)
            return result
        return 0, b""

    def api(self, method, path, params=None, body=None):
        """Returns (status_code, json_or_None)."""
        url = "/v1" + path
        if params:
            url += "?" + urllib.parse.urlencode(params)
        data = json.dumps(body).encode() if body is not None else (b"" if method in ("PUT", "POST") else None)
        for attempt in (1, 2):
            headers = {"Authorization": "Bearer " + self.token()}
            if data is not None:
                headers["Content-Length"] = str(len(data))
                if body is not None:
                    headers["Content-Type"] = "application/json"
            status, raw = self._send(method, url, headers, data)
            if status == 401 and attempt == 1:
                self.cfg["expires_at"] = 0       # token expired: refresh and retry
                continue
            try:
                return status, (json.loads(raw) if raw and raw.strip() else None)
            except ValueError:
                return status, None
        return 401, None


def image_from_bytes(data, w, h):
    """Decode downloaded picture bytes via a temporary file (works on every ffmpeg build)."""
    fd, name = tempfile.mkstemp(suffix=".img")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        return load_image(w, h, path=name)
    finally:
        try:
            os.unlink(name)
        except OSError:
            pass


class SpotifyRemote:
    """'Now playing' remote for the Spotify app.

    Spotify's servers report a song change a few seconds late, so the remote predicts it:
    it keeps the upcoming song (from the queue) with its cover already downloaded, and
    the previous songs in a history. Pressing ▶| or |◀ updates the screen at once."""

    def __init__(self, sp, opts):
        self.sp, self.opts = sp, opts
        self.state = None            # last /me/player answer (or our prediction)
        self.state_time = 0.0
        self.message = "подключаюсь к spotify…"
        self.lock = threading.Lock()
        self.commands = queue.Queue()
        self.refresh_soon = threading.Event()
        self.running = True
        self.leaving = set()         # songs we skipped away from (Spotify may still report them)
        self.burst_until = 0.0
        self.current_id = None
        self.history = []            # songs played before (for |◀)
        self.upcoming = []           # songs from the queue (for ▶|)
        self.art_cache = {}          # song id -> cover pixels (already sized)
        self.art_shown = None
        self.art_wanted = threading.Event()
        self.redraw_static = True
        self.started = False         # set when play() started something new
        self.wave = None             # «моя волна»: keeps the queue full of new songs
        self.refilling = False
        self.spectrum_levels = [0.0] * 28
        last = load_json("spotify_last.json", None)
        if isinstance(last, dict) and last.get("item"):
            self.state = dict(last, is_playing=False)          # until Spotify answers
            self.current_id = last["item"].get("id")
            self.message = "обновляю…"
        play = (lambda: "❚❚" if (self.state or {}).get("is_playing") else " ▶ ", " ")
        self.view = NowPlayingView(opts, "spotify", [
            (lambda: "⟲¹" if (self.state or {}).get("repeat_state") == "track" else "⟲", "r"),
            ("|◀", "p"), play, ("▶|", "n"), ("⤮", "s")])

    # ---------- background: Spotify state
    def worker(self):
        next_poll = 0.0
        while self.running:
            try:
                cmd = self.commands.get(timeout=0.05)
            except queue.Empty:
                cmd = None
            try:
                if cmd:
                    code, body = self.sp.api(*cmd)
                    if code == 404 and cmd[0] in ("PUT", "POST"):
                        retried = self.retry_on_device(cmd)
                        if retried:
                            code, body = retried
                    with self.lock:
                        if code < 300 and self.message == "включаю…":
                            self.message = ""
                        self.handle_error(code, body)
                    next_poll = time.monotonic() + 0.3
                if self.refresh_soon.is_set() or time.monotonic() >= next_poll:
                    self.refresh_soon.clear()
                    code, body = self.sp.api("GET", "/me/player", {"additional_types": "episode"})
                    with self.lock:
                        if code == 200 and body:
                            self.accept(body, quiet=bool(cmd))
                        elif code == 204:
                            self.state = None
                            self.message = "ничего не играет. нажми ▶ — я сам включу spotify"
                        else:
                            self.handle_error(code, body)
                    fast = self.leaving and time.monotonic() < self.burst_until
                    next_poll = time.monotonic() + (10 if code == 429 else 0.35 if fast else 1.0)
            except Exception as e:      # no internet etc.: keep trying
                with self.lock:
                    self.message = f"нет связи со spotify: {e}"
                next_poll = time.monotonic() + 3

    def refill(self):
        """Add new wave songs to the end of Spotify's queue."""
        try:
            for t in self.wave.spotify_batch(8):
                self.sp.api("POST", "/me/player/queue", {"uri": t["uri"]})
        except Exception:
            pass
        finally:
            self.refilling = False
            self.art_wanted.set()

    def wave_mark(self, liked):
        with self.lock:
            item = (self.state or {}).get("item") or {}
        artist = ((item.get("artists") or [{}])[0]).get("name")
        if not artist:
            return
        if liked:
            self.wave.like(artist)
            self.say(f"♥ волна запомнила: {artist}")
        else:
            self.wave.ban(artist)
            self.skip(True)
            self.say(f"✕ больше не будет: {artist}")

    def say(self, text):
        with self.lock:
            self.message = text

    def retry_on_device(self, cmd):
        """Spotify had no active player: pick or start one, then do the command again there."""
        dev = wake_spotify(self.sp, self.say)
        if not dev:
            return None
        method, path = cmd[0], cmd[1]
        params = dict(cmd[2] or {}) if len(cmd) > 2 else {}
        body = cmd[3] if len(cmd) > 3 else None
        if path == "/me/player/play":
            params["device_id"] = dev
            return self.sp.api(method, path, params, body)
        result = self.sp.api("PUT", "/me/player", None, {"device_ids": [dev], "play": True})
        if path == "/me/player/pause":
            return result
        return self.sp.api(method, path, params or None, body)

    def devices(self):
        """Choose where the music plays: this phone, a computer, a speaker, a TV…"""
        show_message("ищу устройства…", wait=False)
        devices = spotify_devices(self.sp)
        icons = {"Smartphone": "▯", "Computer": "▭", "Speaker": "◖", "TV": "▬", "Tablet": "▯"}
        items = [(("● " if d.get("is_active") else "  ") + icons.get(d.get("type"), "◦") + " " + d.get("name", ""),
                  {"Smartphone": "телефон", "Computer": "компьютер", "Speaker": "колонка", "TV": "телевизор",
                   "Tablet": "планшет", "CastAudio": "колонка", "AVR": "ресивер"}.get(d.get("type"), (d.get("type") or "").lower())
                  + (f" · громкость {d['volume_percent']}%"
                                                   if d.get("volume_percent") is not None else ""))
                 for d in devices]
        items.append(("↗ запустить spotify на телефоне", "если телефона нет в списке"))
        choice = menu("⇄ где играть", items, 0, "spotify connect: музыка играет на выбранном устройстве")
        if choice is not None and choice < len(devices):
            dev = devices[choice]
            self.sp.cfg["device_name"] = dev.get("name")
            self.sp.save()
            self.commands.put(("PUT", "/me/player", None, {"device_ids": [dev["id"]], "play": True}))
            self.say(f"включаю на «{dev.get('name', '')}»")
        elif choice == len(devices):
            threading.Thread(target=wake_spotify, args=(self.sp, self.say), daemon=True).start()
        self.layout()

    def accept(self, body, quiet=False):
        """Take Spotify's answer, unless it is the stale song we just skipped away from."""
        new_item = body.get("item") or {}
        new_id = new_item.get("id")
        if new_id in self.leaving and new_id != self.current_id and time.monotonic() < self.burst_until:
            return                       # Spotify has not caught up yet: keep our prediction
        self.leaving.clear()
        if new_id != self.current_id:    # the song changed by itself (or elsewhere)
            old = (self.state or {}).get("item")
            if old and old.get("id") != new_id:
                self.history = (self.history + [old])[-30:]
            self.current_id = new_id
            self.upcoming = []
            self.art_wanted.set()
        self.state, self.state_time = body, time.monotonic()
        if not quiet:
            self.message = ""
        self.show_art_for(new_item)

    def show_art_for(self, item):
        """Put the cover on screen at once if we already have it (called with the lock held)."""
        item_id = (item or {}).get("id")
        if item_id == self.art_shown:
            return
        if item_id in self.art_cache:
            self.view.set_art(self.art_cache[item_id])
            self.art_shown = item_id
            self.redraw_static = True
        else:
            self.art_wanted.set()

    # ---------- background: covers and the queue
    def fetch_art(self, item, side):
        images = (item.get("album") or {}).get("images") or item.get("images") or []
        if not images or not side:
            return None
        # Spotify gives 640, 300 and 64 px versions: take the smallest that is big enough
        fitting = [im for im in images if (im.get("width") or 640) >= side * 2] or images
        url = min(fitting, key=lambda im: im.get("width") or 640)["url"]
        return fetch_picture(url, side, side)          # kept on the phone: instant next time

    def art_worker(self):
        while self.running:
            if not self.art_wanted.wait(0.5):
                continue
            self.art_wanted.clear()
            with self.lock:
                item = (self.state or {}).get("item") or {}
                side = self.view.side
            item_id = item.get("id")
            if item_id and item_id not in self.art_cache:            # 1. the current cover
                art = self.fetch_art(item, side)
                with self.lock:
                    self.art_cache[item_id] = art
                    if ((self.state or {}).get("item") or {}).get("id") == item_id:
                        self.art_shown = None
                        self.show_art_for(item)
            try:                                                   # 2. what comes next
                code, body = self.sp.api("GET", "/me/player/queue")
                upcoming = (body or {}).get("queue") or [] if code == 200 else []
            except Exception:
                upcoming = []
            with self.lock:
                self.upcoming = [u for u in upcoming if u.get("id") != self.current_id][:5]
            if self.wave and len(upcoming) < 6 and not self.refilling \
                    and time.monotonic() - getattr(self, "last_refill", 0) > 45:     # the wave never ends
                self.refilling = True
                self.last_refill = time.monotonic()
                threading.Thread(target=self.refill, daemon=True).start()
            for nxt in self.upcoming[:3]:                           # 3. covers ahead of time
                if nxt.get("id") and nxt["id"] not in self.art_cache:
                    art = self.fetch_art(nxt, side)
                    with self.lock:
                        self.art_cache[nxt["id"]] = art
            with self.lock:
                for key in list(self.art_cache)[:-12]:              # keep memory small
                    del self.art_cache[key]

    def handle_error(self, code, body):
        if code < 300:
            return
        reason = ""
        if isinstance(body, dict) and isinstance(body.get("error"), dict):
            reason = body["error"].get("reason") or body["error"].get("message", "")
        text = reason.lower()
        if code == 404 or reason == "NO_ACTIVE_DEVICE":
            self.message = "нет активного устройства: открой spotify и включи песню."
        elif "registered" in text or "not approved" in text:
            self.message = "аккаунт не добавлен: dashboard → termplay → user management → свой email."
        elif "owner" in text and "premium" in text:
            self.message = "spotify пока не видит premium у создателя приложения (бывает до пары часов)."
        elif reason == "PREMIUM_REQUIRED":
            self.message = "spotify говорит: нужен premium на аккаунте, где играет музыка."
        elif code == 403:
            self.message = f"spotify запретил действие: {reason or 'без объяснения'}"
        elif code == 429:
            self.message = "слишком много запросов, подожди немного…"
        else:
            self.message = f"ошибка spotify {code} {reason}"

    # ---------- screen
    def progress(self):
        st = self.state or {}
        item = st.get("item") or {}
        duration = (item.get("duration_ms") or 0) / 1000
        played = (st.get("progress_ms") or 0) / 1000
        if st.get("is_playing"):
            played += time.monotonic() - self.state_time
        return min(played, duration), duration

    def layout(self):
        with self.lock:
            old_side = self.view.side
            self.view.plan(True)
            if self.view.side != old_side:      # new size: covers must be fetched again
                self.art_cache.clear()
                self.art_shown = None
            self.redraw_static = True
        self.art_wanted.set()

    def fake_levels(self, playing):
        """Spotify does not share its sound, so the wave dances to a gentle made-up beat."""
        t = time.monotonic()
        target = [0.0] * 28
        if playing:
            beat = 0.55 + 0.45 * abs(math.sin(t * 3.4))
            for i in range(28):
                target[i] = beat * (0.35 + 0.3 * math.sin(t * 2.1 + i * 0.55)
                                    + 0.25 * math.sin(t * 5.3 + i * 1.7)) * (1 - i / 40)
        self.spectrum_levels = [a * 0.6 + max(0, b) * 0.4 for a, b in zip(self.spectrum_levels, target)]
        return self.spectrum_levels

    def draw(self):
        v = self.view
        with self.lock:
            st, msg = self.state, self.message
            redraw, self.redraw_static = self.redraw_static, False
            played, duration = self.progress()
            nxt = self.upcoming[0] if self.upcoming else None
        if redraw:
            if self.wave:
                v.draw_static(buttons=[("♥", "like"), ("✕", "dislike"), ("⇄", "devices")])
            else:
                v.draw_static(buttons=[("⌕", "search"), ("≡", "lists"), ("⇄", "devices"), ("✦", "m")])
        item = (st or {}).get("item") or {}
        playing = bool((st or {}).get("is_playing"))
        if item:
            v.draw_text(item.get("name", ""), artists_of(item))
        else:
            v.draw_text("spotify", "")
        v.draw_viz(self.fake_levels(playing), alive=playing)
        v.draw_seek(played, duration, pseudo_wave(item.get("id"), v.bar_w * 2) if item else None)
        on = set()
        if (st or {}).get("repeat_state", "off") != "off":
            on.add("r")
        if (st or {}).get("shuffle_state"):
            on.add("s")
        v.draw_controls(active=on | {" "}, dim={"r", "s"} - on)
        vol = ((st or {}).get("device") or {}).get("volume_percent")
        v.draw_volume(vol if vol is not None else 0)
        if msg:
            v.draw_footer(msg, flash=True)
        else:
            v.draw_footer(f"далее · {nxt.get('name', '')} — {artists_of(nxt)}" if nxt else "")
        if playing and duration and played >= duration + 0.3:
            self.song_ended()
        sys.stdout.flush()
        SNOW.tick()

    # ---------- actions
    def switch_to(self, item, forward):
        """Show `item` right now, before Spotify confirms (called with the lock held)."""
        old = (self.state or {}).get("item")
        if forward and old:
            self.history = (self.history + [old])[-30:]
        if old and old.get("id") != item.get("id"):
            self.leaving.add(old.get("id"))
        self.burst_until = time.monotonic() + 8
        self.current_id = item.get("id")
        self.state = dict(self.state or {}, item=item, progress_ms=0, is_playing=True)
        self.state_time = time.monotonic()
        self.show_art_for(item)
        self.art_wanted.set()          # fetch the queue again (and the cover, if missing)

    def skip(self, forward):
        with self.lock:
            played, _ = self.progress()
            if forward and self.upcoming:
                self.switch_to(self.upcoming.pop(0), True)
            elif not forward and self.history and played < 3:
                self.switch_to(self.history.pop(), False)
            elif not forward and self.state:
                self.state["progress_ms"] = 0       # Spotify restarts the song first
                self.state_time = time.monotonic()
            else:
                self.leaving.add(((self.state or {}).get("item") or {}).get("id"))
                self.burst_until = time.monotonic() + 8
        self.commands.put(("POST", "/me/player/next" if forward else "/me/player/previous"))

    def song_ended(self):
        with self.lock:
            if self.upcoming and (self.state or {}).get("repeat_state") != "track":
                self.switch_to(self.upcoming.pop(0), True)
        self.refresh_soon.set()

    def set_volume(self, vol):
        with self.lock:
            dev = (self.state or {}).get("device") or {}
            if dev.get("volume_percent") is None:
                self.message = "это устройство не даёт менять громкость отсюда."
                return
            vol = max(0, min(100, int(vol)))
            dev["volume_percent"] = vol
        self.commands.put(("PUT", "/me/player/volume", {"volume_percent": vol}))

    def seek(self, frac):
        with self.lock:
            _, duration = self.progress()
            if not self.state or not duration:
                return
            ms = int(max(0.0, min(1.0, frac)) * duration * 1000)
            self.state["progress_ms"] = ms                 # move the bar right away
            self.state_time = time.monotonic()
        self.commands.put(("PUT", "/me/player/seek", {"position_ms": ms}))

    def play(self, context_uri=None, uris=None, offset=0, item=None):
        """Start something new in Spotify; show it at once if we already know the song."""
        self.started = True
        body = {"context_uri": context_uri} if context_uri else {"uris": uris}
        if context_uri and offset:
            body["offset"] = {"position": offset}
        with self.lock:
            if item:
                self.switch_to(item, True)
            else:
                self.leaving.add(((self.state or {}).get("item") or {}).get("id"))
                self.burst_until = time.monotonic() + 8
            self.upcoming = []
            self.message = "включаю…"
        self.commands.put(("PUT", "/me/player/play", None, body))     # sent in the background
        self.art_wanted.set()

    def api_list(self, path, params, key):
        """Fetch a list from Spotify, or show the reason it failed. Returns [] on failure."""
        show_message("загружаю…", wait=False)
        code, body = self.sp.api("GET", path, params)
        if code >= 300 or not body:
            reason = ((body or {}).get("error") or {}).get("message", "") if isinstance(body, dict) else ""
            if code in (401, 403):
                reason += "\n\nвозможно, spotify закрыл это для новых приложений,\n" \
                          "или нужно войти заново: главное меню → spotify."
            show_message(f"spotify не ответил ({code}) {reason}")
            return None
        return body.get(key, body) if key else body

    def search(self):
        query = text_input("⌕ поиск в spotify", "песня, исполнитель, альбом или плейлист:")
        if query:
            body = self.api_list("/search", {"q": query, "type": "track,album,playlist", "limit": 10}, None)
            if body is not None:
                tracks = [t for t in ((body.get("tracks") or {}).get("items") or []) if t]
                albums = [a for a in ((body.get("albums") or {}).get("items") or []) if a]
                lists = [p for p in ((body.get("playlists") or {}).get("items") or []) if p]
                items, actions = [], []
                for n, t in enumerate(tracks):
                    items.append(("♪ " + t.get("name", ""), artists_of(t), small_image(t.get("album"))))
                    actions.append(("track", n))
                for a in albums:
                    items.append(("◫ " + a.get("name", ""), "альбом · " + artists_of(a), small_image(a)))
                    actions.append(("context", a))
                for p in lists:
                    owner = (p.get("owner") or {}).get("display_name", "")
                    items.append(("≡ " + p.get("name", ""), "плейлист · " + owner, small_image(p)))
                    actions.append(("context", p))
                if not items:
                    show_message(f"ничего не нашлось по «{query}»")
                else:
                    choice = menu(f"⌕ {query}", items, 0, "♪ песни · ◫ альбомы · ≡ плейлисты")
                    if choice is not None:
                        kind, value = actions[choice]
                        if kind == "track":       # the chosen song, then the other results
                            self.play(uris=[t["uri"] for t in tracks[value:] if t.get("uri")],
                                      item=tracks[value])
                        else:
                            self.play(context_uri=value["uri"])
        self.layout()

    def playlists(self):
        body = self.api_list("/me/playlists", {"limit": 50}, "items")
        if body is not None:
            lists = [p for p in body if p]
            items = [("♥ любимые треки", "песни, которые ты лайкнул", None)]
            for p in lists:
                total = ((p.get("tracks") or p.get("items") or {}) or {}).get("total")
                owner = (p.get("owner") or {}).get("display_name", "")
                hint = " · ".join(x for x in ((f"{total} песен" if total is not None else ""), owner) if x)
                items.append(("≡ " + p.get("name", ""), hint, small_image(p)))
            choice = menu("≡ мои плейлисты", items, 0, f"плейлистов: {len(lists)}")
            if choice == 0:
                liked = self.api_list("/me/tracks", {"limit": 50}, "items")
                if liked:
                    tracks = [x["track"] for x in liked if x.get("track")]
                    if tracks:
                        self.play(uris=[t["uri"] for t in tracks if t.get("uri")], item=tracks[0])
                    else:
                        show_message("пока нет любимых треков")
            elif choice:
                self.play(context_uri=lists[choice - 1]["uri"])
        self.layout()

    def recommendations(self):
        with self.lock:
            item = (self.state or {}).get("item") or {}
        artist = ((item.get("artists") or [{}])[0]).get("name")
        if not artist:
            self.message = "сначала включи песню в spotify"
            return
        show_recommendations(self.opts, artist, item.get("name", ""), self.sp)
        self.layout()

    def run(self):
        if self.wave:
            self.view.label = "◎ моя волна"
        threading.Thread(target=self.worker, daemon=True).start()
        threading.Thread(target=self.art_worker, daemon=True).start()
        self.art_wanted.set()
        last_size = None
        with fullscreen():
            try:
                while True:
                    if term_size() != last_size:
                        last_size = term_size()
                        self.layout()
                    self.draw()
                    ev = read_key(0.08)
                    if isinstance(ev, tuple) and ev[0] == "tap":
                        ev = self.view.hit(ev[1], ev[2])
                    if isinstance(ev, tuple) and ev[0] == "seek":
                        self.seek(ev[1])
                    elif isinstance(ev, tuple) and ev[0] == "vol":
                        self.set_volume(ev[1] * 100)
                    elif ev == "q":
                        break
                    elif ev == "m" and not self.wave:
                        self.recommendations()
                    elif ev in ("like", "dislike") and self.wave:
                        self.wave_mark(ev == "like")
                    elif ev == "search":
                        self.search()
                    elif ev == "devices":
                        self.devices()
                    elif ev == "lists":
                        self.playlists()
                    elif ev == " ":
                        with self.lock:
                            playing = bool((self.state or {}).get("is_playing"))
                            if self.state:          # instant feedback on screen
                                now = time.monotonic()
                                self.state["progress_ms"] = (self.state.get("progress_ms") or 0) + \
                                    int((now - self.state_time) * 1000 * playing)
                                self.state_time = now
                                self.state["is_playing"] = not playing
                        self.commands.put(("PUT", "/me/player/pause" if playing else "/me/player/play"))
                    elif ev == "n":
                        self.skip(True)
                    elif ev == "p":
                        self.skip(False)
                    elif ev in ("left", "right"):
                        played, duration = self.progress()
                        if duration:
                            self.seek((played + (-10 if ev == "left" else 10)) / duration)
                    elif ev in ("+", "up", "-", "down"):
                        vol = ((self.state or {}).get("device") or {}).get("volume_percent") or 0
                        self.set_volume(vol + (10 if ev in ("+", "up") else -10))
                    elif ev == "s":
                        shuffle = not (self.state or {}).get("shuffle_state")
                        with self.lock:
                            if self.state:
                                self.state["shuffle_state"] = shuffle
                        self.commands.put(("PUT", "/me/player/shuffle", {"state": str(shuffle).lower()}))
                        self.art_wanted.set()          # the queue order changes
                    elif ev == "r":
                        states = ["off", "context", "track"]
                        cur = (self.state or {}).get("repeat_state", "off")
                        new = states[(states.index(cur) + 1) % 3 if cur in states else 0]
                        with self.lock:
                            if self.state:
                                self.state["repeat_state"] = new
                        self.commands.put(("PUT", "/me/player/repeat", {"state": new}))
            except KeyboardInterrupt:
                pass
            finally:
                self.running = False
                with self.lock:
                    if self.state and self.state.get("item"):
                        try:
                            save_json("spotify_last.json", {k: self.state.get(k) for k in
                                      ("item", "device", "progress_ms", "repeat_state", "shuffle_state")})
                        except OSError:
                            pass


def spotify_devices(sp):
    try:
        code, body = sp.api("GET", "/me/player/devices")
    except Exception:
        return []
    return ((body or {}).get("devices") or []) if code == 200 else []


def open_spotify_app():
    """Start the official Spotify app, so there is a player for the music."""
    for cmd in (["am", "start", "-a", "android.intent.action.VIEW", "-d", "spotify:"],
                ["termux-open-url", "spotify:"], ["xdg-open", "spotify:"], ["open", "-a", "Spotify"]):
        if shutil.which(cmd[0]):
            try:
                subprocess.Popen(cmd, stdin=DEVNULL, stdout=DEVNULL, stderr=DEVNULL)
                return True
            except OSError:
                continue
    return False


def back_to_termux():
    """Come back to Termux after Spotify was started (works if Termux may draw over apps)."""
    if shutil.which("am"):
        try:
            subprocess.Popen(["am", "start", "-n", "com.termux/com.termux.app.TermuxActivity"],
                             stdin=DEVNULL, stdout=DEVNULL, stderr=DEVNULL)
        except OSError:
            pass


def wake_spotify(sp, say=lambda text: None):
    """No player is active: use one that is available (this phone first),
    or start the Spotify app and wait for it. Returns a device id or None."""
    devices = spotify_devices(sp)
    if not devices:
        say("запускаю spotify…")
        if open_spotify_app():
            for _ in range(24):
                time.sleep(0.5)
                devices = spotify_devices(sp)
                if devices:
                    break
            back_to_termux()
    if not devices:
        say("не нашёл spotify: открой его один раз, и дальше я сам")
        return None
    wanted = sp.cfg.get("device_name")
    order = sorted(devices, key=lambda d: (not d.get("is_active"), d.get("name") != wanted,
                                           d.get("type") != "Smartphone"))
    say(f"включаю на «{order[0].get('name', '')}»")
    return order[0]["id"]


def play_anywhere(sp, say=lambda text: None):
    """Press play; if no player is active, wake one up and continue there."""
    code, _ = sp.api("PUT", "/me/player/play")
    if code == 404:
        dev = wake_spotify(sp, say)
        if dev:
            sp.api("PUT", "/me/player", None, {"device_ids": [dev], "play": True})


def small_image(obj):
    """The smallest picture link of a Spotify album / playlist (good enough for a list)."""
    images = (obj or {}).get("images") or []
    return min(images, key=lambda im: im.get("width") or 640)["url"] if images else None


def artists_of(item):
    return ", ".join(a.get("name", "") for a in (item or {}).get("artists", [])) or \
        ((item or {}).get("show") or {}).get("name", "")


# ---------- recommendations (Deezer's open catalogue: free, no key needed)

def deezer(path, params=None):
    url = "https://api.deezer.com" + path + ("?" + urllib.parse.urlencode(params) if params else "")
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=8) as r:
        data = json.load(r)
    if isinstance(data, dict) and data.get("error"):
        raise RuntimeError(data["error"].get("message", "deezer error"))
    return data


def recommend(artist, title=""):
    """Songs you may like: the artist's best songs plus songs of similar artists."""
    found = deezer("/search/artist", {"q": artist, "limit": 1}).get("data") or []
    if not found:
        return []
    main = found[0]
    recs = []
    top = deezer(f"/artist/{main['id']}/top", {"limit": 6}).get("data") or []
    recs += [(t, f"ещё от {main['name']}") for t in top
             if t.get("title", "").lower() != (title or "").lower()][:3]
    related = (deezer(f"/artist/{main['id']}/related", {"limit": 10}).get("data") or [])[:10]

    def tops(a):
        try:
            return [(t, f"похоже на {main['name']}")
                    for t in deezer(f"/artist/{a['id']}/top", {"limit": 2}).get("data") or []]
        except Exception:
            return []
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
        for group in pool.map(tops, related):
            recs += group
    return recs


def play_recs_in_spotify(sp, tracks, start):
    """Find the chosen songs in Spotify and play them there. Returns an error text or ''."""
    def find(t):
        artist = (t.get("artist") or {}).get("name", "")
        for q in (f'track:"{t.get("title", "")}" artist:"{artist}"', f'{t.get("title", "")} {artist}'):
            code, body = sp.api("GET", "/search", {"q": q, "type": "track", "limit": 1})
            if code != 200:
                return None, code
            items = ((body or {}).get("tracks") or {}).get("items") or []
            if items:
                return items[0]["uri"], code
        return None, 200
    chosen = tracks[start:start + 10]
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
        found = list(pool.map(find, chosen))
    uris = [uri for uri, _ in found if uri]
    if not uris:
        code = found[0][1] if found else 0
        return "spotify не нашёл эти песни" if code == 200 else f"spotify не дал искать (ошибка {code})"
    code, body = sp.api("PUT", "/me/player/play", body={"uris": uris})
    if code >= 300:
        reason = ((body or {}).get("error") or {}).get("message", "") if isinstance(body, dict) else ""
        return f"spotify не включил песню ({code} {reason})"
    return ""


def show_recommendations(opts, artist, title="", sp=None):
    show_message("✦ подбираю похожую музыку…", wait=False)
    try:
        recs = recommend(artist, title)
    except Exception as e:
        show_message(f"не получилось найти рекомендации:\n{e}")
        return
    if not recs:
        show_message(f"не нашёл похожего на «{artist}»")
        return
    tracks = [t for t, _ in recs]
    items = [(t.get("title", ""), f"{(t.get('artist') or {}).get('name', '')} · {why}",
              (t.get("album") or {}).get("cover_medium")) for t, why in recs]
    sel = 0
    while True:
        choice = menu(f"✦ похоже на {artist}", items, sel,
                      "нажми — заиграет в spotify" if sp else "30-секундные отрывки")
        if choice is None:
            return
        sel = choice
        if sp:
            show_message("включаю в spotify…", wait=False)
            error = play_recs_in_spotify(sp, tracks, choice)
            if not error:
                return
            show_message(error + "\n\nсыграю 30-секундный отрывок.")
        previews = [t for t in tracks[choice:] if t.get("preview")]
        if not previews:
            show_message("у этих песен нет отрывков")
            continue

        def make(t, audio, ctx):
            return MusicPlayer(t["preview"], opts, audio, ctx, t.get("title", ""),
                               (t.get("artist") or {}).get("name", ""), duration=30.0,
                               art=(t.get("album") or {}).get("cover_big"))
        play_list(previews, opts, make, name=lambda t: t.get("title", ""))


_SPOTIFY = []


def get_spotify():
    """One Spotify object for the whole program: its open connections are re-used everywhere."""
    if not _SPOTIFY:
        _SPOTIFY.append(Spotify())
    return _SPOTIFY[0]


def spotify_ready(sp):
    return bool(sp.cfg.get("refresh_token")) and set(SPOTIFY_SCOPES.split()) <= set(sp.cfg.get("scope", "").split())


HOME_FRESH = {"at": 0.0}


def prewarm_spotify(opts):
    """While you look at the main menu: refresh the login, open a connection, load the home page,
    its pictures and the current song's cover. Then Spotify opens instantly."""
    sp = get_spotify()
    if not spotify_ready(sp):
        return
    try:
        sections = load_home(sp)
        if sections:
            save_json("spotify_home.json", sections)
            HOME_FRESH["at"] = time.monotonic()
            for sec in sections:
                for it in sec["items"][:10]:
                    if it.get("pic"):
                        fetch_picture(it["pic"], THUMB_W, THUMB_H)
        code, body = sp.api("GET", "/me/player")
        if code == 200 and body and body.get("item"):
            save_json("spotify_last.json", {k: body.get(k) for k in
                                            ("item", "device", "progress_ms", "repeat_state", "shuffle_state")})
            view = NowPlayingView(opts, "", [])
            side = view.plan(True)
            images = (body["item"].get("album") or {}).get("images") or []
            if side and images:
                fitting = [im for im in images if (im.get("width") or 640) >= side * 2] or images
                fetch_picture(min(fitting, key=lambda im: im.get("width") or 640)["url"], side, side)
    except Exception:
        pass


def spotify_find(sp, title, artist):
    """The Spotify song for a title + artist (or None). Returns (item, status code)."""
    for q in (f'track:"{title}" artist:"{artist}"', f"{title} {artist}"):
        code, body = sp.api("GET", "/search", {"q": q, "type": "track", "limit": 1})
        if code != 200:
            return None, code
        items = ((body or {}).get("tracks") or {}).get("items") or []
        if items:
            return items[0], code
    return None, 200


# ---------- «моя волна»: an endless stream of music picked for you (like Yandex Music's My Wave)

WAVE_CHARACTER = [("love", "♥ любимое", "твои исполнители и похожие на них"),
                  ("new", "✧ незнакомое", "новые для тебя артисты"),
                  ("popular", "🔥 популярное", "то, что слушают сейчас")]
WAVE_MOOD = [("any", "любое"), ("energy", "бодрое"), ("happy", "весёлое"),
             ("calm", "спокойное"), ("sad", "грустное")]
WAVE_ACTIVITY = [("any", "любое"), ("work", "работаю"), ("sport", "тренируюсь"), ("sleep", "засыпаю")]
# words in the names of Deezer's ready-made mixes that fit a mood / an activity
WAVE_WORDS = {
    "energy": ("workout", "energy", "rock", "party", "power", "dance"),
    "happy": ("happy", "party", "pop", "summer", "good", "feel"),
    "calm": ("chill", "relax", "acoustic", "lounge", "calm", "soft"),
    "sad": ("sad", "blues", "melanchol", "rain", "heartbreak", "emo"),
    "work": ("focus", "study", "work", "concentrat", "lofi", "piano"),
    "sport": ("workout", "running", "fitness", "gym", "sport"),
    "sleep": ("sleep", "night", "calm", "ambient", "dream"),
}


class Wave:
    """Picks songs: from your Spotify taste (top artists, recent plays), similar artists,
    charts and mood mixes (Deezer's open catalogue), never repeating, learning from ♥ and ✕."""

    def __init__(self, sp, settings):
        self.sp = sp
        self.cfg = settings.setdefault("wave", {"character": "love", "mood": "any", "activity": "any"})
        self.profile = load_json("wave_profile.json", {"liked": [], "banned": [], "played": []})
        self.lock = threading.Lock()
        self._seeds = None
        self._mixes = None

    def save(self):
        self.profile["played"] = self.profile["played"][-400:]
        try:
            save_json("wave_profile.json", self.profile)
        except OSError:
            pass

    def like(self, artist):
        if artist and artist not in self.profile["liked"]:
            self.profile["liked"].append(artist)
            self.save()

    def ban(self, artist):
        if artist and artist not in self.profile["banned"]:
            self.profile["banned"].append(artist)
            if artist in self.profile["liked"]:
                self.profile["liked"].remove(artist)
            self.save()

    def seeds(self):
        """Artists you love: Spotify's top + recent plays + what you liked in the wave."""
        if self._seeds is None:
            names = list(self.profile["liked"])
            if self.sp:
                for path, params in (("/me/top/artists", {"limit": 20, "time_range": "short_term"}),
                                     ("/me/top/artists", {"limit": 20, "time_range": "medium_term"})):
                    try:
                        code, body = self.sp.api("GET", path, params)
                        if code == 200:
                            names += [a.get("name") for a in (body or {}).get("items") or []]
                    except Exception:
                        pass
                try:
                    code, body = self.sp.api("GET", "/me/player/recently-played", {"limit": 50})
                    if code == 200:
                        for e in (body or {}).get("items") or []:
                            names += [a.get("name") for a in ((e.get("track") or {}).get("artists") or [])[:1]]
                except Exception:
                    pass
            seen = set()
            self._seeds = [n for n in names if n and not (n in seen or seen.add(n))
                           and n not in self.profile["banned"]]
        return self._seeds

    def mix_tracks(self):
        """Songs from Deezer's ready-made mixes that fit the chosen mood and activity."""
        words = WAVE_WORDS.get(self.cfg["mood"], ()) + WAVE_WORDS.get(self.cfg["activity"], ())
        if not words:
            return []
        if self._mixes is None:
            try:
                self._mixes = deezer("/radio", {"limit": 200}).get("data") or []
            except Exception:
                self._mixes = []
        fitting = [m for m in self._mixes if any(w in (m.get("title") or "").lower() for w in words)]
        tracks = []
        for m in random.sample(fitting, min(3, len(fitting))):
            try:
                tracks += deezer(f"/radio/{m['id']}/tracks", {"limit": 40}).get("data") or []
            except Exception:
                pass
        return tracks

    def artist_tops(self, name, n):
        found = deezer("/search/artist", {"q": name, "limit": 1}).get("data") or []
        if not found:
            return [], None
        return deezer(f"/artist/{found[0]['id']}/top", {"limit": n}).get("data") or [], found[0]

    def candidates(self):
        """A fresh pile of songs for the chosen character, mood and activity."""
        character = self.cfg["character"]
        seeds = self.seeds()
        pile = []
        if character == "popular" or not seeds:
            try:
                pile += deezer("/chart/0/tracks", {"limit": 60}).get("data") or []
            except Exception:
                pass
        if seeds and character in ("love", "new"):
            def gather(name):
                out = []
                try:
                    tops, artist = self.artist_tops(name, 6)
                    if artist is None:
                        return out
                    if character == "love":
                        out += random.sample(tops, min(3, len(tops)))
                    related = deezer(f"/artist/{artist['id']}/related", {"limit": 12}).get("data") or []
                    if character == "new":       # only artists you do not listen to yet
                        related = [r for r in related if r.get("name") not in seeds]
                    for r in random.sample(related, min(2 if character == "love" else 3, len(related))):
                        t = deezer(f"/artist/{r['id']}/top", {"limit": 5}).get("data") or []
                        out += random.sample(t, min(2, len(t)))
                except Exception:
                    pass
                return out
            picks = random.sample(seeds[:25], min(5, len(seeds[:25])))
            with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
                for group in pool.map(gather, picks):
                    pile += group
        mix = self.mix_tracks()
        if mix:        # with a mood or an activity: about half of the wave comes from fitting mixes
            pile = random.sample(pile, min(len(pile), max(4, len(mix) // 2))) + mix
        random.shuffle(pile)
        return pile

    def next_batch(self, n=10):
        """n new songs that were not played before and are not from banned artists."""
        out, tries = [], 0
        with self.lock:
            while len(out) < n and tries < 3:
                tries += 1
                for t in self.candidates():
                    artist = (t.get("artist") or {}).get("name", "")
                    key = f"{t.get('title', '')}|{artist}".lower()
                    if artist in self.profile["banned"] or key in self.profile["played"] \
                            or any(o["key"] == key for o in out):
                        continue
                    if sum(1 for o in out if o["artist"] == artist) >= 2:
                        continue                      # not too much of one artist in a row
                    out.append({"key": key, "title": t.get("title", ""), "artist": artist, "deezer": t})
                    if len(out) >= n:
                        break
            self.profile["played"] += [o["key"] for o in out]
            self.save()
        return out

    def spotify_batch(self, n=10):
        """next_batch() found in Spotify (full Spotify songs, ready to play)."""
        picks = self.next_batch(n + 4)
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
            found = list(pool.map(lambda o: spotify_find(self.sp, o["title"], o["artist"]), picks))
        items = [item for item, _ in found if item and item.get("uri")]
        if not items and found and found[0][1] != 200:
            raise RuntimeError(f"spotify не дал искать (ошибка {found[0][1]})")
        return items[:n]


def wave_menu(opts, settings):
    """The wave's settings (character, mood, activity) and the start button."""
    sel = 0
    while True:
        cfg = settings.setdefault("wave", {"character": "love", "mood": "any", "activity": "any"})
        character = next(c for c in WAVE_CHARACTER if c[0] == cfg["character"])
        source = cfg.get("source") or ("spotify" if spotify_ready(get_spotify()) else "audius")
        cfg["source"] = source
        items = [("▶  запустить волну", "бесконечный поток музыки под тебя"),
                 ("где играть: " + ("spotify" if source == "spotify" else "termplay сам (audius)"),
                  "spotify — твоя музыка, нужен spotify · audius — полные песни без spotify"),
                 ("характер: " + character[1], character[2]),
                 ("настроение: " + dict(WAVE_MOOD)[cfg["mood"]], " · ".join(n for _, n in WAVE_MOOD)),
                 ("занятие: " + dict(WAVE_ACTIVITY)[cfg["activity"]], " · ".join(n for _, n in WAVE_ACTIVITY)),
                 ("↺  забыть вкусы волны", "лайки, дизлайки и историю волны")]
        choice = menu("◎ моя волна", items, sel, "нажимай на настройки — они переключаются")
        if choice is None:
            return
        sel = choice
        if choice == 1:
            cfg["source"] = "audius" if source == "spotify" else "spotify"
        elif choice == 2:
            keys = [c[0] for c in WAVE_CHARACTER]
            cfg["character"] = keys[(keys.index(cfg["character"]) + 1) % len(keys)]
        elif choice == 3:
            keys = [k for k, _ in WAVE_MOOD]
            cfg["mood"] = keys[(keys.index(cfg["mood"]) + 1) % len(keys)]
        elif choice == 4:
            keys = [k for k, _ in WAVE_ACTIVITY]
            cfg["activity"] = keys[(keys.index(cfg["activity"]) + 1) % len(keys)]
        elif choice == 5:
            save_json("wave_profile.json", {"liked": [], "banned": [], "played": []})
            show_message("волна всё забыла ✓\nначнём с чистого листа.")
        save_json("settings.json", settings)
        if choice == 0:
            start_wave(opts, settings)


def start_wave(opts, settings):
    remember_last({"kind": "wave", "title": "моя волна"})
    if settings.get("wave", {}).get("source") == "audius":
        start_audius_wave(opts, settings)
        return
    sp = get_spotify()
    if sp.cfg.get("refresh_token") and not spotify_ready(sp):
        with cooked():
            print("Для волны Spotify нужно разрешить ещё раз (один раз).\n")
            sp.login()
    use_spotify = spotify_ready(sp)
    wave = Wave(sp if use_spotify else None, settings)
    show_message("◎ настраиваю волну под тебя…", wait=False)
    try:
        if use_spotify:
            items = wave.spotify_batch(12)
            if not items:
                show_message("волна не нашла песен. проверь интернет\nили выбери другой характер.")
                return
            remote = SpotifyRemote(sp, opts)
            remote.wave = wave
            remote.play(uris=[t["uri"] for t in items], item=items[0])
            remote.run()
        else:          # no Spotify: the wave plays 30-second previews
            picks = [o["deezer"] for o in wave.next_batch(40) if o["deezer"].get("preview")]
            if not picks:
                show_message("волна не нашла песен. проверь интернет.")
                return

            def make(t, audio, ctx):
                return MusicPlayer(t["preview"], opts, audio, ctx, t.get("title", ""),
                                   (t.get("artist") or {}).get("name", ""), duration=30.0,
                                   art=(t.get("album") or {}).get("cover_big"))
            play_list(picks, opts, make, name=lambda t: t.get("title", ""))
    except Exception as e:
        show_message(f"волна не запустилась:\n{e}")


# ---------- Audius: an open music service whose songs may be played in full, free (no Spotify needed)

AUDIUS_APP = "termplay"
_AUDIUS_HOST = []


def audius_host():
    """Audius' API address (asked once: the service lists its servers itself)."""
    if not _AUDIUS_HOST:
        _AUDIUS_HOST.append("https://api.audius.co")
    return _AUDIUS_HOST[0]


def audius(path, params=None):
    """GET from Audius. Raises if there is no internet."""
    query = dict(params or {}, app_name=AUDIUS_APP)
    url = f"{audius_host()}/v1{path}?{urllib.parse.urlencode(query)}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=10) as r:
            return (json.load(r) or {}).get("data") or []
    except urllib.error.HTTPError:
        if _AUDIUS_HOST and _AUDIUS_HOST[0] != "https://api.audius.co":
            _AUDIUS_HOST[0] = "https://api.audius.co"        # that server is down: use the main one
            return audius(path, params)
        raise


def audius_stream(track):
    return f"{audius_host()}/v1/tracks/{track['id']}/stream?app_name={AUDIUS_APP}"


def audius_art(track):
    art = track.get("artwork") or {}
    return art.get("480x480") or art.get("1000x1000") or art.get("150x150")


def audius_artist(track):
    return (track.get("user") or {}).get("name", "")


def make_audius_player(opts):
    def make(track, audio, ctx):
        return MusicPlayer(audius_stream(track), opts, audio, ctx, track.get("title", ""),
                           audius_artist(track), duration=float(track.get("duration") or 0),
                           art=audius_art(track))
    return make


AUDIUS_GENRES = ["Electronic", "Hip-Hop/Rap", "Lo-Fi", "Pop", "Rock", "Alternative", "Ambient",
                 "Techno", "House", "Trap", "R&B/Soul", "Jazz", "Punk", "Metal", "Experimental",
                 "Dubstep", "Drum & Bass", "Acoustic", "Classical", "Soundtrack"]
AUDIUS_MOODS = {
    "energy": {"Energizing", "Excited", "Upbeat", "Fiery", "Empowering", "Rowdy", "Aggressive", "Defiant"},
    "happy": {"Upbeat", "Excited", "Easygoing", "Romantic", "Empowering"},
    "calm": {"Peaceful", "Easygoing", "Tender", "Cool", "Sophisticated", "Sensual"},
    "sad": {"Melancholy", "Yearning", "Sentimental", "Brooding", "Serious"},
}
AUDIUS_ACTIVITY = {
    "work": ["Lo-Fi", "Ambient", "Electronic", "Jazz", "Classical"],
    "sport": ["Hip-Hop/Rap", "Electronic", "Trap", "Dubstep", "Rock", "Drum & Bass"],
    "sleep": ["Ambient", "Lo-Fi", "Classical", "Acoustic"],
}


class AudiusWave(Wave):
    """«моя волна» without Spotify: endless full songs from Audius, played by termplay itself."""

    def __init__(self, settings):
        super().__init__(None, settings)
        self._liked_genres = []

    def candidates(self):
        cfg = self.cfg
        genres = AUDIUS_ACTIVITY.get(cfg["activity"]) or [None]
        pile = []
        if cfg["character"] == "new":
            pile += audius("/tracks/trending/underground", {"limit": 100})
        if cfg["character"] == "love" and self.profile["liked"]:
            for name in random.sample(self.profile["liked"], min(3, len(self.profile["liked"]))):
                try:
                    users = audius("/users/search", {"query": name})
                    if users:
                        pile += audius(f"/users/{users[0]['id']}/tracks", {"limit": 20, "sort": "plays"})
                except Exception:
                    pass
        for genre in random.sample(genres, min(2, len(genres))):
            params = {"time": random.choice(["week", "month", "year"]), "limit": 100}
            if genre:
                params["genre"] = genre
            try:
                pile += audius("/tracks/trending", params)
            except Exception:
                pass
        moods = AUDIUS_MOODS.get(cfg["mood"])
        if moods:
            fitting = [t for t in pile if t.get("mood") in moods]
            pile = fitting if len(fitting) >= 8 else fitting + random.sample(pile, min(len(pile), 12))
        random.shuffle(pile)
        # make them look like the other catalogue's songs, so next_batch() can be shared
        return [dict(t, artist={"name": audius_artist(t)}) for t in pile if t.get("id") and t.get("is_streamable", True)]


def audius_menu(opts):
    """Full songs without Spotify: what is popular now (by genre) and search."""
    sel = 0
    while True:
        items = [("⌕  поиск", "песня или исполнитель"), ("★  популярное сейчас", "все жанры")]
        items += [("#  " + g.lower(), "популярное в жанре") for g in AUDIUS_GENRES]
        choice = menu("♪ audius", items, sel, "полные песни, играет сам termplay — spotify не нужен")
        if choice is None:
            return
        sel = choice
        show_message("загружаю…", wait=False)
        try:
            if choice == 0:
                query = text_input("⌕ поиск в audius", "песня или исполнитель:")
                if not query:
                    continue
                show_message("ищу…", wait=False)
                tracks, title = audius("/tracks/search", {"query": query}), f"⌕ {query}"
            elif choice == 1:
                tracks, title = audius("/tracks/trending", {"time": "week", "limit": 50}), "★ популярное сейчас"
            else:
                genre = AUDIUS_GENRES[choice - 2]
                tracks, title = audius("/tracks/trending", {"genre": genre, "time": "month", "limit": 50}), genre.lower()
        except Exception as e:
            show_message(f"audius не ответил (нет интернета?)\n{e}")
            continue
        tracks = [t for t in tracks if t.get("id") and t.get("is_streamable", True)]
        if not tracks:
            show_message("ничего не нашлось")
            continue
        pick = 0
        while True:
            pick = menu(title, [(t.get("title", ""), f"{audius_artist(t)} · {fmt_time(t.get('duration') or 0)}",
                                 audius_art(t)) for t in tracks], pick, f"песен: {len(tracks)}")
            if pick is None:
                break
            keep = ("id", "title", "user", "duration", "artwork", "is_streamable")
            remember_last({"kind": "audius", "title": tracks[pick].get("title", ""),
                           "tracks": [{k: t.get(k) for k in keep} for t in tracks[pick:pick + 30]]})
            play_list(tracks, opts, make_audius_player(opts), start=pick, name=lambda t: t.get("title", ""),
                      source=audius_stream)


def start_audius_wave(opts, settings):
    """The endless wave with full songs from Audius, played by termplay itself (no Spotify)."""
    wave = AudiusWave(settings)
    show_message("◎ настраиваю волну под тебя…", wait=False)
    try:
        first = [o["deezer"] for o in wave.next_batch(10)]
    except Exception as e:
        show_message(f"audius не ответил (нет интернета?)\n{e}")
        return
    if not first:
        show_message("волна не нашла песен. попробуй другое настроение.")
        return
    play_list(first, opts, make_audius_player(opts), name=lambda t: t.get("title", ""),
              more=lambda: [o["deezer"] for o in wave.next_batch(8)], ctx={"wave": wave},
              source=audius_stream)


def run_spotify(opts):
    sp = get_spotify()
    if opts.spotify_logout:
        for name in ("spotify.json", "spotify_last.json", "spotify_home.json"):
            try:
                os.remove(os.path.join(CONFIG_DIR, name))
            except OSError:
                pass
        print("Вышел из Spotify (данные входа удалены).")
        return
    needed = set(SPOTIFY_SCOPES.split())
    if not sp.cfg.get("refresh_token") or not needed <= set(sp.cfg.get("scope", "").split()):
        with cooked():
            if sp.cfg.get("refresh_token"):
                print("Для главной страницы, поиска и плейлистов Spotify нужно разрешить ещё раз (один раз).\n")
            sp.login()
    spotify_home(sp, opts)


# ---------- Spotify home page

def slim_track(t):
    """Keep only what the screens need (the cache stays small)."""
    album = t.get("album") or {}
    return {"id": t.get("id"), "uri": t.get("uri"), "name": t.get("name"),
            "duration_ms": t.get("duration_ms"),
            "artists": [{"name": a.get("name")} for a in t.get("artists") or []],
            "album": {"name": album.get("name"), "uri": album.get("uri"),
                      "images": album.get("images") or []}}


def load_home(sp):
    """Everything for the home page, fetched in parallel. Sections Spotify refuses are left out."""
    def get(path, params):
        try:
            code, body = sp.api("GET", path, params)
            return body if code == 200 else None
        except Exception:
            return None
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        recent = pool.submit(get, "/me/player/recently-played", {"limit": 50})
        lists = pool.submit(get, "/me/playlists", {"limit": 20})
        artists = pool.submit(get, "/me/top/artists", {"limit": 10, "time_range": "short_term"})
        tracks = pool.submit(get, "/me/top/tracks", {"limit": 10, "time_range": "short_term"})
        recent, lists, artists, tracks = recent.result(), lists.result(), artists.result(), tracks.result()
    sections = []
    if recent:
        seen, items = set(), []
        for entry in recent.get("items") or []:
            t = entry.get("track") or {}
            album = t.get("album") or {}
            if album.get("uri") and album["uri"] not in seen:
                seen.add(album["uri"])
                items.append({"label": album.get("name", ""), "hint": artists_of(t),
                              "pic": small_image(album), "context_uri": album["uri"]})
        if items:
            sections.append({"title": "недавнее", "style": "grid", "items": items[:6]})
    if lists is not None:
        items = [{"label": "♥ любимые треки", "hint": "плейлист", "pic": None, "liked": True}]
        for p in (lists.get("items") or []):
            if p:
                items.append({"label": p.get("name", ""), "hint": (p.get("owner") or {}).get("display_name", ""),
                              "pic": small_image(p), "context_uri": p.get("uri")})
        sections.append({"title": "твои плейлисты", "style": "grid", "items": items[:10]})
    if artists and artists.get("items"):
        sections.append({"title": "твои исполнители", "style": "grid", "items": [
            {"label": a.get("name", ""), "hint": "исполнитель", "pic": small_image(a),
             "context_uri": a.get("uri")} for a in artists["items"][:6]]})
    if tracks and tracks.get("items"):
        top = [slim_track(t) for t in tracks["items"] if t.get("uri")]
        sections.append({"title": "часто слушаешь", "style": "list", "items": [
            {"label": t["name"], "hint": artists_of(t), "pic": small_image(t["album"]),
             "uris": [x["uri"] for x in top[i:]], "item": t} for i, t in enumerate(top)]})
    return sections


def greeting():
    hour = time.localtime().tm_hour
    text = ("доброй ночи" if hour < 5 else "доброе утро" if hour < 12 else
            "добрый день" if hour < 18 else "добрый вечер")
    return text + (f", {UI['name']}" if UI.get("name") else "")


HOME_BUTTONS = [("‹ назад", "esc"), ("⌕ поиск", "search"), ("▲", "up"), ("▼", "down"), ("ok ›", "enter")]


def spotify_home(sp, opts):
    """Spotify's home page: tiles with covers, your playlists, artists, top songs,
    and a 'now playing' bar. Shows the saved page at once and refreshes it in the background."""
    state = {"sections": load_json("spotify_home.json", []), "fresh": False, "np": None, "error": ""}
    changed = threading.Event()
    alive = {"on": True}

    def refresh():
        sections = load_home(sp)
        if sections:
            state["sections"] = sections
            try:
                save_json("spotify_home.json", sections)
            except OSError:
                pass
        elif not state["sections"]:
            state["error"] = "spotify не отдал главную. поиск ⌕ и плеер всё равно работают."
        state["fresh"] = True
        changed.set()

    def now_playing():
        while alive["on"]:
            try:
                code, body = sp.api("GET", "/me/player")
                new = body if code == 200 and body and body.get("item") else None
                if (new or {}).get("item", {}).get("id") != (state["np"] or {}).get("item", {}).get("id") \
                        or bool((new or {}).get("is_playing")) != bool((state["np"] or {}).get("is_playing")):
                    state["np"] = new
                    changed.set()
            except Exception:
                pass
            for _ in range(30):
                if not alive["on"]:
                    return
                time.sleep(0.1)

    if time.monotonic() - HOME_FRESH["at"] < 90:
        state["fresh"] = True               # the menu already refreshed it a moment ago
    else:
        threading.Thread(target=refresh, daemon=True).start()
    threading.Thread(target=now_playing, daemon=True).start()
    with fullscreen():
        try:
            _home_loop(sp, opts, state, changed)
        finally:
            alive["on"] = False


def _home_loop(sp, opts, state, changed):
    buttons = Buttons(HOME_BUTTONS, gap=2)
    selected, offset, size = 0, 0, None
    dirty = True
    if True:
        while True:
            if term_size() != size:
                size = term_size()
                clear_screen()
                dirty = True
            if changed.is_set() or thumbs_ready.is_set():
                changed.clear()
                thumbs_ready.clear()
                dirty = True
            cols, rows = size
            # ---- lay the page out: (y, height, kind, payload)
            blocks, order, y = [], [], 0
            tile_w = max(12, (cols - 5) // 2)
            for sec in state["sections"]:
                blocks.append((y, 2, "header", sec["title"]))
                y += 2
                items = sec["items"]
                if sec["style"] == "grid" and cols >= 34:
                    for i in range(0, len(items), 2):
                        pair = items[i:i + 2]
                        blocks.append((y, 4, "grid", pair))
                        order += [(y, it) for it in pair]
                        y += 4
                else:
                    for it in items:
                        blocks.append((y, 4, "list", it))
                        order.append((y, it))
                        y += 4
            top, bottom = 5, rows - 5                     # page area on screen
            view_h = max(4, bottom - top + 1)
            if order:
                selected = max(0, min(selected, len(order) - 1))
                sel_y = order[selected][0]
                if sel_y - 2 < offset:
                    offset = max(0, sel_y - 2)
                elif sel_y + 4 > offset + view_h:
                    offset = sel_y + 4 - view_h
            chosen = order[selected][1] if order else None
            if dirty:
                dirty = False
                np = state["np"]
                put(1, f" ‹{' ' * max(1, cols - 12)}spotify ", DIM)
                put(2, "")
                put(3, " " + greeting(), WHITE)
                put(4, "" if state["fresh"] or not state["sections"] else " " + DARK + "обновляю…", "")
                hit = {}
                segs = {r: [] for r in range(top, bottom + 1)}     # screen row -> pieces of text
                for by, bh, kind, payload in blocks:
                    sy = top + by - offset
                    if sy + bh - 1 < top or sy > bottom:
                        continue
                    if kind == "header":
                        if top <= sy <= bottom:
                            segs[sy].append((2, CSI + "1;38;5;250m" + payload))
                        continue
                    if sy < top or sy + 2 > bottom:
                        continue                     # only whole tiles are shown
                    tiles = payload if kind == "grid" else [payload]
                    for n, it in enumerate(tiles):
                        x0 = 2 + n * (tile_w + 1) if kind == "grid" else 2
                        full = tile_w if kind == "grid" else cols - 3
                        width = full - THUMB_W - 2
                        is_sel = it is chosen
                        for r in range(3):
                            for x in range(x0, x0 + full):
                                hit[(x, sy + r)] = it
                        pic = thumb_rows(it.get("pic"), "♥" if it.get("liked") else "♪")
                        tx = x0 + THUMB_W + 1
                        segs[sy] += [(x0, pic[0]), (tx, (WHITE if is_sel else GREY) + fit(it["label"], width))]
                        segs[sy + 1] += [(x0, pic[1]), (tx, (GREY if is_sel else DARK) +
                                                         fit(it.get("hint") or "", width))]
                        segs[sy + 2] += [(x0, pic[2])] + ([(tx, WHITE + "─" * min(width, 6))] if is_sel else [])
                for r, parts in segs.items():    # one write per row; unchanged rows are skipped
                    put(r, "".join(f"{CSI}{r};{x}H{text}{CSI}0m" for x, text in sorted(parts, key=lambda p: p[0])))
                if not state["sections"]:
                    put(top + 2, center(state["error"] or "загружаю главную…", cols - 1), DIM)
                # ---- now playing bar
                put(rows - 4, " " + "─" * (cols - 2), DARK)
                if np:
                    item = np["item"]
                    icon = "❚❚" if np.get("is_playing") else " ▶ "
                    put(rows - 3, f"  {WHITE}{fit(item.get('name', ''), cols - 10)}"
                                  f"{CSI}{rows - 3};{cols - 4}H{WHITE}{icon}")
                    put(rows - 2, f"  {DIM}{fit(artists_of(item), cols - 10)}"
                                  f"{CSI}{rows - 2};{cols - 6}H{DARK}плеер ›")
                else:
                    put(rows - 3, "  " + DARK + "сейчас ничего не играет", "")
                    put(rows - 2, "  " + DARK + "открой плеер: ›", "")
                buttons.draw(rows, cols)
                sys.stdout.flush()
            SNOW.tick()
            ev = read_event(0.07 if SNOW.on else 0.25)
            if ev is None:
                continue
            action = None
            if isinstance(ev, tuple) and ev[0] == "tap":
                x, y = ev[1], ev[2]
                key = buttons.hit(x, y)
                if key:
                    ev = key
                elif y <= 2 and x <= 6:
                    ev = "esc"
                elif y in (rows - 3, rows - 2):
                    if x >= cols - 6 and y == rows - 3 and state["np"]:
                        ev = "pause"
                    else:
                        ev = "player"
                elif (x, y) in hit:
                    action = hit[(x, y)]
                else:
                    continue
            if isinstance(ev, tuple) and ev[0] == "char":
                ev = {"q": "esc", "й": "esc", "/": "search", "k": "up", "j": "down",
                      "p": "player", " ": "pause"}.get(ev[1])
            dirty = True
            if ev in ("up", "wheelup"):
                selected = max(0, selected - 1)
            elif ev in ("down", "wheeldown"):
                selected = min(max(0, len(order) - 1), selected + 1)
            elif ev in ("esc", "left", "backspace"):
                return
            elif ev in ("enter", "right") and chosen:
                action = chosen
            elif ev == "pause" and state["np"]:
                playing = state["np"].get("is_playing")
                state["np"]["is_playing"] = not playing
                if playing:
                    threading.Thread(target=sp.api, args=("PUT", "/me/player/pause"), daemon=True).start()
                else:
                    threading.Thread(target=play_anywhere, args=(sp,), daemon=True).start()
            elif ev in ("player", "search"):
                remote = SpotifyRemote(sp, opts)
                if ev == "search":
                    remote.search()
                    if not remote.started:
                        clear_screen()
                        continue
                remote.run()
                clear_screen()
                continue
            if action:
                if order:
                    selected = next((i for i, (_, it) in enumerate(order) if it is action), selected)
                remote = SpotifyRemote(sp, opts)
                if action.get("liked"):
                    liked = remote.api_list("/me/tracks", {"limit": 50}, "items")
                    tracks = [x["track"] for x in liked or [] if x.get("track")]
                    if not tracks:
                        if liked is not None:
                            show_message("пока нет любимых треков")
                        clear_screen()
                        continue
                    remote.play(uris=[t["uri"] for t in tracks if t.get("uri")], item=tracks[0])
                elif action.get("context_uri"):
                    remote.play(context_uri=action["context_uri"])
                elif action.get("uris"):
                    remote.play(uris=action["uris"], item=action.get("item"))
                remote.run()
                clear_screen()


# ====================================================================== menus (the interface)

MENU_BUTTONS = [("‹ назад", "esc"), ("▲", "up"), ("▼", "down"), ("ok ›", "enter")]

THUMB_W, THUMB_H = 6, 6        # 6 cells wide x 3 rows tall = a little square picture


CARD_PIC = 10      # the "now playing" card: a 10 x 5 cell cover


def menu(title, items, selected=0, subtitle="", logo=False, refresh=None, card=None):
    """Minimal black-and-white list. items = [(label, hint)] or [(label, hint, picture)],
    where picture is a file path or a link to an image (shown in pixels next to the item).
    refresh() (optional) returns fresh (items, subtitle) — called about once a second.
    card() (optional) returns {"pic", "title", "hint", "more"} for a big card above the list
    (or None); choosing the card returns -1.
    Returns the chosen index, or None for back. Arrows + Enter, wheel, or a tap."""
    card_data = None
    if not items:
        return None
    last_refresh = time.monotonic()
    selected = max(0, min(selected, len(items) - 1))
    buttons = Buttons(MENU_BUTTONS, gap=3)
    offset = 0
    dirty = clear = True
    size = None
    hit_rows = {}
    has_pics = any(len(it) > 2 and it[2] for it in items)
    while True:
        if term_size() != size:
            size = term_size()
            dirty = clear = True
        if thumbs_ready.is_set():
            thumbs_ready.clear()
            dirty = True
        if refresh and time.monotonic() - last_refresh > 1.0:
            last_refresh = time.monotonic()
            new_items, new_subtitle = refresh()
            if new_items != items or new_subtitle != subtitle:
                pics = any(len(it) > 2 and it[2] for it in new_items)
                if pics != has_pics or len(new_items) != len(items):
                    clear = True
                if len(new_items) != len(items):     # keep the same item chosen when a card appears
                    selected = max(0, min(len(new_items) - 1, selected + len(new_items) - len(items)))
                items, subtitle, has_pics, dirty = new_items, new_subtitle, pics, True
        cols, rows = size
        item_h = (3 if has_pics else 2) if rows >= 20 else 1     # tall items: easy to tap
        show_logo = logo and rows >= 22
        list_top = 9 if show_logo else 5
        new_card = card() if card and rows >= 26 else None
        if new_card != card_data:
            if (new_card is None) != (card_data is None):
                clear = True
            card_data, dirty = new_card, True
        card_top = list_top
        if card_data:
            list_top += CARD_PIC // 2 + 1
        if selected == -1 and not card_data:
            selected = 0
        visible = max(1, (rows - list_top - 3) // item_h)
        if selected >= 0 and selected < offset:
            offset = selected
        elif selected >= offset + visible:
            offset = selected - visible + 1
        if dirty:
            dirty = False
            if clear:
                clear = False
                clear_screen()
            if show_logo:
                put(2, center(UI["title"] or "termplay", cols - 1), WHITE)
                put(3, center(subtitle, cols - 1), DIM)
            else:
                put(1, " " + fit(title, cols - 2), WHITE)
                put(2, " " + fit(subtitle, cols - 2), DIM)
                put(3, " " + "─" * (cols - 2), DARK)
            hit_rows = {}
            if card_data:                 # the big card: cover on the left, three lines of text
                img = get_thumb(card_data["pic"], CARD_PIC, CARD_PIC) if card_data.get("pic") else False
                pic = rgb_rows(img, CARD_PIC, CARD_PIC, IMAGE["mode"]) if img else \
                    tuple(f"{DARK}{'·' * CARD_PIC}{CSI}0m" for _ in range(CARD_PIC // 2))
                texts = [(WHITE, card_data.get("title", "")), (GREY, card_data.get("hint", "")),
                         (DARK, card_data.get("more", ""))]
                tx = 3 + CARD_PIC + 2
                for r in range(CARD_PIC // 2):
                    row = card_top + r
                    mark = f"{WHITE}{UI['marker']}" if selected == -1 and r == 0 else " "
                    text = ""
                    if 1 <= r <= 3:
                        style, words = texts[r - 1]
                        text = f"{CSI}{row};{tx}H{style}{fit(words, cols - tx)}"
                    put(row, f"{mark}{CSI}0m{CSI}{row};3H{pic[r]}{text}")
                    hit_rows[row] = -1
                put(card_top + CARD_PIC // 2, "")
            text_x = 3 + (THUMB_W + 2 if has_pics and item_h == 3 else 0)
            width = cols - text_x
            for n in range(visible):
                idx = offset + n
                row = list_top + n * item_h
                if idx >= len(items):
                    for r in range(row, row + item_h):
                        put(r, "")
                    continue
                label, hint = items[idx][0], items[idx][1]
                pic = items[idx][2] if len(items[idx]) > 2 else None
                chosen = idx == selected
                mark = f"{WHITE}{UI['marker']}" if chosen else " "
                pics = thumb_rows(pic) if has_pics and pic and item_h == 3 else ("", "", "")
                pic_at = [f"{CSI}{row + r};3H{pics[r]}" if pics[r] else "" for r in range(3)]
                put(row, mark + f"{CSI}0m" + pic_at[0] + f"{CSI}{row};{text_x}H" +
                    (WHITE if chosen else GREY) + fit(label, width))
                if item_h >= 2:
                    put(row + 1, pic_at[1] + f"{CSI}{row + 1};{text_x}H" + (GREY if chosen else DARK) +
                        fit(hint or "", width))
                    if item_h == 3:
                        put(row + 2, pic_at[2])
                for r in range(row, row + item_h):
                    hit_rows[r] = idx
            put(list_top - 1, f"{CSI}{list_top - 1};{cols - 2}H{DIM}▲" if offset > 0 else "")
            put(rows - 2, f"{CSI}{rows - 2};{cols - 2}H{DIM}▼" if offset + visible < len(items) else "")
            buttons.draw(rows, cols)
            sys.stdout.flush()

        if show_logo and UI["menu_wave"] == "off":
            put(5, "")
            put(6, "")
        elif show_logo:      # the living wave under the title
            w = cols - 4
            t = time.monotonic()

            def amp(x, w=w, t=t):
                f = x / (2 * w - 1)
                return (0.25 + 0.35 * math.sin(t * 1.8 + f * 11) * math.sin(t * 0.7 + f * 4)
                        + 0.2 * math.sin(t * 3.1 + f * 23)) * math.sin(f * math.pi) ** 0.8

            def color(c, r, w=w, t=t):
                return rgb(mix(THEME_ACCENT[0], DIM_RGB, 0.25 + 0.6 * abs(math.sin(c / w * math.pi + t))))
            for i, line in enumerate(braille_wave(w, 2, amp, color)):
                put(5 + i, f"{CSI}{5 + i};3H{line}")
            sys.stdout.flush()
        SNOW.tick()
        MASCOT.tick(list_top)
        ev = read_event(0.07 if show_logo or SNOW.on or MASCOT.on else 0.3)
        if ev is None:
            continue
        MASCOT.poke()
        if isinstance(ev, tuple) and ev[0] == "tap":
            if MASCOT.saw_tap(ev[1], ev[2]):
                continue                     # she was petted
            button = buttons.hit(ev[1], ev[2])
            if button:
                ev = button
            elif ev[2] in hit_rows:
                return hit_rows[ev[2]]
            else:
                continue
        if isinstance(ev, tuple) and ev[0] == "char":
            ev = {"q": "esc", "й": "esc", "k": "up", "j": "down"}.get(ev[1], ev[1])
        dirty = True
        if ev in ("up", "wheelup"):
            if card_data and selected == 0:
                selected = -1
            else:
                selected = (selected - 1) % len(items) if selected >= 0 else len(items) - 1
        elif ev in ("down", "wheeldown"):
            if card_data and selected == len(items) - 1:
                selected = -1
            else:
                selected = (selected + 1) % len(items)
        elif ev == "pageup":
            selected = max(0, selected - visible)
        elif ev == "pagedown":
            selected = min(len(items) - 1, selected + visible)
        elif ev in ("enter", "right"):
            return selected
        elif ev in ("esc", "left", "backspace"):
            return None


def text_input(title, prompt, initial=""):
    """Ask for a line of text (Russian works). Returns the text, or None for back."""
    text = initial
    mouse_reporting(False)     # so a tap on the screen opens the phone keyboard
    sys.stdout.write(CSI + "?25h")
    try:
        while True:
            cols, rows = term_size()
            clear_screen()
            put(1, fit(title, cols), CSI + "1;38;5;81m")
            put(3, fit(prompt, cols))
            put(6, "Enter — готово, Esc — назад", CSI + "2m")
            put(7, "(клавиатура не видна? нажми на экран)", CSI + "2m")
            shown = text[-(cols - 4):]
            put(4, "> " + shown, CSI + "1m")
            sys.stdout.write(f"{CSI}4;{len(shown) + 3}H")
            sys.stdout.flush()
            ev = read_event(None)
            if ev == "enter":
                return text.strip()
            if ev == "esc":
                return None
            if ev == "backspace":
                text = text[:-1]
            elif isinstance(ev, tuple) and ev[0] == "char":
                text += ev[1]
    finally:
        sys.stdout.write(CSI + "?25l")
        mouse_reporting(True)


def show_message(text, wait=True):
    cols, rows = term_size()
    clear_screen()
    lines = []
    for paragraph in str(text).split("\n"):
        while len(paragraph) > cols - 2:
            cut = paragraph.rfind(" ", 0, cols - 2)
            cut = cut if cut > 0 else cols - 2
            lines.append(paragraph[:cut])
            paragraph = paragraph[cut:].lstrip()
        lines.append(paragraph)
    top = max(1, rows // 2 - len(lines) // 2 - 1)
    for n, line in enumerate(lines):
        put(top + n, " " + line)
    if wait:
        put(top + len(lines) + 2, " Нажми любую клавишу или на экран…", CSI + "2m")
    sys.stdout.flush()
    if wait:
        while read_event(None) is None:
            pass


def short_path(path):
    home = os.path.expanduser("~")
    return "~" + path[len(home):] if path.startswith(home) else path


def human_size(n):
    for unit in ("Б", "КБ", "МБ", "ГБ"):
        if n < 1024:
            return f"{n:.0f} {unit}"
        n /= 1024
    return f"{n:.1f} ТБ"


def browse(start, opts):
    """Folder browser: open folders, play a file (and the rest of the folder after it)."""
    path = os.path.abspath(start)
    remembered = {}
    while True:
        try:
            entries = sorted(os.scandir(path), key=lambda e: e.name.lower())
        except OSError as e:
            show_message(f"не открывается папка:\n{short_path(path)}\n{e}")
            parent = os.path.dirname(path)
            if parent == path:
                return
            path = parent
            continue
        dirs = [e for e in entries if not e.name.startswith(".") and e.is_dir()]
        files = [e for e in entries if not e.name.startswith(".") and e.is_file()
                 and os.path.splitext(e.name)[1].lower() in MEDIA_EXT]
        items, actions = [], []
        parent = os.path.dirname(path)
        if parent != path:
            items.append(("↑  наверх", short_path(parent)))
            actions.append(("dir", parent))
        if files:
            items.append(("▶  играть всё", f"{len(files)} файлов по порядку"))
            actions.append(("all", False))
            items.append(("⤮  вперемешку", "в случайном порядке"))
            actions.append(("all", True))
        for d in dirs:
            items.append(("▸  " + d.name, "папка"))
            actions.append(("dir", d.path))
        for n, f in enumerate(files):
            kind = "видео" if os.path.splitext(f.name)[1].lower() in VIDEO_EXT else "♪ музыка"
            try:
                size = human_size(f.stat().st_size)
            except OSError:
                size = ""
            items.append((os.path.splitext(f.name)[0], f"{kind} · {size}", f.path))
            actions.append(("file", n))
        if not dirs and not files:
            items.append(("здесь пусто", "нет видео и музыки"))
            actions.append(("none", None))

        choice = menu(short_path(path), items, remembered.get(path, 0),
                      f"{len(dirs)} папок · {len(files)} файлов")
        if choice is None:
            return
        remembered[path] = choice
        kind, value = actions[choice]
        paths = [f.path for f in files]
        if kind == "dir":
            path = value
        elif kind == "all":
            if value:
                random.shuffle(paths)
            remember_last({"kind": "files", "title": os.path.basename(path), "paths": paths, "start": 0})
            play_list(paths, opts, make_file_player(opts))
        elif kind == "file":
            remember_last({"kind": "files", "title": os.path.splitext(os.path.basename(paths[value]))[0],
                           "paths": paths, "start": value})
            play_list(paths, opts, make_file_player(opts), start=value)


RADIO_GENRES = [
    ("популярное", "", ""),
    ("поп", "pop", ""),
    ("рок", "rock", ""),
    ("пост-панк", "post-punk", ""),
    ("русский рок", "rock", "RU"),
    ("русский пост-панк", "post-punk", "RU"),
    ("русские хиты", "pop", "RU"),
    ("darkwave / coldwave", "darkwave", ""),
    ("new wave", "new wave", ""),
    ("lo-fi", "lofi", ""),
    ("джаз", "jazz", ""),
    ("хип-хоп", "hip-hop", ""),
    ("электроника", "electronic", ""),
    ("танцевальная", "dance", ""),
    ("чилаут", "chillout", ""),
    ("метал", "metal", ""),
    ("инди", "indie", ""),
    ("классика", "classical", ""),
    ("новости", "news", ""),
]


def pick_and_play_stations(stations, opts, title):
    sel = 0
    while True:
        items = [(("★ " if is_favorite(s) else "") + (s.get("name") or "?").strip(), station_info(s),
                  s.get("favicon") or None) for s in stations]
        choice = menu(title, items, sel, f"станций: {len(stations)}")
        if choice is None:
            return
        sel = choice
        play_stations(stations, opts, choice)


def radio_menu(opts, settings):
    sel = 0
    while True:
        country = settings.get("radio_country", "")
        items = [("★  избранное", f"{len(favorites())} станций"),
                 ("⌕  поиск", "название станции или жанр"),
                 ("◍  страна: " + ("только россия" if country == "RU" else "все"),
                  "нажми, чтобы переключить")]
        items += [("#  " + label, (tag or "всё подряд") + (" · россия" if c else ""))
                  for label, tag, c in RADIO_GENRES]
        choice = menu("радио", items, sel, "выбери жанр")
        if choice is None:
            return
        sel = choice
        if choice == 0:
            favs = favorites()
            if not favs:
                show_message("пока пусто.\n\nво время радио нажми ☆ (или клавишу f),\n"
                             "чтобы добавить станцию в избранное.")
            else:
                pick_and_play_stations(favs, opts, "избранное")
            continue
        if choice == 2:
            settings["radio_country"] = "" if country == "RU" else "RU"
            save_json("settings.json", settings)
            continue
        if choice == 1:
            words = text_input("поиск радио", "название станции или жанр:")
            if not words:
                continue
            title, tag, cc = f"⌕ {words}", words, country
        else:
            label, tag, cc = RADIO_GENRES[choice - 3]
            title = label
            cc = cc or country
        stations = cached_radio(tag, cc)
        if stations is None:
            show_message("ищу станции…", wait=False)
            try:
                stations = radio_search(tag, cc)
                remember_radio(tag, cc, stations)
            except RadioError as e:
                show_message(str(e))
                continue
        else:              # shown instantly from the phone; refreshed quietly for next time
            threading.Thread(target=refresh_radio, args=(tag, cc), daemon=True).start()
        if not stations:
            hint = "\nпопробуй выключить фильтр «только россия»." if cc else ""
            show_message("ничего не нашлось" + hint)
            continue
        pick_and_play_stations(stations, opts, title)


def first_existing(*paths):
    for p in paths:
        p = os.path.expanduser(p)
        if os.path.isdir(p):
            return p
    return os.path.expanduser("~")


MODES = [("color", "цветная"), ("gray", "чёрно-белая"), ("ascii", "из символов")]


HELP_TEXT = (
    "меню: нажимай на пункт пальцем или выбирай стрелками и enter. "
    "«‹ назад» внизу или в углу возвращает назад.\n\n"
    "в плеере:\n"
    "|◀  ▶|   предыдущий / следующий\n"
    "◀◀  ▶▶   назад / вперёд на 10 секунд\n"
    "❚❚        пауза\n"
    "−  +     громкость\n"
    "⟲  ⤮     повтор / вперемешку\n"
    "☆        станцию в избранное\n\n"
    "в spotify вверху: ⌕ поиск, ≡ плейлисты, ✦ похожее.\n\n"
    "перемотка: нажми на волну под названием,\n"
    "и песня перескочит туда.")


def appearance_menu(settings):
    """Every look option in one list: tap to switch to the next choice, changes show at once."""
    sel = 0
    while True:
        items = []
        for key, name, values in UI_OPTIONS:
            shown = dict(values).get(UI[key], UI[key])
            items.append((f"{name}: {shown}", " · ".join(v for _, v in values)[:60]))
        items += [(f"название на главной: {UI['title'] or '—'}", "нажми, чтобы написать своё"),
                  (f"твоё имя: {UI['name'] or '—'}", "для приветствия в spotify"),
                  ("↺ сбросить оформление", "вернуть всё как было")]
        choice = menu("✎ оформление", items, sel, "нажимай — значение меняется сразу")
        if choice is None:
            return
        sel = choice
        if choice < len(UI_OPTIONS):
            key, _, values = UI_OPTIONS[choice]
            keys = [v for v, _ in values]
            UI[key] = keys[(keys.index(UI[key]) + 1) % len(keys)] if UI[key] in keys else keys[0]
        elif choice == len(UI_OPTIONS):
            text = text_input("название на главной", "как назвать плеер?", UI["title"])
            if text is not None:
                UI["title"] = text
        elif choice == len(UI_OPTIONS) + 1:
            text = text_input("твоё имя", "как к тебе обращаться?", UI["name"])
            if text is not None:
                UI["name"] = text
        else:
            UI.clear()
            UI.update(UI_DEFAULTS)
        settings["ui"] = dict(UI)
        save_json("settings.json", settings)
        apply_ui()
        SNOW.flakes.clear()
        clear_screen()


def settings_menu(opts, settings):
    sel = 0
    while True:
        items = [("✎  оформление", "темы, волна, обложка, снег, значки, имя"),
                 ("◐  картинка: " + dict(MODES)[opts.mode], "цветная · чёрно-белая · из символов"),
                 ("*  снег: " + ("включён" if SNOW.on else "выключен"), "снежинки падают по экрану"),
                 ("▤  все папки телефона", "найти музыку и видео где угодно"),
                 ("⌫  очистить кэш картинок", "если обложки показываются старые"),
                 ("⏏  выйти из spotify", "забыть вход в аккаунт"),
                 ("?  как пользоваться", "кнопки и подсказки")]
        choice = menu("⚙ настройки", items, sel, "")
        if choice is None:
            return
        sel = choice
        if choice == 0:
            appearance_menu(settings)
        elif choice == 1:
            names = [m for m, _ in MODES]
            opts.mode = names[(names.index(opts.mode) + 1) % len(names)]
            IMAGE["mode"] = settings["mode"] = opts.mode
        elif choice == 2:
            SNOW.on = settings["snow"] = not SNOW.on
            clear_screen()
        elif choice == 3:
            browse(first_existing("~/storage/shared", "~/storage", "~"), opts)
        elif choice == 4:
            shutil.rmtree(CACHE_DIR, ignore_errors=True)
            _thumbs.clear()
            _thumbs_pending.clear()
            show_message("кэш очищен ✓")
        elif choice == 5:
            for name in ("spotify.json", "spotify_last.json", "spotify_home.json"):
                try:
                    os.remove(os.path.join(CONFIG_DIR, name))
                except OSError:
                    pass
            _SPOTIFY.clear()
            show_message("вышел из spotify ✓\nв следующий раз он попросит войти заново.")
        elif choice == 6:
            show_message(HELP_TEXT)
        save_json("settings.json", settings)


LAST_KINDS = {"radio": "радио", "files": "мои файлы", "audius": "audius", "wave": "моя волна"}


def spotify_now(sp, box, alive):
    """Keeps box["np"] (what Spotify plays) and box["next"] fresh while the main menu is open."""
    last_id = None
    while alive["on"]:
        try:
            code, body = sp.api("GET", "/me/player")
            np = body if code == 200 and body and body.get("item") else None
            box["np"], box["at"] = np, time.monotonic()
            item_id = ((np or {}).get("item") or {}).get("id")
            if item_id and item_id != last_id:
                last_id = item_id
                code, q = sp.api("GET", "/me/player/queue")
                nxt = ((q or {}).get("queue") or [None])[0] if code == 200 else None
                box["next"] = f"{nxt.get('name', '')} — {artists_of(nxt)}" if nxt else ""
        except Exception:
            pass
        for _ in range(40):
            if not alive["on"]:
                return
            time.sleep(0.1)


def main_menu(opts):
    settings = load_json("settings.json", {})
    if settings.get("mode") in dict(MODES) and opts.mode_default:
        opts.mode = settings["mode"]
    SNOW.on = bool(settings.get("snow", False))
    threading.Thread(target=prewarm_spotify, args=(opts,), daemon=True).start()
    sp = get_spotify()
    box = {"np": None, "next": "", "at": 0.0}
    alive = {"on": True}
    if spotify_ready(sp):
        box["started"] = True
        threading.Thread(target=spotify_now, args=(sp, box, alive), daemon=True).start()
    built = {}

    def build():
        """The menu as it is right now: cards first, then the usual items."""
        items, actions = [], []
        last = load_json("last.json", None)
        if isinstance(last, dict) and last.get("kind") in LAST_KINDS:
            items.append(("↻ продолжить: " + fit(last.get("title", ""), 40), LAST_KINDS[last["kind"]]))
            actions.append("resume")
        wave = settings.get("wave", {})
        wave_hint = " · ".join([dict((k, n) for k, n, _ in WAVE_CHARACTER).get(wave.get("character"), "♥ любимое"),
                                dict(WAVE_MOOD).get(wave.get("mood"), "любое") + " настроение"])
        items += [("◎  моя волна", wave_hint),
                  ("●  spotify", "главная, поиск, плейлисты, пульт"),
                  ("♪  audius", "полные песни без spotify"),
                  ("◉  радио", "тысячи станций, жанры, избранное"),
                  ("♫  мои файлы", "музыка и видео из «загрузок»"),
                  ("✦  рекомендации", "похожая музыка на любимого исполнителя"),
                  ("⚙  настройки", "оформление, снег, папки, помощь"),
                  ("✕  выход", "до встречи")]
        actions += ["wave", "spotify", "audius", "radio", "files", "recs", "settings", "exit"]
        built["actions"] = actions
        return items, f"{greeting()} · {time.strftime('%H:%M')}"

    def now_card():
        """What Spotify plays: cover, name, artist, time left and the next song."""
        np = box["np"]
        MASCOT.music = bool(np and np.get("is_playing"))     # she sways when music plays
        if not np:
            return None
        item = np["item"]
        played = (np.get("progress_ms") or 0) / 1000
        if np.get("is_playing"):
            played += time.monotonic() - box["at"]
        left = max(0, (item.get("duration_ms") or 0) / 1000 - played)
        more = f"{'▶' if np.get('is_playing') else '❚❚'} ещё {fmt_time(left)}"
        if box["next"]:
            more += f" · далее: {box['next']}"
        return {"pic": small_image(item.get("album")), "title": item.get("name", ""),
                "hint": artists_of(item), "more": more}

    chosen = "wave"
    with fullscreen():
        try:
            while True:
                IMAGE["mode"] = opts.mode
                items, subtitle = build()
                actions = built["actions"]
                sel = actions.index(chosen) if chosen in actions else 0   # the same item, even if cards moved it
                choice = menu("termplay", items, sel, subtitle, logo=True, refresh=build, card=now_card)
                if choice is None:
                    return
                action = "np" if choice == -1 else built["actions"][choice]
                if action == "exit":
                    return
                chosen = action
                try:
                    if action == "np":
                        SpotifyRemote(sp, opts).run()
                    elif action == "resume":
                        resume_last(opts, settings)
                    elif action == "wave":
                        wave_menu(opts, settings)
                    elif action == "spotify":
                        run_spotify(opts)
                    elif action == "audius":
                        audius_menu(opts)
                    elif action == "radio":
                        radio_menu(opts, settings)
                    elif action == "files":
                        browse(first_existing("~/storage/downloads", "~/Downloads", "~"), opts)
                    elif action == "recs":
                        artist = text_input("✦ рекомендации", "какой исполнитель тебе нравится?")
                        if artist:
                            show_recommendations(opts, artist, sp=sp if spotify_ready(sp) else None)
                    elif action == "settings":
                        settings_menu(opts, settings)
                except SystemExit as e:        # e.g. Spotify login cancelled: stay in the menu
                    if e.code not in (None, 0):
                        show_message(str(e.code))
                except KeyboardInterrupt:
                    pass
                except Exception as e:
                    show_message(f"что-то пошло не так:\n{e}")
                if spotify_ready(sp) and not box.get("started"):
                    box["started"] = True     # logged in just now: start watching Spotify
                    threading.Thread(target=spotify_now, args=(sp, box, alive), daemon=True).start()
        finally:
            alive["on"] = False


# ====================================================================== main

def _quiet_thread_errors(args):
    """A background task failed: write it to a log file instead of over the screen."""
    try:
        os.makedirs(CACHE_DIR, exist_ok=True)
        with open(os.path.join(CACHE_DIR, "errors.log"), "a") as f:
            f.write(f"{time.ctime()} {args.exc_type.__name__}: {args.exc_value}\n")
    except OSError:
        pass


def main():
    threading.excepthook = _quiet_thread_errors
    ap = argparse.ArgumentParser(
        description="Видео, музыка, радио и пульт Spotify прямо в терминале. "
                    "Без параметров открывается меню.")
    ap.add_argument("path", nargs="?", help="видео/песня или папка с ними")
    ap.add_argument("--radio", metavar="ЖАНР", nargs="?", const="pop",
                    help="интернет-радио: жанр (rock, jazz, lofi, russian…) или ссылка на поток")
    ap.add_argument("--spotify", action="store_true", help="пульт для приложения Spotify")
    ap.add_argument("--spotify-logout", action="store_true", help="забыть вход в Spotify")
    ap.add_argument("--shuffle", action="store_true", help="перемешать файлы в папке")
    ap.add_argument("--mode", choices=["color", "gray", "ascii"], default=None,
                    help="color (по умолчанию), gray или ascii")
    ap.add_argument("--no-audio", action="store_true", help="без звука")
    ap.add_argument("--width", type=int, help="ограничить ширину (меньше = быстрее)")
    opts = ap.parse_args()
    opts.mode_default = opts.mode is None
    opts.mode = opts.mode or "color"
    IMAGE["mode"] = opts.mode
    apply_ui(load_json("settings.json", {}).get("ui", {}))

    if opts.spotify or opts.spotify_logout:
        try:
            run_spotify(opts)
        except KeyboardInterrupt:
            pass
        return
    if not shutil.which("ffmpeg") or not shutil.which("ffprobe"):
        sys.exit("Нет ffmpeg. В Termux выполни:  pkg install ffmpeg")
    if not opts.no_audio and not (shutil.which("mpv") or shutil.which("ffplay")):
        print("(нет mpv: будет без звука. В Termux: pkg install mpv)")
        time.sleep(1.5)
    try:
        if opts.radio:
            run_radio(opts)
        elif not opts.path:
            main_menu(opts)
        else:
            if not os.path.exists(opts.path):
                sys.exit(f"Не нашёл: {opts.path}")
            files = collect_files(opts.path, opts.shuffle)
            if not files:
                sys.exit("В этой папке нет видео или музыки.")
            play_list(files, opts, make_file_player(opts))
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
