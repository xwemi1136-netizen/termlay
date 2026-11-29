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
import hashlib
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
    sys.stdout.write(CSI + "?1049h" + CSI + "?25l" + CSI + "?1000h" + CSI + "?1006h" + CSI + "2J")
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
          "s": "s", "S": "s", "ы": "s", "f": "f", "F": "f", "а": "f"}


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


def put(row, text, style=""):
    """Write one full line at `row` (1-based), clearing what was there."""
    sys.stdout.write(f"{CSI}{row};1H{CSI}0m{CSI}2K{style}{text}{CSI}0m")


def center(text, width):
    """Centre `text` in `width` cells (emoji-aware)."""
    text = fit(text, width)
    left = max(0, (width - disp_width(text)) // 2)
    return " " * left + text


WAVE_CHARS = "▁▂▃▄▅▆▇█"
GREY, DIM, DARK, WHITE = CSI + "38;5;250m", CSI + "38;5;245m", CSI + "38;5;239m", CSI + "1;38;5;255m"


def seek_bar(frac, width, wave=None):
    """A thin line, or the song's waveform; played part white, the rest grey."""
    frac = max(0.0, min(1.0, frac))
    width = max(4, width)
    done = min(width, int(width * frac + 0.5))
    if wave:
        chars = "".join(WAVE_CHARS[min(7, int(wave[min(len(wave) - 1, i * len(wave) // width)] * 7.99))]
                        for i in range(width))
        return f"{CSI}38;5;255m{chars[:done]}{DARK}{chars[done:]}{CSI}0m"
    if done >= width:
        return f"{CSI}38;5;255m{'━' * (width - 1)}●{CSI}0m"
    return f"{CSI}38;5;255m{'━' * done}●{DARK}{'─' * (width - done - 1)}{CSI}0m"


def time_row(t, duration, width):
    left, right = fmt_time(t), fmt_time(duration) if duration else ""
    return f"{DIM}  {left}{' ' * max(1, width - 4 - len(left) - len(right))}{right}{CSI}0m"


def waveform(path, n):
    """Loudness of the whole file squeezed into n numbers 0..1 (for the seek bar)."""
    try:
        res = subprocess.run(["ffmpeg", "-loglevel", "quiet", "-i", path, "-vn", "-ac", "1",
                              "-ar", "1000", "-f", "s16le", "-"],
                             capture_output=True, stdin=DEVNULL, timeout=120)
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
    return [max(0.05, (p / top) ** 0.7) for p in peaks]


class Buttons:
    """A row of buttons drawn only with symbols. Taps hit the nearest button (3 rows tall)."""

    def __init__(self, items, gap=3):
        self.items = items          # [(label or function returning label, key)]
        self.gap = gap
        self.spans = []
        self.row = -10

    def draw(self, row, cols, active=None):
        self.row = row
        labels = [label() if callable(label) else label for label, _ in self.items]
        n = len(labels)
        total = sum(disp_width(t) for t in labels)
        gap = max(1, min(self.gap * 2, (cols - total) // max(1, n + 1)))
        x = max(1, (cols - total - gap * (n - 1)) // 2 + 1)
        self.spans = []
        out = [f"{CSI}{row};1H{CSI}0m{CSI}2K"]
        for (_, key), text in zip(self.items, labels):
            style = WHITE if key == active else GREY
            out.append(f"{CSI}{row};{x}H{style}{text}{CSI}0m")
            self.spans.append((x, x + disp_width(text) - 1, key))
            x += disp_width(text) + gap
        sys.stdout.write("".join(out))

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


# ---------- small pictures for lists (album covers, video frames, radio logos)

_thumbs = {}
_thumbs_pending = set()
_thumbs_queue = queue.Queue()
thumbs_ready = threading.Event()
_thumbs_thread = None
IMAGE = {"mode": "color"}


def _thumb_worker():
    while True:
        src, w, h = _thumbs_queue.get()
        img = None
        try:
            if src.startswith(("http://", "https://")):
                req = urllib.request.Request(src, headers={"User-Agent": USER_AGENT})
                with urllib.request.urlopen(req, timeout=6) as r:
                    img = load_image(w, h, data=r.read(3_000_000))
            else:
                is_video = os.path.splitext(src)[1].lower() in VIDEO_EXT
                img = load_image(w, h, path=src, seek=1.0 if is_video else None)
                if img is None and is_video:
                    img = load_image(w, h, path=src)
        except Exception:
            img = None
        _thumbs[(src, w, h)] = img or False
        thumbs_ready.set()


def get_thumb(src, w, h):
    """The picture if it is ready, False if there is none, None while it is loading."""
    global _thumbs_thread
    key = (src, w, h)
    if key in _thumbs:
        return _thumbs[key]
    if key not in _thumbs_pending:
        _thumbs_pending.add(key)
        if _thumbs_thread is None:
            _thumbs_thread = threading.Thread(target=_thumb_worker, daemon=True)
            _thumbs_thread.start()
        _thumbs_queue.put(key)
    return None


# ====================================================================== pictures

def draw_rgb(buf, w, h, top=1, left=1, mode="color"):
    """Draw an RGB24 image with half blocks: one cell = 2 vertical pixels."""
    out = []
    row_bytes = w * 3
    for y in range(0, h - 1, 2):
        top_px = buf[y * row_bytes:(y + 1) * row_bytes]
        bot_px = buf[(y + 1) * row_bytes:(y + 2) * row_bytes]
        line = [f"{CSI}{top + y // 2};{left}H"]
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
        out.append("".join(line))
    sys.stdout.write("".join(out))


def load_image(w, h, path=None, data=None, seek=None):
    """Decode a picture (file, or bytes like a JPEG) into RGB24 of size w x h."""
    cmd = ["ffmpeg", "-loglevel", "quiet"]
    if seek:
        cmd += ["-ss", str(seek)]
    if path:
        cmd += ["-i", path, "-map", "0:v:0"]
    else:
        cmd += ["-i", "-"]
    cmd += ["-frames:v", "1", "-vf", f"scale={w}:{h}:flags=area",
            "-f", "rawvideo", "-pix_fmt", "rgb24", "-"]
    try:
        res = subprocess.run(cmd, input=data, capture_output=True, timeout=15,
                             stdin=None if data is not None else DEVNULL)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return res.stdout if len(res.stdout) == w * h * 3 else None


# ====================================================================== sound output

class AudioOut:
    """Plays sound through mpv (preferred, controllable) or ffplay."""

    def __init__(self, enabled=True):
        self.kind = None
        if enabled:
            self.kind = "mpv" if shutil.which("mpv") else "ffplay" if shutil.which("ffplay") else None
        self.proc = None
        self.sock = os.path.join(tempfile.gettempdir(), f"termplay-{os.getpid()}.sock")
        self.volume = 100
        self.paused = False

    def start(self, src, t=0.0):
        self.stop()
        self.paused = False
        if not self.kind:
            return
        if self.kind == "mpv":
            cmd = ["mpv", "--no-video", "--really-quiet", "--no-terminal",
                   f"--volume={self.volume}", f"--input-ipc-server={self.sock}"]
            if t > 0:
                cmd.append(f"--start={t:.2f}")
        else:
            cmd = ["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet",
                   "-volume", str(min(100, self.volume))]
            if t > 0:
                cmd += ["-ss", f"{t:.2f}"]
        self.proc = subprocess.Popen(cmd + [src], stdin=DEVNULL, stdout=DEVNULL, stderr=DEVNULL)

    def alive(self):
        return self.proc is not None and self.proc.poll() is None

    def _ipc(self, *command):
        """Send a command to mpv's control socket; returns the reply or None."""
        if self.kind != "mpv" or not self.alive() or not hasattr(socket, "AF_UNIX"):
            return None
        try:
            with socket.socket(socket.AF_UNIX) as s:
                s.settimeout(0.3)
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

    def change_volume(self, delta):
        self.volume = max(0, min(130, self.volume + delta))
        self._ipc("set_property", "volume", self.volume)

    def media_title(self):
        msg = self._ipc("get_property", "media-title")
        data = msg.get("data") if msg else None
        return data if isinstance(data, str) and data.strip() else None

    def stop(self):
        if self.alive():
            try:
                if hasattr(signal, "SIGCONT"):
                    self.proc.send_signal(signal.SIGCONT)
                self.proc.kill()
                self.proc.wait(timeout=2)
            except Exception:
                pass
        self.proc = None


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
    def __init__(self, path, info, opts, audio, header):
        self.path, self.info, self.opts, self.audio, self.header = path, info, opts, audio, header
        self.mode = opts.mode
        self.fps = info["fps"]
        self.duration = info["duration"]
        cols, rows = term_size()
        self.cols, self.rows = cols, rows
        if opts.width:
            cols = min(cols, opts.width)
        vw, vh = info["width"], info["height"]
        scale = min(cols / vw, max(2, rows - 7) * 2 / vh)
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
        self.wave = waveform(self.path, self.bar_w)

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
        sys.stdout.write(CSI + "2J")

    def stop(self):
        if self.video and self.video.poll() is None:
            self.video.kill()
            self.video.wait()
        self.video = None
        self.audio.stop()

    def render(self, buf):
        w, h = self.w, self.h
        if self.mode == "color":
            draw_rgb(buf, w, h, left=self.left)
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
        put(rows - 5, center(self.header + self.info["title"], cols - 1), WHITE)
        frac = t / self.duration if self.duration else 0
        sys.stdout.write(f"{CSI}{rows - 4};1H{CSI}2K{CSI}{rows - 4};{self.bar_x}H" +
                         seek_bar(frac, self.bar_w, self.wave))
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
                if isinstance(ev, tuple) and ev[0] == "tap" and abs(ev[2] - (self.rows - 4)) <= 1 \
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


class MusicPlayer:
    """'Now playing' screen for a song file or a radio stream:
    big pixel cover, title, equalizer, waveform you can tap to seek, symbol buttons."""
    RATE = 8000
    FPS = 20
    WINDOW = 256

    def __init__(self, src, opts, audio, header, title, subtitle="",
                 duration=0.0, live=False, cover=False, station=None):
        self.src, self.opts, self.audio, self.header = src, opts, audio, header
        self.title, self.subtitle, self.duration, self.live = title, subtitle, duration, live
        self.station = station
        self.art_src = src if cover else (station or {}).get("favicon") or None
        self.viz = None
        self.paused = False
        self.window = [0.0] * self.WINDOW
        self.now_playing = None
        self.last_title = 0.0
        self.flash = ("", 0.0)
        self.wave = None
        play = (lambda: " ▶ " if self.paused else "❚❚", " ")
        if live:
            self.buttons = Buttons([("|◀", "p"), play, ("▶|", "n")], gap=4)
        else:
            self.buttons = Buttons([("|◀", "p"), ("◀◀", "left"), play, ("▶▶", "right"), ("▶|", "n")])
        extra = [("−", "-"), (lambda: f"громкость {self.audio.volume}%", "noop"), ("+", "+")]
        if station:
            extra.append((lambda: "★" if is_favorite(self.station) else "☆", "f"))
        self.extra = Buttons(extra, gap=2)

    def start(self, t=0.0):
        self.stop()
        self.position = max(0.0, min(t, self.duration - 1)) if self.duration else 0.0
        cmd = ["ffmpeg", "-loglevel", "quiet"]
        if self.position:
            cmd += ["-ss", f"{self.position:.2f}"]
        cmd += ["-i", self.src, "-vn", "-ac", "1", "-ar", str(self.RATE), "-f", "s16le", "-"]
        self.viz = subprocess.Popen(cmd, stdout=subprocess.PIPE, stdin=DEVNULL, stderr=DEVNULL)
        self.audio.start(self.src, self.position)
        self.clock_start = time.monotonic()
        self.frames = 0
        self.paused = False
        self.buffer = b""

    def stop(self):
        if self.viz and self.viz.poll() is None:
            self.viz.kill()
            self.viz.wait()
        self.viz = None
        self.audio.stop()

    def _load_wave(self):
        self.wave = waveform(self.src, self.bar_w)

    def layout(self):
        cols, rows = term_size()
        if self.opts.width:
            cols = min(cols, self.opts.width)
        self.cols, self.rows = cols, rows
        self.bar_x, self.bar_w = 3, max(4, cols - 4)
        free = rows - 14                      # rows left for the cover + equalizer
        self.art = None
        if self.art_src and free >= 10:
            side = min(cols - 4, (free - 4) * 2)
            side -= side % 2
            if side >= 8:
                if self.art_src.startswith(("http://", "https://")):
                    pixels = get_thumb(self.art_src, side, side)
                    if pixels is None:            # not downloaded yet: wait a moment
                        deadline = time.monotonic() + 4
                        while pixels is None and time.monotonic() < deadline:
                            time.sleep(0.1)
                            pixels = get_thumb(self.art_src, side, side)
                else:
                    pixels = load_image(side, side, path=self.art_src)
                if pixels:
                    self.art = (pixels, side, (cols - side) // 2 + 1)
        y = 3
        if self.art:
            y += self.art[1] // 2 + 1
            self.eq_h = 3
        else:
            self.eq_h = max(3, free)
        self.title_y = y
        self.eq_top = y + 3
        y = self.eq_top + self.eq_h + 1
        self.wave_y, self.time_y = y, y + 1
        self.btn_y = y + 3
        self.extra_y = min(rows, y + 5)
        self.spectrum = Spectrum(max(8, min(32, cols // 2)), self.RATE)
        sys.stdout.write(CSI + "2J")
        right = self.header.strip() or ("радио" if self.live else "")
        put(1, f" ‹ назад{' ' * max(1, cols - 10 - disp_width(right))}{right}", DIM)
        if self.art:
            draw_rgb(self.art[0], self.art[1], self.art[1], top=3, left=self.art[2], mode=self.opts.mode)
        if not self.live and self.duration and self.wave is None:
            threading.Thread(target=self._load_wave, daemon=True).start()

    def draw(self, levels):
        if self.live and time.monotonic() - self.last_title > 2:
            self.last_title = time.monotonic()
            live_title = self.audio.media_title()
            if live_title and live_title != self.src:
                self.now_playing = live_title
        cols = self.cols
        put(self.title_y, center(self.title, cols - 1), WHITE)
        put(self.title_y + 1, center(self.now_playing or self.subtitle, cols - 1), DIM)
        draw_bars(levels, self.eq_top, self.eq_h, cols, self.opts.mode)
        if self.live:
            elapsed = fmt_time(time.monotonic() - self.clock_start)
            state = "❚❚ пауза" if self.paused else "● в эфире"
            put(self.wave_y, center(f"{state}  ·  {elapsed}", cols - 1), GREY)
        else:
            t = self.position + self.frames / self.FPS
            frac = t / self.duration if self.duration else 0
            sys.stdout.write(f"{CSI}{self.wave_y};1H{CSI}2K{CSI}{self.wave_y};{self.bar_x}H" +
                             seek_bar(frac, self.bar_w, self.wave))
            put(self.time_y, time_row(t, self.duration, cols))
        if time.monotonic() < self.flash[1]:
            put(self.time_y if self.live else self.time_y + 1, center(self.flash[0], cols - 1), GREY)
        elif self.live:
            put(self.time_y, "")
        else:
            put(self.time_y + 1, "")
        self.buttons.draw(self.btn_y, cols, active=" ")
        self.extra.draw(self.extra_y, cols)
        sys.stdout.flush()

    def feed(self, chunk):
        n = len(chunk) // 2
        samples = [int.from_bytes(chunk[i * 2:i * 2 + 2], "little", signed=True) / 32768.0
                   for i in range(n)]
        self.window = (self.window + samples)[-self.WINDOW:]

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
                    x, y = ev[1], ev[2]
                    if y <= 2 and x <= 12:
                        return "quit"                 # "‹ назад" in the corner
                    if not self.live and self.duration and abs(y - self.wave_y) <= 1:
                        frac = (x - self.bar_x) / max(1, self.bar_w - 1)
                        self.start(max(0.0, min(1.0, frac)) * self.duration)   # tap to seek
                        continue
                key = tap_to_key(ev, self.buttons, self.extra)
                if key in ("q", "n", "p"):
                    return {"q": "quit", "n": "next", "p": "prev"}[key]
                if key == "f" and self.station:
                    added = toggle_favorite(self.station)
                    self.flash = ("★ добавлено в избранное" if added else "убрано из избранного",
                                  time.monotonic() + 2)
                if key == " ":
                    self.paused = not self.paused
                    if self.paused:
                        self.audio.set_pause(True)
                        self.pause_started = time.monotonic()
                    elif self.live:     # live radio: reconnect instead of lagging behind
                        self.start(0.0)
                    else:
                        self.audio.set_pause(False)
                        self.clock_start += time.monotonic() - self.pause_started
                if key in ("+", "up", "-", "down"):
                    self.audio.change_volume(10 if key in ("+", "up") else -10)
                if key in ("left", "right") and not self.live and self.duration:
                    t = self.position + self.frames / self.FPS
                    self.start(t + (-10 if key == "left" else 10))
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

                # song file: decode in step with the clock so bars match the sound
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


def play_list(items, opts, make_player, start=0):
    """Play items in order; n/p move around, q quits."""
    audio = AudioOut(not opts.no_audio)
    i = start
    direction = 1
    errors = 0
    with fullscreen():
        try:
            while 0 <= i < len(items):
                header = f"[{i + 1}/{len(items)}] " if len(items) > 1 else ""
                try:
                    player = make_player(items[i], audio, header)
                    errors = 0
                except Exception as e:   # broken file: show it and skip
                    errors += 1
                    sys.stdout.write(CSI + "2J")
                    put(1, fit(f"Пропускаю {items[i] if isinstance(items[i], str) else ''}: {e}",
                               term_size()[0]))
                    sys.stdout.flush()
                    time.sleep(1)
                    if errors >= len(items):
                        break
                    i += direction
                    continue
                action = player.run()
                if action == "quit":
                    break
                direction = -1 if action == "prev" else 1
                i = max(0, i - 1) if action == "prev" else i + 1
        except KeyboardInterrupt:
            pass
        finally:
            audio.stop()


def make_file_player(opts):
    def make(path, audio, header):
        info = probe(path)
        if info["has_video"]:
            return VideoPlayer(path, info, opts, audio, header)
        if not info["has_audio"]:
            raise ValueError("нет ни видео, ни звука")
        sub = " — ".join(x for x in (info["artist"], info["album"]) if x)
        return MusicPlayer(path, opts, audio, header, info["title"], sub,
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


def play_stations(stations, opts, start=0):
    def make(station, audio, header):
        return MusicPlayer(station["url_resolved"], opts, audio, header,
                           (station.get("name") or "Радио").strip(), station_info(station),
                           live=True, station=station)
    play_list(stations, opts, make, start)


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
SPOTIFY_SCOPES = "user-read-playback-state user-modify-playback-state user-read-currently-playing"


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
        self.save()

    def token(self):
        if time.time() > self.cfg.get("expires_at", 0):
            self._token_request({"grant_type": "refresh_token", "client_id": self.cfg["client_id"],
                                 "refresh_token": self.cfg["refresh_token"]})
        return self.cfg["access_token"]

    def api(self, method, path, params=None):
        """Returns (status_code, json_or_None)."""
        url = "https://api.spotify.com/v1" + path
        if params:
            url += "?" + urllib.parse.urlencode(params)
        for attempt in (1, 2):
            headers = {"Authorization": "Bearer " + self.token()}
            data = None
            if method in ("PUT", "POST"):
                data = b""
                headers["Content-Length"] = "0"
            req = urllib.request.Request(url, method=method, headers=headers, data=data)
            try:
                with urllib.request.urlopen(req, timeout=10) as r:
                    body = r.read()
                    return r.status, (json.loads(body) if body.strip() else None)
            except urllib.error.HTTPError as e:
                if e.code == 401 and attempt == 1:
                    self.cfg["expires_at"] = 0       # token expired: refresh and retry
                    continue
                try:
                    return e.code, json.loads(e.read() or b"null")
                except ValueError:
                    return e.code, None
        return 401, None


class SpotifyRemote:
    """'Now playing' remote for the Spotify app: pixel cover, track, seek bar, symbol buttons."""

    def __init__(self, sp, opts):
        self.sp, self.opts = sp, opts
        self.state = None            # last /me/player answer
        self.state_time = 0.0
        self.message = "подключаюсь к spotify…"
        self.art = None
        self.art_for = None
        self.art_side = 0
        self.need_clear = True
        self.buttons = Buttons([("⤮", "s"), ("|◀", "p"),
                                (lambda: "❚❚" if (self.state or {}).get("is_playing") else " ▶ ", " "),
                                ("▶|", "n"), ("✕", "q")], gap=4)
        self.extra = Buttons([("−", "-"), (self._volume_label, "noop"), ("+", "+")], gap=2)
        self.commands = queue.Queue()
        self.lock = threading.Lock()
        self.refresh_soon = threading.Event()
        self.running = True

    def _volume_label(self):
        vol = ((self.state or {}).get("device") or {}).get("volume_percent")
        return f"громкость {vol}%" if vol is not None else "громкость"

    def worker(self):
        """Background thread: talks to Spotify so the screen never freezes."""
        next_poll = 0.0
        while self.running:
            try:
                cmd = self.commands.get(timeout=0.1)
            except queue.Empty:
                cmd = None
            try:
                if cmd:
                    code, body = self.sp.api(*cmd)
                    with self.lock:
                        self.handle_error(code, body)
                    next_poll = time.monotonic() + 0.4
                if self.refresh_soon.is_set() or time.monotonic() >= next_poll:
                    self.refresh_soon.clear()
                    code, body = self.sp.api("GET", "/me/player", {"additional_types": "episode"})
                    with self.lock:
                        if code == 200 and body:
                            self.state, self.state_time = body, time.monotonic()
                            if not cmd:
                                self.message = ""
                        elif code == 204:
                            self.state = None
                            self.message = "ничего не играет. открой spotify и включи любую песню."
                        else:
                            self.handle_error(code, body)
                    next_poll = time.monotonic() + (10 if code == 429 else 1.5)
                    self.update_art()
            except Exception as e:      # no internet etc.: keep trying
                with self.lock:
                    self.message = f"нет связи со spotify: {e}"
                next_poll = time.monotonic() + 3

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
            self.message = ("аккаунт не добавлен в приложение: dashboard → termplay → "
                            "user management → добавь свой email.")
        elif "owner" in text and "premium" in text:
            self.message = ("spotify пока не видит premium у создателя приложения. "
                            "это может обновляться несколько часов.")
        elif reason == "PREMIUM_REQUIRED":
            self.message = "spotify говорит: для этого нужен premium на аккаунте, где играет музыка."
        elif code == 403:
            self.message = f"spotify запретил действие: {reason or 'без объяснения'}"
        elif code == 429:
            self.message = "слишком много запросов, подожди немного…"
        else:
            self.message = f"ошибка spotify {code} {reason}"

    def update_art(self):
        item = (self.state or {}).get("item") or {}
        images = (item.get("album") or {}).get("images") or item.get("images") or []
        key = (item.get("id"), self.art_side)
        if key == self.art_for:
            return
        self.art_for = key
        art = None
        if images and self.art_side >= 8:
            # images go from biggest to smallest; the 300px one is plenty
            url = (images[1] if len(images) > 1 else images[0])["url"]
            try:
                with urllib.request.urlopen(url, timeout=10) as r:
                    art = load_image(self.art_side, self.art_side, data=r.read())
            except Exception:
                art = None
        with self.lock:
            self.art = art
            self.need_clear = True

    def layout(self):
        cols, rows = term_size()
        if self.opts.width:
            cols = min(cols, self.opts.width)
        self.cols, self.rows = cols, rows
        side = min(cols - 4, max(0, (rows - 16) * 2))
        self.art_side = side - side % 2
        self.bar_x, self.bar_w = 3, max(4, cols - 4)
        with self.lock:
            self.need_clear = True

    def progress(self):
        """(seconds played, song length) right now, guessing between server updates."""
        st = self.state or {}
        item = st.get("item") or {}
        duration = (item.get("duration_ms") or 0) / 1000
        played = (st.get("progress_ms") or 0) / 1000
        if st.get("is_playing"):
            played += time.monotonic() - self.state_time
        return min(played, duration), duration

    def draw(self):
        with self.lock:
            st, art, msg = self.state, self.art, self.message
            clear, self.need_clear = self.need_clear, False
            played, duration = self.progress()
        cols, rows = self.cols, self.rows
        top = 3 + (self.art_side // 2 + 1 if art else 0)
        self.wave_y = top + 4
        if clear:
            sys.stdout.write(CSI + "2J")
            put(1, f" ‹ назад{' ' * max(1, cols - 17)}spotify", DIM)
            if art:
                draw_rgb(art, self.art_side, self.art_side, top=3,
                         left=(cols - self.art_side) // 2 + 1, mode=self.opts.mode)
        if st and st.get("item"):
            item = st["item"]
            artists = ", ".join(a["name"] for a in item.get("artists", [])) or \
                (item.get("show") or {}).get("name", "")
            album = (item.get("album") or {}).get("name", "")
            put(top, center(item.get("name", ""), cols - 1), WHITE)
            put(top + 1, center(artists, cols - 1), GREY)
            put(top + 2, center(album, cols - 1), DARK)
            frac = played / duration if duration else 0
            sys.stdout.write(f"{CSI}{self.wave_y};1H{CSI}2K{CSI}{self.wave_y};{self.bar_x}H" +
                             seek_bar(frac, self.bar_w))
            put(self.wave_y + 1, time_row(played, duration, cols))
            if st.get("is_playing") and duration and played >= duration:
                self.refresh_soon.set()            # song ended: ask what's next
        else:
            for r in range(top, top + 3):
                put(r, "")
            put(top, center("spotify", cols - 1), WHITE)
        shuffle_on = (st or {}).get("shuffle_state")
        self.buttons.items[0] = ("⤮" + ("•" if shuffle_on else ""), "s")
        self.buttons.draw(self.wave_y + 3, cols, active=" ")
        self.extra.draw(self.wave_y + 5, cols)
        put(rows, center(msg, cols - 1) if msg else "", DIM)
        sys.stdout.flush()

    def volume(self, delta):
        with self.lock:
            dev = (self.state or {}).get("device") or {}
            vol = dev.get("volume_percent")
            if vol is None:
                self.message = "это устройство не даёт менять громкость отсюда."
                return
            vol = max(0, min(100, vol + delta))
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

    def run(self):
        self.layout()
        self.wave_y = 7
        threading.Thread(target=self.worker, daemon=True).start()
        last_size = term_size()
        with fullscreen():
            try:
                while True:
                    if term_size() != last_size:
                        last_size = term_size()
                        self.layout()
                        self.art_for = None
                        self.refresh_soon.set()
                    self.draw()
                    ev = read_key(0.25)
                    if isinstance(ev, tuple) and ev[0] == "tap":
                        x, y = ev[1], ev[2]
                        if y <= 2 and x <= 12:
                            break                                   # "‹ назад"
                        if abs(y - self.wave_y) <= 1:
                            self.seek((x - self.bar_x) / max(1, self.bar_w - 1))   # tap to seek
                            continue
                    key = tap_to_key(ev, self.buttons, self.extra, default=None)
                    if key == "q":
                        break
                    if key == " ":
                        with self.lock:
                            playing = bool((self.state or {}).get("is_playing"))
                            if self.state:          # instant feedback on screen
                                now = time.monotonic()
                                self.state["progress_ms"] = (self.state.get("progress_ms") or 0) + \
                                    int((now - self.state_time) * 1000 * playing)
                                self.state_time = now
                                self.state["is_playing"] = not playing
                        self.commands.put(("PUT", "/me/player/pause" if playing else "/me/player/play"))
                    elif key == "n":
                        self.commands.put(("POST", "/me/player/next"))
                    elif key == "p":
                        self.commands.put(("POST", "/me/player/previous"))
                    elif key in ("left", "right"):
                        played, duration = self.progress()
                        if duration:
                            self.seek((played + (-10 if key == "left" else 10)) / duration)
                    elif key in ("+", "up"):
                        self.volume(10)
                    elif key in ("-", "down"):
                        self.volume(-10)
                    elif key == "s":
                        shuffle = not (self.state or {}).get("shuffle_state")
                        self.commands.put(("PUT", "/me/player/shuffle", {"state": str(shuffle).lower()}))
            except KeyboardInterrupt:
                pass
            finally:
                self.running = False


def run_spotify(opts):
    sp = Spotify()
    if opts.spotify_logout:
        try:
            os.remove(SPOTIFY_CFG)
        except OSError:
            pass
        print("Вышел из Spotify (данные входа удалены).")
        return
    if not sp.cfg.get("refresh_token"):
        with cooked():
            sp.login()
    SpotifyRemote(sp, opts).run()


# ====================================================================== menus (the interface)

MENU_BUTTONS = [("‹ назад", "esc"), ("▲", "up"), ("▼", "down"), ("ok ›", "enter")]

# tiny pixel font for the logo (3x5, M is 5 wide)
_FONT = {
    "T": ["###", ".#.", ".#.", ".#.", ".#."], "E": ["###", "#..", "##.", "#..", "###"],
    "R": ["##.", "#.#", "##.", "#.#", "#.#"], "M": ["#...#", "##.##", "#.#.#", "#...#", "#...#"],
    "P": ["##.", "#.#", "##.", "#..", "#.."], "L": ["#..", "#..", "#..", "#..", "###"],
    "A": [".#.", "#.#", "###", "#.#", "#.#"], "Y": ["#.#", "#.#", ".#.", ".#.", ".#."],
}
_GRADIENT = [255, 255, 254, 253, 252, 251, 250, 249, 248, 247]


def draw_logo(word, top, cols):
    """Big title made of half blocks, white fading to grey. Returns rows used."""
    columns = []
    for i, ch in enumerate(word):
        glyph = _FONT[ch]
        for x in range(len(glyph[0])):
            columns.append([row[x] == "#" for row in glyph] + [False])
        if i < len(word) - 1:
            columns.append([False] * 6)
    width = len(columns)
    if cols < width + 2:
        put(top, center(word.lower(), cols - 1), WHITE)
        return 1
    left = (cols - width) // 2 + 1
    for r in range(3):
        line = [f"{CSI}{top + r};1H{CSI}2K{CSI}{top + r};{left}H"]
        for x, col in enumerate(columns):
            a, b = col[r * 2], col[r * 2 + 1]
            ch = "█" if a and b else "▀" if a else "▄" if b else " "
            line.append(f"{CSI}38;5;{_GRADIENT[x * len(_GRADIENT) // width]}m{ch}")
        sys.stdout.write("".join(line) + CSI + "0m")
    return 3


THUMB_W, THUMB_H = 4, 4        # 4 cells wide x 2 rows tall = a little square picture


def menu(title, items, selected=0, subtitle="", logo=False):
    """Minimal black-and-white list. items = [(label, hint)] or [(label, hint, picture)],
    where picture is a file path or a link to an image (shown in pixels next to the item).
    Returns the chosen index, or None for back. Arrows + Enter, wheel, or a tap."""
    if not items:
        return None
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
        cols, rows = size
        item_h = 2 if rows >= 20 else 1          # two lines per item: easier to tap
        show_logo = logo and rows >= 26
        list_top = 9 if show_logo else 5
        visible = max(1, (rows - list_top - 3) // item_h)
        if selected < offset:
            offset = selected
        elif selected >= offset + visible:
            offset = selected - visible + 1
        if dirty:
            dirty = False
            if clear:
                clear = False
                sys.stdout.write(CSI + "2J")
            if show_logo:
                draw_logo("TERMPLAY", 2, cols)
                put(6, center(subtitle, cols - 1), DIM)
                put(7, center("─" * min(30, cols - 4), cols - 1), DARK)
            else:
                put(1, " " + fit(title, cols - 2), WHITE)
                put(2, " " + fit(subtitle, cols - 2), DIM)
                put(3, " " + "─" * (cols - 2), DARK)
            hit_rows = {}
            text_x = 3 + (THUMB_W + 2 if has_pics and item_h == 2 else 0)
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
                mark = f"{WHITE}›" if chosen else " "
                put(row, f"{CSI}{row};{text_x}H" + (WHITE if chosen else GREY) + fit(label, width))
                sys.stdout.write(f"{CSI}{row};1H{mark}{CSI}0m")
                if item_h == 2:
                    put(row + 1, f"{CSI}{row + 1};{text_x}H" + (GREY if chosen else DARK) + fit(hint or "", width))
                    if has_pics and pic:
                        img = get_thumb(pic, THUMB_W, THUMB_H)
                        if img:
                            draw_rgb(img, THUMB_W, THUMB_H, top=row, left=3, mode=IMAGE["mode"])
                        else:
                            sys.stdout.write(f"{CSI}{row};3H{DARK}┌──┐{CSI}{row + 1};3H└──┘{CSI}0m")
                for r in range(row, row + item_h):
                    hit_rows[r] = idx
            put(list_top - 1, f"{CSI}{list_top - 1};{cols - 2}H{DIM}▲" if offset > 0 else "")
            put(rows - 2, f"{CSI}{rows - 2};{cols - 2}H{DIM}▼" if offset + visible < len(items) else "")
            buttons.draw(rows, cols)
            sys.stdout.flush()

        ev = read_event(0.3)
        if ev is None:
            continue
        if isinstance(ev, tuple) and ev[0] == "tap":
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
            selected = (selected - 1) % len(items)
        elif ev in ("down", "wheeldown"):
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
            sys.stdout.write(CSI + "2J")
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
    sys.stdout.write(CSI + "2J")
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
            play_list(paths, opts, make_file_player(opts))
        elif kind == "file":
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
        show_message("ищу станции…", wait=False)
        try:
            stations = radio_search(tag, cc)
        except RadioError as e:
            show_message(str(e))
            continue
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


def main_menu(opts):
    settings = load_json("settings.json", {})
    if settings.get("mode") in dict(MODES) and opts.mode_default:
        opts.mode = settings["mode"]
    sel = 0
    with fullscreen():
        while True:
            mode_name = dict(MODES)[opts.mode]
            items = [("♫  видео и музыка", "из папки «загрузки»"),
                     ("▤  все папки", "музыка, видео, камера…"),
                     ("◉  радио", "тысячи станций, жанры, избранное"),
                     ("●  spotify", "пульт для приложения spotify"),
                     ("◐  картинка: " + mode_name, "нажми, чтобы переключить"),
                     ("?  как пользоваться", "кнопки и подсказки"),
                     ("✕  выход", "до встречи")]
            IMAGE["mode"] = opts.mode
            choice = menu("termplay", items, sel, "видео · музыка · радио · spotify", logo=True)
            if choice is None or choice == 6:
                return
            sel = choice
            try:
                if choice == 0:
                    browse(first_existing("~/storage/downloads", "~/Downloads", "~"), opts)
                elif choice == 1:
                    browse(first_existing("~/storage/shared", "~/storage", "~"), opts)
                elif choice == 2:
                    radio_menu(opts, settings)
                elif choice == 3:
                    run_spotify(opts)
                elif choice == 4:
                    names = [m for m, _ in MODES]
                    opts.mode = names[(names.index(opts.mode) + 1) % len(names)]
                    settings["mode"] = opts.mode
                    save_json("settings.json", settings)
                elif choice == 5:
                    show_message(
                        "меню: нажимай на пункт пальцем или выбирай стрелками и enter. "
                        "«‹ назад» внизу или в углу возвращает назад.\n\n"
                        "в плеере:\n"
                        "|◀  ▶|   предыдущий / следующий\n"
                        "◀◀  ▶▶   назад / вперёд на 10 секунд\n"
                        "❚❚        пауза\n"
                        "−  +     громкость\n"
                        "☆        станцию в избранное\n\n"
                        "перемотка: нажми на волну или полоску\n"
                        "под названием, и песня перескочит туда.")
            except SystemExit as e:        # e.g. Spotify login cancelled: stay in the menu
                if e.code not in (None, 0):
                    show_message(str(e.code))
            except KeyboardInterrupt:
                pass
            except Exception as e:
                show_message(f"Что-то пошло не так:\n{e}")


# ====================================================================== main

def main():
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
