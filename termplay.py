#!/usr/bin/env python3
"""termplay - video, music, radio and a Spotify remote inside the terminal.

Works in Termux, Linux and macOS terminals. Needs Python 3 and ffmpeg.
Sound is played through mpv (best) or ffplay.

    python termplay.py video.mp4            play one video or song
    python termplay.py ~/storage/music      play every song/video in a folder
    python termplay.py --radio rock         search internet radio by genre
    python termplay.py --spotify            remote control for the Spotify app

Keys:  space pause | left/right seek 10s | n / p next / previous
       + / - volume | s shuffle (Spotify) | q quit
"""

import argparse
import base64
import hashlib
import http.server
import json
import math
import os
import queue
import random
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
MEDIA_EXT = {".mp4", ".mkv", ".webm", ".avi", ".mov", ".m4v", ".3gp", ".flv",
             ".mp3", ".m4a", ".aac", ".flac", ".ogg", ".opus", ".wav", ".wma"}
USER_AGENT = "termplay/2.0"


# ====================================================================== terminal

def term_size():
    size = shutil.get_terminal_size((80, 24))
    return size.columns, size.lines


@contextmanager
def fullscreen():
    """Raw keyboard + alternate screen + hidden cursor, always restored."""
    old = None
    if termios and sys.stdin.isatty():
        old = termios.tcgetattr(sys.stdin)
        tty.setcbreak(sys.stdin.fileno())
    sys.stdout.write(CSI + "?1049h" + CSI + "?25l" + CSI + "2J")
    sys.stdout.flush()
    try:
        yield
    finally:
        sys.stdout.write(CSI + "0m" + CSI + "?25h" + CSI + "?1049l")
        sys.stdout.flush()
        if old:
            termios.tcsetattr(sys.stdin, termios.TCSADRAIN, old)


_pending_keys = []
KEYMAP = {"q": "q", "Q": "q", " ": " ", "n": "n", "N": "n", "p": "p", "P": "p",
          "+": "+", "=": "+", "-": "-", "_": "-", "s": "s", "S": "s"}


def read_key(timeout):
    """Return a key name or None. Never blocks longer than `timeout` seconds."""
    if _pending_keys:
        return _pending_keys.pop(0)
    if termios is None or not sys.stdin.isatty():
        if timeout:
            time.sleep(timeout)
        return None
    ready, _, _ = select.select([sys.stdin], [], [], max(0, timeout))
    if not ready:
        return None
    ch = os.read(sys.stdin.fileno(), 1).decode(errors="ignore")
    if ch == "\x1b":
        seq = ""
        if select.select([sys.stdin], [], [], 0.02)[0]:
            seq = os.read(sys.stdin.fileno(), 2).decode(errors="ignore")
        return {"[D": "left", "[C": "right", "[A": "up", "[B": "down"}.get(seq)
    return KEYMAP.get(ch)


def wait_with_keys(delay):
    """Sleep up to `delay` seconds, but remember any key pressed meanwhile."""
    if delay > 0:
        key = read_key(delay)
        if key:
            _pending_keys.append(key)


def fmt_time(seconds):
    seconds = max(0, int(seconds))
    if seconds >= 3600:
        return f"{seconds // 3600}:{seconds % 3600 // 60:02d}:{seconds % 60:02d}"
    return f"{seconds // 60:02d}:{seconds % 60:02d}"


def fit(text, width):
    return text if len(text) <= width else text[:max(0, width - 1)] + "…"


def put(row, text, style=""):
    """Write one full line at `row` (1-based), clearing what was there."""
    sys.stdout.write(f"{CSI}{row};1H{CSI}0m{CSI}2K{style}{text}{CSI}0m")


def progress_line(t, duration, width, paused=False):
    icon = "⏸" if paused else "▶"
    left, right = fmt_time(t), fmt_time(duration)
    bar_len = max(5, width - len(left) - len(right) - 5)
    done = int(bar_len * min(1.0, t / duration)) if duration else 0
    return f"{icon} {left} {'━' * done}●{'─' * (bar_len - done)} {right}"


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


def load_image(w, h, path=None, data=None):
    """Decode a picture (file, or bytes like a JPEG) into RGB24 of size w x h."""
    cmd = ["ffmpeg", "-loglevel", "quiet"]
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
        if opts.width:
            cols = min(cols, opts.width)
        vw, vh = info["width"], info["height"]
        scale = min(cols / vw, (rows - 2) * 2 / vh)
        self.w = max(2, int(vw * scale))
        self.h = max(2, int(vh * scale))
        if self.mode == "ascii":
            self.h //= 2                          # one char per pixel, cells are tall
        self.h -= self.h % 2
        self.video = None
        self.paused = False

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

    def stop(self):
        if self.video and self.video.poll() is None:
            self.video.kill()
            self.video.wait()
        self.video = None
        self.audio.stop()

    def render(self, buf):
        w, h = self.w, self.h
        out = []
        if self.mode == "color":
            draw_rgb(buf, w, h)
            return
        if self.mode == "gray":
            for y in range(0, h, 2):
                top, bot = buf[y * w:(y + 1) * w], buf[(y + 1) * w:(y + 2) * w]
                line, last = [], None
                for x in range(w):
                    key = (232 + top[x] * 23 // 255, 232 + bot[x] * 23 // 255)
                    if key != last:
                        line.append(f"{CSI}38;5;{key[0]};48;5;{key[1]}m")
                        last = key
                    line.append("▀")
                out.append("".join(line))
        else:
            n = len(ASCII_RAMP) - 1
            for y in range(h):
                out.append("".join(ASCII_RAMP[v * n // 255] for v in buf[y * w:(y + 1) * w]))
        sys.stdout.write(CSI + "H" + (CSI + "0m\r\n").join(out) + CSI + "0m")

    def status(self, t):
        cols, _ = term_size()
        rows = self.h if self.mode == "ascii" else self.h // 2
        put(rows + 1, fit(self.header + self.info["title"], cols), CSI + "1m")
        put(rows + 2, fit(progress_line(t, self.duration, min(cols, max(self.w, 40)), self.paused), cols))
        sys.stdout.flush()

    def run(self):
        """Play until the end or a key; returns 'end', 'next', 'prev' or 'quit'."""
        frame_size = self.w * self.h * (3 if self.mode == "color" else 1)
        frame_time = 1.0 / self.fps
        sys.stdout.write(CSI + "2J")
        self.start(0.0)
        try:
            while True:
                key = read_key(0.1 if self.paused else 0)
                now = self.position + self.frame_index * frame_time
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
                    sys.stdout.write(CSI + "2J")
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
    if t < 0.5:     # green -> yellow
        r, g, b = int(40 + 430 * t), 220, int(120 - 200 * t)
    else:           # yellow -> red
        r, g, b = 255, int(220 - 300 * (t - 0.5)), 30
    return f"{CSI}38;2;{min(r, 255)};{max(g, 0)};{max(b, 0)}m"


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
    """Plays a song file or a radio stream with a dancing equalizer."""
    RATE = 8000
    FPS = 20
    WINDOW = 256

    def __init__(self, src, opts, audio, header, title, subtitle="",
                 duration=0.0, live=False, cover=False):
        self.src, self.opts, self.audio, self.header = src, opts, audio, header
        self.title, self.subtitle, self.duration, self.live = title, subtitle, duration, live
        self.cover = cover
        self.viz = None
        self.paused = False
        self.window = [0.0] * self.WINDOW
        self.now_playing = None
        self.last_title = 0.0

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

    def layout(self):
        cols, rows = term_size()
        if self.opts.width:
            cols = min(cols, self.opts.width)
        self.cols, self.rows = cols, rows
        self.art = None
        art_rows = (rows - 9) // 2
        if self.cover and art_rows >= 5:
            side = min(cols, art_rows * 2)
            side -= side % 2
            pixels = load_image(side, side, path=self.src)
            if pixels:
                self.art = (pixels, side, (cols - side) // 2 + 1)
        self.text_top = (self.art[1] // 2 + 2) if self.art else 2
        self.bars_top = self.text_top + 3
        self.bars_h = max(3, rows - self.bars_top - 2)
        self.spectrum = Spectrum(max(8, min(32, cols // 2)), self.RATE)
        sys.stdout.write(CSI + "2J")
        if self.art:
            draw_rgb(self.art[0], self.art[1], self.art[1], top=1, left=self.art[2], mode=self.opts.mode)

    def draw(self, levels):
        if self.live and time.monotonic() - self.last_title > 2:
            self.last_title = time.monotonic()
            live_title = self.audio.media_title()
            if live_title and live_title != self.src:
                self.now_playing = live_title
        cols = self.cols
        put(self.text_top, fit(self.header + self.title, cols), CSI + "1m")
        sub = "♪ " + self.now_playing if self.now_playing else self.subtitle
        put(self.text_top + 1, fit(sub, cols), CSI + "2m")
        draw_bars(levels, self.bars_top, self.bars_h, cols, self.opts.mode)
        if self.live:
            icon = "⏸ пауза" if self.paused else f"{CSI}31m●{CSI}0m В ЭФИРЕ"
            status = f"{icon}  {fmt_time(time.monotonic() - self.clock_start)}  громкость {self.audio.volume}%"
            put(self.rows - 1, status)
            help_line = "␣ пауза  n/p станция  +/- звук  q выход"
        else:
            t = self.position + self.frames / self.FPS
            put(self.rows - 1, fit(progress_line(t, self.duration, cols, self.paused), cols))
            help_line = "␣ пауза  ←→ 10с  n/p трек  +/- звук  q выход"
        put(self.rows, fit(help_line, cols), CSI + "2m")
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
                key = read_key(0)
                if key in ("q", "n", "p"):
                    return {"q": "quit", "n": "next", "p": "prev"}[key]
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


def play_list(items, opts, make_player):
    """Play items in order; n/p move around, q quits."""
    audio = AudioOut(not opts.no_audio)
    i = 0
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
                    put(1, fit(f"Пропускаю {items[i]}: {e}", term_size()[0]))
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


def radio_search(words):
    """Find popular working stations by genre tag, falling back to a name search."""
    last_error = None
    for field in ("tag", "name"):
        for host in RADIO_HOSTS:
            params = {field: words, "limit": 40, "order": "clickcount", "reverse": "true",
                      "hidebroken": "true"}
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
        sys.exit(f"Не получилось найти радио (нет интернета?): {last_error}")
    return []


def run_radio(opts):
    query = opts.radio
    if query.startswith(("http://", "https://")):
        stations = [{"name": query, "url_resolved": query, "tags": "", "country": ""}]
    else:
        print(f"Ищу радио: {query} …")
        stations = radio_search(query)
        if not stations:
            sys.exit("Ничего не нашлось. Попробуй другое слово: pop, rock, jazz, lofi, dance, russian")
        print()
        for n, s in enumerate(stations, 1):
            extra = ", ".join(x for x in (s.get("country") or "", (s.get("tags") or "")[:30]) if x)
            print(f"{n:3}. {s['name'].strip()[:40]}  {CSI}2m{extra}{CSI}0m")
        print()
        try:
            choice = input("Номер станции (Enter = 1): ").strip()
        except (EOFError, KeyboardInterrupt):
            return
        start = int(choice) - 1 if choice.isdigit() and 1 <= int(choice) <= len(stations) else 0
        stations = stations[start:] + stations[:start]

    def make(station, audio, header):
        sub = ", ".join(x for x in (station.get("country") or "", station.get("tags") or "") if x)
        return MusicPlayer(station["url_resolved"], opts, audio, header,
                           station["name"].strip(), sub, live=True)
    play_list(stations, opts, make)


# ====================================================================== Spotify

SPOTIFY_CFG = os.path.expanduser("~/.config/termplay/spotify.json")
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
        try:
            with open(SPOTIFY_CFG) as f:
                self.cfg = json.load(f)
        except (OSError, ValueError):
            self.cfg = {}

    def save(self):
        os.makedirs(os.path.dirname(SPOTIFY_CFG), exist_ok=True)
        fd = os.open(SPOTIFY_CFG, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w") as f:
            json.dump(self.cfg, f)

    def login(self):
        if not self.cfg.get("client_id"):
            print("Первый запуск: нужен Client ID твоего Spotify-приложения.")
            print("Как его получить, написано в README.md (раздел Spotify).\n")
            try:
                cid = input("Вставь Client ID и нажми Enter: ").strip()
            except (EOFError, KeyboardInterrupt):
                sys.exit("\nОтменено.")
            if not cid:
                sys.exit("Client ID не введён.")
            self.cfg["client_id"] = cid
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
        try:
            while "code" not in result:
                server.handle_request()
        except KeyboardInterrupt:
            sys.exit("\nОтменено.")
        finally:
            server.server_close()
        if not result.get("code"):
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
    """Full-screen remote: cover art, track, progress, and buttons."""

    def __init__(self, sp, opts):
        self.sp, self.opts = sp, opts
        self.state = None            # last /me/player answer
        self.state_time = 0.0
        self.message = "Подключаюсь к Spotify…"
        self.art = None
        self.art_for = None
        self.art_side = 0
        self.need_clear = True
        self.commands = queue.Queue()
        self.lock = threading.Lock()
        self.refresh_soon = threading.Event()
        self.running = True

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
                            self.message = "Ничего не играет. Открой Spotify и включи любую песню."
                        else:
                            self.handle_error(code, body)
                    next_poll = time.monotonic() + (10 if code == 429 else 1.5)
                    self.update_art()
            except Exception as e:      # no internet etc.: keep trying
                with self.lock:
                    self.message = f"Нет связи со Spotify: {e}"
                next_poll = time.monotonic() + 3

    def handle_error(self, code, body):
        if code < 300:
            return
        reason = ""
        if isinstance(body, dict) and isinstance(body.get("error"), dict):
            reason = body["error"].get("reason") or body["error"].get("message", "")
        if code == 404 or reason == "NO_ACTIVE_DEVICE":
            self.message = "Нет активного устройства: открой Spotify и включи песню."
        elif code == 403:
            self.message = "Spotify запретил действие (нужен Premium или действие недоступно)."
        elif code == 429:
            self.message = "Слишком много запросов, подожди немного…"
        else:
            self.message = f"Ошибка Spotify {code} {reason}"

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
        side = min(cols, max(0, (rows - 9) * 2))
        self.art_side = side - side % 2
        with self.lock:
            self.need_clear = True

    def draw(self):
        with self.lock:
            st, art, msg = self.state, self.art, self.message
            age = time.monotonic() - self.state_time
            clear, self.need_clear = self.need_clear, False
        cols, rows = self.cols, self.rows
        if clear:
            sys.stdout.write(CSI + "2J")
            if art:
                draw_rgb(art, self.art_side, self.art_side, top=1,
                         left=(cols - self.art_side) // 2 + 1, mode=self.opts.mode)
        top = self.art_side // 2 + 2 if art else 2
        if st and st.get("item"):
            item = st["item"]
            artists = ", ".join(a["name"] for a in item.get("artists", [])) or \
                (item.get("show") or {}).get("name", "")
            album = (item.get("album") or {}).get("name", "")
            playing = st.get("is_playing")
            duration = (item.get("duration_ms") or 0) / 1000
            progress = (st.get("progress_ms") or 0) / 1000 + (age if playing else 0)
            put(top, fit(item.get("name", ""), cols), CSI + "1m")
            put(top + 1, fit(artists, cols))
            put(top + 2, fit(album, cols), CSI + "2m")
            put(top + 4, fit(progress_line(min(progress, duration), duration, cols, not playing), cols),
                CSI + "32m")
            dev = st.get("device") or {}
            extras = [f"📱 {dev.get('name', '?')}"]
            if dev.get("volume_percent") is not None:
                extras.append(f"громкость {dev['volume_percent']}%")
            if st.get("shuffle_state"):
                extras.append("🔀 перемешано")
            put(top + 5, fit("  ".join(extras), cols), CSI + "2m")
            if playing and progress >= duration > 0:
                self.refresh_soon.set()            # song ended: ask what's next
        else:
            for r in range(top, top + 6):
                put(r, "")
            put(top, "Spotify", CSI + "1;32m")
        put(rows - 1, fit(msg, cols), CSI + "33m")
        put(rows, fit("␣ пауза  n/p трек  +/- звук  s микс  q выход", cols), CSI + "2m")
        sys.stdout.flush()

    def volume(self, delta):
        with self.lock:
            dev = (self.state or {}).get("device") or {}
            vol = dev.get("volume_percent")
            if vol is None:
                self.message = "Это устройство не даёт менять громкость отсюда."
                return
            vol = max(0, min(100, vol + delta))
            dev["volume_percent"] = vol
        self.commands.put(("PUT", "/me/player/volume", {"volume_percent": vol}))

    def run(self):
        self.layout()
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
                    key = read_key(0.25)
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
                    elif key in ("n", "right"):
                        self.commands.put(("POST", "/me/player/next"))
                    elif key in ("p", "left"):
                        self.commands.put(("POST", "/me/player/previous"))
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
        sp.login()
    SpotifyRemote(sp, opts).run()


# ====================================================================== main

def main():
    ap = argparse.ArgumentParser(
        description="Видео, музыка, радио и пульт Spotify прямо в терминале.")
    ap.add_argument("path", nargs="?", help="видео/песня или папка с ними")
    ap.add_argument("--radio", metavar="ЖАНР", nargs="?", const="pop",
                    help="интернет-радио: жанр (rock, jazz, lofi, russian…) или ссылка на поток")
    ap.add_argument("--spotify", action="store_true", help="пульт для приложения Spotify")
    ap.add_argument("--spotify-logout", action="store_true", help="забыть вход в Spotify")
    ap.add_argument("--shuffle", action="store_true", help="перемешать файлы в папке")
    ap.add_argument("--mode", choices=["color", "gray", "ascii"], default="color",
                    help="color (по умолчанию), gray или ascii")
    ap.add_argument("--no-audio", action="store_true", help="без звука")
    ap.add_argument("--width", type=int, help="ограничить ширину (меньше = быстрее)")
    opts = ap.parse_args()

    if opts.spotify or opts.spotify_logout:
        run_spotify(opts)
        return
    if not shutil.which("ffmpeg") or not shutil.which("ffprobe"):
        sys.exit("Нет ffmpeg. В Termux выполни:  pkg install ffmpeg")
    if not opts.no_audio and not (shutil.which("mpv") or shutil.which("ffplay")):
        print("(нет mpv: будет без звука. В Termux: pkg install mpv)")
        time.sleep(1.5)
    if opts.radio:
        run_radio(opts)
        return
    if not opts.path:
        ap.print_help()
        return
    if not os.path.exists(opts.path):
        sys.exit(f"Не нашёл: {opts.path}")
    files = collect_files(opts.path, opts.shuffle)
    if not files:
        sys.exit("В этой папке нет видео или музыки.")
    play_list(files, opts, make_file_player(opts))


if __name__ == "__main__":
    main()
