#!/usr/bin/env python3
"""termplay - play MP4 (or any video) right inside the terminal.

Works in Termux, Linux and macOS terminals. Needs only Python 3 and ffmpeg.
Sound is played through mpv or ffplay if one of them is installed.

Usage:
    python termplay.py video.mp4 [--mode color|gray|ascii] [--no-audio] [--width N]

Keys while playing:
    space        pause / resume
    left/right   seek -10s / +10s
    q            quit
"""

import argparse
import json
import os
import select
import shutil
import signal
import subprocess
import sys
import time

try:
    import termios
    import tty
except ImportError:  # Windows: no raw keyboard, playback still works
    termios = tty = None

ASCII_RAMP = " .:-=+*#%@"
CSI = "\x1b["


def probe(path):
    """Return (width, height, fps, duration, has_audio) using ffprobe."""
    out = subprocess.run(
        ["ffprobe", "-v", "error", "-print_format", "json",
         "-show_streams", "-show_format", path],
        capture_output=True, text=True, check=True,
    ).stdout
    info = json.loads(out)
    video = next(s for s in info["streams"] if s["codec_type"] == "video")
    has_audio = any(s["codec_type"] == "audio" for s in info["streams"])
    num, den = video.get("avg_frame_rate", "25/1").split("/")
    fps = float(num) / float(den) if float(den) else 25.0
    if not 1 <= fps <= 120:
        fps = 25.0
    duration = float(info["format"].get("duration", 0) or 0)
    return int(video["width"]), int(video["height"]), fps, duration, has_audio


def fit_size(vw, vh, mode, max_cols=None):
    """Pick a pixel size that fits the terminal while keeping aspect ratio."""
    term = shutil.get_terminal_size((80, 24))
    cols = min(term.columns, max_cols) if max_cols else term.columns
    rows = term.lines - 1                      # keep one line for the status bar
    # color/gray: 1 cell = 1 px wide, 2 px tall.  ascii: 1 cell = 1 px, cells ~2x tall.
    px_per_row = 2
    max_w, max_h = cols, rows * px_per_row
    scale = min(max_w / vw, max_h / vh)
    w = max(2, int(vw * scale))
    h = max(2, int(vh * scale))
    if mode == "ascii":
        h //= 2                                # one char per pixel, cells are tall
    h -= h % 2
    return w, max(2, h)


class Player:
    def __init__(self, path, mode, audio, max_cols):
        self.path = path
        self.mode = mode
        self.vw, self.vh, self.fps, self.duration, has_audio = probe(path)
        self.w, self.h = fit_size(self.vw, self.vh, mode, max_cols)
        self.audio_cmd = self._audio_command() if (audio and has_audio) else None
        self.video = None
        self.audio = None
        self.paused = False
        self.position = 0.0

    # ---------- subprocesses ----------
    def _audio_command(self):
        if shutil.which("mpv"):
            return lambda t: ["mpv", "--no-video", "--really-quiet",
                              "--no-terminal", f"--start={t:.2f}", self.path]
        if shutil.which("ffplay"):
            return lambda t: ["ffplay", "-nodisp", "-autoexit", "-loglevel",
                              "quiet", "-ss", f"{t:.2f}", self.path]
        return None

    def start(self, t):
        self.stop()
        self.position = max(0.0, min(t, max(0.0, self.duration - 0.5)))
        pix_fmt = "rgb24" if self.mode == "color" else "gray"
        self.video = subprocess.Popen(
            ["ffmpeg", "-loglevel", "quiet", "-ss", f"{self.position:.2f}",
             "-i", self.path, "-an",
             "-vf", f"scale={self.w}:{self.h}:flags=area",
             "-r", f"{self.fps}", "-f", "rawvideo", "-pix_fmt", pix_fmt, "-"],
            stdout=subprocess.PIPE, stdin=subprocess.DEVNULL,
            bufsize=self.w * self.h * 3 * 4,
        )
        if self.audio_cmd:
            self.audio = subprocess.Popen(
                self.audio_cmd(self.position), stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.clock_start = time.monotonic()
        self.frame_index = 0

    def stop(self):
        for proc in (self.video, self.audio):
            if proc and proc.poll() is None:
                try:
                    proc.send_signal(signal.SIGCONT) if hasattr(signal, "SIGCONT") else None
                    proc.kill()
                    proc.wait(timeout=2)
                except Exception:
                    pass
        self.video = self.audio = None

    def set_paused(self, paused):
        if paused == self.paused:
            return
        self.paused = paused
        if self.audio and self.audio.poll() is None and hasattr(signal, "SIGSTOP"):
            self.audio.send_signal(signal.SIGSTOP if paused else signal.SIGCONT)
        if paused:
            self.pause_started = time.monotonic()
        else:   # shift the clock so the video does not try to "catch up"
            self.clock_start += time.monotonic() - self.pause_started

    # ---------- drawing ----------
    def render(self, buf):
        w, h = self.w, self.h
        out = []
        if self.mode == "color":
            row_bytes = w * 3
            for y in range(0, h, 2):
                top = buf[y * row_bytes:(y + 1) * row_bytes]
                bot = buf[(y + 1) * row_bytes:(y + 2) * row_bytes]
                line = []
                last = None
                for x in range(0, row_bytes, 3):
                    key = top[x:x + 3] + bot[x:x + 3]
                    if key != last:   # only send colour codes when they change
                        line.append(f"{CSI}38;2;{key[0]};{key[1]};{key[2]};"
                                    f"48;2;{key[3]};{key[4]};{key[5]}m")
                        last = key
                    line.append("▀")
                out.append("".join(line))
        elif self.mode == "gray":
            for y in range(0, h, 2):
                top = buf[y * w:(y + 1) * w]
                bot = buf[(y + 1) * w:(y + 2) * w]
                line = []
                last = None
                for x in range(w):
                    # map 0-255 to the 24-step xterm grayscale (232-255)
                    key = (232 + top[x] * 23 // 255, 232 + bot[x] * 23 // 255)
                    if key != last:
                        line.append(f"{CSI}38;5;{key[0]};48;5;{key[1]}m")
                        last = key
                    line.append("▀")
                out.append("".join(line))
        else:  # ascii
            n = len(ASCII_RAMP) - 1
            for y in range(h):
                row = buf[y * w:(y + 1) * w]
                out.append("".join(ASCII_RAMP[v * n // 255] for v in row))
        sys.stdout.write(CSI + "H" + (CSI + "0m\r\n").join(out) + CSI + "0m")

    def status(self, t):
        def fmt(s):
            s = int(s)
            return f"{s // 60:02d}:{s % 60:02d}"
        state = "⏸ " if self.paused else "▶ "
        bar_len = max(5, self.w - 30)
        done = int(bar_len * (t / self.duration)) if self.duration else 0
        bar = "█" * done + "░" * (bar_len - done)
        text = f"{state}{fmt(t)} {bar} {fmt(self.duration)}  [q]uit"
        rows = self.h // 2 if self.mode != "ascii" else self.h
        sys.stdout.write(f"{CSI}{rows + 1};1H{CSI}0m{CSI}2K{text[:shutil.get_terminal_size().columns]}")
        sys.stdout.flush()

    # ---------- main loop ----------
    def run(self):
        frame_size = self.w * self.h * (3 if self.mode == "color" else 1)
        frame_time = 1.0 / self.fps
        self.start(0.0)
        while True:
            key = read_key(0 if not self.paused else 0.1)
            if key == "q":
                break
            if key == " ":
                self.set_paused(not self.paused)
            if key in ("left", "right"):
                current = self.position + self.frame_index * frame_time
                self.paused = False
                self.start(current + (-10 if key == "left" else 10))
                sys.stdout.write(CSI + "2J")
                continue
            if self.paused:
                self.status(self.position + self.frame_index * frame_time)
                continue

            # drop frames if the terminal is too slow to keep up with the audio
            elapsed = time.monotonic() - self.clock_start
            target = int(elapsed / frame_time)
            while self.frame_index < target - 1:
                if len(self.video.stdout.read(frame_size)) < frame_size:
                    return
                self.frame_index += 1

            buf = self.video.stdout.read(frame_size)
            if len(buf) < frame_size:
                return       # end of video
            self.frame_index += 1
            self.render(buf)
            t = self.position + self.frame_index * frame_time
            self.status(t)

            # wait until it is time for the next frame (still reacting to keys)
            delay = self.frame_index * frame_time - (time.monotonic() - self.clock_start)
            if delay > 0:
                key = read_key(delay)
                if key:
                    pending_keys.append(key)


pending_keys = []


def read_key(timeout):
    """Return 'q', ' ', 'left', 'right' or None. Never blocks longer than timeout."""
    if pending_keys:
        return pending_keys.pop(0)
    if termios is None or not sys.stdin.isatty():
        if timeout:
            time.sleep(timeout)
        return None
    ready, _, _ = select.select([sys.stdin], [], [], timeout)
    if not ready:
        return None
    ch = os.read(sys.stdin.fileno(), 1).decode(errors="ignore")
    if ch == "\x1b":
        seq = os.read(sys.stdin.fileno(), 2).decode(errors="ignore") \
            if select.select([sys.stdin], [], [], 0.01)[0] else ""
        return {"[D": "left", "[C": "right"}.get(seq)
    return ch.lower() if ch in "qQ " else None


def main():
    ap = argparse.ArgumentParser(description="Play a video in the terminal.")
    ap.add_argument("file", help="video file (mp4, mkv, webm, ...)")
    ap.add_argument("--mode", choices=["color", "gray", "ascii"], default="color",
                    help="color = 24-bit colour blocks (default), gray, or plain ascii")
    ap.add_argument("--no-audio", action="store_true", help="play without sound")
    ap.add_argument("--width", type=int, help="limit width in columns (smaller = faster)")
    args = ap.parse_args()

    if not shutil.which("ffmpeg") or not shutil.which("ffprobe"):
        sys.exit("ffmpeg is missing. In Termux run:  pkg install ffmpeg")
    if not os.path.isfile(args.file):
        sys.exit(f"File not found: {args.file}")

    player = Player(args.file, args.mode, not args.no_audio, args.width)
    if not args.no_audio and player.audio_cmd is None:
        print("(no mpv/ffplay found: playing without sound. Termux: pkg install mpv)")
        time.sleep(1.5)

    old_tty = None
    if termios and sys.stdin.isatty():
        old_tty = termios.tcgetattr(sys.stdin)
        tty.setcbreak(sys.stdin.fileno())
    # alternate screen + hide cursor
    sys.stdout.write(CSI + "?1049h" + CSI + "?25l" + CSI + "2J")
    try:
        player.run()
    except KeyboardInterrupt:
        pass
    finally:
        player.stop()
        sys.stdout.write(CSI + "0m" + CSI + "?25h" + CSI + "?1049l")
        sys.stdout.flush()
        if old_tty:
            termios.tcsetattr(sys.stdin, termios.TCSADRAIN, old_tty)


if __name__ == "__main__":
    main()
