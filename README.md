# termplay: an MP4 player for the terminal (Termux)

Plays videos inside the terminal using coloured half-block characters (`▀`), with sound.

## Install in Termux

```sh
pkg update
pkg install python ffmpeg mpv     # mpv is only needed for sound
termux-setup-storage              # lets Termux read your phone's files
```

Download the player:

```sh
pkg install git
git clone https://github.com/xwemi1136-netizen/termlay
cd termlay
```

## Play a video

```sh
python termplay.py ~/storage/downloads/video.mp4
```

Options:

| option | what it does |
|---|---|
| `--mode color` | 24-bit colour (default, looks best) |
| `--mode gray` | grayscale, for terminals without true colour |
| `--mode ascii` | plain ASCII characters `.:-=+*#%@` |
| `--width 60` | limit the width; smaller is faster on slow phones |
| `--no-audio` | play without sound |

## Keys

| key | action |
|---|---|
| `space` | pause / resume |
| `←` / `→` | seek back / forward 10 seconds |
| `q` | quit |

## Tips

- **Pinch-zoom out** in Termux (smaller font) to get more "pixels" and a sharper picture.
- If the video stutters, use `--width 50` or less. The player skips frames to stay in sync with the sound.
