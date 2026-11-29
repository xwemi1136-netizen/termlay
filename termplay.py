#!/usr/bin/env python3
"""termplay — start here:  python termplay.py

The program itself lives in termplay_app.py. Python remembers the translated
(compiled) version of an imported file, so starting through this small file
skips that work every time and the menu opens faster."""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from termplay_app import main  # noqa: E402

if __name__ == "__main__":
    main()
