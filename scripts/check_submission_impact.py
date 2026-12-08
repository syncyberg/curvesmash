#!/usr/bin/env python3
"""Audit an explicit or frozen set of BN254 GT-DLP submissions."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from leaderboard_audit.batch import main

if __name__ == "__main__":
    raise SystemExit(main())
