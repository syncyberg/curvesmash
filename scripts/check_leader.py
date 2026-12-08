#!/usr/bin/env python3
"""Check the current BN254 GT-DLP leaderboard leader for the EI cutoff bug."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from leaderboard_audit.__main__ import main

if __name__ == "__main__":
    raise SystemExit(main())
