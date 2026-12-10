#!/usr/bin/env python3
"""Fetch and cryptographically verify the pinned v109 upstream snapshot from Layr-Labs/curvesma.sh.

Rather than vendoring 32 third-party submission files in Git, this repository commits only
`v109-bug-repro/upstream/MANIFEST.sha256.json` (pinning the exact repository, 40-character
commit SHA, submission path, byte sizes, SHA-256 digests, and Git blob SHA-1 digests).

Run once after cloning:
    python3 scripts/fetch_v109_upstream.py
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import sys
import time
import urllib.error
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parents[1]
DEFAULT_UPSTREAM = ROOT / "v109-bug-repro" / "upstream"


def git_blob_sha(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def verify_file(path: pathlib.Path, info: dict) -> bool:
    if not path.is_file():
        return False
    data = path.read_bytes()
    if len(data) != info["size"]:
        return False
    if hashlib.sha256(data).hexdigest() != info["sha256"]:
        return False
    if "git_sha" in info and git_blob_sha(data) != info["git_sha"]:
        return False
    return True


def fetch_bytes(url: str, expected_size: int, attempts: int = 3) -> bytes:
    headers = {"User-Agent": "ec-dlp-h3-upstream-fetch/1.0", "Cache-Control": "no-cache"}
    token = os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = f"Bearer {token}"
    last_exc: Exception | None = None
    for attempt in range(1, attempts + 1):
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=30) as resp:
                data = resp.read(expected_size + 1)
            if len(data) != expected_size:
                raise ValueError(f"Size mismatch for {url}: got {len(data)}, expected {expected_size}")
            return data
        except (urllib.error.URLError, TimeoutError, OSError, ValueError) as exc:
            last_exc = exc
            if attempt < attempts:
                time.sleep(1.5 * attempt)
                continue
            raise
    assert last_exc is not None
    raise last_exc


def ensure_upstream(upstream_dir: pathlib.Path = DEFAULT_UPSTREAM, manifest_path: pathlib.Path | None = None, verify_only: bool = False) -> dict:
    mp = manifest_path or (upstream_dir / "MANIFEST.sha256.json")
    manifest = json.loads(mp.read_text())
    repo = manifest.get("repo", "Layr-Labs/curvesma.sh")
    commit = manifest["commit"]
    sub_path = manifest["path"]
    files: dict[str, dict] = manifest["files"]

    upstream_dir.mkdir(parents=True, exist_ok=True)
    missing = [name for name, info in files.items() if not verify_file(upstream_dir / name, info)]
    if not missing:
        return {"commit": commit, "path": sub_path, "files_verified": len(files), "fetched": 0}
    if verify_only:
        raise FileNotFoundError(
            f"{len(missing)} pinned upstream file(s) missing or modified in {upstream_dir}. "
            "Run: python3 scripts/fetch_v109_upstream.py"
        )

    raw_base = f"https://raw.githubusercontent.com/{repo}/{commit}/{sub_path}"

    def download_one(name: str) -> str:
        info = files[name]
        data = fetch_bytes(f"{raw_base}/{name}", info["size"])
        sha = hashlib.sha256(data).hexdigest()
        if sha != info["sha256"]:
            raise ValueError(f"SHA-256 mismatch for {name}: got {sha}, expected {info['sha256']}")
        if "git_sha" in info and git_blob_sha(data) != info["git_sha"]:
            raise ValueError(f"Git blob SHA-1 mismatch for {name}")
        target = upstream_dir / name
        tmp = target.with_suffix(target.suffix + ".tmp")
        tmp.write_bytes(data)
        tmp.replace(target)
        return name

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(download_one, missing))

    still_bad = [name for name, info in files.items() if not verify_file(upstream_dir / name, info)]
    if still_bad:
        raise RuntimeError(f"Post-fetch verification failed for: {still_bad}")
    return {"commit": commit, "path": sub_path, "files_verified": len(files), "fetched": len(missing)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dest", type=pathlib.Path, default=DEFAULT_UPSTREAM, help="Destination directory for upstream files")
    parser.add_argument("--manifest", type=pathlib.Path, default=None, help="Path to MANIFEST.sha256.json")
    parser.add_argument("--verify-only", action="store_true", help="Fail without downloading if any file is missing or invalid")
    args = parser.parse_args()
    info = ensure_upstream(args.dest.resolve(), args.manifest.resolve() if args.manifest else None, verify_only=args.verify_only)
    print(
        f"Verified {info['files_verified']} pinned upstream files @ {info['commit'][:12]} "
        f"({info['fetched']} downloaded) -> {args.dest.resolve()}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
