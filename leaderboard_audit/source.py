"""Discover the evaluated leader and download a content-verified snapshot."""

from __future__ import annotations

import concurrent.futures
import gzip
import hashlib
import io
import json
import math
import os
import re
import time
import urllib.error
import urllib.request
from decimal import Decimal
from pathlib import Path, PurePosixPath

API = "https://api.yukon.org/api"
BENCHMARK = "de6743cc-866c-45ce-9328-9c3d1adacf6d"
REPO = "Layr-Labs/curvesma.sh"
TRACK = "bn254-gt-dlp"
BASELINE_COMMIT = "d5bbe7407bd5d6c971e41e6c8e230fb1af3224f4"


def _build_headers(url: str) -> dict[str, str]:
    headers = {
        "User-Agent": "ei-cutoff-repro-audit/1.1",
        "Accept": "application/json",
        "Cache-Control": "no-cache",
        "Accept-Encoding": "gzip",
    }
    token = os.environ.get("GITHUB_TOKEN")
    if token and (url.startswith("https://api.github.com/") or url.startswith("https://raw.githubusercontent.com/")):
        headers["Authorization"] = f"Bearer {token}"
    return headers


def fetch(url: str, limit: int = 20 * 1024 * 1024, attempts: int = 3) -> bytes:
    last_exc: Exception | None = None
    for attempt in range(1, max(1, attempts) + 1):
        request = urllib.request.Request(url, headers=_build_headers(url))
        deadline = time.monotonic() + 90
        try:
            with urllib.request.urlopen(request, timeout=25) as response:
                if response.headers.get("Link") and 'rel="next"' in response.headers["Link"]:
                    raise ValueError("Paginated response requires a new source adapter")
                chunks, size = [], 0
                while size <= limit:
                    if time.monotonic() > deadline:
                        raise TimeoutError("Download exceeded the total time limit")
                    chunk = response.read1(min(65536, limit + 1 - size))
                    if not chunk:
                        break
                    chunks.append(chunk)
                    size += len(chunk)
                data = b"".join(chunks)
                encoding = response.headers.get("Content-Encoding")
            if encoding == "gzip":
                with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
                    data = stream.read(limit + 1)
            elif encoding not in {None, "identity"}:
                raise ValueError("Unsupported response encoding")
            if len(data) > limit:
                raise ValueError("Response exceeds the audit download limit")
            return data
        except urllib.error.HTTPError as exc:
            last_exc = exc
            if exc.code in {429, 500, 502, 503, 504} and attempt < attempts:
                time.sleep(1.5 * attempt)
                continue
            raise
        except (TimeoutError, urllib.error.URLError, OSError) as exc:
            last_exc = exc
            if attempt < attempts:
                time.sleep(1.5 * attempt)
                continue
            raise
    assert last_exc is not None
    raise last_exc


def read_json(url: str):
    return json.loads(fetch(url))


def select_leaders(benchmark: dict, payload: dict) -> list[dict]:
    if (benchmark.get("id") != BENCHMARK or benchmark.get("trackName") != TRACK
            or benchmark.get("direction") != "-"
            or benchmark.get("sourceUrl") != f"https://github.com/{REPO}"
            or benchmark.get("objectives") != [{"name": "time_log2", "direction": "-"}]):
        raise ValueError("Benchmark identity or ranking semantics changed")
    rows = payload["submissions"]
    if (any(payload.get(k) for k in ("next", "nextCursor", "hasMore", "cursor"))
            or payload.get("total", len(rows)) != len(rows)):
        raise ValueError("Submission listing may be incomplete")
    valid = []
    for row in rows:
        if row.get("benchmarkId") != BENCHMARK:
            raise ValueError("Unexpected track in submission listing")
        if row.get("status") in {"rejected", "failed", "cancelled"}:
            continue
        if (row.get("judgment") or {}).get("valid") is not True:
            continue
        if row.get("status") not in {"review", "accepted", "approved", "published"}:
            raise ValueError("Unknown status for a valid submission")
        score = row.get("officialScore")
        if score is None or isinstance(score, bool) or not math.isfinite(float(score)):
            raise ValueError("Valid submission has no finite official score")
        if row.get("officialScoreExact") is not None:
            raise ValueError("Exact-score ranking requires a new source adapter")
        valid.append(row)
    if not valid:
        raise ValueError("No valid, scored submission found")
    best = min(Decimal(str(row["officialScore"])) for row in valid)
    return [row for row in valid if Decimal(str(row["officialScore"])) == best]


def leader_identity(row: dict) -> tuple:
    return row["id"], row.get("evaluatedCommitSha"), row["officialScore"]


def compact(row: dict) -> dict:
    keys = ("id", "benchmarkId", "solverUsername", "status", "officialScore",
            "judgment", "evaluatedCommitSha", "evaluationId", "createdAt", "updatedAt")
    return {key: row.get(key) for key in keys}


def discover() -> tuple[dict, dict]:
    benchmark = read_json(f"{API}/benchmarks/{BENCHMARK}")["benchmark"]
    payload = read_json(f"{API}/benchmarks/{BENCHMARK}/submissions")
    leaders = select_leaders(benchmark, payload)
    evidence = {
        "benchmark": benchmark,
        "submissions_url": f"{API}/benchmarks/{BENCHMARK}/submissions",
        "submissions": [compact(row) for row in payload["submissions"]],
        "leaders": [compact(row) for row in leaders],
    }
    if len(leaders) != 1:
        raise ValueError(f"{len(leaders)} tied leaders; do not silently choose one")
    leader = read_json(f"{API}/submissions/{leaders[0]['id']}")["submission"]
    # A separate detail read must agree with the list before pinning its commit.
    if (leader_identity(leader) != leader_identity(leaders[0])
            or (leader.get("judgment") or {}).get("valid") is not True
            or leader.get("status") != leaders[0].get("status")):
        raise ValueError("Leader changed between listing and detail requests")
    evidence["leader"] = compact(leader)
    return compact(leader), evidence


def git_blob_sha(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def download_snapshot(leader: dict, destination: Path) -> dict:
    commit = leader.get("evaluatedCommitSha", "")
    if not isinstance(commit, str) or not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("Leader has no immutable evaluated commit")
    raw_root = f"https://raw.githubusercontent.com/{REPO}/{commit}"
    selection = fetch(f"{raw_root}/tracks/{TRACK}/selected-submission.txt", 4096).decode().strip()
    path = PurePosixPath(selection)
    if (len(path.parts) != 3 or path.parts[:2] != ("submissions", TRACK)
            or not re.fullmatch(r"[a-zA-Z0-9_.-]+", path.parts[2])
            or path.parts[2] in {".", ".."}):
        raise ValueError("Selected submission path is unsupported")
    entries = read_json(f"https://api.github.com/repos/{REPO}/contents/{selection}?ref={commit}")
    if not isinstance(entries, list) or not 1 <= len(entries) <= 128:
        raise ValueError("Unsupported submission directory")
    destination.mkdir(parents=True, mode=0o755)
    for item in entries:
        if (item.get("type") != "file" or item.get("path") != f"{selection}/{item['name']}"
                or not re.fullmatch(r"[a-zA-Z0-9_.-]+", item["name"])
                or item["name"] in {".", ".."} or item.get("size", 0) > 2**20):
            raise ValueError("Nested, linked, oversized or unsafe snapshot entry")

    def download(item):
        data = fetch(f"{raw_root}/{selection}/{item['name']}", 2**20)
        if len(data) != item["size"] or git_blob_sha(data) != item["sha"]:
            raise ValueError(f"Git blob verification failed: {item['name']}")
        (destination / item["name"]).write_bytes(data)
        return item["name"], {"size": len(data), "git_sha": item["sha"],
                              "sha256": hashlib.sha256(data).hexdigest()}

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        files = dict(pool.map(download, entries))
    manifest = {"commit": commit, "path": selection, "files": files}
    (destination.parent / "snapshot-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


def verify_baseline(directory: Path) -> dict:
    manifest = json.loads((directory / "MANIFEST.sha256.json").read_text())
    if manifest["commit"] != BASELINE_COMMIT:
        raise ValueError("Baseline commit changed")
    missing = [name for name in manifest["files"] if not (directory / name).is_file()]
    if missing:
        raise FileNotFoundError(
            f"{len(missing)} pinned baseline file(s) missing in {directory}. "
            "Run: python3 scripts/fetch_upstream.py"
        )
    for name, expected in manifest["files"].items():
        data = (directory / name).read_bytes()
        if (len(data) != expected["size"]
                or hashlib.sha256(data).hexdigest() != expected["sha256"]
                or ("git_sha" in expected and git_blob_sha(data) != expected["git_sha"])):
            raise ValueError(f"Baseline was modified: {name}")
    return manifest
