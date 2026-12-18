#!/usr/bin/env python3
"""Verify that QldpcFormal/Cert144Data.lean binds bit-for-bit to codes/144-12-12.json.

Parses `def HX`, `def HZ`, and `def checksSha256` directly from Cert144Data.lean,
computes the canonical checks_sha256 (matching qldpc-challenge/verify/qldpc_verify.py),
and verifies exact equality with both the embedded checksSha256 and an optional
codes/144-12-12.json path.
"""
import hashlib
import json
import re
import sys
from pathlib import Path


def parse_matrix(text: str, name: str) -> list[list[int]]:
    m = re.search(rf"def {name}\s*:\s*List \(List Nat\)\s*:=\s*\[(.*?)\n\]", text, re.S)
    if not m:
        raise ValueError(f"Could not find `def {name}`")
    rows = []
    for row_m in re.finditer(r"\[([0-9,\s]*)\]", m.group(1)):
        body = row_m.group(1).strip()
        rows.append([int(x.strip()) for x in body.split(",") if x.strip()])
    return rows


def canonical_checks_sha256(hx: list[list[int]], hz: list[list[int]]) -> str:
    canon = {
        "X": sorted(sorted(int(q) for q in r) for r in hx),
        "Z": sorted(sorted(int(q) for q in r) for r in hz),
    }
    blob = json.dumps(canon, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(blob.encode("ascii")).hexdigest()


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    data_path = root / "QldpcFormal" / "Cert144Data.lean"
    text = data_path.read_text(encoding="utf-8")
    hx = parse_matrix(text, "HX")
    hz = parse_matrix(text, "HZ")
    m_sha = re.search(r'def checksSha256\s*:\s*String\s*:=\s*"([0-9a-f]{64})"', text)
    if not m_sha:
        raise ValueError("Could not find checksSha256 in Cert144Data.lean")
    embedded = m_sha.group(1)
    computed = canonical_checks_sha256(hx, hz)
    assert len(hx) == 72 and len(hz) == 72, (len(hx), len(hz))
    assert computed == embedded, f"Mismatch: computed={computed} != embedded={embedded}"
    if len(sys.argv) > 1:
        doc = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
        target = canonical_checks_sha256(doc["checks"]["X"], doc["checks"]["Z"])
        assert computed == target, f"Mismatch against {sys.argv[1]}: {computed} != {target}"
        print(f"OK: Cert144Data.lean matches {sys.argv[1]} (checks_sha256={computed})")
    else:
        print(f"OK: Cert144Data.lean self-consistent (72 X-checks, 72 Z-checks, checks_sha256={computed})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
