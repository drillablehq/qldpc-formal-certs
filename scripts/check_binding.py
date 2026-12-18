#!/usr/bin/env python3
"""Verify that QldpcFormal/<Module>Data.lean binds bit-for-bit to codes/<slug>.json.

Usage:
  python3 scripts/check_binding.py [codes/144-12-12.json]
  python3 scripts/check_binding.py --module Cert90Data [codes/90-8-10.json]
  python3 scripts/check_binding.py --module Cert108Data [codes/108-8-10.json]
"""
import argparse
import hashlib
import json
import re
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
    ap = argparse.ArgumentParser()
    ap.add_argument("--module", default="Cert144Data", help="Lean data module name under QldpcFormal/")
    ap.add_argument("code_json", nargs="?", help="Optional codes/<slug>.json path to cross-check")
    args = ap.parse_args()

    root = Path(__file__).resolve().parent.parent
    data_path = root / "QldpcFormal" / f"{args.module}.lean"
    text = data_path.read_text(encoding="utf-8")
    hx = parse_matrix(text, "HX")
    hz = parse_matrix(text, "HZ")
    m_sha = re.search(r'def checksSha256\s*:\s*String\s*:=\s*"([0-9a-f]{64})"', text)
    if not m_sha:
        raise ValueError(f"Could not find checksSha256 in {data_path.name}")
    embedded = m_sha.group(1)
    computed = canonical_checks_sha256(hx, hz)
    assert len(hx) > 0 and len(hz) > 0, (len(hx), len(hz))
    assert computed == embedded, f"Mismatch: computed={computed} != embedded={embedded}"
    if args.code_json:
        doc = json.loads(Path(args.code_json).read_text(encoding="utf-8"))
        target = canonical_checks_sha256(doc["checks"]["X"], doc["checks"]["Z"])
        assert computed == target, f"Mismatch against {args.code_json}: {computed} != {target}"
        print(f"OK: {data_path.name} matches {args.code_json} ({len(hx)} X, {len(hz)} Z, checks_sha256={computed})")
    else:
        print(f"OK: {data_path.name} self-consistent ({len(hx)} X, {len(hz)} Z, checks_sha256={computed})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
