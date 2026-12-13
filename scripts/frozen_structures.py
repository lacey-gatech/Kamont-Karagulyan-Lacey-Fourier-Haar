#!/usr/bin/env python3
"""Verify the signature pins of frozen `structure` declarations.

`scripts/frozen_abi.py` pins the anchors in `docs/frozen-anchors.json`, whose
checker admits only a literal `def` for a definition anchor. Approved
structures fall outside it and were pinned by a hash written into an audit
record by hand, with nothing checking that the hash still matched the code.
This script closes that gap: the pins live in `docs/frozen-structures.json`
and are verified against the elaborated declaration.

The hash covers the whole of `#print NAME` under `set_option pp.fullNames
true`, whitespace-normalised. That form names every field and the constructor,
so it moves if a field is added, removed, renamed, reordered, or retyped --
none of which a `#check` of the structure's own type would notice.

Usage:
  python3 scripts/frozen_structures.py            # verify every pin
  python3 scripts/frozen_structures.py --print    # print name<TAB>sha256
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PINS = ROOT / "docs" / "frozen-structures.json"


def build(modules: list[str]) -> None:
    """Bring the modules up to date before elaborating a probe against them.

    `lake env lean` on a probe reads compiled `.olean`s, not the working tree.
    Without this, editing a pinned structure and running the guard without
    rebuilding reports OK -- it would be verifying the last successful build.
    That is the one moment the guard exists for, so it builds first and treats
    a build failure as a verification failure rather than elaborating against
    stale artifacts.
    """
    result = subprocess.run(
        ["lake", "build", *modules],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    if result.returncode != 0:
        sys.exit(f"build failed, cannot verify pins:\n{result.stdout}\n{result.stderr}")


def signature_hashes(entries: list[dict]) -> dict[str, str]:
    """Hash `#print` output for each structure, one block per entry."""
    modules = list(dict.fromkeys(e["module"] for e in entries))
    build(modules)
    probe = "".join(f"import {m}\n" for m in modules)
    probe += "set_option pp.fullNames true\n"
    probe += "".join(f"#print {e['name']}\n" for e in entries)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "structure_probe.lean"
        path.write_text(probe)
        result = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=ROOT, capture_output=True, text=True, check=False,
        )
    if result.returncode != 0:
        sys.exit(f"elaboration failed:\n{result.stdout}\n{result.stderr}")

    # `#print` of a structure opens with "structure <fullname> ..."; the body
    # (parameters, fields, constructor) wraps onto further lines, so a block
    # runs until the line that opens the next one.
    names = [e["name"] for e in entries]
    blocks, current, pending = [], [], list(names)
    for line in result.stdout.splitlines():
        if pending and line.startswith(f"structure {pending[0]} "):
            if current:
                blocks.append("\n".join(current))
            current = [line]
            pending.pop(0)
        elif current:
            current.append(line)
    if current:
        blocks.append("\n".join(current))
    if len(blocks) != len(names):
        sys.exit(
            f"expected {len(names)} #print results, parsed {len(blocks)}; "
            f"unmatched: {pending}"
        )

    hashes = {}
    for name, block in zip(names, blocks):
        normalised = re.sub(r"\s+", " ", block).strip()
        if not normalised.startswith(f"structure {name} "):
            sys.exit(f"{name}: unexpected #print output {normalised[:80]!r}")
        hashes[name] = hashlib.sha256(normalised.encode()).hexdigest()
    return hashes


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", dest="show", action="store_true",
                        help="print the elaborated hashes instead of verifying")
    args = parser.parse_args()

    entries = json.loads(PINS.read_text())["structures"]
    actual = signature_hashes(entries)

    if args.show:
        for name, digest in actual.items():
            print(f"{name}\t{digest}")
        return 0

    drift = [(e["name"], e["signature_sha256"], actual[e["name"]])
             for e in entries if e["signature_sha256"] != actual[e["name"]]]
    for name, recorded, found in drift:
        record = next(e["record"] for e in entries if e["name"] == name)
        print(f"SIGNATURE DRIFT {name}\n"
              f"  pinned     {recorded}  ({record})\n"
              f"  elaborated {found}\n"
              f"  A frozen structure may not change without renewed author\n"
              f"  approval and a renewed audit. Regenerating this hash to\n"
              f"  match defeats the guard.")
    if drift:
        return 1

    unapproved = [e["name"] for e in entries if not e.get("approved")]
    for name in unapproved:
        print(f"NOT APPROVED {name}: pinned but no approval date recorded")
    if unapproved:
        return 1

    print(f"OK: {len(entries)} frozen structures match their recorded signature")
    return 0


if __name__ == "__main__":
    sys.exit(main())
