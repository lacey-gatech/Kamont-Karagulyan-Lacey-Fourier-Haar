#!/usr/bin/env python3
"""Compute a reproducible ABI hash for each frozen export.

The hash covers the elaborated type of the export as Lean pretty-prints it,
normalised for whitespace. It changes when the signature changes, including
changes a whole-file hash would also catch and changes coming from a moved
dependency that leave the file itself untouched.

Usage:
  python3 scripts/frozen_abi.py                 # print export<TAB>sha256
  python3 scripts/frozen_abi.py --verify PATH   # compare against a manifest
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


def abi_hashes(exports: list[str], modules: list[str] | None = None) -> dict[str, str]:
    # Import the anchors' own modules: a quarantined DRAFT_SORRY anchor is not
    # reachable from the root module, by design.
    imports = ["FourierHaarMultipliers", *dict.fromkeys(modules or [])]
    # `lake env lean` on the probe reads compiled `.olean`s, not the working
    # tree. Without building first, editing an anchor and running the guard
    # without rebuilding reports OK -- it would be verifying the last
    # successful build, at exactly the moment the guard exists for. A build
    # failure is a verification failure, not a reason to use stale artifacts.
    built = subprocess.run(
        ["lake", "build", *imports],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    if built.returncode != 0:
        sys.exit(f"build failed, cannot verify ABI hashes:\n"
                 f"{built.stdout}\n{built.stderr}")
    probe = "".join(f"import {m}\n" for m in imports)
    probe += "set_option pp.fullNames true\n" + "".join(
        f"#check @{name}\n" for name in exports
    )
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "abi_probe.lean"
        path.write_text(probe)
        result = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=ROOT, capture_output=True, text=True, check=False,
        )
    if result.returncode != 0:
        sys.exit(f"elaboration failed:\n{result.stdout}\n{result.stderr}")
    # Each #check emits "NAME : TYPE"; a long type wraps onto further lines,
    # so a block runs until the next line that opens with the next export.
    blocks, current = [], []
    pending = list(exports)
    for line in result.stdout.splitlines():
        # A declaration with implicit binders prints as "@Name : ..."; one
        # without prints bare.
        if pending and (line.startswith(pending[0] + " :")
                        or line.startswith("@" + pending[0] + " :")):
            if current:
                blocks.append("\n".join(current))
            current = [line]
            pending.pop(0)
        elif current:
            current.append(line)
    if current:
        blocks.append("\n".join(current))
    if len(blocks) != len(exports):
        sys.exit(f"expected {len(exports)} #check results, parsed {len(blocks)}")
    hashes = {}
    for name, block in zip(exports, blocks):
        normalised = re.sub(r"\s+", " ", block).strip()
        if not normalised.lstrip("@").startswith(name):
            sys.exit(f"{name}: unexpected #check output {normalised[:80]!r}")
        hashes[name] = hashlib.sha256(normalised.encode()).hexdigest()
    return hashes


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path, help="manifest to compare against")
    args = parser.parse_args()

    if args.verify:
        manifest = json.loads(args.verify.read_text())
        anchors = manifest["anchors"]
        exports = [a["export"] for a in anchors]
        modules = [a["path"][:-len(".lean")].replace("/", ".") for a in anchors]
        actual = abi_hashes(exports, modules)
        drift = [(a["export"], a["abi_sha256"], actual[a["export"]])
                 for a in anchors if a["abi_sha256"] != actual[a["export"]]]
        for export, recorded, found in drift:
            print(f"ABI DRIFT {export}\n  manifest {recorded}\n  elaborated {found}")
        if drift:
            return 1
        print(f"OK: {len(anchors)} frozen exports match their recorded ABI hash")
        return 0

    manifest = json.loads((ROOT / "docs" / "frozen-anchors.json").read_text())
    anchors = manifest["anchors"]
    modules = [a["path"][:-len(".lean")].replace("/", ".") for a in anchors]
    for export, digest in abi_hashes([a["export"] for a in anchors], modules).items():
        print(f"{export}\t{digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
