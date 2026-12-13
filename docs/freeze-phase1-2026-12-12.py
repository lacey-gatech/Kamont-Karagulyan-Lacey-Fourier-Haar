#!/usr/bin/env python3
"""One-time freeze script for the Phase-1 batch (2026-12-12).

Assembles docs/frozen-anchors.json from the files on disk: full-file hashes
for definition anchors, prefix/suffix hashes around the marked proof body for
the theorem anchor, and the definition closures. ABI hashes are filled from
`scripts/frozen_abi.py` output passed on stdin (export<TAB>sha256 lines).

Author approval: docs/PROPOSAL-PHASE1-2026-12-11.md, approved 2026-12-12.
Audit: docs/AUDIT-PHASE1-2026-12-11.md.
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE_SHA = "b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2"
TEX = "Fourier_Haar_Multiplers.tex"
APPROVAL = {
    "approved_by": "Michael Lacey",
    "approved_at": "2026-12-12",
    "approval_ref": "docs/PROPOSAL-PHASE1-2026-12-11.md",
    "approval_version": "1",
}


def digest(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def file_sha(path: str) -> str:
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def marker_hashes(path: str) -> tuple[str, str]:
    text = (ROOT / path).read_text()
    begin = text.index("FROZEN_ANCHOR_PROOF_BEGIN")
    end = text.index("FROZEN_ANCHOR_PROOF_END")
    body_start = text.index("\n", begin) + 1
    body_end = text.rfind("\n", 0, end) + 1
    return digest(text[:body_start]), digest(text[body_end:])


DEFS = [
    ("dyadic_left_v1", "paper.I_n_left", f"{TEX}:285-290",
     "FourierHaarMultipliers/Frozen/DyadicLeft.lean",
     "FourierHaarMultipliers.dyadicLeft", []),
    ("dyadic_interval_v1", "paper.I_n", f"{TEX}:285-290",
     "FourierHaarMultipliers/Frozen/DyadicInterval.lean",
     "FourierHaarMultipliers.dyadicInterval",
     ["FourierHaarMultipliers/Frozen/DyadicLeft.lean"]),
    ("maximal_function_v1", "paper.M_q", f"{TEX}:381-385",
     "FourierHaarMultipliers/Frozen/MaximalFunction.lean",
     "FourierHaarMultipliers.maximalFunction", []),
    ("transition_kernel_v1", "paper.K_hn", f"{TEX}:301-309",
     "FourierHaarMultipliers/Frozen/TransitionKernel.lean",
     "FourierHaarMultipliers.transitionKernel",
     ["FourierHaarMultipliers/Frozen/DyadicLeft.lean",
      "FourierHaarMultipliers/Frozen/DyadicInterval.lean"]),
]

THEOREM = ("pointwise_lemma_v1", "paper.l_pointwise", f"{TEX}:405-414",
           "FourierHaarMultipliers/Frozen/PointwiseLemma.lean",
           "FourierHaarMultipliers.transitionKernel_lintegral_le",
           ["FourierHaarMultipliers/Frozen/DyadicLeft.lean",
            "FourierHaarMultipliers/Frozen/DyadicInterval.lean",
            "FourierHaarMultipliers/Frozen/MaximalFunction.lean",
            "FourierHaarMultipliers/Frozen/TransitionKernel.lean"])


def main() -> int:
    abi = {}
    for line in sys.stdin.read().splitlines():
        if "\t" in line:
            name, h = line.split("\t")
            abi[name] = h
    anchors = []
    for aid, contract, rng, path, export, closure in DEFS:
        anchors.append({
            "id": aid, "kind": "definition", "author_approval": APPROVAL,
            "source": {"revision": SOURCE_SHA, "range": rng},
            "contract": {"id": contract, "version": "1"},
            "path": path, "export": export,
            "split_policy": {"source_group": contract, "mode": "NOT_SPLIT",
                             "ruling_ref": "docs/AUDIT-PHASE1-2026-12-11.md"},
            "abi_sha256": abi[export],
            "definition_closure": [
                {"path": p, "sha256": file_sha(p)} for p in closure],
            "state": "SEALED",
            "full_file_sha256": file_sha(path),
        })
    aid, contract, rng, path, export, closure = THEOREM
    prefix, suffix = marker_hashes(path)
    anchors.append({
        "id": aid, "kind": "theorem", "author_approval": APPROVAL,
        "source": {"revision": SOURCE_SHA, "range": rng},
        "contract": {"id": contract, "version": "1"},
        "path": path, "export": export,
        "implementation": {
            "module": "FourierHaarMultipliers.Internal.PointwiseLemma",
            "export": "FourierHaarMultipliers.Internal.transitionKernel_lintegral_le",
        },
        "split_policy": {"source_group": contract, "mode": "NOT_SPLIT",
                         "ruling_ref": "docs/AUDIT-PHASE1-2026-12-11.md"},
        "abi_sha256": abi[export],
        "definition_closure": [
            {"path": p, "sha256": file_sha(p)} for p in closure],
        "state": "DRAFT_SORRY",
        "prefix_sha256": prefix, "suffix_sha256": suffix,
        "draft_allowlist": {"frozen_paths": [], "audit_paths": []},
    })
    manifest = {
        "schema_version": 1,
        "manifest_state": "AUTHOR_APPROVED",
        "seal_limits": {"max_body_lines": 3, "max_body_bytes": 240},
        "anchors": anchors,
    }
    (ROOT / "docs" / "frozen-anchors.json").write_text(
        json.dumps(manifest, indent=1) + "\n")
    print(f"wrote {len(anchors)} anchors")
    return 0


if __name__ == "__main__":
    sys.exit(main())
