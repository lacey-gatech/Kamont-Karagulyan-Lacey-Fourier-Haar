#!/usr/bin/env python3
"""Check the properties that make a frozen anchor mean something.

`check_frozen_anchors.py` verifies that a frozen anchor's *bytes* have not
drifted. It says nothing about whether a sealed theorem is connected to
anything. Its `check_draft_quarantine` opens with

    if anchor["kind"] != "theorem" or anchor["state"] != "DRAFT_SORRY": continue

so every import-direction check it performs is skipped the moment an anchor
is SEALED. The invariant "SEALED means root-reachable and reaches no draft"
was therefore kept by hand, and in practice it slipped repeatedly. This guard
enforces it mechanically:

  A. ROOT-REACHABLE  -- the anchor's module is in the import closure of the
     root module. An unreachable sealed anchor is not built by `lake build`
     and not covered by any downstream check; its statement can be anything.

     A covers DEFINITION anchors as well as sealed theorems. A definition
     that drops out of the root closure is invisible to every other guard
     here: `frozen_abi.py` imports each anchor's own module, so it still
     elaborates the declaration and reports no drift, and
     `check_frozen_anchors.py` only hashes bytes on disk. Measured
     2026-12-08, before this check was widened: deleting the root import of
     a freshly frozen definition left ALL SIX guards reporting OK, while
     `import FourierHaarMultipliers; #check @FourierHaarMultipliers.vectorMultiplier`
     went from printing the type to `Unknown identifier`. B and C stay
     theorem-only: a definition body cannot rest on a draft, and a
     definition that nothing consumes yet is the ordinary state of the next
     object to be built on, not a defect.

  B. NO DRAFT BENEATH A SEAL -- the anchor's import closure contains no
     module holding a DRAFT_SORRY anchor. A draft may satisfy a draft, never
     a proved dependency.

  C. CONSUMED -- at least one other declaration in the project actually
     mentions the export. A sealed theorem that nothing consumes binds
     nothing: the statement can drift away from the role it is supposed to
     play and no build, and no other guard, will notice.

A and B are import-direction properties, so they are computed from the import
headers, and the parser is self-checked against Lean's own module closure
before its answers are used. C is a proof-term property and cannot be had
from text: it is measured by walking the compiled environment.

C alone can be waived, per export, in `docs/seal-unconsumed.json`, with the
reason written out -- the idiom `docs/docxref-absent.json` already uses. A
seal can legitimately be proved before the work that consumes it exists; what
must not happen is that state being invisible. A and B are not waivable: an
unreachable seal and a seal resting on a draft are defects in every case.

Usage:
  python3 scripts/frozen_seal_integrity.py [--manifest docs/frozen-anchors.json]
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ROOT_MODULE = "FourierHaarMultipliers"

IMPORT_RE = re.compile(r"^(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")


def module_of(path: str) -> str:
    """`FourierHaarMultipliers/Frozen/X.lean` -> `FourierHaarMultipliers.Frozen.X`."""
    return path[: -len(".lean")].replace("/", ".")


def header_imports(path: Path) -> list[str]:
    """Imports in a file's header.

    Only the header is scanned. Lean requires imports there, and the
    docstrings in this repository discuss imports in prose -- "the root module
    does not import ..." -- which a whole-file regex would read as an import
    edge and silently invent a dependency.
    """
    out: list[str] = []
    depth = 0
    for line in path.read_text().splitlines():
        s = line.strip()
        if depth:
            depth += s.count("/-") - s.count("-/")
            continue
        if not s or s == "module" or s.startswith("--"):
            continue
        if s.startswith("/-"):
            depth = 1 + s.count("/-") - 1 - s.count("-/")
            depth = max(depth, 0)
            continue
        m = IMPORT_RE.match(s)
        if m:
            out.append(m.group(1))
            continue
        break  # first real code line: the header is over
    return out


def closure(start: str, edges: dict[str, list[str]]) -> set[str]:
    seen, stack = {start}, [start]
    while stack:
        for nxt in edges.get(stack.pop(), []):
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def lean_measure(targets: list[str]) -> tuple[set[str], dict[str, list[tuple[str, str]]]]:
    """Ask Lean for the root module closure and for each target's consumers.

    The probe imports only the root module, so every module and every consumer
    it reports is root-reachable by construction.

    Like the other probe-based guards here, this builds first. `lake env lean`
    reads compiled `.olean`s, so a guard run after an edit but before a
    rebuild would verify the previous build and report a false OK -- at
    exactly the moment the guard exists for.
    """
    built = subprocess.run(["lake", "build", ROOT_MODULE], cwd=ROOT,
                           capture_output=True, text=True, check=False)
    if built.returncode != 0:
        sys.exit(f"build failed, cannot measure seal integrity:\n"
                 f"{built.stdout}\n{built.stderr}")
    names = ",\n  ".join(f"`{t}" for t in targets)
    probe = f"""import {ROOT_MODULE}
open Lean
private def targets : Array Name := #[
  {names}]
run_cmd do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames
  let data := env.header.moduleData
  for i in [0:mods.size] do
    let m := mods[i]!
    unless (`{ROOT_MODULE}).isPrefixOf m do continue
    IO.println s!"MODULE {{m}}"
    for ci in (data[i]!).constants do
      let n := ci.name
      if n.isInternal then continue
      let mut used : NameSet := {{}}
      for c in ci.type.getUsedConstants do used := used.insert c
      -- `value?` treats a proof as opaque by default under the module
      -- system, which silently empties this walk. Proof terms are the
      -- whole point of check C.
      if let some v := ci.value? (allowOpaque := true) then
        for c in v.getUsedConstants do used := used.insert c
      for t in targets do
        if used.contains t && n != t then IO.println s!"USES {{t}} {{n}} {{m}}"
"""
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "seal_integrity_probe.lean"
        p.write_text(probe)
        res = subprocess.run(["lake", "env", "lean", str(p)], cwd=ROOT,
                             capture_output=True, text=True, check=False)
    if res.returncode != 0:
        sys.exit(f"probe failed:\n{res.stdout}\n{res.stderr}")
    reachable: set[str] = set()
    users: dict[str, list[tuple[str, str]]] = {t: [] for t in targets}
    for line in res.stdout.splitlines():
        f = line.split()
        if len(f) == 2 and f[0] == "MODULE":
            reachable.add(f[1])
        elif len(f) == 4 and f[0] == "USES":
            users.setdefault(f[1], []).append((f[2], f[3]))
    return reachable, users


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", default="docs/frozen-anchors.json")
    args = ap.parse_args()

    anchors = json.loads((ROOT / args.manifest).read_bytes())["anchors"]
    sealed = [(i, a) for i, a in enumerate(anchors)
              if a.get("kind") == "theorem" and a.get("state") == "SEALED"]
    draft_modules = {module_of(a["path"]): (i, a["id"]) for i, a in enumerate(anchors)
                     if a.get("kind") == "theorem" and a.get("state") == "DRAFT_SORRY"}
    # Check A applies to definitions too; B and C do not (see the header).
    definitions = [(i, a) for i, a in enumerate(anchors)
                   if a.get("kind") == "definition"]

    files = [ROOT / f"{ROOT_MODULE}.lean", *sorted((ROOT / ROOT_MODULE).rglob("*.lean"))]
    edges = {module_of(str(f.relative_to(ROOT))): header_imports(f) for f in files}

    waived_path = ROOT / "docs" / "seal-unconsumed.json"
    waived = json.loads(waived_path.read_bytes()) if waived_path.exists() else {}

    targets = [a["export"] for _, a in sealed]
    reachable, users = lean_measure(targets)

    failures: list[str] = []

    # A waiver that has become false is itself a defect: it would go on
    # excusing an anchor that no longer needs excusing, and the next
    # unconsumed seal could hide behind the stale entry.
    for export in sorted(waived):
        if users.get(export):
            failures.append(
                f"docs/seal-unconsumed.json waives {export}, but it IS "
                f"consumed now (by {users[export][0][0]}) -- remove the waiver")
        elif export not in targets:
            failures.append(
                f"docs/seal-unconsumed.json waives {export}, which is not a "
                f"SEALED theorem anchor export -- remove the waiver")

    # The import parser is self-checked before its answers are trusted: its
    # closure of the root module must agree with the module list Lean itself
    # reports. A parser that quietly drops an edge would make check B pass by
    # not seeing the path it exists to find.
    textual_root = {m for m in closure(ROOT_MODULE, edges) if m in edges}
    if textual_root != reachable:
        only_text = sorted(textual_root - reachable)[:5]
        only_lean = sorted(reachable - textual_root)[:5]
        failures.append(
            "import parser disagrees with Lean's module closure "
            f"(+{len(textual_root - reachable)} text-only {only_text}, "
            f"+{len(reachable - textual_root)} lean-only {only_lean}); "
            "checks A and B are not trustworthy until this agrees")

    for i, a in definitions:                                            # A
        mod = module_of(a["path"])
        if mod not in reachable:
            failures.append(
                f"anchor[{i}] {a['id']}: definition anchor NOT root-reachable "
                f"-- {mod} is not in the import closure of {ROOT_MODULE}, so "
                f"nothing builds or checks it, and no other guard here will "
                f"notice: restore its `public import` in {ROOT_MODULE}.lean")

    for i, a in sealed:
        mod, export = module_of(a["path"]), a["export"]

        if mod not in reachable:                                        # A
            failures.append(
                f"anchor[{i}] {a['id']}: SEALED but NOT root-reachable -- "
                f"{mod} is not in the import closure of {ROOT_MODULE}, so "
                f"nothing builds or checks it")

        for d in sorted(closure(mod, edges) & set(draft_modules)):      # B
            j, did = draft_modules[d]
            failures.append(
                f"anchor[{i}] {a['id']}: SEALED but reaches DRAFT_SORRY "
                f"anchor[{j}] {did} via {d} -- a proved result may not rest "
                f"on a draft")

        if not users.get(export) and export not in waived:              # C
            failures.append(
                f"anchor[{i}] {a['id']}: SEALED but CONSUMED BY NOTHING -- no "
                f"declaration mentions {export}, so the frozen statement "
                f"binds nothing and may drift from its intended role. Write a "
                f"consumer, or record the export in docs/seal-unconsumed.json "
                f"with the reason")

    if failures:
        print("SEAL-INTEGRITY GUARD FAILED:")
        for f in failures:
            print(f"- {f}")
        return 1
    consumed = sum(1 for _, a in sealed if users.get(a["export"]))
    print(f"SEAL-INTEGRITY GUARD OK: {len(sealed)} sealed theorem anchors are "
          f"root-reachable and rest on no draft; {consumed} are consumed "
          f"({len(sealed) - consumed} waived in docs/seal-unconsumed.json); "
          f"{len(definitions)} definition anchors are root-reachable")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
