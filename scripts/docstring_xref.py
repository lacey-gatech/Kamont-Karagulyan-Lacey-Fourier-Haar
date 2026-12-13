#!/usr/bin/env python3
"""Fourth guard: every Lean name backticked in a docstring must resolve.

The other three guards check frozen whole-file hashes, ABI hashes and
structure signatures.  None of them reads prose.  A frozen docstring naming a
declaration nobody ever wrote is invisible to all of them, and a frozen file
cannot be edited to fix it -- the declaration has to be written.  Three such
references were found the first time this ran:

  * `target_integrand_intervalIntegrable`  (Frozen/FourierInv.lean)
  * `periodization_eq_sum`                 (Frozen/Periodization.lean)
  * `localImprove_feeds_oneScale_full`     (Frozen/LocalImprove.lean)

Names a docstring mentions *in order to say they do not exist* belong in
`docs/docxref-absent.json`, with the reason.

Usage:  python3 scripts/docstring_xref.py
Exit code 0 if every name resolves, 1 otherwise.
"""
import json
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "FourierHaarMultipliers"

DOC = re.compile(r"/--(.*?)-/|/-!(.*?)-/", re.S)
TICK = re.compile(r"`([^`\n]+)`")
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")
# `D_m`, `K_s`, `A_circ`, `p_m'`: a letter with a sub/superscript, not a name.
MATHSUB = re.compile(r"^[A-Za-z]_[A-Za-z0-9]{1,5}'*$")
# `I.Nonempty`, `h.1`: dot-notation on a local, whose head is not a namespace.
DOTVAR = re.compile(r"^[a-zA-Z]\.")
# A plausible declaration name carries a separator or a camelCase hump.  Bare
# all-lowercase words are prose far more often than they are names (`supp`,
# `hpq`, `returns`), and a real one resolves anyway, so skipping them costs
# only the ability to catch a dangling bare-lowercase name.
SEPARATED = re.compile(r"[._]|[a-z][A-Z]")

PREFIXES = [
    "", "FourierHaarMultipliers", "FourierHaarMultipliers.Internal",
    "Function", "Finset", "Set", "Nat", "Int",
    "Real", "Complex", "ENNReal", "NNReal", "MeasureTheory", "Filter",
    "Metric", "intervalIntegral", "Finsupp", "Rat", "List", "Multiset",
    "Function.Periodic", "MeasureTheory.Measure", "Topology", "Asymptotics",
]

STOP = {
    "sorry", "rfl", "simp", "ring", "omega", "decide", "norm_num", "positivity",
    "nlinarith", "linarith", "fun_prop", "exact", "refine", "calc", "have",
    "let", "def", "theorem", "lemma", "structure", "instance", "example",
    "noncomputable", "open", "import", "module", "public", "section", "end",
    "SEALED", "DRAFT_SORRY", "NOT_SPLIT", "INDEPENDENT_BY_AUTHOR",
    "MAJOR", "MODERATE", "MINOR", "TODO", "FROZEN",
    "abi_sha256", "sha256", "split_policy", "source_group",
    "definition_closure", "whole_file", "prefix_suffix",
    # manifest vocabulary: anchor states and `draft_allowlist` field names,
    # which are prose about the manifest rather than Lean declarations.
    "EXTERNAL", "draft_allowlist", "frozen_paths", "audit_paths",
    "provider_paths", "implementation.module", "implementation.export",
}


def structure_namespaces():
    """`hρ.annularKernel_two_pow` is `IsLittlewoodPaleyBump.…`."""
    ns = set()
    pat = re.compile(r"^(?:structure|class|inductive|abbrev)\s+([A-Za-z_][\w']*)", re.M)
    for f in SRC.rglob("*.lean"):
        ns.update(pat.findall(f.read_text()))
    return sorted("FourierHaarMultipliers." + n for n in ns)


def manifest_names():
    """What the manifest, rather than the Lean environment, is authority on.

    Two kinds.  First, names living in the quarantined `DRAFT_SORRY` modules:
    those are not imported by the root module, so a probe that imports
    `FourierHaarMultipliers` cannot see them, and importing one would break the
    quarantine.  Second, the manifest's own anchor ids (`..._v1`), which a
    docstring may legitimately cite and which are not Lean names at all.
    """
    f = ROOT / "docs" / "frozen-anchors.json"
    if not f.exists():
        return set()
    out = set()
    for e in json.load(open(f)).get("anchors", []):
        exp = e.get("export")
        if isinstance(exp, str):
            out.update({exp, exp.split(".")[-1]})
        anchor_id = e.get("id")
        if isinstance(anchor_id, str):
            out.add(anchor_id)
        path = e.get("path")
        if isinstance(path, str) and path.endswith(".lean"):
            mod = path[: -len(".lean")].replace("/", ".")
            out.update({mod, mod.split(".")[-1]})
    return out


def candidates():
    out = {}
    for f in sorted(SRC.rglob("*.lean")):
        text = f.read_text()
        for m in DOC.finditer(text):
            body = m.group(1) or m.group(2) or ""
            line = text[: m.start()].count("\n") + 1
            for tok in {t.strip() for t in TICK.findall(body)}:
                if len(tok) < 3 or not IDENT.match(tok):
                    continue
                if tok in STOP or tok.lower() in STOP:
                    continue
                if tok.endswith((".md", ".lean", ".json", ".py", ".tex")):
                    continue
                if MATHSUB.match(tok) or DOTVAR.match(tok):
                    continue
                if not SEPARATED.search(tok) and not tok[0].isupper():
                    continue
                out.setdefault(tok, []).append(f"{f.relative_to(ROOT)}:{line}")
    return out


def provider_modules():
    """The `implementation.module` of every anchor.

    Providers are where proof work lands, and the frozen-anchor guard forbids
    any repository module -- the root included -- from importing one.  Without
    these imports a docstring inside a provider would be unchecked, so the
    probe imports them itself.  That is not a quarantine breach: the probe is
    a throwaway file outside the repository, it resolves names and asserts
    nothing, and a provider carries no `sorry` and names no `DRAFT_SORRY`
    export -- what the quarantine forbids is a proved claim resting on an
    unproved anchor.
    """
    f = ROOT / "docs" / "frozen-anchors.json"
    if not f.exists():
        return []
    mods = set()
    for a in json.load(open(f)).get("anchors", []):
        impl = a.get("implementation") or {}
        m = impl.get("module")
        if isinstance(m, str) and (SRC.parent / (m.replace(".", "/") + ".lean")).exists():
            mods.add(m)
    return sorted(mods)


def probe_source(names):
    prefixes = "[" + ", ".join(
        ("`" + p if p else "Lean.Name.anonymous")
        for p in PREFIXES + structure_namespaces()) + "]"
    body = ",\n".join(f"    {json.dumps(n)}" for n in names)
    imports = "\n".join("import " + m for m in provider_modules())
    return f"""import Mathlib
import FourierHaarMultipliers
{imports}
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let prefixes : List Lean.Name := {prefixes}
  let mods := env.header.moduleNames
  let cands : List String := [
{body}
  ]
  for s in cands do
    let n := s.toName
    let asDecl := prefixes.any (fun p => env.contains (p ++ n))
    let asMod := mods.any (fun m =>
      m == n || m.toString.endsWith ("." ++ s) || m.toString.startsWith (s ++ "."))
    unless asDecl || asMod do
      Lean.logInfo s!"UNRESOLVED {{s}}"
"""


def main():
    cand = candidates()
    known = manifest_names()
    absent = json.load(open(ROOT / "docs" / "docxref-absent.json"))
    names = sorted(n for n in cand if n not in known and n not in absent)

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as fh:
        fh.write(probe_source(names))
        probe = fh.name
    res = subprocess.run(["lake", "env", "lean", probe], cwd=ROOT,
                         capture_output=True, text=True)
    bad = re.findall(r"UNRESOLVED (\S+)", res.stdout + res.stderr)
    noise = [l for l in (res.stdout + res.stderr).splitlines()
             if l.strip() and "UNRESOLVED" not in l]
    if noise:
        print("probe did not run cleanly:")
        print("\n".join(noise[:20]))
        return 2
    if not bad:
        print(f"DOCSTRING XREF GUARD OK: {len(names)} backticked names resolve "
              f"({len(absent)} recorded as deliberately absent)")
        return 0
    print(f"{len(bad)} backticked name(s) resolve to nothing:\n")
    for b in sorted(bad):
        print(f"  {b}")
        for loc in cand.get(b, []):
            print(f"      {loc}")
    print("\nIf a name is mentioned in order to say it does NOT exist, record")
    print("it in docs/docxref-absent.json with the reason. Otherwise the")
    print("declaration is missing -- and if the docstring is frozen, the fix")
    print("is to write the declaration, not to edit the file.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
