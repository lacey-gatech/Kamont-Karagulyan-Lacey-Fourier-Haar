# Handoff — Phases 1-6 sealed (2026-12-12)

Read AGENTS.md first. This file supersedes HANDOFF-PHASE5-2026-12-12.md. The
"Key interfaces" and "Seal procedure" sections of HANDOFF-NEXT-ORCHESTRATOR.md
are still valid.

## State

- **Phases 1-4** (Lemma 2.3, (pointd), `∑ ΔH_𝐧 = I`, P1, T2, C-smooth, T1, (sharpLP)): sealed, see AGENTS.md.
- **Phase 5**: approved by the author ("Approve and freeze") and sealed on 2026-12-12: **Theorem T3**
  (tex:734-741), the two resolutions of the identity on `𝕋^d` (tex:726-732), the Haar block formula
  (tex:728-731), Lemmas `haarshift`, `down`, `up` (tex:827-833, 881-884, 900-906), with twelve definitions.
  Statements and rulings R29-R35: PROPOSAL-PHASE5-2026-12-12.md (sha256 of its Lean block:
  `25f6ec3d558311b47e29cf45a0f340ce8ef66e20b3efd717709d5633241c6808`). Proof plan:
  BLUEPRINT-PHASE5-2026-12-12.md. Seal audit: SEAL-AUDIT-PHASE5-2026-12-12.md, PASS WITH FINDINGS
  (comments and records only; applied, except F9 and F10, which need no action).
- The proof of T3 is not the paper's: it goes from T1 by transference between `𝕋^d` and `ℝ^d`
  (`TransferenceToTorus`, `TransferenceToLine`, `TorusMaximal`). Lemma `up` follows from T3 and `haarshift`.
- Not formalized in Section 5: the remarks (tex:956-977, 1008-1012), and the shift lemmas for `d > 1`, which the
  text only sketches (the paper states them for `d = 1`).
- **No external input anywhere**, no `sorry`, no custom axioms.
- Nothing is committed to git.

Checked after the seal: the 19 declarations are byte for byte the approved text, and in Lean they agree with
it up to unfolding of instances; from-scratch rebuild in a separate copy (6802 jobs, 141 project modules,
Mathlib's downloaded artifacts reused), warnings only the two unused `hh` in `FarFieldBounds.lean`; five
guards; axiom scan of all 2236 project constants; `leanchecker` replay of the 43 modules of Phase 5 (by the
seal auditor). After the rebuild and the replay, comments (not statements or proofs) changed in ten library
modules; the full build, the guards, the axiom scan and the replay of these ten modules were
repeated in this checkout.

Dependency graph of Phases 1-5: reviewed in GLOBAL-REVIEW-PHASE5-2026-12-12.md and the slice reviews named there; the present
graph is described under Phase 6.

## Phase 6 (Section 6: Theorems T4, T5, T8, tex:248-255 and 1014-1195): sealed

Approved by the author ("Approve and freeze") and sealed on 2026-12-12: Theorem **T4** (tex:248-255), **T5**
(tex:1072-1077), **T8** (tex:1028-1033), Lemma `ell2smooth` (tex:1060-1062), with four definitions.

- Statements and rulings R36-R42: PROPOSAL-PHASE6-2026-12-12.md (sha256 of its Lean
  block: `707cd608120a310917d27ce317480e404e407ec58acc6f9471ee96146a1cf6b5`). Statement audit:
  AUDIT-PHASE6-2026-12-12.md. Seal audit: SEAL-AUDIT-PHASE6-2026-12-12.md, PASS WITH
  FINDINGS (comments and records only; applied, except F5 and F6, which need no action).
- Proof plan: BLUEPRINT-PHASE6-2026-12-12.md, refereed in BLUEPRINT-REVIEW-PHASE6-2026-12-12.md (PASS WITH FINDINGS, applied).
- No result that Section 6 cites is used. Modules: `MartingaleDifference`, `MartingaleMaximal`, `SmoothSpace`, `SmoothMartingale`,
  `SmoothMartingaleLarge`, `MartingaleSquareFunction`, `MultiMartingale`, `ProductFiltration`, `ProductMartingale` (T5, T8),
  `HaarMartingale`, `LogUpperBound`, `RademacherExample`, `LogBound` (T4).
- T5 and T8 hold for every filtration; σ-finiteness is not assumed (R36). T4 does not follow from T8 as printed if `d ≥ 2`
  (R41, SOURCE-FINDINGS.md row 15); the proof uses the form for finite boxes in `MultiMartingale`.
- Not formalized in Section 6: the facts quoted from the literature (tex:1051-1059, 1147-1152), the two remarks (tex:1035-1044, 1198-1204),
  and the periodic version of T4, which the paper mentions (tex:1021) but does not state (R39).

Checked after the seal: the eight declarations are byte for byte the approved text, and in Lean they agree with it (the definitions
by `rfl`, each approved theorem statement is proved by the frozen theorem);
from-scratch rebuild in a separate copy (6938 jobs, Mathlib's downloaded artifacts reused), warnings only the two unused `hh` in
`FarFieldBounds.lean`; five guards; axiom scan of all 2705 project constants; `leanchecker` replay of the 25 new or changed modules, by the
director and again by the seal auditor. After that, comments (not statements or proofs) changed in six library modules; the full
build, the guards, the axiom scan and the replay of these six modules were repeated in this checkout.

Dependency graph: 191 nodes, 812 edges, 256 coverage items, all REVIEWED, no external leaf; reviews
GRAPH-SLICE-REVIEW-PHASE6A-2026-12-12.md, GRAPH-SLICE-REVIEW-PHASE6B-2026-12-12.md (both FAIL for wording only; all replacements
applied) and GLOBAL-REVIEW-PHASE6-2026-12-12.md (PASS). It covers the paper except the abstract, Section 1.1 and Section 7.

## Phase 7

Sealed on 2026-12-13; see HANDOFF-PHASE7-2026-12-13.md, which supersedes this file.

## Waiting for the author

1. **Stale wording inside pinned bytes**: the header comment, the title and the
   docstring of `Frozen/PointwiseLemma.lean` still say "unproved" and that no
   module may import it (lines 7-14, 22, 57-58). Correcting them changes
   `prefix_sha256`, the manifest hash and the DEPGRAPH.md header, but not the
   statement or its ABI hash.
2. **Three small departures in Phase 2 that no ruling names** (seal audit of Phase 2,
   F4): `ℝ^d` is `Fin d → ℝ` (since named by R13); (pointd) assumes `g`
   a.e.-measurable, where tex:489 names no class; `coordMaximalFunction` is defined for
   every real `q`.
3. Findings about the paper: SOURCE-FINDINGS.md, twenty-eight items.

## Scripts that must not be rerun

`docs/freeze-phase1-2026-12-12.py` rewrites the manifest with `DRAFT_SORRY`.

## Running things on this machine

The toolchain is not on PATH for the `claude` account. It is at
`<elan home>/toolchains/leanprover--lean4---v4.36.0/bin`; prefix
commands with `PATH=<that>:$PATH`, read-only. The skills are not installed at
`~/.claude/skills`; clone
<https://github.com/scottnarmstrong/LeanAutoformalizationSkills> and run
`skills/lean-orchestrator/scripts/check_frozen_anchors.py` from there. With 16 GB
of RAM, three concurrent Lean processes (`LEAN_NUM_THREADS=2`) worked well.
`leanchecker` on the root name itself crashes (exit 139, cause unknown); replay the
modules one by one.

```text
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED: 23 theorems, 43 definitions
```
