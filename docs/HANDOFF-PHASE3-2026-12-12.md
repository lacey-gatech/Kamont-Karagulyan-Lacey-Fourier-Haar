# Handoff — Phases 1 and 2 sealed, Phase 3 statements awaiting approval (2026-12-12)

> Superseded by HANDOFF-PHASE4-2026-12-12.md: Phase 3 was approved and sealed later the same day.

Read AGENTS.md first. This file supersedes HANDOFF-PHASE2-2026-12-12.md. The
"Key interfaces" and "Seal procedure" sections of HANDOFF-NEXT-ORCHESTRATOR.md
are still valid.

## State

- **Phase 1**: `transitionKernel_lintegral_le`, the kernel bound of Lemma 2.3
  (tex:405-411). SEAL-AUDIT-PHASE1-2026-12-12.md, PASS.
- **Phase 2**: approved by the author and sealed on 2026-12-12.
  `eNorm_transitionOperator_le`, the last claim of Lemma 2.3 (tex:411-413), and
  `tensorTransitionKernel_lintegral_le`, the bound (pointd) (tex:487-491).
  SEAL-AUDIT-PHASE2-2026-12-12.md, PASS WITH FINDINGS (records only).
- DEPGRAPH.md: 40 of 40 nodes reviewed and `PROVED`. Reviews:
  GRAPH-SLICE-REVIEW-PHASE2-2026-12-12.md, GLOBAL-REVIEW-PHASE2-2026-12-12.md.
- No `sorry` in the library and no custom axioms. Checked on a from-scratch
  rebuild of the 37 project modules in a separate copy (Mathlib's downloaded
  artifacts reused), by an axiom scan of every project constant, and by a
  `leanchecker` replay of each of the 36 modules below the root. (`leanchecker`
  on the root name itself crashes with exit 139. The cause is unknown; it is not
  the stack limit, and the root declares no constants.)
- Nothing is committed to git.
- The rebuild and replay counts above are from the seal of Phase 2. Phase 3 has
  since added seven modules.

## Phase 3

- **Statements**: PROPOSAL-PHASE3-2026-12-12.md, 15 declarations and rulings
  R13-R22. Audit: AUDIT-PHASE3-2026-12-12.md, all findings applied. **Not approved,
  not frozen, not in the library.**
- **Proof plan**: BLUEPRINT-PHASE3-2026-12-12.md with the repairs of
  BLUEPRINT-REVIEW-PHASE3-2026-12-12.md (read both; section 6 of the review replaces
  the reduction to finite arrays). No external input is needed.
- **Proved groundwork, dimension one, nothing frozen**: `MaximalTheorem`,
  `PositiveKernel`, `TransitionVectorBound`, `DyadicAverage`, `TwoPointInequality`,
  `HaarSquareFunction`, `HaarLittlewoodPaley`. All are imported by the root. Checked
  2026-12-12: each target re-proved from a separately pinned statement, root build,
  all guards, axiom scan (580 constants in 44 modules, only the three standard
  axioms), `leanchecker` replay of the seven new modules. These were incremental
  builds; there was no from-scratch rebuild after they landed.
- **Left, after approval**: freeze; extend DEPGRAPH.md to tex:470-667 (the
  groundwork modules are not in the graph yet); blueprint section 5 (passage to
  `ℝ^d` one variable at a time), section 6 (P1, T2), section 7 (C-smooth); seal.

## Waiting for the author

1. **Stale wording inside pinned bytes**: the header comment, the title and the
   docstring of `Frozen/PointwiseLemma.lean` still say "unproved" and that no
   module may import it (lines 7-14, 22, 57-58). Correcting them changes
   `prefix_sha256`, the manifest hash and the DEPGRAPH.md header, but not the
   statement or its ABI hash.
2. **Three small departures in Phase 2 that no ruling names** (seal audit, F4):
   `ℝ^d` is `Fin d → ℝ`; (pointd) assumes `g` a.e.-measurable, where tex:489
   names no class; `coordMaximalFunction` is defined for every real `q`.
3. Findings about the paper: SOURCE-FINDINGS.md.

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

```text
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED: 3 theorems, 11 definitions
```
