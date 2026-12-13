> **SUPERSEDED 2026-12-12.** Phase 2 is sealed. Current state:
> [HANDOFF-PHASE3-2026-12-12.md](HANDOFF-PHASE3-2026-12-12.md).

# Handoff — Phase 1 sealed, Phase 2 awaiting the author (2026-12-12)

Read AGENTS.md first. This file supersedes HANDOFF-NEXT-ORCHESTRATOR.md, whose
"Key interfaces" and "Seal procedure" sections are still valid.

## State

- **Phase 1 is complete.** `FourierHaarMultipliers.transitionKernel_lintegral_le`,
  the kernel bound of Lemma 2.3 (tex:405-414), is `SEALED`. Seal audit:
  SEAL-AUDIT-PHASE1-2026-12-12.md, PASS. DEPGRAPH.md: 25 of 25 nodes `PROVED`.
- No `sorry` in the library, no custom axioms. Checked on a from-scratch rebuild
  of the project modules in a separate copy, with Mathlib's downloaded artifacts
  reused: axiom scan of every project constant, and a `leanchecker` replay of
  each of the 21 modules below the root. (`leanchecker` on the root name itself
  crashes with exit 139, undiagnosed; the root declares nothing.)
- **The "In particular" sentence of Lemma 2.3 (tex:411-412) is not proved yet.**
  It is item 8 of the Phase 2 batch.
- Nothing is committed to git.

Modules added on 2026-12-12: `DecayIntegral`, `KernelGridBound`, `GridCounting`,
`Internal/PointwiseNeg`, `Internal/PointwiseFar`, `Internal/PointwiseNear`,
`Internal/PointwiseLemma`.

## Waiting for the author

1. **Phase 2 freeze batch**: PROPOSAL-PHASE2-2026-12-12.md (7 definitions, 2
   theorems, rulings R6-R12), audited in AUDIT-PHASE2-2026-12-12.md, PASS. (The
   audited hash there predates one edit: the wording of R12 the auditor itself
   suggested as F8. The Lean block is unchanged.) No
   Phase 2 declaration may enter the library before approval.
2. **Stale wording inside pinned bytes**: the header comment, the title and the
   docstring of `Frozen/PointwiseLemma.lean` still say "unproved" (lines 7-10,
   22, 57-58). Correcting them changes `prefix_sha256`, the manifest hash and
   the DEPGRAPH.md header, but not the statement or its ABI hash.
3. Findings about the paper: SOURCE-FINDINGS.md.

## After approval of Phase 2

- Freeze the nine declarations, one per file. In the same manifest change, move
  the `split_policy` of `pointwise_lemma_v1` to `INDEPENDENT_BY_AUTHOR` (R11);
  the checker rejects a lone entry in that mode. Then run
  `scripts/proof_depgraph.py` after refreshing the manifest hash in DEPGRAPH.md.
- Do not rerun `docs/freeze-phase1-2026-12-12.py`: it rewrites the manifest with
  `DRAFT_SORRY`.
- Extend the dependency graph: (repn) as its own node (R12), the operator bound,
  the `ℝ≥0∞`-valued form of Lemma 2.3, measurability of the inner maximal
  function, and (pointd).
- Complete scratch proofs of items 8 and 9 and of (repn), written by the Phase 2
  auditor, are in `docs/phase2-scratch-proofs/*.lean.txt`. They compiled on
  2026-12-12 but are not library code: they need splitting into modules, narrow
  imports, style, and a fresh auditor, because their author audited the
  statements.

## Phase 3 and later

Phase 3 onward consumes classical results the paper cites without proof (list in
SOURCE.md). Each must be stated as its own quarantined `DRAFT_SORRY` anchor, and
T1-T5, T8 cannot be called proved until those are proved too. The first two are
Haar Littlewood-Paley (tex:396-400) and Fefferman-Stein (tex:387-394); state the
second for `ℝ≥0∞`-valued functions, since `M_q^S` iterates it.

## Running things on this machine

The toolchain is not on PATH for the `claude` account. It is at
`<elan home>/toolchains/leanprover--lean4---v4.36.0/bin`; prefix
commands with `PATH=<that>:$PATH`, read-only. The skills are not installed at
`~/.claude/skills`; clone
<https://github.com/scottnarmstrong/LeanAutoformalizationSkills> and run
`skills/lean-orchestrator/scripts/check_frozen_anchors.py` from there. With 16 GB
of RAM, three concurrent Lean processes (`LEAN_NUM_THREADS=2`) worked well for
six workers.

```text
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 1 — FourierHaarMultipliers.transitionKernel_lintegral_le
```
