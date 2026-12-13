# Handoff — Phases 1-4 sealed (2026-12-12)

**Superseded by HANDOFF-PHASE6-2026-12-12.md.** Phase 5 was approved and sealed later the same
day; what follows is the state before that.

Read AGENTS.md first. This file supersedes HANDOFF-PHASE4-2026-12-12.md. The
"Key interfaces" and "Seal procedure" sections of HANDOFF-NEXT-ORCHESTRATOR.md
are still valid.

## State

- **Phases 1-3** (Lemma 2.3, (pointd), `∑ ΔH_𝐧 = I`, P1, T2, C-smooth): sealed, see AGENTS.md.
- **Phase 4**: approved by the author ("Approve and seal") and sealed on 2026-12-12:
  **Theorem T1** (tex:221-232), (sharpLP) (tex:699-704), existence and uniqueness of the
  operators `𝒯_𝐧` on `L^p` (tex:204-214), `ΔH_𝐧` as the projection onto the Haar block
  (tex:201-202), with five definitions. Statements and rulings R23-R28:
  PROPOSAL-PHASE4-2026-12-12.md (sha256 of its Lean block:
  `1d86c9a0e73da31678b58f3553c6114d8d5ac3642fd51a401add3d3eb6e60091`). Proof plan:
  BLUEPRINT-PHASE4-2026-12-12.md. Seal audit: SEAL-AUDIT-PHASE4-2026-12-12.md, PASS WITH
  FINDINGS (comments and records only; applied).
- The four theorems are short consequences, through `isBlockMultiplier_iff_hasSymbol`
  (`BlockMultiplier.lean`), of statements about operators with a given Fourier symbol
  (`SharpTransference.lean`). Only the Haar block expansion has its whole proof in its
  provider.
- **No external input anywhere**, no `sorry`, no custom axioms.
- Nothing is committed to git.

Checked after the seal: the nine declarations are byte for byte the approved text, and in Lean
they agree with it up to unfolding of instances; from-scratch rebuild in a separate copy
(6706 jobs, 98 project modules, Mathlib's downloaded artifacts reused), warnings only the two
unused `hh` in `FarFieldBounds.lean`; five guards; axiom scan of all 1468 project constants;
`leanchecker` replay of the 14 modules added with the seal (the others were replayed before).
After that rebuild, comments (not statements or proofs) changed in `SharpTransference`,
`OrthantProjection`, `SmoothMultiplierKernel` and `MarcinkiewiczZygmund`; the full build, the
guards, the axiom scan and the replay of these four modules were repeated in this checkout.

Dependency graph: 119 nodes, 468 edges, 141 coverage items, all REVIEWED, no external leaf;
reviews GRAPH-SLICE-REVIEW-PHASE4-2026-12-12.md and GLOBAL-REVIEW-PHASE4-2026-12-12.md (PASS).
The one sentence that the global reviewer rewrote (NOTE of `s-dilation-shift`) was read by the
director, not by another independent agent.

## Phase 5 (Theorem T3, the periodic case, tex:713-1006): proved, not frozen

Statements: PROPOSAL-PHASE5-2026-12-12.md, 12 definitions and 7 theorems (T3, the two resolutions of the
identity, the Haar block formula on `𝕋^d`, Lemmas `haarshift`, `down`, `up`), rulings R29-R35. **Waiting for
the author's approval; nothing of Phase 5 is frozen or sealed.** Independent statement audit:
AUDIT-PHASE5-2026-12-12.md (PASS WITH FINDINGS, all applied; recheck PASS).

All seven theorems are proved with the proposed wording, without `sorry`, with the three standard axioms.
The proof is not the paper's: T3 is deduced from T1 by transference between `𝕋^d` and `ℝ^d`
(BLUEPRINT-PHASE5-2026-12-12.md, refereed in BLUEPRINT-REVIEW-PHASE5-2026-12-12.md). No citation is used.
The modules, what remains for the freeze, and the prepared proofs are in phase5-prepared/README.md.

After approval: freeze and seal, seal audit, extension of DEPGRAPH.md and DEPGRAPH_COVERAGE.md to
tex:713-1006 with its reviews, AGENTS.md.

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
3. Findings about the paper: SOURCE-FINDINGS.md, twelve items.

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
SEALED: 12 theorems, 27 definitions
```
