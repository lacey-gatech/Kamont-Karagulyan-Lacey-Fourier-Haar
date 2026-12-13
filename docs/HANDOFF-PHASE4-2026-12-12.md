# Handoff — Phases 1-3 sealed, Phase 4 started (2026-12-12)

**Superseded by HANDOFF-PHASE5-2026-12-12.md.** Phase 4 was approved and sealed later the same
day; what follows is the state before that.

Read AGENTS.md first. This file supersedes HANDOFF-PHASE3-2026-12-12.md. The
"Key interfaces" and "Seal procedure" sections of HANDOFF-NEXT-ORCHESTRATOR.md
are still valid.

## State

- **Phases 1 and 2**: Lemma 2.3 (tex:405-414) and (pointd) (tex:487-491), sealed.
- **Phase 3**: approved by the author ("Approve and prove") and sealed on
  2026-12-12: `∑ ΔH_𝐧 = I` (tex:211-214), Proposition P1 (tex:523-535), both parts of
  Theorem T2 (tex:571-585), Corollary C-smooth (tex:646-657), with eleven
  definitions. Statements and rulings R13-R22: PROPOSAL-PHASE3-2026-12-12.md.
  SEAL-AUDIT-PHASE3-2026-12-12.md, PASS WITH FINDINGS (records and comments only; applied).
- **No external input anywhere**, no `sorry`, no custom axioms. Checked: from-scratch
  rebuild in a separate copy (Mathlib's downloaded artifacts reused), axiom scan of all
  1129 project constants, `leanchecker` replay of the 75 modules below the root, the five
  guards. After the audit, docstrings of seven modules were corrected; those were
  rebuilt incrementally and replayed again.
- DEPGRAPH.md covers tex:263-667: 91 nodes, all `PROVED`. Reviews:
  GRAPH-SLICE-REVIEW-PHASE3-2026-12-12.md, GLOBAL-REVIEW-PHASE3-2026-12-12.md,
  GRAPH-THIRD-READING-PHASE3-2026-12-12.md; every record is `REVIEWED`.
- Nothing is committed to git.

## Phase 4 (Theorem T1, tex:221-232, proof tex:670-711)

Plan: BLUEPRINT-PHASE4-2026-12-12.md. No external input: the Littlewood-Paley
inequality that the paper cites (tex:699-704) is proved, from Corollary C-smooth's
ingredients and a Marcinkiewicz-Zygmund lemma. Operators are tracked by their
Fourier symbols (`HasSymbol`).

**Proved, in the library and imported by the root** (ordinary theorems, not frozen):
`MarcinkiewiczZygmund`, `SmoothMultiplierKernel`, `FourierSymbol`, `SymbolPairing`,
`SymbolOperations`, `OrthantProjection`, `SharpBlocks`, `SharpTransference`. The last one has T1
in terms of symbols, `maximalSum_sharpBlock_equiv`, and (sharpLP),
`squareFunction_sharpBlock_equiv`. Checked: from-scratch rebuild in a separate copy, five
guards, axiom scan (1406 constants, 84 modules), `leanchecker` replay of the eight modules.

**Waiting for the author's approval:** PROPOSAL-PHASE4-2026-12-12.md, five definitions and four
theorems, rulings R23-R28. Audit: AUDIT-PHASE4-2026-12-12.md, findings applied. **Nothing of
Phase 4 is frozen. Freezing needs the author's approval of the exact text.** The four theorems
are proved with the proposed wording in `docs/phase4-prepared/`.

After approval: freeze the definitions and theorems (one declaration per file), move the
proofs to `Internal/`, add the manifest entries, seal, extend DEPGRAPH.md to tex:182-232 and
tex:668-711 with independent review, have the seal audited, delete `docs/phase4-prepared/`.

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
3. Findings about the paper: SOURCE-FINDINGS.md, eight items.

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
SEALED: 8 theorems, 22 definitions
```
