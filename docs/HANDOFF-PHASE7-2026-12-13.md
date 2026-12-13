# Handoff — all seven phases sealed (2026-12-13)

Read AGENTS.md first. This file supersedes HANDOFF-PHASE6-2026-12-12.md, whose sections on
Phases 1-6 are still valid. The "Key interfaces" and "Seal procedure" sections of
HANDOFF-NEXT-ORCHESTRATOR.md are still valid too.

## State

Every theorem, proposition, lemma and corollary that the paper states and proves is frozen and sealed: 25
theorems and 49 definitions. There is no `sorry`, no custom axiom and no external input.

- **Phases 1-6** (Sections 2-6): see HANDOFF-PHASE6-2026-12-12.md and the tables in AGENTS.md.
- **Phase 7** (Section 7, tex:1207-1366): approved by the author ("Approve and freeze") and sealed on 2026-12-13:
  Corollary **C1** (tex:1298-1308) and Corollary **C2** (tex:1363-1366), with six definitions (Weyl, RC-, UC- and
  PC-multipliers, the shells `U_m`, the systems (r33)).
- Git: the state after Phase 7 is the first commit on `main`, made on 2026-12-13 at the author's request. Later commits
  and pushes need the author's explicit yes again. The remote `origin` is the private repository
  <https://github.com/lacey-gatech/Kamont-Karagulyan-Lacey-Fourier-Haar>.

## Phase 7

- Statements and rulings R43-R48: PROPOSAL-PHASE7-2026-12-12.md (sha256 of its Lean block:
  `397ceaa62fda39f87cfe638a806d6b9e3093b9deeb3b1fc330ad6306e96d008f`). Statement audit with recheck:
  AUDIT-PHASE7-2026-12-12.md, PASS WITH FINDINGS, all applied. Seal audit: SEAL-AUDIT-PHASE7-2026-12-13.md, PASS WITH
  FINDINGS (comments and records only; applied, except F5, which needs no action).
- Proof plan: BLUEPRINT-PHASE7-2026-12-12.md. No result that Section 7 cites is used (Karagulyan's PC-multiplier theorem,
  Poleshchuk's theorem, Ul'yanov's Theorem OT1).
- Modules: `LogMaximalBound` (the property "(t8) for all finite sequences of distinct members"), `WeylMultiplier` (from it to C1's
  Weyl multiplier; PC ⟹ RC ⟹ Weyl), `UCMultiplier` (from it to C2), `ShellFiltration`, `ShellMaximal` (the sums of
  the `ΔH_𝐧` over the shells are martingale differences; their maximal inequality), `ShellPolynomials` ((t8), from T3), `WeylCorollaries`.
- (t8), tex:1310-1314, is not frozen (R48). It is the library theorem `exists_hasLogMaximalBound_shellPolynomials`.
- Not formalized in Section 7: the results of the literature that it quotes (tex:1217-1265), and the description of the partial sums over
  shells as conditional expectations and of the system `𝓓` (tex:1276-1296), which the proof does not need.
- T3 and `torusHaarBlock_ae_eq_sum_torusHaarFunction` now have a consumer; their waivers in seal-unconsumed.json were removed.

Checked after the seal: the eight declarations are byte for byte the approved text, and in Lean they agree with it (the definitions
are equal to the approved ones, each approved theorem statement is proved by the frozen theorem); from-scratch rebuild in a separate copy
(6978 jobs, Mathlib's downloaded artifacts reused), warnings only the two unused `hh` in `FarFieldBounds.lean`; five guards; axiom
scan of all 2969 project constants; `leanchecker` replay of the 17 new or changed modules, by the
director and again by the seal auditor. After that, comments (not statements or proofs) changed in `ShellMaximal` and `UCMultiplier`; the full
build, the guards, the axiom scan and the replay of these two modules and of `ShellPolynomials` and `WeylCorollaries` were repeated in this checkout.

Dependency graph: 215 nodes, 879 edges, 315 coverage items, all REVIEWED, no external leaf; reviews
GRAPH-SLICE-REVIEW-PHASE7A-2026-12-13.md, GRAPH-SLICE-REVIEW-PHASE7B-2026-12-13.md (both FAIL for wording only; all replacements
applied) and GLOBAL-REVIEW-PHASE7-2026-12-13.md (PASS). It covers the whole mathematical text, tex:131-1366. The director read the
lines that the global reviewer wrote.

## Waiting for the author

1. **Stale wording inside pinned bytes**: the header comment, the title and the
   docstring of `Frozen/PointwiseLemma.lean` still say "unproved" and that no
   module may import it (lines 7-14, 22, 57-58). Correcting them changes
   `prefix_sha256`, the manifest hash and the DEPGRAPH.md header, but not the
   statement or its ABI hash.
   The same holds for the name "Lemma 2.3" in that file and in `Frozen/TransitionOperatorBound.lean`: the PDF prints
   Lemma 2.1 (table of printed numbers in SOURCE.md).
2. **Three small departures in Phase 2 that no ruling names** (seal audit of Phase 2,
   F4): `ℝ^d` is `Fin d → ℝ` (since named by R13); (pointd) assumes `g`
   a.e.-measurable, where tex:489 names no class; `coordMaximalFunction` is defined for
   every real `q`.
3. Findings about the paper: SOURCE-FINDINGS.md, twenty-nine items. Eighteen were corrected in the TeX file on 2026-12-13,
   line for line (see SOURCE.md, "The corrected version"); the authors should read these corrections. Of the other eleven, the ones
   to look at first are rows 24 (a step of the proof of C1 that rests on [Kar1]) and 29 (Remark `dimd` is incomplete for `d > 1`).

## Scripts that must not be rerun

`docs/freeze-phase1-2026-12-12.py` rewrites the manifest with `DRAFT_SORRY`.

## Running things on this machine

See the section of the same name in HANDOFF-PHASE6-2026-12-12.md.

On 2026-12-13 the author asked to remove this machine's folder paths from the records. In 27 files of `docs/` they
are now `<scratch>` (the temporary folder of the session that wrote the report), `<elan home>` (the elan folder of the
other local account, which holds the Lean toolchain) and `<other account's home>`. Nothing else in those files changed.
Other reports quote the earlier sha256 of 9 of them:

| File in `docs/` | sha256 as quoted | sha256 now |
|---|---|---|
| GLOBAL-REVIEW-PHASE6-2026-12-12.md | `bb7dd27aeea0…` | `17df3c9d5b16…` |
| GRAPH-SLICE-REVIEW-PHASE4-2026-12-12.md | `34a6c4d4faf3…` | `a76257a732bc…` |
| GRAPH-SLICE-REVIEW-PHASE5A-2026-12-12.md | `67862a324a5c…` | `6b3d0e3cb869…` |
| GRAPH-SLICE-REVIEW-PHASE5B-2026-12-12.md | `389019061420…` | `d9520ab2824e…` |
| GRAPH-SLICE-REVIEW-PHASE6A-2026-12-12.md | `d70a4e4ee67b…` | `880a7f3f0a0f…` |
| GRAPH-SLICE-REVIEW-PHASE6B-2026-12-12.md | `9a4fcaccff07…` | `3b8d2f4189b3…` |
| GRAPH-SLICE-REVIEW-PHASE7A-2026-12-13.md | `172f4d0ffdf5…` | `0e110b55e1c8…` |
| GRAPH-SLICE-REVIEW-PHASE7B-2026-12-13.md | `ac5eb7ffeadc…` | `5910facc2dbd…` |
| SEAL-AUDIT-PHASE7-2026-12-13.md | `18109881e227…` | `3af83ed2a1f9…` |

```text
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED: 25 theorems, 49 definitions
```
