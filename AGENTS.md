# FourierHaarMultipliers

Lean 4 formalization of *On maximal Fourier multipliers over dyadic blocks*
(Kamont–Karagulyan–Lacey). The pinned source, its sha256, the statement
inventory with tex-line pins, and the section-to-module map are in
[docs/SOURCE.md](docs/SOURCE.md). Read that file before touching any
declaration. The phase plan and carrier decisions are in
[docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

The goal is to prove **the theorems the source actually states**. A green
build checks a formal statement; it does not check that the statement is the
right one.

> **Resuming the campaign?** All seven phases are sealed: Phases 1-6 (Sections 2-6 of the paper: Lemma
> 2.3, (pointd), Proposition P1, Theorem T2, Corollary C-smooth, Theorem T1, Theorem T3,
> Lemmas `haarshift`, `down`, `up`, Theorems T4, T5, T8 and Lemma `ell2smooth`) on 2026-12-12, Phase 7
> (Section 7: Corollaries C1 and C2) on 2026-12-13. The current state and what is open are in
> [docs/HANDOFF-PHASE7-2026-12-13.md](docs/HANDOFF-PHASE7-2026-12-13.md).
> Start there after this file.

## Toolchain and build policy

- Toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`);
  Mathlib is pinned in `lakefile.toml` at `v4.36.0` and recorded in
  `lake-manifest.json`. Do not change either without explicit authorization.
- Every regular `.lean` file is a Lean **module** (`module` header after the
  copyright comment; `public import` for interface imports, plain `import`
  for proof-only imports; API in a `public section`). Frozen and
  source-facing definitions are `@[expose]`d.
- Validate the narrowest target covering the edit, e.g.
  `lake build FourierHaarMultipliers.MaximalFunction`. Reserve a bare
  `lake build` for integration.
- If Mathlib artifacts are missing, run `lake exe cache get`. Never delete
  dependency `.olean`, trace, hash, IR, or object files as an invalidation
  shortcut, and do not run `lake clean` or `lake update` without
  authorization.
- Report project compilation separately from dependency compilation in any
  performance or build report.

## Statements

- Source-facing declarations go one per file under
  `FourierHaarMultipliers/Frozen/` and are pinned in
  `docs/frozen-anchors.json` (file hash, source range, declaration closure),
  following the discipline of the sibling repository
  `~/Formalizations/PrimeSparseDec2026` (see its AGENTS.md for the full
  rationale and failure history; its rules apply here unchanged).
- Before any declaration is frozen: pin its source region, elaborate the
  complete proposed command, obtain an independent statement audit of every
  binder, implicit argument, carrier, constant dependency, and conclusion
  against the source, and get the author's approval of the exact command.
- Re-derive every `tex:` pin from the source, not from memory, and quote the
  draft's Lean from the file rather than retyping it — in audit briefs and
  proposal documents as well as docstrings.
- A frozen **theorem** anchor states every hypothesis to the right of the
  colon, not as signature binders; the provider under `Internal/` carries the
  binders. A `SEALED` body is a trivial assembly of its provider.
- Changing a frozen statement requires renewed author approval, a versioned
  successor, and renewed audits. Never weaken a frozen statement to make a
  proof close. Never move a proof obligation into a hypothesis.
- External classical inputs the source cites (the list is in
  docs/SOURCE.md) are drafts like any other: quarantined `DRAFT_SORRY`
  anchors, counted among the `sorry`s; nothing resting on one may be claimed
  proved or `SEALED`.
- No custom axioms. Audit public declarations with `#print axioms` from an
  untracked probe file, not from a compiled source file.
- Guard runs (once anchors exist):

  ```
  python3 <skills>/lean-orchestrator/scripts/check_frozen_anchors.py \
      --root . --manifest docs/frozen-anchors.json
  ```

  (`<skills>` is the `skills` folder of your clone of LeanAutoformalizationSkills; it
  is not installed under `~/.claude/skills` on every account),
  plus `scripts/frozen_seal_integrity.py` (root-reachable, no draft beneath a
  seal, consumed or waived in `docs/seal-unconsumed.json`) and the other guards
  in `scripts/`.

## Drafts

A draft theorem carries at most one explicitly authorized `by sorry`, is
marked `DRAFT_SORRY` in the manifest, and is quarantined: the root module
does not import it, and no module outside the manifest allowlist may import
it or name its export. Definitions never have placeholder bodies.

There are currently none.

`transitionKernel_lintegral_le` (the kernel bound of Lemma 2.3 `pointwise`,
tex:405-414) is `SEALED` at `FourierHaarMultipliers/Frozen/PointwiseLemma.lean`,
provider `FourierHaarMultipliers/Internal/PointwiseLemma.lean`. Sealed
2026-12-12, audited in docs/SEAL-AUDIT-PHASE1-2026-12-12.md. The header comment
and docstring of that file still say "unproved": they are pinned bytes, written
before the seal, and changing them needs the author's approval. The "In
particular" sentence of Lemma 2.3 (tex:411-413) is a separate anchor:

`eNorm_transitionOperator_le` (tex:411-413) and
`tensorTransitionKernel_lintegral_le` ((pointd), tex:487-491) are `SEALED` at
`Frozen/TransitionOperatorBound.lean` and `Frozen/TensorPointwiseLemma.lean`,
providers of the same file names under `Internal/`. Sealed 2026-12-12, audited in
docs/SEAL-AUDIT-PHASE2-2026-12-12.md. (repn), tex:301-309, is the ordinary
theorem `transitionOperator_eq_integral` in `KernelRepresentation.lean`.

Phase 3, sealed 2026-12-12, audited in docs/SEAL-AUDIT-PHASE3-2026-12-12.md; each
has its provider under the same file name in `Internal/`:

| Theorem | Source | File in `Frozen/` |
|---|---|---|
| `hasSum_haarBlock` (`∑ ΔH_𝐧 = I` in `L^p`) | tex:211-214 | `HaarResolution.lean` |
| `exists_haarBlock_sum_decay` (Proposition P1) | tex:523-535 | `HaarBlockDecay.lean` |
| `maximalSum_le_haar` (Theorem T2, first part) | tex:571-579 | `TransferenceForward.lean` |
| `haar_le_maximalSum` (Theorem T2, second part) | tex:580-585 | `TransferenceReverse.lean` |
| `exists_isSubordinate_tensorKernelOperator` (Corollary C-smooth) | tex:646-657 | `KernelSubordination.lean` |

Phase 4, sealed 2026-12-12, audited in docs/SEAL-AUDIT-PHASE4-2026-12-12.md, with
providers as in Phase 3:

| Theorem | Source | File in `Frozen/` |
|---|---|---|
| `haarBlock_ae_eq_tsum_haarFunction` (`ΔH_𝐧` is the projection onto the Haar block) | tex:201-202 | `HaarBlockExpansion.lean` |
| `exists_unique_blockMultiplier` (the operators `𝒯_𝐧` on `L^p`) | tex:204-214 | `BlockMultiplierExistence.lean` |
| `blockMultiplier_squareFunction_equiv` ((sharpLP)) | tex:699-704 | `SharpLittlewoodPaley.lean` |
| `maximalSum_blockMultiplier_equiv_haar` (Theorem T1) | tex:221-232 | `MaximalEquivalence.lean` |

Phase 5, sealed 2026-12-12, audited in docs/SEAL-AUDIT-PHASE5-2026-12-12.md, with
providers as in Phase 3. The proof of T3 is not the one of the paper: it goes from T1
by transference between `𝕋^d` and `ℝ^d`.

| Theorem | Source | File in `Frozen/` |
|---|---|---|
| `torusBlock_resolution` (the `𝒯_𝐧` on `𝕋^d`) | tex:726-732 | `TorusBlockResolution.lean` |
| `torusHaarBlock_resolution` (the `ΔH_𝐧` on `𝕋^d`) | tex:728-732 | `TorusHaarBlockResolution.lean` |
| `torusHaarBlock_ae_eq_sum_torusHaarFunction` | tex:728-731 | `TorusHaarBlockExpansion.lean` |
| `torusMaximalSum_torusBlock_equiv_haar` (Theorem T3) | tex:734-741 | `TorusMaximalEquivalence.lean` |
| `torusMaximalSum_haar_shiftArray_le` (Lemma `haarshift`) | tex:827-833 | `TorusHaarShift.lean` |
| `torusMaximalSum_shiftArray_le_add_two` (Lemma `down`) | tex:881-884 | `TorusShiftDown.lean` |
| `torusMaximalSum_shiftArray_neg_le` (Lemma `up`) | tex:900-906 | `TorusShiftUp.lean` |

Phase 6, sealed 2026-12-12, audited in docs/SEAL-AUDIT-PHASE6-2026-12-12.md, with
providers as in Phase 3. No result that Section 6 cites is used. T4 does not go through T8
as printed (ruling R41), but through the more general `exists_multiMartingale_maximal_le`.

| Theorem | Source | File in `Frozen/` |
|---|---|---|
| `isSmoothSpace_lp_two` (Lemma `ell2smooth`) | tex:1060-1062 | `SmoothSpaceLpTwo.lean` |
| `exists_productSystem_smooth_le` (Theorem T5) | tex:1072-1077 | `ProductSystemSmooth.lean` |
| `exists_productSystem_maximal_le` (Theorem T8) | tex:1028-1033 | `ProductSystemMaximal.lean` |
| `maximalSum_boundedArrays_equiv_log` (Theorem T4) | tex:248-255 | `LogarithmicBound.lean` |

Phase 7, sealed 2026-12-13, audited in docs/SEAL-AUDIT-PHASE7-2026-12-13.md, with
providers as in Phase 3. No result that Section 7 cites is used. Both corollaries come from
the maximal inequality (t8), the library theorem `exists_hasLogMaximalBound_shellPolynomials`,
which rests on T3.

| Theorem | Source | File in `Frozen/` |
|---|---|---|
| `isPCMultiplier_log_of_isShellPolynomialSystem` (Corollary C1) | tex:1298-1308 | `LogPCMultiplier.lean` |
| `isUCMultiplier_of_isShellPolynomialSystem` (Corollary C2) | tex:1363-1366 | `ShellUCMultiplier.lean` |

In total 25 theorem anchors and 49 definition anchors are `SEALED` and
root-reachable; docs/frozen-anchors.json is the list. The structures
`IsAdaptedKernelFamily` and `IsSubordinate` are pinned field by field in
`docs/frozen-structures.json`. Inside a provider, name a frozen theorem by its
full name `FourierHaarMultipliers.<name>`: the short name resolves to the
`Internal` copy there, and the seal guard rejects that.

## Conventions

- Mathlib naming, docstrings, and file organization (`lean-naming-style`).
- Narrow imports; a module imports what it uses.
- One module per source topic, per the map in `docs/SOURCE.md`.
- ≤ 1500-line files; `simp only` over bare `simp` in finished proofs.

## Delegated work

Give each worker a bounded task with disjoint write sets, the exact target
and source region, allowed dependencies, the validation command, and a stop
condition. A reviewer must be independent of the work being audited. One
owner holds frozen declarations and integration.

Installed skills: `lean-workflow` routes; see also
`lean-project-architecture`, `lean-search-discovery`, `lean-proof-patterns`,
`lean-statement-audit`, `lean-orchestrator`, `build-proof-dependency-graph`.
