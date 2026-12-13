# Seal audit — Lemma 2.3 `pointwise` (Phase 1), 2026-12-12

Independent, refute-first. The auditor wrote none of the object, orchestrated
none of it, and edited no repository file except this one.

## Object

- Export `FourierHaarMultipliers.transitionKernel_lintegral_le`, anchor
  `pointwise_lemma_v1`, file `FourierHaarMultipliers/Frozen/PointwiseLemma.lean`
  (sha256 `66284fb3f60f502ab0230622b431c68e45357e9e1ff5ba144a21d8eaf2052279`).
- Provider `FourierHaarMultipliers.Internal.transitionKernel_lintegral_le`,
  `FourierHaarMultipliers/Internal/PointwiseLemma.lean`
  (sha256 `73a5dce132bf577ea89700d35972062e69ec7b3a7a4e77ab1de029ba76d0ce2e`).
- Manifest `docs/frozen-anchors.json`
  (sha256 `7d6c6eb6ff893e71886996db8ce1e8673d65e8b4aa9f5b1318ead32c2d27d3fc`).
- Source `Fourier_Haar_Multiplers.tex`, sha256 recomputed:
  `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2` (matches the pin).
- Nothing is committed, so the object is the working tree. No file of the
  library, the manifest, `DEPGRAPH.md` or the waiver changed during the audit
  (frozen files, manifest and source by hash at start and end; the rest by
  modification time). Phase-2 documents under `docs/` did
  change while the audit ran; they are not part of the object.

Below, `LK` is `<scratch>/bin/lk` and
`W` is `<scratch>/workers/AUDS`. All
commands run from the repository root. Lean 4.36.0, commit 611c117b.

## 1. Frozen bytes — PASS

`python3 -I $W/bytes.py`:

- The pre-seal and present frozen files agree on every byte before and after
  the proof body. Both prefix and suffix hashes equal `prefix_sha256` and
  `suffix_sha256` in the manifest.
- The body went from `  by sorry` to
  `  by exact FourierHaarMultipliers.Internal.transitionKernel_lintegral_le`
  (1 line, 73 bytes; limits 3 and 240).
- The only manifest difference is `state`: `DRAFT_SORRY` -> `SEALED`.
- The pre-seal manifest handed to me hashes to `e3d16564...42ec7`, the value
  that `docs/GLOBAL-REVIEW-2026-12-12.md` recorded before the seal. So the
  "before" files are corroborated by an older record.
- The statement, from `theorem` to `:=`, is byte-identical in the Phase 1
  proposal, the frozen file and the provider. The four frozen definitions and
  the structure are also byte-identical to the proposal, and their file hashes
  and the closure hashes match the manifest.

Guards, all with exit code 0: `check_frozen_anchors.py`,
`frozen_abi.py --verify docs/frozen-anchors.json` (5 exports),
`frozen_structures.py`, `frozen_seal_integrity.py`, `docstring_xref.py`, and the
graph lint `proof_depgraph.py ... --require-reviewed --require-complete-coverage
--require-all-reachable --check`.

## 2. Statement against the source — PASS

| Binder | Bin | Source |
|---|---|---|
| `μ δ q : ℝ` (implicit) | TYPING | tex:265, 406 |
| `0 < μ`, `0 < δ` | SOURCE | tex:265 |
| `1 < q` | SOURCE | tex:406 |
| `2 * (q - 1) ≤ δ * q` | SOURCE | tex:406, `q'δ ≥ 2` with `q' = q/(q-1)` |
| `K` | TYPING | tex:266-268, R2 |
| `IsAdaptedKernelFamily μ δ K`, 6 fields | SOURCE | tex:266-275; `measurable` is (r37) as read in R3 |
| `g` | TYPING | tex:411, R2 |
| `AEMeasurable g` | SOURCE | the measurability part of `g ∈ L^q_loc`, tex:411, R4 |
| `n h : ℤ`, `x : ℝ` | SOURCE | tex:409 |

EXCESS: 0. `C` is bound after `(μ, δ, q)` and before `K, g, n, h, x`, as
tex:215-217 requires, with `C ≠ 0` and `C ≠ ⊤`. The exponent is
`-(min (δ/2) (min 1 ((q-1)/q))) * |h|`, which is `γ^{|h|}` for the `γ` of
tex:412-413. R1-R5 are respected.

This was tested, not only read. `$W/SourceForm.lean` transcribes the source
independently and derives it from the frozen export, with no `sorry` and the
three standard axioms:

- `src_iff`: K1)-K3) written from tex:271-274, required of `K` and of
  `(x,y) ↦ K(y,x)` for K4), is equivalent to `IsAdaptedKernelFamily`.
- `dyadic_unique`: `dyadicInterval n x` is the unique interval
  `[k2^{-n}, (k+1)2^{-n})` containing `x` (tex:289, R1).
- `Khn_eq`: `transitionKernel` equals the difference of mean values in the first
  line of (y19).
- `Mq_eq`: `maximalFunction` equals the supremum over bounded open intervals
  `I ∋ x` of `(|I|⁻¹ ∫_I |f|^q)^{1/q}` (r24).
- `lemma23`: under `q/(q-1)·δ ≥ 2`, with `γ = 2^{-min{δ/2,1,1/q'}}`, one has
  `0 < γ < 1` and a real `C > 0` such that for `g ∈ L^q_loc` with
  `M_q g(x) < ∞` the function `|K_{h,n}(x,·)||g|` is integrable and its
  Bochner integral is at most `C γ^{|h|} M_q g(x)`. This is (point) in the
  source's own terms.

The provider's type and the frozen type are the same `Expr` (`==`,
`$W/Axioms.lean`). The approved command, retyped as a theorem in a scratch
file, also elaborates to the same `Expr` (`$W/Diff.lean`).

The sentence "In particular `|T_{h,n}g| ≲ ...`" (tex:411-412) is outside this
anchor, as approved. The seal does not cover it, so Lemma 2.3 is not yet
formalized in full.

## 3. Proof — PASS

I read the provider, the six new modules, and the older modules they rest on
(`KernelEstimates`, `NearField`, `FarFieldBounds`, `ApproxIdentity`, `Annuli`,
`MaximalFunctionAPI`, `DyadicIntervalAPI`).

**Comparison with the source.**

| Step | Lean | Difference from the source |
|---|---|---|
| (y22), tex:360-373 | `norm_setIntegral_Ico_le_decay`, constant `2μ/δ` | `[a,b)` for `(a,b)`. Same three cases, same use of K3) in the first variable for `a < t < b`. |
| Endpoints, tex:374-375 | four `gridDist_le_abs_sub_dyadic*` lemmas | none |
| (y13), tex:374-379 | `norm_transitionKernel_le_gridDist`, `3μ/δ` | none |
| (y15a), tex:423-426 | `setLIntegral_nearField_transitionKernel_le`, `38μ` | proved for every `h`; `J_0` is padded to an open interval of length `19·2^{-n}` |
| (y15), tex:427-432 | `..._le_of_neg` | works on `J_0ᶜ` directly, without the annuli |
| (y7), tex:435-443 | `..._le_of_nonneg` | annuli indexed `J_{k+1} ∖ J_k`, `k ≥ 0`; uses `\|x-t\| ≥ 2^{k-n}` |
| `d_n` count, tex:448-452 | `setLIntegral_nearField_one_add_gridDist_rpow_neg_le`, `36/(ρ-1)` | instead of counting values at most 36 times, splits each of the 18 cells into two translated half-lines |
| (u56), tex:443-456 | `setLIntegral_nearField_transitionKernel_le_rpow` | Hölder is applied to the majorant (y13), not to `K_{h,n}`, which avoids measurability of `K_{h,n}` in `t`; holds for every `h` |
| Assembly, tex:433, 457 | provider | one constant, the sum of the four; splits `ℝ = J_0 ∪ J_0ᶜ` |

**What I looked for and did not find.**

- *Smuggled or undischarged premises.* The case lemmas assume only `0 < μ`,
  `0 < δ`, the sign of `h` where the source does, `1 < q`, `2(q-1) ≤ δq`, and
  the kernel structure. The provider supplies each one. In the Hölder step
  `ρ = δq'` satisfies `ρ ≥ 2 > 1`, derived from the hypothesis. All constants
  are chosen before `K, g, n, h, x`.
- *Junk values.* The Bochner integrals are of integrable functions wherever
  additivity or K3)/K4) is used: `integrable_fst` proves integrability on `ℝ`
  from K1), and `integrableOn_dyadicInterval` on intervals. Elsewhere only
  `‖∫f‖ ≤ ∫⁻‖f‖` is used. Every real denominator is proved positive. In
  `ℝ≥0∞`, `C` is neither `0` nor `⊤` and the power of `2` is a positive finite
  number, so `⊤·0` does not arise from the constant.
- *Shadowed notions, options, axioms.* A search of `FourierHaarMultipliers/`
  for `sorry`, `axiom`, `native_decide`, `set_option`, `opaque`, `unsafe`,
  `notation`, `macro`, `instance`, `attribute`, `local` and similar finds only
  the word `sorry` in the frozen file's header comment.
- *Conditional helpers posing as source results.* None.

**Not vacuous.** `$W/NonVac.lean` (no `sorry`, standard axioms) proves:

- `Kex_adapted : IsAdaptedKernelFamily 50 1 Kex`, where
  `Kex n x y = 2^n ψ(2^n(x-y))` and `ψ` is the tent at `1` minus the tent at `-1`.
- `Kex_transition`: `transitionKernel Kex (-1) 1 0 t = -1/4` for `t ∈ [0,1]`.
- `frozen_nontrivial`: for `q = 2`, `g = 1`, the frozen inequality has left side
  at least `1/4` and a finite right side.

**Kernel replay.**

- `$LK env leanchecker <module>` succeeds for each of the 21 modules below the
  root.
- `$LK env leanchecker FourierHaarMultipliers` crashes (exit 139, reproducible,
  no message). The root module declares nothing. I did not diagnose the crash.
- `$W/Replay.lean` is my own replay: all 171 project constants (154 theorems)
  are re-added by the kernel to an environment that imports only non-project
  modules. All are accepted, and a forged theorem body is rejected.

## 4. Dependency consumption — PASS, with finding F3

`$W/Edges.lean` (generated from `DEPGRAPH.md` by `$W/gen.py`) and
`$W/Axioms.lean` walk types and proof terms from the frozen theorem.

All 24 nodes are marked PROVED, and every `LEAN_REF` names an existing
declaration in the named file. I read all 24 statements against their
`SOURCE_CONCLUSION`. The nine requested nodes:

| Node | `LEAN_REF` declaration | Renders the conclusion | Root reaches it |
|---|---|---|---|
| e-y22 | `norm_setIntegral_Ico_le_decay` | yes | yes |
| s-grid-endpoints | `gridDist_le_abs_sub_dyadicLeft` | one endpoint of four; the other three are named in `LEAN_NOTE` | yes, all four |
| e-y13 | `norm_transitionKernel_le_gridDist` | yes | yes |
| s-dn-count | `setLIntegral_nearField_one_add_gridDist_rpow_neg_le` | yes, for every `ρ > 1` | yes |
| s-y15a | `setLIntegral_nearField_transitionKernel_le` | yes | yes |
| s-y15 | `setLIntegral_compl_nearField_transitionKernel_le_of_neg` | yes | yes |
| s-y7 | `setLIntegral_compl_nearField_transitionKernel_le_of_nonneg` | yes | yes |
| s-u56 | `setLIntegral_nearField_transitionKernel_le_rpow` | yes | yes |
| e-osc | `norm_transitionKernel_le_of_osc` | yes, in the form "`≤ C` whenever the oscillation is `≤ C`" | yes |

That `gridDist` is the minimum of `|t - j2^{-n}|`, attained, is not stated in
the library; I proved it in scratch (`gridDist_attained`).

Of the other 15, the root reaches 13 named declarations. The two exceptions are
s-annuli and e-u2 (finding F3).

## 5. Axioms — PASS

`$LK env lean $W/Axioms.lean`, importing the root module `FourierHaarMultipliers`:

```text
'FourierHaarMultipliers.transitionKernel_lintegral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

My own walk (43086 constants, none missing) finds the same three. The project
declares no axiom and no opaque constant.

## 6. Draft hygiene — PASS

- No `sorry` in any term: no project constant uses `sorryAx`
  (`$W/Consumers.lean`). The word remains in one comment (F1).
- `lk build --no-build FourierHaarMultipliers` reports every target up to date,
  so the compiled files match the sources. The frozen module and the provider
  are in the root's import closure.
- The waiver in `docs/seal-unconsumed.json` is accurate. No project constant
  uses the export, the two Phase-2 theorems it names are proposed and not
  frozen, and its source ranges are right.

### Stale prose

Pinned bytes are everything from byte 0 of the frozen file to the proof body,
including the header comment above the `FROZEN_ANCHOR_PREFIX_BEGIN` marker.

| Place | What is stale | Inside the frozen prefix |
|---|---|---|
| `Frozen/PointwiseLemma.lean:7-10` | "STATE: DRAFT_SORRY. This theorem is UNPROVED", body is `by sorry`, proof "to be developed", no module may import it | **yes** |
| `Frozen/PointwiseLemma.lean:22` | title "(frozen, unproved)" | **yes** |
| `Frozen/PointwiseLemma.lean:57-58` | theorem docstring "UNPROVED (`DRAFT_SORRY`). The proof will be developed in ..." | **yes** |
| `AGENTS.md:12-18` | pointer to the mid-campaign handoff and its remaining briefs | no |
| `AGENTS.md:73-75` | "port its scripts when the first anchor is sealed" (done) | no |
| `AGENTS.md:84-92` | "There is currently one, carrying exactly one such `sorry`" | no |
| `AGENTS.md:94-95` | lists only the definitions as sealed | no |
| `docs/HANDOFF-NEXT-ORCHESTRATOR.md:15-22` | one DRAFT_SORRY anchor, provider "an empty stub", root imports neither | no |
| `docs/HANDOFF-NEXT-ORCHESTRATOR.md:49, 69-80` | "16/25 nodes PROVED, 9 remaining" and the list of remaining work | no |
| `docs/HANDOFF-NEXT-ORCHESTRATOR.md:154-158, 169-288, 290-316, 333-334, 340` | quarantine rule, worker briefs, seal steps, `DRAFT_ANCHORS: 1` | no |
| `DEPGRAPH.md:751-753` | `l-pointwise` is `NOT_STARTED` with no `LEAN_REF`; left so on purpose until this audit | no |
| `DEPGRAPH.md:574` | note on s-approx-id says `LEAN_STATUS NOT_STARTED`, but the node is PROVED (another node, same kind of staleness) | no |
| `docs/ARCHITECTURE.md:95-96` | "The first seal target is the Phase-1 anchor" | no |
| `docs/PROPOSAL-PHASE1-2026-12-11.md:4-6` | approval "is requested" | no |

Dated records that were true when written and need no change:
`docs/AUDIT-PHASE1-2026-12-11.md` (FROZEN_UNPROVED),
`docs/GLOBAL-REVIEW-2026-12-12.md` (pre-seal manifest hash), and the "Initial
state" column of the Phase 1 proposal. General policy, still correct:
`FourierHaarMultipliers.lean:6-7`, `lakefile.toml:22-23`, `docs/SOURCE.md:108-110`.

## Findings

None invalidates the seal.

- **F1, moderate (prose, inside pinned bytes).** The sealed file says three times
  that the theorem is unproved, and one of these is the docstring that users
  see. The error is on the safe side, but it is public and contradicts the
  manifest. Correcting it changes `prefix_sha256`, the manifest hash and the
  `FROZEN_MANIFEST` line of `DEPGRAPH.md`; the statement and the ABI hash would
  not change. It needs the author's decision. For later anchors, keep the proof
  state out of the prefix.
- **F2, low.** The stale prose outside the prefix listed above.
- **F3, low (graph metadata).** Two `LEAN_REF`s lead with a declaration the proof
  does not use. For s-annuli, `lintegral_eq_nearField_add_tsum_annuli` is proved
  but unused; the proof uses `iUnion_annulus_eq_compl_nearField`,
  `abs_sub_ge_of_mem_annulus` and
  `setLIntegral_nearFieldDilate_le_maximalFunction`, and splits off `J_0` with
  Mathlib's `lintegral_add_compl`. For e-u2, `norm_sub_snd_le_rpow` is unused and
  `norm_sub_fst_le_rpow` is the one consumed. Both nodes' content is proved.
- **F4, low (source pins).** `Internal/PointwiseNeg.lean:19,45` pins (y15a) to
  tex:421-424; it is tex:423-426. Lines 21 and 75 pin (y15) to tex:425-429; it is
  tex:427-432. `Internal/PointwiseFar.lean:20,108` pins (y7) to tex:432-443; it is
  tex:435-443.
- **F5, low.** `docs/freeze-phase1-2026-12-12.py` writes the manifest with state
  `DRAFT_SORRY` hard-coded. Running it again would undo the seal in the manifest.
- **F6, for the author, about the source.** (a) Under the lemma's hypotheses
  `min{δ/2, 1, 1/q'}` is always `1/q'`, because `q'δ ≥ 2` says `1/q' ≤ δ/2`
  (`min_redundant`, scratch). (b) For `δ > 1`, K1) and K2) force `K_n(x,y) = 0`
  for all `y ≠ x` (`zero_of_one_lt`, scratch), so the lemma has content only for
  `δ ≤ 1`. The frozen statement transcribes the source faithfully in both
  respects.
- **F7, information.** The proof uses neither K2) nor K3) in the second variable.
  The source's proof does not use them either.

## Not checked

- The act of author approval. The manifest and headers record it (2026-12-12);
  the proposal still says it is requested, and I found no other record.
- The PDF against the `.tex`.
- Mathlib, the toolchain and the `.olean` files as a trusted base. I ran no clean
  rebuild in a fresh clone, replayed no Mathlib constant, and used no second
  kernel. The conclusion assumes that no project code ran during the build that
  produced these files; the sources contain no metaprogramming.
- The coverage manifest, the topology review and the Phase 2 documents, beyond
  running the graph lint.

## Verdict

| name | module | source lines | MATCH or DIFF | axioms | verdict |
|---|---|---|---|---|---|
| `FourierHaarMultipliers.transitionKernel_lintegral_le` | `FourierHaarMultipliers.Frozen.PointwiseLemma` | tex:405-414, 460-467 | MATCH | propext, Classical.choice, Quot.sound | PASS: PROVED |

VERDICT: PASS
