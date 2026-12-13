**Verdict: PASS. The proof in `BLUEPRINT-PHASE5-2026-12-12.md` is correct, every statement in `Stubs6.lean` is true as stated, and the interface suffices for worker L. No step is false and no stub must change. Section 3 needs one sentence fixed (finding 1).**

Referee REF5, 2026-12-12. Reviewed: the blueprint, the pinned interface `stub/Stubs6.lean`, `TorusDefs.lean`, the paper tex:182-232 and
tex:668-1006. Scratch files are in `<scratch>/workers/REF5/` (called `REF5/` below).

How each part was checked:

- **Blueprint:** by hand, with numerical tests of the index rules, of the identities in section 5, and of the size of the maximal norms.
- **Stubs:** by hand, against the definitions they use. I did not prove them in Lean.
- **Sufficiency of the interface:** in Lean. `REF5/J5.lean` derives both targets of worker L from the stubs, with the exact pinned types. `REF5/J6.lean`
  does the same against the modules that had landed at 17:14 (`TorusCube`, `WeakNorm`, `StepSymbols`, `DyadicIndex`, `TorusFourier`).

## A. The blueprint, section by section

| Section | Result | Remarks |
|---|---|---|
| 1. Chain | PASS | The shift is right: `Λ'` has the value `λ((𝐧+𝟏)^+)` on `D_𝐧`, so `λ(m)` sits on `2^{m-1} < \|ξ\| ≤ 2^m` for `m ≥ 1` and `λ(0)` on `0 < \|ξ\| ≤ 1`. For `ξ > 0` the half-open ends differ from `Δ_m` at integers only, a null set. For `ξ < 0` the condition is `⌊ξ⌋+1 ∈ Δ_m`. |
| 2. Haar side | PASS | The constants are equal in both directions, strong and weak, also for `A = ∞`. `H_0 = ∑_{m≤0} ΔH_m` in `L^p` uses `p > 1`, which is available. |
| 3. Step symbols | PASS with remark | Both identities are correct. The last sentence is wrong if read literally in the direction `𝕋^d → ℝ^d` (finding 1). |
| 4. `ℝ^d → 𝕋^d` | PASS | The identity is exact: `η^(·-𝐣-½)` lives in the open cube `𝐣+(0,1)^d`, where `M_a = a(𝐣)`. Valid for `1 ≤ p < ∞`. Such an `η` exists: take `η^ ≥ 0` even and supported in `(-¼,¼)^d`; then `cos(2πxξ) > 0` for `0 ≤ x ≤ 1`, so `η > 0` on the closed cube. |
| 5(a) coefficients | PASS | `e(-𝐣·𝐱) = e(-𝐣·(𝐱+𝐥))`; Fubini holds because `f` is Schwartz and the cube is bounded. |
| 5(b) size | PASS | `h_x = (G_x ψ^)^∨` with `G_x ψ^` integrable, so the projection to `Q` gives exactly `u(x,·)`. Hölder is correct. `u` is continuous, hence jointly measurable. |
| 5(c) diagonal | PASS | `W_k f(x) = V_k(x,x)` and the reproducing formula hold at every `x`. |
| 5(d) averaging | PASS | After `y = x+𝐥-z` the constant is `sup ∑_𝐥 \|ψ(·+𝐥)\|`. In the weak case `∫_s^∞ r^{-p} dr = s^{1-p}/(p-1)`, which needs `p > 1`. `‖ψ‖_1 > 0` since `ψ^(0) = 1`. `N = ∞` and `t = 0` are trivial. |
| 5(e) conclusion | PASS | The hypothesis is used for `g = u(·,y)`, which is continuous and so in `L^p(𝕋^d)`. Tonelli for level sets is correct. Density and Fatou need one subsequence for all `k`, which exists because `k` is countable. |
| 6. Series | PASS with remark | The uniform torus bound needs section 3 as well as section 4 (finding 2). The truncation and the limit `N → ∞` are correct: `E_N ⊂ ℕ^d` is finite, so the step symbols have finite support, and the bound does not depend on `N`. |
| 7. Differences | PASS with remark | The claim that no periodic Riesz projections are used is true only for the corrected order in finding 1. |

Boundary cases:

- `d = 0`: both spaces are one point, and both norms equal `sup_k |λ_k|`.
- `A = ∞`: the only content is `f = 0`, where both sides are `0`. The constants `C` must then be positive, which is always possible.
- `Λ = 0`: both norms are `0`; no normalization is needed.

**Uniformity.** The constants depend on `d` and `p` only: `η`, `ψ` and the `2^d` projections `P_σ` are chosen before `Λ`, `k`, `N` and `A`.

**Circularity.** None. Phases 1-4 do not import any torus module, and `maximalSum_blockMultiplier_equiv_haar` depends only on
`propext`, `Classical.choice`, `Quot.sound` (checked). The series statement of section 6 uses sections 3 and 4 and Phase 4 only. The stubs form an acyclic order.

**Comparison with Remark `sharpconst` (tex:956-962).** There is no contradiction.

- The blueprint gives `‖𝒯*_{Λ_{-h}}‖ ≤ C(‖𝒯*_Λ‖ + 1)` with `C` independent of `h`. This is stronger than Lemma `up`, whose constant is `C_p^h`.
- The paper's own results give the same: by (bdb) and then T3, `‖𝒯*_{Λ_{-h}}‖ ≤ A(X + C_3) ≲ Y + 1`, uniformly in `h`.
- The remark describes the cost of the decimation argument. The paper proves no lower bound for the growth in `h`. The blueprint does not claim `C = 1`.
- If the author wants to keep the remark after the formalization, it should say that the loss belongs to the method and not to the inequality.

**Attempts to break the claim** (`REF5/idx.py`, `band.py`, `maxnorm.py`, `line.py`):

- The index rules hold for `|j| ≤ 5000`, and the rule for `⌊ξ⌋` in exact arithmetic on 200000 rationals and near all powers of 2. There were no failures.
- The identities 5(a), 5(c) and the periodicity of `u` hold to `10^{-13}` or better for a modulated Gaussian.
- Strong norms were estimated from below for random signs, partial sums, alternating signs and the bottom block alone. For `p = 2` and shifts `h = 0,…,3`
  they do not grow with `h`. For `p = 1.4, 2, 4` the line and the torus differ by a factor at most about `1.3`.
- The factor is not `1`. For `λ = (1,0,0,…)` and `p = 4` the torus norm is `1` and the line norm is at least `1.21`. So `~` cannot be replaced by `=` between the two `𝒯` sides.

## B. The stubs

TRUE means true as stated, including measurability hypotheses, junk values, `0·∞`, empty index sets and `d = 0`.

| Worker | Stubs | Result | Remarks |
|---|---|---|---|
| A | all 15 theorems | PASS | `lintegral_eq_tsum_unitCube` holds for nonmeasurable `F` (countable measurable partition, translations are measurable equivalences). `ae_torusMk_iff` holds for every `P`. In `mFourierCoeff_eq_setIntegral` both sides are `0` for a function that is not integrable or not a.e. measurable. |
| B | `weakLpNorm_eq_weakNorm`, `torusWeakLpNorm_eq_weakNorm` | PASS | True by definition. |
| B | `weakNorm_mono_ae`, `weakNorm_mono_measure` | PASS | True for all `p`, with `1/0 = 0` at `p = ∞`. |
| B | `weakNorm_const_mul`, `weakNorm_comp_measurePreserving`, `weakNorm_le_eLpNorm`, `weakNorm_sum_le`, `measure_lt_le_of_weakNorm` | PASS | `c = 0` and the empty sum give `0 = 0` because `1/p > 0`. No measurability is needed for the sum. An infinite weak norm gives `⊤ ^ p = ⊤`. |
| B | `eLpNorm_iSup_le_of_tendsto`, `weakNorm_iSup_le_of_tendsto`, `eLpNorm_iSup_le_of_dense`, `weakNorm_iSup_le_of_dense` | PASS | True for arbitrary measures; `A = ⊤` with `f = 0` uses `L k 0 = 0`. |
| C | `exists_averaging_bounds` | PASS | `C` depends on `p, M, K` only. `ν` need not be s-finite: if the weak norm is finite, the sets `{S > t}`, `t > 0`, have finite measure. The types in `Type` (universe 0) are enough for worker J. |
| D | 3 theorems | PASS | See section 4 above for `exists_schwartz_bandlimited`. |
| E | `measurable_stepSymbol`, `sum_signIndicator`, `HasSymbol.modulate_stepSymbol` | PASS | `⌊ξ-𝐥⌋ = ⌊ξ⌋-𝐥`; the sign of `𝐥` is right. |
| E | `exists_unitCubeProjection`, `exists_hasSymbol_stepSymbol`, `exists_signProjection` | PASS | These follow from the orthant projection, by reflections and modulations. |
| E | `exists_hasSymbol_of_blocks` | PASS | The a.e. hypothesis on `m` is exactly what `cellIndex_floor` provides. |
| F | 5 theorems | PASS | Also tested numerically. The hypothesis `h3` (no integers) cannot be dropped: `ξ = 1` gives `cellIndex 1 = 1`, but `(m+1).toNat = 0`. |
| G | 9 theorems | PASS | True for all `p ≥ 1`; only the density statement needs `p < ∞`. The measure inside `mFourierCoeff` is `torusMeasure d` by definition. |
| H | `exists_torus_le_line` | PASS | Also true for `p = 1`, as stated. `A = ⊤` and a zero polynomial are consistent. |
| I | `continuous_bandSplit`, `mFourierCoeff_bandSplit` | PASS | True for Schwartz `f`. The signs agree with `f^(ξ) = invFourier f (-ξ)`. |
| I | `bandSplit_add_intCast`, `exists_lintegral_bandSplit_le` | PASS | The first holds for every `f`, because `tsum` is invariant under a bijection of the index set. |
| J | `exists_line_le_torus` | PASS | The hypotheses are exactly those of section 5; `C` is chosen before `s`, `a`, `W`, `A`. |
| K | `coeFn_torusHaarBlock`, `torusHaarBlock_torusHaarBlock`, `integral_torusHaarBlock_mul_conj`, `hasSum_torusHaarBlock` | PASS | The representative of `f` is strongly measurable, so the iterated averages are measurable; sections that are not integrable form a null set. |
| K | `torusHaar_le_iff` | PASS | The constant is `1` in both directions, strong and weak. `extendArray` is `λ(𝐧^+)`. |
| L | `exists_summable_torusBlock`, `torusMaximalSum_equiv` | PASS | Follow from the other stubs; checked in Lean, see below. |

**Sufficiency.** `REF5/J5.lean` proves both targets of worker L from the other stubs. In `REF5/J6.lean`, with the landed modules imported, the proof
uses only four unproved stubs: `exists_torus_le_line`, `exists_line_le_torus`, `hasSum_torusHaarBlock` and `torusHaar_le_iff`. Both files compile without errors;
their `sorry`s are the stubs and nothing else.

**Lemmas that the assembly needs and the interface does not contain.** All are elementary and proved in `REF5/J5.lean` (name in brackets):

1. Almost every `ξ ∈ ℝ^d` has no integer coordinate (`J_ae`).
2. For `|b| ≤ 1` on `ℕ^d`, the line operator `∑_𝐧 b((𝐧+𝟏)^+) 𝒯_𝐧` has the step symbol `b(c(𝐣))` (`J_line`).
3. The two changes `c → ν` and `ν → c` by modulation and `P_σ` (`J_toTorus`, `J_toLine`), and the sum over `σ` by uniqueness of the symbol (`J_sum`).
4. A maximal bound survives an integer modulation on both sides and a bounded operator applied first (`J_modbound`).
5. For a summable family and an increasing exhausting sequence of index sets, the truncated sums converge (`J_trunc`, from `Summable.tsum_vanishing`).
6. Uniformly bounded finite partial sums and convergence on a dense set give summability everywhere (`J_dense`).
7. `𝒯_𝐧` and `∑_𝐧 b(𝐧)𝒯_𝐧` on a trigonometric polynomial, and its values a.e. (`J_mem`, `J_block_trig`, `J_hasSum_trig`, `J_coe_trig`).
8. `f ↦ ∑' 𝐧, b 𝐧 • torusBlock 𝐧 f` as a bounded operator (`J_op`); `eLpNorm_iSup_le_of_dense` needs this form.

Three imports are needed beyond those of `Stubs6.lean`: `Frozen.BlockMultiplierExistence` (existence of `T`), `SharpTransference`
(`isDilationCovariant_sharpBlock`) and `LpDilation` (the two shift lemmas for `maximalSum`).

## Findings

No critical or major finding.

1. **Minor, section 3, last sentence (and section 7, first item).** "Sections 4 and 5, applied to each `σ`" fails as written in the direction `𝕋^d → ℝ^d`.
   Section 5 for the array `λ_k(ν(𝐣-τ_σ)) 1_σ(𝐣)` would need its bound on `𝕋^d`, that is, a periodic Riesz projection, and section 7 says none is used.
   *Repair:* replace the sentence by: "From `ℝ^d` to `𝕋^d`, section 4 is applied to the arrays `λ_k(c(𝐣+τ_σ)) 1_σ(𝐣)`; their line operators are modulations
   of the given ones composed with `P_σ`. From `𝕋^d` to `ℝ^d`, section 5 is applied once, to `λ_k(ν(𝐣))` truncated as in section 6; then the line operators are modulated,
   composed with `P_σ` on `ℝ^d`, and summed over `σ`." The stubs already fit this order.
2. **Minor, section 6, "Torus".** "Section 4 for a single operator bounds `∑_{𝐧∈E} c(𝐧)𝒯_𝐧`" also needs the splitting of section 3.
   *Repair:* write "Sections 3 and 4 for a single operator, with the uniform line bound above".
3. **Remark, section 5(e).** Add that `u(·,y)` is continuous, so the hypothesis applies to it, and that `C > 0` may be assumed, so that `A = ∞` is trivial.
4. **Remark, section 4.** The existence of `η` is not proved. One line is enough; see the table in part A.
5. **Remark for the freeze.** With `variable {p}` the pinned types begin with `{p} (d)`, while the frozen T1 begins with `(d) {p}`. Choose the order of T1 in the frozen statement of T3.
6. **Remark for worker L.** `torusMultiplier` has landed with `@[no_expose]`. This is harmless: the assembly uses only `torusMultiplier_apply` and `torusBlock_eq_torusMultiplier`.

## Not checked

- The stubs of workers C, H, I, J and K were not proved in Lean; their truth is checked by hand only. I did not review the proofs in the landed modules.
- Whether the draft definitions in `TorusDefs.lean` are the right rendering of tex:721-741 for the freeze. I read them, found no discrepancy, and used them as given.
- The proofs of the paper in tex:804-1006 (`haarshift`, `down`, `up`, the bootstrap), except for the comparison with Remark `sharpconst`. The interface `Stubs6M.lean` was outside this review.
- The weak norms were not tested numerically. The numerical strong norms are lower bounds from an iteration on a grid. They are evidence, not proof.
