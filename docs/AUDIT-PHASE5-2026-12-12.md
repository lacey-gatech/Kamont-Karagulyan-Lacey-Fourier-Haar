PASS WITH FINDINGS

# Independent statement audit, Phase 5 proposal (2026-12-12)

- Object: `docs/PROPOSAL-PHASE5-2026-12-12.md`, sha256 `90289f3fe613b5a75770fd4b64fd14ceef4d97fc6327c808ef8e47b28b6c34a4`; its one Lean block has
  sha256 `cefe7a9712b0447646891457ef264941345fea795de8826adb27929f17dac0d9`.
- Source: `Fourier_Haar_Multiplers.tex`, sha256 `b09c996f…a0b1f2`, matches the pin. Read: tex:130-320, 470-1040. Every `tex:` pin of the proposal was
  compared with the numbered source; all are right, up to F6.
- Also read: AGENTS.md, the Phase 4 proposal and audit, the Phase 5 blueprint and its review, SOURCE-FINDINGS.md, `TorusDefs.lean`, Mathlib's
  `AddCircleMulti.lean`, and the frozen files that the block uses or copies in form.
- Method: the block was extracted by script, never retyped. With the four header lines it elaborates with only the six `sorry` warnings. Casts,
  instances and binders were read off `#print` and `#check`; no theorem picks up an extra argument from `variable {d : ℕ}`. The definitions of
  `TorusDefs.lean` have the same bodies and docstrings, except that `torusMeasure` is a `def` with an instance there and an `abbrev` here (compared by
  script).
- "Lean" below means: proved in scratch files in `…/scratchpad/workers/AUD5/` (`Chk1`, `Chk2`, `Chk3f`, `F1`), axioms `propext, Classical.choice,
  Quot.sound` only, unless stated otherwise. They use Mathlib and the sealed Phases 1-4, not the modules `Torus*.lean`. They are evidence for this
  audit, not repository results. "Hand" means an argument, "numerically" a floating-point computation.

**Result.** No type or body is false, vacuous or ill-typed, and no theorem has a hypothesis that is neither in the paper nor in a ruling. Items 8-11
say what they claim to say. Nothing is blocking. Four things should be settled before the freeze: the Haar side is not yet identified with "the usual
Haar block projections" (F1); the reason that R34 gives for `|λ_k(n)| ≤ 1` is right for two lemmas and wrong for the third (F2); four docstrings (F3);
the state of the proofs is not mentioned (F4).

## Items

**1. `torusMeasure`, `TorusLp`: PASS.** Lean: the measure has total mass 1, and the measure inside Mathlib's `mFourierCoeff` (a local instance) is
`torusMeasure d` by `rfl`.

**2. `frequencyBlock`, `torusBlock`: PASS.**
- Lean: `Δ_0 = {0}`; for `n ≥ 1`, `j ∈ Δ_n` if and only if `2^{n-1} ≤ |j| < 2^n`; every integer is in exactly one block; `#Δ_n = 2^n` for every `n ≥
  0`.
- Lean: `mFourier j x = exp(2πi ∑ j_i x_i)`, and `mFourierCoeff f j = ∫ mFourier (-j) · f`. The signs and the normalization are those of tex:728.
- Lean, every `d` and `𝐧`: for `p = 2`, `torusBlock 𝐧 f` is in the span of the characters with `𝐣 ∈ Δ_𝐧`, and `f - torusBlock 𝐧 f` is orthogonal to
  it. So it is the projection of tex:726-728. Linearity and boundedness on `L^p` can be read off the definition (a finite sum of bounded functionals
  times fixed functions). No further statement is needed here.

**3. The Haar side: PASS as definitions; F1.**
- Lean: the representative is in `[0,1)`. For `x ∈ [k2^{-n},(k+1)2^{-n})`, `0 ≤ k < 2^n`, `n ≥ 0`, that interval lies in `[0,1)` and `torusHaarAverage
  n f x` is `2^n` times the integral of `f` over it. The half-open intervals agree with the Haar function of tex:182-191.
- Lean: `torusHaarDifference 0 f = ∫ f = H_0 f` for every `f`, so the two cases fit together. The index `n` has the block `h_{n-1,k}`, as in tex:202.
- Lean: for `d = 2` the composition is `ΔH_{n_0}` in `x_0` applied to `ΔH_{n_1}` in `x_1`, so the first variable is outermost, as the docstring says.
  The order does not matter: F1 gives a formula that is symmetric in the variables.
- *Junk values.* A divergent integral counts as 0 (R8). Almost all slices of `f ∈ L^p` are integrable, so this happens only on a null set; that is
  part of the proof of F1. The first claim of item 7 implies that `torusTensorHaarDifference 𝐧 f ∈ L^p` (Lean), so the second case of `torusHaarBlock`
  is then never used.

**4. `torusMaximalSum`, `torusWeakLpNorm`: PASS; F6.** Same form as the frozen `maximalSum` and `weakLpNorm`. `tsum` is the unconditional sum in
`L^p`; its value 0 for a divergent family is excluded by the two `Summable` clauses of item 8, also for the shifted arrays, since `|Λ_𝐡| ≤ 1` (Lean).
A countable supremum of measurable functions is measurable, so `eLpNorm` is not `⊤` by default. With `>` or `≥` the weak norm is the same.

**5. `shiftArray`: PASS.** Lean, every `d`: for `𝐡 ≥ 0` it is `λ_k(𝐧+𝐡)`; for `-𝐡` it is `λ_k(𝐧-𝐡)` if `𝐡 ≤ 𝐧` and 0 otherwise. This is tex:805-807.

**6. `hasSum_torusBlock`: PASS; F3, F5.** For `p = 2` it is the statement of tex:731-732 about `{𝒯_𝐧}`: idempotent, self-adjoint, products 0, sum `I`.
Lean, every `1 ≤ p ≤ ∞`: the second clause holds for **all** `f, g ∈ L^p`.

**7. `hasSum_torusHaarBlock`: PASS as a statement about `torusHaarBlock`; F1, F3, F5.** The four clauses show that `torusHaarBlock 𝐧` is, for `p = 2`,
an orthogonal projection onto *some* subspace. They do not say which one.

**8. `torusMaximalSum_torusBlock_equiv_haar` (T3): PASS as a statement about `torusHaarBlock`; F1.**
- *Quantifiers.* `d`, `p`, then `C`, then `Λ`, then `A`. So `C` depends on `d` and `p` only, and both operators are compared for the same `Λ`. The
  order strong `ℋ→𝒯`, strong `𝒯→ℋ`, weak `ℋ→𝒯`, weak `𝒯→ℋ` is complete.
- *Not weaker than the paper.* Put `‖N‖ = sup_f ‖N f‖/‖f‖_p` in `[0,∞]`. Lean, taking item 8 with its `sorry`: `‖𝒯*_Λ‖ ≤ C‖ℋ*_Λ‖` and `‖ℋ*_Λ‖ ≤
  C‖𝒯*_Λ‖`, strong and weak. So item 8 is exactly (T3-strong) and (T3-weak) for each fixed array, and it includes "one norm is infinite if and only if
  the other is".
- *Trivial cases.* `A = 0` forces `Λ = 0` on either side, since no block is 0. For `A = ∞` only `f = 0` has content, and then both sides are 0 (Lean:
  `𝒯_𝐧 0 = 0`, `ΔH_𝐧 0 = 0`, and both maximal functions vanish a.e.). `d = 0`: there is one index, both operators are the identity (Lean for `ΔH`),
  and both norms are `sup_k |λ_k|`. Finite families are `Λ k = 0` for large `k`.
- *True.* By hand: the chain in the blueprint (T1 and transference) is correct, as its referee says. I checked again the index rule (`λ(m)` sits on
  `2^{m-1} < |ξ| ≤ 2^m`, `λ(0)` on `0 < |ξ| ≤ 1`, and `c(j) = ν(j)` for `j ≥ 0`, `c(j-1) = ν(j)` for `j < 0`) and the Haar side. Not checked in Lean.

**9. `torusMaximalSum_haar_shiftArray_le` (`haarshift`): PASS; F2, F3.** True with `C = 3` (hand). The factor of `A` is exactly 1: at tex:867 one has
to use Minkowski's inequality in `L^p([0,1))`; `(a+b)^p ≲ a^p+b^p` on each `I` would give a factor greater than 1 (see F7).

**10. `torusMaximalSum_shiftArray_le_add_two` (`down`): PASS; F2.** True with exactly 1 and 2 (hand). With `σ_h f(x) = f(2^h x)`: `(𝒯*_{Λ_h} f)(2^h x)
≤ 𝒯*_Λ(σ_h f)(x) + 2|f^(0)|`, where one `|f^(0)|` comes from `λ_k(0)` and one from `λ_k(h)`, both of modulus at most 1. `σ_h` preserves the norm, and
`|f^(0)| ≤ ‖f‖_p`. The pointwise inequality was also tested numerically (`h ≤ 3`, 50 random cases).

**11. `torusMaximalSum_shiftArray_neg_le` (`up`): PASS; F2, F3.** True with `C` independent of `h`: `‖𝒯*_{Λ_{-h}}‖ ≤ C‖ℋ*_{Λ_{-h}}‖ ≤ C(‖ℋ*_Λ‖ + C) ≤
C(C‖𝒯*_Λ‖ + C)` by items 8 and 9. The paper contains the same bound, by (bdb) at tex:990-994 and T3. Lean, taking items 9-11 with their `sorry`: they
are the stated inequalities between operator norms, and item 11 implies both claims of Lemma `up`, with `C_p = max(C,1)`.

Binders of items 6-11: typing (`d`, `p`, `Fact (1 ≤ p)`); source (`1 < p < ∞`, `Λ`, `h`, `|λ| ≤ 1` in item 8); ruled (`A`: R19; `MemLp · 2`: R32; `|λ|
≤ 1` in items 9-11: R34). In excess: none.

## Is `|λ| ≤ 1` needed in items 9-11?

For `Λ` replaced by `tΛ`, `t → ∞`, an inequality `‖·_{Λ_h}‖ ≤ ‖·_Λ‖ + C` for all arrays becomes `‖·_{Λ_h}‖ ≤ ‖·_Λ‖`. So the question is whether the
additive constant can be 0.
- *`haarshift`: no for `p ≠ 2`.* `Λ ≡ 1`, `h = -1`: `ℋ_Λ = I`, `ℋ_{Λ_{-1}} = I - ΔH_0`. Let `g = 3` on `[0,1/4)` and `-1` on `[1/4,1)`. Then `∫
  sgn(g)|g|^{p-1} = (3^{p-1}-3)/4 ≠ 0`, so some constant `c` has `‖g+c‖_p < ‖g‖_p = ‖(I-ΔH_0)(g+c)‖_p` (hand). For `p = 2`, and for `h ≥ 0` and every
  `p`, the constant can be 0 for every array (F7).
- *`down`: no for `p = 2`.* `h = 1`, two rows `λ_1 = (0,1,1,0,…)`, `λ_2 = (0,1,-1,0,…)`. Then `‖𝒯*_{Λ_1}‖² = 1 + 2√2/π`, so the norm is 1.3785 (hand),
  and `‖𝒯*_Λ‖² = 1 + sup ∫|Re(ū g)|` over unit vectors `u`, `g` of the blocks 1 and 2. This supremum is at most 0.8804 (hand reduction to three real
  parameters, then branch and bound with Lipschitz constants, numerically), so `‖𝒯*_Λ‖ ≤ 1.3713`; direct maximization gives 1.3597. So item 10 without
  its hypothesis fails for `tΛ`, `t ≥ 300`.
- *`up`: yes, it is true for every array.* With `M = sup|λ_k(n)|`, the lemma for `Λ/M` gives `‖𝒯*_{Λ_{-h}}‖ ≤ C(‖𝒯*_Λ‖ + M) ≤ 2C‖𝒯*_Λ‖`, because `M ≤
  ‖𝒯*_Λ‖` (test characters). The factor `C_p` absorbs the constant. The *proof* in the paper uses `|λ| ≤ 1` (tex:941, 947).

## Attempts to refute T3

`λ_0(𝐧_0) = 1`, all else 0: both norms are at least 1 and bounded uniformly in `𝐧_0`. `λ ≡ 1`: both norms are 1. `p = 2`, one row: both norms are
`sup|λ|`. `λ_k = 1_{n ≤ k}` (`d = 1`): the dyadic maximal function against maximal lacunary partial sums, both bounded. `λ_k(0) = 1`, all else 0: both
are `|∫f|`. All sign patterns: both norms infinite. Arrays supported on `n ≥ h` (`Λ_{-h}`): uniform in `h` on both sides, by item 9. No clause fails.

## Rulings

| Ruling | Judgement |
|---|---|
| R29 | Correct (Lean: probability measure). |
| R30 | Correct (Lean: the projection for `p = 2`). |
| R31 | Correct as a description of the definition. It does not say that these are "the usual Haar block projections": F1. |
| R32 | Correct. "The case `p = 2` is the statement of the paper" holds for `{𝒯_𝐧}`; for `{ΔH_𝐧}` it needs F1. |
| R33 | Correct. |
| R34 | The hypothesis is right. The reason is right for `haarshift` (`p ≠ 2`) and `down`, wrong for `up`: F2. The weak-type versions should be mentioned: F2. |
| R35 | Correct. Remark `sharpconst` speaks of the decimation argument and proves no lower bound; the paper's own (bdb) with T3 gives a bound uniform in `h`. |

The other sentences of the proposal are right: the scope, the count of 11 definitions, the description of R18, R19, R25, "no external input", and "not
the paper's proof" (against the blueprint and its review; the proofs themselves were not read).

## Findings

**F1 (should fix, coverage). The Haar side of T3.** tex:729-730 takes "the usual Haar block projections on `[0,1)`" and their tensor products. Items 7
and 8 use compositions of differences of averages, and nothing in the batch says that these are the projections onto the spans of the Haar blocks.
This is the point of F1 in the Phase 4 audit, where `haarBlock_ae_eq_tsum_haarFunction` was added for `ℝ^d`; that theorem does not cover `𝕋^d`,
because of the indices `n_j = 0`. The statement below is true. Lean: proved for every `d`, with Phases 1-4 only (`F1.lean`, about 350 lines, a third
of them auxiliary facts that the library already has). Add after item 7:

```lean
/-- The Haar system of `[0,1)^d` as functions on `𝕋^d` (tex:728-731): the product over `j` of
`1` if `n_j = 0`, and of `h_{n_j-1,k_j}(x_j)`, with `x_j` represented in `[0,1)`, if `n_j ≥ 1`. -/
noncomputable def torusHaarFunction (n k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∏ j, if n j = 0 then 1 else (2 : ℝ) ^ (((n j : ℝ) - 1) / 2) *
    haarMother ((2 : ℝ) ^ (n j - 1) * (AddCircle.equivIco 1 0 (x j) : ℝ) - k j)

/-- `ΔH_𝐧` on `𝕋^d` is the projection onto the span of the `𝐧`-th Haar block of `[0,1)^d`
(tex:728-731): `0 ≤ k_j < 2^{n_j-1}` if `n_j ≥ 1`, and `k_j = 0` if `n_j = 0`. -/
theorem torusHaarBlock_ae_eq_sum_torusHaarFunction :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (n : Fin d → ℕ) (f : TorusLp d p),
      torusHaarBlock n f =ᵐ[torusMeasure d] fun x =>
        ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
          (∫ y, (torusHaarFunction n k y : ℂ) * f y ∂torusMeasure d) *
            torusHaarFunction n k x := by sorry
```
The header then needs two more lines: `public import Mathlib.Analysis.SpecialFunctions.Pow.Real` and `public import
FourierHaarMultipliers.Frozen.HaarMother`. Add at the end of R31: "The paper calls these "the usual Haar block projections on `[0,1)`" (tex:729-730).
The theorem `torusHaarBlock_ae_eq_sum_torusHaarFunction` says that they are: `ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧,𝐤}⟩ h_{𝐧,𝐤}`, a finite sum, where `h_{𝐧,𝐤}` is the
product of the functions `1` (`n_j = 0`) and `h_{n_j-1,k_j}` (`n_j ≥ 1`). These functions are orthonormal, so for `p = 2` this is that projection (the
orthonormality is not part of the batch). The formula also shows that `ΔH_𝐧` is linear and bounded on `L^p`." In the table add the two declarations
with pin tex:728-731, and change "11 declarations" to 12. If the author does not want more anchors, both can be ordinary library declarations, and R31
should then say so.

**F2 (should fix, ruling). R34.** "the additive constants cannot be independent of `Λ` without it" is not true of Lemma `up`. Replace R34 by: "**R34 —
the shift lemmas** are stated for `d = 1`, as in the paper (tex:823-825), and for arrays with `|λ_k(n)| ≤ 1`, the normalization of tex:812-814. The
paper says "every array `Λ`", but its proofs use this bound. In Lemmas `haarshift` and `down` it cannot be dropped: applied to `tΛ`, `t → ∞`, they
would hold without the additive constant, and that is false (`haarshift`: `Λ ≡ 1`, `h = -1`, every `p ≠ 2`, since `I - ΔH_0` has norm greater than 1;
`down`: `p = 2`, `h = 1`, the two rows `(0,1,1,0,…)` and `(0,1,-1,0,…)`, checked numerically by the auditor). Lemma `up` has a factor `C_p` and is
true for every array, because `|λ_k(n)| ≤ ‖𝒯*_Λ‖`; it is stated with the same hypothesis for uniformity. The extension to `d > 1` in Remark `dimd` is
not stated. The paper also uses the three lemmas tacitly for the weak norm (tex:1004-1005). Those versions are not stated here, and the proof of T3
here does not need any of the lemmas." (Hand: for the norm `‖·‖_{(p,∞)}` of tex:620-623 the weak versions hold in the same form; for the quasi-norm of
item 4 `A + C` has to be replaced by `C(A + 1)`.)

**F3 (should fix, docstrings; frozen bytes).** The docstring of item 6 writes `⟨𝒯_𝐧 f, g⟩` without the class of `f`, `g` and without saying what
`⟨·,·⟩` is (S1 of the Phase 4 audit). Four docstring lines, in items 6, 7, 9 and 11, are longer than 100 characters (103, 102, 103, 101). Replace the
docstrings by, in this order:

```lean
/-- `{𝒯_𝐧}`, `𝐧 ∈ ℕ^d`, is a complete family of mutually orthogonal projections on `𝕋^d`
(tex:726-732): `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for `f, g ∈ L^p ∩ L^2`,
where `⟨f, g⟩` is the integral of `f` times the conjugate of `g`. Moreover `∑_𝐧 𝒯_𝐧 f = f`
unconditionally in `L^p`, `1 < p < ∞`. The source states the case `p = 2`. -/

/-- `{ΔH_𝐧}`, `𝐧 ∈ ℕ^d`, is a complete family of mutually orthogonal projections on `𝕋^d`
(tex:728-732), in the same sense as in `hasSum_torusBlock`. The first claim says that
`torusHaarBlock` is `ΔH_𝐧` and not the junk value `0`. -/

/-- Lemma `haarshift` (tex:827-833), for arrays with `|λ_k(n)| ≤ 1`: the norm of `ℋ*_{Λ_h}` on
`L^p(𝕋)` is at most the norm of `ℋ*_Λ` plus a constant that depends on `p` only. -/

/-- Lemma `up` (tex:900-906), for arrays with `|λ_k(n)| ≤ 1`, with a constant that does not
depend on `h`. The source has `C_p` for `h = 1` and `C_p^h` for general `h`. -/
```
The block with F1 and F3 applied elaborates with only the seven `sorry` warnings, and no line is longer than 100 characters.

**F4 (should fix, status).** The proposal does not say whether items 6-11 are proved, and "items 6-11 frozen theorems" reads as if they were. When
this audit ended, other workers were finishing the proofs. Add after the first paragraph, and correct on the day of approval: "The proofs of items
6-11 are in progress. An item is frozen as a theorem only if it is proved by then with the exact wording below, without `sorry`; otherwise it is a
quarantined `DRAFT_SORRY` anchor (AGENTS.md, "Drafts")."

**F5 (note, optional). A superfluous hypothesis.** In items 6 and 7 the hypotheses `MemLp f 2` and `MemLp g 2` can be dropped: `𝒯_𝐧 f` and `ΔH_𝐧 f`
are bounded functions, and the equation holds for all `f, g ∈ L^p` (Lean for `𝒯_𝐧`; for `ΔH_𝐧` by hand from F1). The clauses are true as they are,
parallel to Phase 4, and contain the case `p = 2`. No change is needed. The stronger form of the clause in item 6 is
```lean
      (∀ n (f g : TorusLp d p),
        ∫ t, torusBlock n f t * conj (g t) ∂torusMeasure d =
          ∫ t, f t * conj (torusBlock n g t) ∂torusMeasure d) ∧
```
and the same with `torusHaarBlock` in item 7; then replace "for `f, g ∈ L^p ∩ L^2`" by "for `f, g ∈ L^p`" in F3 and in R32.

**F6 (note, pins).** Section 5 does not define `𝒯*_Λ` and `ℋ*_Λ` on `𝕋^d`; the definition is the one of tex:224-226. `𝕋^d` first appears at tex:728
and `L^p(𝕋^d)` at tex:738. In the table replace the pin of item 1 by "tex:721, 728, 738" and the pin of item 4 by "tex:224-226, 734-741"; in the
docstring of `torusMaximalSum` replace "(tex:734-741)" by "(tex:224-226, 734-741)".

**F7 (note, for SOURCE-FINDINGS.md; no change of the batch).**
- tex:827-833, 881-884: Lemmas `haarshift` (`p ≠ 2`) and `down` (`p = 2`) are false for "every array `Λ`". They need `|λ_k(n)| ≤ 1`, which is the
  normalization of tex:812-814 when they are used.
- tex:865-870: raising to the power `p` gives `≲`, so a factor greater than 1 in front of `‖ℋ*_Λ‖`, while the lemma has the factor 1. Minkowski's
  inequality on `[0,1)` repairs it.
- tex:827-873 can be shortened. For `h = 1` let `F(x) = f(2x)` on `[0,1/2)` and `-f(2x-1)` on `[1/2,1)`; then `ℋ*_Λ F(x) = (ℋ*_{Λ_1} f)(2x)`, so
  `‖ℋ*_{Λ_h}‖ ≤ ‖ℋ*_Λ‖` for `h ≥ 0`. For `h ≥ 1`, on each `I` with `|I| = 2^{-h}`, `ℋ*_{Λ_{-h}} g = ℋ*_Λ((g - H_{h-1}g)∘φ_I)∘φ_I^{-1}`, so
  `‖ℋ*_{Λ_{-h}}‖ ≤ 2‖ℋ*_Λ‖`, and `≤ ‖ℋ*_Λ‖` for `p = 2`. Both hold for every array (hand; the two identities also numerically).

## Not checked

Items 6-11 are not proved in this audit; their truth rests on the arguments marked "hand", on the blueprint and its review, and on the paper. The
library modules `Torus*.lean` were not read, except `TorusDefs.lean` and lists of names. By hand only: the orthonormality of the functions in F1, the
weak-type versions in F2, the boundedness used in F5 for `ΔH_𝐧`. The bound 0.8804 for `down` is a floating-point computation, not a proof. I did not
decide whether the additive constant in `down` is needed for other `p`.

## Recheck of the revised proposal

**Object.** The revised `PROPOSAL-PHASE5-2026-12-12.md`, compared with the version audited above (sha256 `90289f3f…34a4`). sha256 of the Lean block (the
bytes between the line "```lean" and the closing "```", with the final newline):

`25f6ec3d558311b47e29cf45a0f340ce8ef66e20b3efd717709d5633241c6808`

The line `@@STATUS@@` is a placeholder and was not judged. Item numbers in this section are those of the revised table (items 7-13 are the theorems).

**Verdict: PASS for this Lean block.** F1, F2, F3, F5, F6 and F7 are applied. F4 is applied when the status line is filled. The notes N1-N4 below do not
change the block.

**1. The diff.**
- *Lean block.* It elaborates; the only messages are the seven `sorry` warnings (Lean). The longest line has 98 characters. It now needs two more
  imports, `Mathlib.Analysis.SpecialFunctions.Pow.Real` and `FourierHaarMultipliers.Frozen.HaarMother`.
- *Items 4 and 9* are the text of F1, byte for byte (script). The theorem was proved in this audit for every `d` (Lean).
- *Items 7 and 8 without `MemLp`.* True: self-adjointness for all `f, g ∈ L^p` is now checked in Lean for `torusHaarBlock` too (`1 < p < ∞`, from
  item 9); before it was "hand". All other clauses are unchanged.
- *Names.* None of the seven theorem names occurs in the library modules. The twelve definitions do: eleven with
  identical bytes, `shiftArray` up to N4 (script).
- *T3 (item 10)* is unchanged. *`haarshift` and `down` (items 11, 12)* have the same statements; only the docstring of `haarshift` changed, to the F3 text.
- *Text.* Pins, R31, R32 and the counts (12 definitions, 7 theorems) are correct. R34 is correct: the counterexample for `haarshift` holds for every
  `p ≠ 2`, and the status of the one for `down` is stated honestly.

**2. Item 13 for every array.** True as stated, and it says what Lemma `up` says. Scratch file `AUD5/v2/Item13b.lean`; axioms `propext`,
`Classical.choice`, `Quot.sound` only.
- *It follows from items 10 and 11* as they are stated in the batch (Lean, with the two items as hypotheses). So its truth rests on these two.
- *Unbounded arrays, junk value.* If the hypothesis holds with `A`, then `|λ_k(n)| ≤ A` for all `k`, `n` (Lean, for every `d`, no summability
  assumed): for a character `e_𝐣`, `𝐣 ∈ Δ_𝐧`, only one term of the series is not `0`, so the `tsum` is `λ_k(𝐧) e_𝐣` for any `Λ`. So an array that is
  unbounded in `n` or in `k` satisfies the hypothesis only with `A = ∞`. For `A < ∞` all series converge (item 10 for `Λ/A`), and the value `0` of a
  divergent `tsum` plays no role.
- *`A = ∞`.* The conclusion is trivial for `f ≠ 0` if `C > 0`, and both sides are `0` for `f = 0` (Lean, `C > 0` in the proof).
- *`A = 0`.* Then `Λ = 0` and the left side is `0` (included in the Lean proof).
- *The source.* Item 13 implies both claims of Lemma `up` for every array, as inequalities between operator norms in `[0,∞]`, with `max(C,1)` as the
  constant of the source (Lean). The `+1` is not needed for either (hand: scaling).

**3. Rows 9-12 of `SOURCE-FINDINGS.md`** (sha256 of the file `9386f096…cab9`). All four are accurate in substance.
- *Row 9:* correct. `1 + 2√2/π = 1.3785²` is the shifted array (hand), 1.3713 bounds the norm for `Λ` itself (numerical). See N2.
- *Row 10:* correct (hand).
- *Row 11:* correct (hand); also in section A of the blueprint review.
- *Row 12:* "proved in Lean" is correct for T3: item 10 with the exact wording of the block follows from `torusMaximalSum_equiv` in `TorusMaximal.lean`
  without further work, with the three standard axioms only (Lean, with the compiled module present at the time of this check). See N3.

**Notes (none blocks the freeze).**
- *N1, R35.* "It follows from T3 and Lemma `haarshift`" skips a step, since both need `|λ_k(n)| ≤ 1`. Add after this sentence: "For a general array
  with `‖𝒯*_Λ‖ ≤ A < ∞`, testing on characters gives `|λ_k(n)| ≤ A`, and the normalized case is applied to `Λ/A`."
- *N2, row 9.* Say which norm is which. Replace "(norms 1.3785 and at most 1.3713; the second number is a floating-point bound, not a proof)" by
  "(`‖𝒯*_{Λ_1}‖ = 1.3785…` by hand, `‖𝒯*_Λ‖ ≤ 1.3713` by a floating-point bound, not a proof)".
- *N3, row 12.* tex:742 is a blank line; the pin should be tex:743-1006.
- *N4, for the freeze.* The docstring of `shiftArray` in `TorusShifts.lean` ("where `λ_k(𝐦) = 0`") differs from the block ("with `λ_k(𝐦) = 0`"), and the
  binder `{d : ℕ}` is explicit there. The frozen file should have the bytes of the block.

**Not checked in the recheck.** The proofs in the library modules `Torus*.lean` (only the axioms of T3). Items 11 and 12 are still not proved in this
audit.
