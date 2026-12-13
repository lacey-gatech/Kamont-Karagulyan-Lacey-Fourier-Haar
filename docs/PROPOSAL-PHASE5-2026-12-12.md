# PROPOSAL — Phase 5 freeze batch (2026-12-12)

**Status: APPROVED by the author on 2026-12-12 ("Approve and freeze"), as the text with
sha256 `f88523551edc601d0a8e3336845bbdd423354d75d9d70e552c638a783f28ae78`, and frozen and sealed the
same day.** Only this passage has changed since: putting back "**Status: DRAFT, awaiting author
approval. Nothing below is frozen.** Audited by an independent" (one line; it replaces everything
from "**Status: APPROVED" to the last occurrence of "Audited by an independent") reproduces that
hash. The folder `phase5-prepared` mentioned below was deleted when
its proofs moved to `Internal/`, and `TorusDefs.lean` when its definitions moved to `Frozen/`. Audited by an independent
reader ([AUDIT-PHASE5-2026-12-12.md](AUDIT-PHASE5-2026-12-12.md), PASS WITH FINDINGS); all findings
are applied. Scope: Theorem T3, tex:734-741, with the definitions it needs, tex:721-732, and the
three shift lemmas of Section 5, tex:827-833, 881-884, 900-906.

Source: `Fourier_Haar_Multiplers.tex`,
sha256 `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`.
Proof plan: [BLUEPRINT-PHASE5-2026-12-12.md](BLUEPRINT-PHASE5-2026-12-12.md), refereed in
[BLUEPRINT-REVIEW-PHASE5-2026-12-12.md](BLUEPRINT-REVIEW-PHASE5-2026-12-12.md) (PASS). It uses no
external input. It is not the paper's proof: T3 is deduced from Theorem T1 by transference between
`𝕋^d` and `ℝ^d`, and the periodic kernels, the periodic Littlewood-Paley inequality, the Riesz
projections and the bootstrap of Section 5 are not used.

Items 7-13 are already proved in Lean with the exact wording below, without `sorry` and with the three
standard axioms only. The proofs rest on library modules that are finished but not imported by the
root module, because they use the definitions proposed here; see
[phase5-prepared](phase5-prepared/README.md).

| # | Declaration | Kind | Source pin |
|---|---|---|---|
| 1 | `torusMeasure`, `TorusLp` (`𝕋^d`, `L^p(𝕋^d)`) | defs | tex:721, 728, 738 |
| 2 | `frequencyBlock`, `torusBlock` (`Δ_n`, `𝒯_𝐧`) | defs | tex:721-728 |
| 3 | `torusHaarAverage`, `torusHaarDifference`, `torusTensorHaarDifference`, `torusHaarBlock` (`ΔH_𝐧`) | defs | tex:728-731 |
| 4 | `torusHaarFunction` (the Haar system of `[0,1)^d`) | def | tex:728-731 |
| 5 | `torusMaximalSum`, `torusWeakLpNorm` (`𝒯*_Λ`, `ℋ*_Λ`, weak `L^p`) | defs | tex:224-226, 734-741 |
| 6 | `shiftArray` (`Λ_𝐡`) | def | tex:805-807 |
| 7 | `torusBlock_resolution` (the `𝒯_𝐧` are a complete orthogonal family) | theorem | tex:726-732 |
| 8 | `torusHaarBlock_resolution` (the same for `ΔH_𝐧`) | theorem | tex:728-732 |
| 9 | `torusHaarBlock_ae_eq_sum_torusHaarFunction` (`ΔH_𝐧` projects onto the Haar block) | theorem | tex:728-731 |
| 10 | `torusMaximalSum_torusBlock_equiv_haar` (Theorem T3) | theorem | tex:734-741 |
| 11 | `torusMaximalSum_haar_shiftArray_le` (Lemma `haarshift`) | theorem | tex:827-833 |
| 12 | `torusMaximalSum_shiftArray_le_add_two` (Lemma `down`) | theorem | tex:881-884 |
| 13 | `torusMaximalSum_shiftArray_neg_le` (Lemma `up`) | theorem | tex:900-906 |

On approval, items 1-6 become frozen definitions (12 declarations) and items 7-13 frozen theorems.

## Rulings requested

R1-R28 carry over, in particular R18 (sums are unconditional sums in `L^p`, convergence is a
conclusion), R19 (a norm inequality is stated for every bound `A ∈ [0,∞]`) and R25 (the form of `∼`). New:

- **R29 — the torus.** `𝕋^d` is Mathlib's `UnitAddTorus (Fin d)`, the functions from `{1,…,d}` to
  `ℝ/ℤ`, with the Haar probability measure. `d = 0` is allowed (one point).
- **R30 — `𝒯_𝐧` on `L^p(𝕋^d)`.** tex:726-728 defines `𝒯_𝐧` on `L^2` as the projection onto the span of the
  characters `e^{2πi 𝐣·𝐱}`, `𝐣 ∈ Δ_𝐧`. This set is finite, so `𝒯_𝐧 f` is defined here directly as
  `∑_{𝐣∈Δ_𝐧} f^(𝐣) e^{2πi 𝐣·𝐱}`, `f^(𝐣) = ∫ e^{-2πi 𝐣·𝐱} f(𝐱) d𝐱`, for every `f ∈ L^p`, `p ≥ 1`. For `p = 2` this is
  that projection, because the characters are orthonormal.
- **R31 — `ΔH_𝐧` on `𝕋^d`.** In one variable `ΔH_0 f = ∫ f` and, for `n ≥ 1`, "the usual Haar block projections on
  `[0,1)`" are `ΔH_n = H_n - H_{n-1}`, as in (r15), where `H_n f(x)` is the mean value of `f` over the dyadic interval
  of length `2^{-n}` in `[0,1)` that contains the representative of `x`. The tensor product is the
  composition of these operators in the separate variables, as in R14. Item 9 says that the result is
  the usual Haar block projection: `ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧,𝐤}⟩ h_{𝐧,𝐤}`, a finite sum, where `h_{𝐧,𝐤}` is the product of the
  functions `1` (`n_j = 0`) and `h_{n_j-1,k_j}` (`n_j ≥ 1`). These functions are orthonormal, so for `p = 2` this is
  that projection (the orthonormality is not part of the batch).
- **R32 — complete orthogonal families.** tex:731-732 is a statement about `L^2(𝕋^d)`. Items 7 and 8
  state it in `L^p`, `1 < p < ∞`: `S_𝐦S_𝐧 = δ_{𝐦𝐧}S_𝐧`, `⟨S_𝐧 f, g⟩ = ⟨f, S_𝐧 g⟩` for all `f, g ∈ L^p`, and
  `∑_𝐧 S_𝐧 f = f` unconditionally in `L^p`. The case `p = 2` is the statement of the paper.
- **R33 — T3** has the form of T1 (R25): four implications, one constant `C` that depends on `d` and `p` only, the same
  `Λ` on both sides, `k ∈ {0,1,…}`. The summability of both series is a conclusion. There is no normalization
  `sup|λ| = 1` and no additive constant.
- **R34 — the shift lemmas** are stated for `d = 1`, as in the paper (tex:823-825). The paper says "every
  array `Λ`". Lemma `up` is stated for every array. Lemmas `haarshift` and `down` are stated for arrays with
  `|λ_k(n)| ≤ 1`, the normalization of tex:812-814, and this bound cannot be dropped: applied to `tΛ`,
  `t → ∞`, the two lemmas would hold without the additive constant, and that is false. For `haarshift`
  take `Λ ≡ 1`, `h = -1` and any `p ≠ 2`, since `I - ΔH_0` then has norm greater than 1. For `down` take `p = 2`, `h = 1`
  and the two rows `(0,1,1,0,…)`, `(0,1,-1,0,…)` (one of the two norms was bounded numerically by the auditor, not
  proved). The extension to `d > 1` in Remark `dimd` is not stated. The paper also uses the three lemmas
  for the weak norm (tex:1004-1005); those versions are not stated, and the proof of T3 here does not need
  any of the lemmas.
- **R35 — Lemma `up`, strengthened.** The paper has the factor `C_p` for `h = 1` and `C_p^h` for `h ≥ 0`. Item 13 has one
  constant for all `h ≥ 0`, which implies both. It follows from T3 and Lemma `haarshift`; for a general array
  with `‖𝒯*_Λ‖ ≤ A < ∞`, testing on characters gives `|λ_k(n)| ≤ A`, and the normalized case is applied to
  `Λ/max(A,1)`. Remark `sharpconst`
  (tex:956-962) explains why the argument of the paper loses a factor in each step; it is not contradicted,
  but the loss belongs to that argument and not to the inequality.

## Lean block

```lean
namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ}

/-- The Haar probability measure of `𝕋^d = (ℝ/ℤ)^d` (tex:721). -/
noncomputable abbrev torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- The complex space `L^p(𝕋^d)`. -/
abbrev TorusLp (d : ℕ) (p : ℝ≥0∞) : Type :=
  Lp ℂ p (torusMeasure d)

/-- The dyadic blocks `Δ_0 = {0}` and `Δ_n = {j : 2^{n-1} ≤ |j| < 2^n}`, `n ≥ 1`, of `ℤ`
(tex:721-726). -/
def frequencyBlock : ℕ → Finset ℤ
  | 0 => {0}
  | n + 1 => {j ∈ Finset.Ioo (-(2 : ℤ) ^ (n + 1)) (2 ^ (n + 1)) | 2 ^ n ≤ |j|}

/-- `𝒯_𝐧 f = ∑_{𝐣 ∈ Δ_𝐧} f^(𝐣) e^{2πi 𝐣·𝐱}` as an element of `L^p(𝕋^d)` (tex:726-728). -/
noncomputable def torusBlock {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : Fin d → ℕ) (f : TorusLp d p) :
    TorusLp d p :=
  ∑ j ∈ Fintype.piFinset fun i => frequencyBlock (n i),
    UnitAddTorus.mFourierCoeff f j •
      ContinuousMap.toLp p (torusMeasure d) ℂ (UnitAddTorus.mFourier j)

/-- The mean value of `f` over the dyadic interval of length `2^{-n}` of `[0,1)` that contains
`x`, for `f` on `𝕋 = ℝ/ℤ` (the averaging operator `H_n` of tex:285-289 on `[0,1)`). -/
noncomputable def torusHaarAverage (n : ℕ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  haarAverage n (fun t => f t) (AddCircle.equivIco 1 0 x)

/-- On `𝕋`: `ΔH_0 f = ∫ f` and `ΔH_n = H_n - H_{n-1}` for `n ≥ 1` (tex:728-730). -/
noncomputable def torusHaarDifference :
    ℕ → (UnitAddCircle → ℂ) → UnitAddCircle → ℂ
  | 0, f, _ => ∫ t, f t ∂AddCircle.haarAddCircle
  | n + 1, f, x => torusHaarAverage (n + 1) f x - torusHaarAverage n f x

/-- `ΔH_𝐧` on `𝕋^d`: the composition of the one-dimensional `ΔH_{n_j}` acting in the variables
`x_j`, the first variable outermost (tex:730-731). -/
noncomputable def torusTensorHaarDifference (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    UnitAddTorus (Fin d) → ℂ :=
  (List.finRange d).foldr
    (fun j g x => torusHaarDifference (n j) (fun s => g (Function.update x j s)) (x j)) f

/-- `ΔH_𝐧 f` as an element of `L^p(𝕋^d)`. The value `0` in the second case is not used for
`1 < p < ∞`. -/
noncomputable def torusHaarBlock {p : ℝ≥0∞} (n : Fin d → ℕ) (f : TorusLp d p) : TorusLp d p :=
  open scoped Classical in
  if hf : MemLp (torusTensorHaarDifference n f) p (torusMeasure d) then hf.toLp _ else 0

/-- The Haar system of `[0,1)^d` as functions on `𝕋^d` (tex:728-731): the product over `j` of
`1` if `n_j = 0`, and of `h_{n_j-1,k_j}(x_j)`, with `x_j` represented in `[0,1)`, if `n_j ≥ 1`. -/
noncomputable def torusHaarFunction (n k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∏ j, if n j = 0 then 1 else (2 : ℝ) ^ (((n j : ℝ) - 1) / 2) *
    haarMother ((2 : ℝ) ^ (n j - 1) * (AddCircle.equivIco 1 0 (x j) : ℝ) - k j)

/-- The maximal function `sup_k |∑_𝐧 λ_k(𝐧) u_𝐧|` of a sequence `u` in `L^p(𝕋^d)`, `𝐧 ∈ ℕ^d`; the
inner sum is the unconditional sum in `L^p`. With `u_𝐧 = 𝒯_𝐧 f` it is `𝒯*_Λ f`, with
`u_𝐧 = ΔH_𝐧 f` it is `ℋ*_Λ f` (tex:224-226, 734-741). -/
noncomputable def torusMaximalSum {p : ℝ≥0∞} [Fact (1 ≤ p)] (Λ : ℕ → (Fin d → ℕ) → ℂ)
    (u : (Fin d → ℕ) → TorusLp d p) (x : UnitAddTorus (Fin d)) : ℝ≥0∞ :=
  ⨆ k, ‖(∑' n, Λ k n • u n : TorusLp d p) x‖ₑ

/-- The quasi-norm of weak `L^p(𝕋^d)`: `sup_t t |{F > t}|^{1/p}`. -/
noncomputable def torusWeakLpNorm (F : UnitAddTorus (Fin d) → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * torusMeasure d {x | (t : ℝ≥0∞) < F x} ^ (1 / p.toReal)


/-- The shifted array `Λ_𝐡 = {λ_k(𝐧+𝐡)}`, with `λ_k(𝐦) = 0` for `𝐦 ∉ ℕ^d` (tex:805-807). -/
def shiftArray (h : Fin d → ℤ) (Λ : ℕ → (Fin d → ℕ) → ℂ) (k : ℕ) (n : Fin d → ℕ) : ℂ :=
  if ∀ i, 0 ≤ (n i : ℤ) + h i then Λ k fun i => ((n i : ℤ) + h i).toNat else 0

/-- `{𝒯_𝐧}`, `𝐧 ∈ ℕ^d`, is a complete family of mutually orthogonal projections on `𝕋^d`
(tex:726-732): `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for `f, g ∈ L^p`, where
`⟨f, g⟩` is the integral of `f` times the conjugate of `g`. Moreover `∑_𝐧 𝒯_𝐧 f = f`
unconditionally in `L^p`, `1 < p < ∞`. The source states the case `p = 2`. -/
theorem torusBlock_resolution :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
      (∀ m n (f : TorusLp d p),
        torusBlock m (torusBlock n f) = if m = n then torusBlock n f else 0) ∧
      (∀ n (f g : TorusLp d p),
        ∫ t, torusBlock n f t * conj (g t) ∂torusMeasure d =
          ∫ t, f t * conj (torusBlock n g t) ∂torusMeasure d) ∧
      ∀ f : TorusLp d p, HasSum (fun n => torusBlock n f) f := by sorry

/-- `{ΔH_𝐧}`, `𝐧 ∈ ℕ^d`, is a complete family of mutually orthogonal projections on `𝕋^d`
(tex:728-732), in the same sense as in `torusBlock_resolution`. The first claim says that
`torusHaarBlock` is `ΔH_𝐧` and not the junk value `0`. -/
theorem torusHaarBlock_resolution :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
      (∀ n (f : TorusLp d p),
        torusHaarBlock n f =ᵐ[torusMeasure d] torusTensorHaarDifference n f) ∧
      (∀ m n (f : TorusLp d p),
        torusHaarBlock m (torusHaarBlock n f) = if m = n then torusHaarBlock n f else 0) ∧
      (∀ n (f g : TorusLp d p),
        ∫ t, torusHaarBlock n f t * conj (g t) ∂torusMeasure d =
          ∫ t, f t * conj (torusHaarBlock n g t) ∂torusMeasure d) ∧
      ∀ f : TorusLp d p, HasSum (fun n => torusHaarBlock n f) f := by sorry

/-- `ΔH_𝐧` on `𝕋^d` is the projection onto the span of the `𝐧`-th Haar block of `[0,1)^d`
(tex:728-731): `0 ≤ k_j < 2^{n_j-1}` if `n_j ≥ 1`, and `k_j = 0` if `n_j = 0`. -/
theorem torusHaarBlock_ae_eq_sum_torusHaarFunction :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (n : Fin d → ℕ) (f : TorusLp d p),
      torusHaarBlock n f =ᵐ[torusMeasure d] fun x =>
        ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
          (∫ y, (torusHaarFunction n k y : ℂ) * f y ∂torusMeasure d) *
            torusHaarFunction n k x := by sorry

/-- Theorem T3 (tex:734-741). The constant `C` depends on `d` and `p` only. -/
theorem torusMaximalSum_torusBlock_equiv_haar :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ Λ : ℕ → (Fin d → ℕ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) →
      (∀ k (f : TorusLp d p), Summable fun n => Λ k n • torusBlock n f) ∧
      (∀ k (f : TorusLp d p), Summable fun n => Λ k n • torusHaarBlock n f) ∧
      ∀ A : ℝ≥0∞,
        ((∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure d) ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure d) ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure d) ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure d) ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
              C * A * eLpNorm f p (torusMeasure d)) := by sorry

/-- Lemma `haarshift` (tex:827-833), for arrays with `|λ_k(n)| ≤ 1`: the norm of `ℋ*_{Λ_h}` on
`L^p(𝕋)` is at most the norm of `ℋ*_Λ` plus a constant that depends on `p` only. -/
theorem torusMaximalSum_haar_shiftArray_le :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ (h : Fin 1 → ℤ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ), (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray h Λ) fun n => torusHaarBlock n f) p
          (torusMeasure 1) ≤ (A + C) * eLpNorm f p (torusMeasure 1) := by sorry

/-- Lemma `down` (tex:881-884), for arrays with `|λ_k(n)| ≤ 1`. -/
theorem torusMaximalSum_shiftArray_le_add_two :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (h : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ), (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray (fun _ => (h : ℤ)) Λ) fun n => torusBlock n f) p
          (torusMeasure 1) ≤ (A + 2) * eLpNorm f p (torusMeasure 1) := by sorry

/-- Lemma `up` (tex:900-906), for every array, with a constant that does not depend on `h`. The
source has `C_p` for `h = 1` and `C_p^h` for general `h`. -/
theorem torusMaximalSum_shiftArray_neg_le :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ (h : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (A : ℝ≥0∞),
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray (fun _ => -(h : ℤ)) Λ) fun n => torusBlock n f) p
          (torusMeasure 1) ≤ C * (A + 1) * eLpNorm f p (torusMeasure 1) := by sorry

end FourierHaarMultipliers
```
