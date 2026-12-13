# PROPOSAL — Phase 4 freeze batch (2026-12-12)

**Status: APPROVED by the author on 2026-12-12 ("Approve and seal"), as the text with
sha256 `86963e5327dfba364c7469e1db222866a8ab59192c6c937170e859e404bd5273`, and frozen and sealed the
same day.** Only this passage has changed since: putting back "**Status: DRAFT, awaiting author
approval. Nothing below is frozen.** Audited by an independent" (one line, up to the word
"independent") reproduces that hash. The folder `phase4-prepared` mentioned below was deleted when
its proofs moved to `BlockMultiplier.lean` and `Internal/`. Audited by an independent
reader ([AUDIT-PHASE4-2026-12-12.md](AUDIT-PHASE4-2026-12-12.md), PASS WITH FINDINGS); all six
findings are applied. Scope: Theorem T1, tex:221-232, with the definitions it needs,
tex:182-214, and the Littlewood-Paley inequality used in its proof, tex:699-704.

Source: `Fourier_Haar_Multiplers.tex`,
sha256 `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`.
Proof plan: [BLUEPRINT-PHASE4-2026-12-12.md](BLUEPRINT-PHASE4-2026-12-12.md). It uses no
external input: it contains a proof of (sharpLP), which the paper cites from Zygmund and Stein.
Items 5-8 are already proved in Lean with the exact wording below, without `sorry` and with the
three standard axioms only; the proofs rest on library modules that are finished
(`SharpTransference.lean` and the modules it imports) and on the files in
[phase4-prepared](phase4-prepared/README.md), which wait for the approval of the definitions.

| # | Declaration | Kind | Source pin |
|---|---|---|---|
| 1 | `dyadicRectangle` (`D_𝐧`) | def | tex:207-210 |
| 2 | `fourierTransform` (`f^` for `f ∈ L^1`) | def | tex:204-206 |
| 3 | `IsBlockMultiplier` (`𝒯_𝐧`) | def (Prop) | tex:204-206 |
| 4 | `haarMother`, `haarFunction` (`h`, `h_{𝐧,𝐤}`) | defs | tex:182-200 |
| 5 | `haarBlock_ae_eq_tsum_haarFunction` | theorem | tex:201-202 |
| 6 | `exists_unique_blockMultiplier` | theorem | tex:204-214 |
| 7 | `blockMultiplier_squareFunction_equiv` ((sharpLP)) | theorem | tex:699-704 |
| 8 | `maximalSum_blockMultiplier_equiv_haar` (Theorem T1) | theorem | tex:221-232 |

On approval, items 1-4 become frozen definitions and items 5-8 frozen theorems.
`haarBlock` (`ΔH_𝐧`), `maximalSum`, `weakLpNorm`, `squareFunction` are the frozen definitions of
Phase 3.

## Rulings requested

R1-R22 carry over: R13 (`ℝ^d` is `Fin d → ℝ`; `d = 0` allowed), R18 (sums are unconditional sums
in `L^p`, convergence is a conclusion), R19 (a norm inequality is stated for every bound
`A ∈ [0,∞]`). New:

- **R23 — normalization.** `f^(ξ) = ∫ e^{-2πi x·ξ} f(x) dx`. The paper does not fix the
  normalization on `ℝ^d`; it uses `e^{2πi j·x}` on the torus (tex:728). T1 does not depend on
  it: without the `2π` the operators `𝒯_𝐧` are conjugated by the dilation `x ↦ 2πx`, which
  multiplies the `L^p` and the `L^{p,∞}` norm of every function by the same constant, so the
  operator norms in T1 do not change. `fourierTransform` is not Mathlib's `𝓕`, which needs an
  inner product space; the two agree on `EuclideanSpace ℝ (Fin d)`.
- **R24 — `𝒯_𝐧` on `L^p`.** (sharpblock) is a formula for the Fourier transform of `𝒯_𝐧 f`; the
  paper does not say for which `f`. Here `𝒯_𝐧` is a bounded operator on `L^p` for which
  `𝒯_𝐧 f(x) = ∫_{D_𝐧} e^{2πi x·ξ} f^(ξ) dξ` a.e. for every `f ∈ L^1 ∩ L^p`. All integrals are
  ordinary and converge absolutely. Item 6 says that there is exactly one such operator for
  `1 < p < ∞`. T1 and (sharpLP) are stated for every family with this property, that is, for
  this one. For `p = 2` it is the operator of (sharpblock) with the Fourier transform of `L^2`
  (checked in Lean by the auditor; not part of the batch).
- **R25 — `∼` in T1** is four implications, one for each direction of (T1-strong) and
  (T1-weak), with one constant `C`. It depends on `d` and `p` only, not on `Λ` (tex:215-217).
  Each implication compares `𝒯*_Λ` and `ℋ*_Λ` for the same `Λ` (tex:217-220). The index `k` runs
  over `{0,1,…}` in place of `k ≥ 1`, which is a relabelling.
- **R26 — (sharpLP)** is stated for one `p`, `1 < p < ∞`, with both inequalities. The paper cites
  it. It is proposed as a frozen theorem because it is of independent interest; T1 does
  not need it to be frozen.
- **R27 — the Haar side of T1.** tex:201-202 defines `ΔH_𝐧` as the orthogonal projection of `L^2`
  onto the closed span of `{h_{𝐧-𝟏,𝐤} : 𝐤 ∈ ℤ^d}`; `haarBlock` is the composition of one-dimensional
  differences, and R14 left open that they agree. Item 5 says that they do:
  `ΔH_𝐧 f = ∑_𝐤 ⟨f, h_{𝐧-𝟏,𝐤}⟩ h_{𝐧-𝟏,𝐤}` for `f ∈ L^p`. These Haar functions are orthonormal, so
  for `p = 2` this is that projection (the orthonormality is not part of the batch).
- **R28 — orthogonal projections, as a conclusion.** R21 reads "mutually orthogonal
  projections with sum `I`" as `S_𝐦S_𝐧 = δ_{𝐦𝐧}S_𝐧` and `∑ S_𝐧 f = f`. That was a hypothesis of T2. In
  item 6 it is a conclusion, so self-adjointness is stated too: `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for
  `f, g ∈ L^p ∩ L^2` (then `𝒯_𝐧 f ∈ L^2`, so both integrals converge; checked in Lean by the
  auditor, not part of the batch). tex:211-213 says the same of `{ΔH_𝐧}`: of this `∑ ΔH_𝐧 = I` is frozen
  (`hasSum_haarBlock`), `ΔH_𝐦ΔH_𝐧 = δ_{𝐦𝐧}ΔH_𝐧` is the ordinary theorem `haarL_haarL`, and
  self-adjointness can be read off from item 5. tex:212 also says that both families satisfy the
  Littlewood-Paley inequalities: for `{𝒯_𝐧}` this is item 7; for `{ΔH_𝐧}` it is (y21), proved in
  the library (`TensorLittlewoodPaley.lean`) and not frozen.

## Lean block

```lean
namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ}

/-- The dyadic rectangle `D_𝐧` (tex:207-210). -/
def dyadicRectangle (n : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {ξ | ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1)}

/-- The Fourier transform `∫ e^{-2πi x·ξ} f(x) dx` of an integrable function on `ℝ^d` (used in
tex:204-206; the normalization is ruling R23). -/
noncomputable def fourierTransform (f : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I * ∑ j, (x j : ℂ) * ξ j)) * f x

/-- `T` is the block multiplier `𝒯_𝐧` on `L^p(ℝ^d)` (tex:204-206): for `f ∈ L^1 ∩ L^p`, `T f` is
the inverse Fourier integral of `𝟙_{D_𝐧} f^`. By `exists_unique_blockMultiplier` there is exactly
one such bounded operator when `1 < p < ∞`. -/
def IsBlockMultiplier {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : Fin d → ℤ)
    (T : LpSpace d p →L[ℂ] LpSpace d p) : Prop :=
  ∀ f : LpSpace d p, Integrable f volume →
    T f =ᵐ[volume] fun x => ∫ ξ in dyadicRectangle n,
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (x j : ℂ) * ξ j) * fourierTransform f ξ

/-- The Haar function `h` of the real line (tex:182-191). -/
noncomputable def haarMother (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 / 2 then 1 else if 1 / 2 ≤ x ∧ x < 1 then -1 else 0

/-- The Haar functions `h_{𝐧,𝐤}(𝐱) = ∏_j 2^{n_j/2} h(2^{n_j} x_j - k_j)` (tex:193-200). -/
noncomputable def haarFunction (n k : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, (2 : ℝ) ^ ((n j : ℝ) / 2) * haarMother ((2 : ℝ) ^ n j * x j - k j)

/-- `ΔH_𝐧` is the projection onto the Haar block `{h_{𝐧-𝟏,𝐤} : 𝐤 ∈ ℤ^d}` (tex:201-202). At each
`𝐱` at most one term of the sum is not zero. -/
theorem haarBlock_ae_eq_tsum_haarFunction :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (n : Fin d → ℤ) (f : LpSpace d p),
      haarBlock n f =ᵐ[volume] fun x => ∑' k : Fin d → ℤ,
        (∫ y, (haarFunction (n - 1) k y : ℂ) * f y) * haarFunction (n - 1) k x := by sorry

/-- The multipliers `𝒯_𝐧` exist on `L^p`, `1 < p < ∞`, and are unique. They are mutually
orthogonal projections: `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for
`f, g ∈ L^p ∩ L^2`, where `⟨f, g⟩` is the integral of `f` times the conjugate of `g`. Moreover
`∑_𝐧 𝒯_𝐧 f = f` unconditionally in `L^p` (tex:204-214, the statements about `𝒯_𝐧`). -/
theorem exists_unique_blockMultiplier :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) ∧
      (∀ n (R : LpSpace d p →L[ℂ] LpSpace d p), IsBlockMultiplier n R → R = T n) ∧
      (∀ m n f, T m (T n f) = if m = n then T n f else 0) ∧
      (∀ n (f g : LpSpace d p), MemLp f 2 volume → MemLp g 2 volume →
        ∫ x, T n f x * conj (g x) = ∫ x, f x * conj (T n g x)) ∧
      ∀ f, HasSum (fun n => T n f) f := by sorry

/-- The Littlewood-Paley inequality for the sharp dyadic decomposition, (sharpLP)
(tex:699-704). -/
theorem blockMultiplier_squareFunction_equiv :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) → ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => T n f) p volume ≤ C * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ C * eLpNorm (squareFunction fun n => T n f) p volume := by sorry

/-- Theorem T1 (tex:221-232). The constant `C` depends on `d` and `p` only. -/
theorem maximalSum_blockMultiplier_equiv_haar :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) →
      ∀ Λ : ℕ → (Fin d → ℤ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) →
        (∀ k f, Summable fun n => Λ k n • T n f) ∧
        (∀ k (f : LpSpace d p), Summable fun n => Λ k n • haarBlock n f) ∧
        ∀ A : ℝ≥0∞,
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => T n f) p volume ≤ C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => T n f) p volume ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤
                C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => T n f) p ≤ C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => T n f) p ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤
                C * A * eLpNorm f p volume) := by sorry

end FourierHaarMultipliers
```
