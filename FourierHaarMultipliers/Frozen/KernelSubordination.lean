-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsSubordinate
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import FourierHaarMultipliers.Frozen.KernelOperator
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import FourierHaarMultipliers.Internal.KernelSubordination

/-!
# Corollary `C-smooth` (frozen)

Source: tex:646-657, pinned in `docs/SOURCE.md`. Rulings R15-R19 and R22: K6) is
not assumed.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

/-- Corollary `C-smooth` (tex:646-657), without hypothesis K6): `{𝒰_𝐧}` is subordinate to
itself, and `𝒰*_Λ` is bounded by `ℋ*_Λ` in the strong and in the weak norm. -/
theorem exists_isSubordinate_tensorKernelOperator :
    ∀ (d : ℕ) {μ δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
      [ENNReal.HolderConjugate p p'] (ν : ℕ), 0 < μ → 0 < δ → 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
      (∀ n (f : ℝ → ℂ), MemLp f p volume →
        kernelOperator K n (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelOperator K (n + i) f x)
            =ᵐ[volume] kernelOperator K n f ∧
        (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelOperator K (n + i) (kernelOperator K n f) x)
            =ᵐ[volume] kernelOperator K n f) →
      ∃ (U : LpFamily d p) (U' : LpFamily d p'),
        (∀ n f, U n f =ᵐ[volume] tensorKernelOperator K n f) ∧ IsSubordinate K ν C U U' ∧
        ∀ Λ : ℕ → (Fin d → ℤ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => U n f) p volume ≤ C * A * eLpNorm f p volume) ∧
          ((∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => haarBlock n f) p ≤ A * eLpNorm f p volume) →
            ∀ f : LpSpace d p,
              weakLpNorm (maximalSum Λ fun n => U n f) p ≤ C * A * eLpNorm f p volume) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.exists_isSubordinate_tensorKernelOperator
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
