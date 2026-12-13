-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsSubordinate
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import FourierHaarMultipliers.Internal.HaarBlockDecay

/-!
# Proposition P1 (frozen)

Source: tex:523-535, pinned in `docs/SOURCE.md`. Rulings R15-R18 and R20.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

/-- Proposition P1 (tex:523-535). -/
theorem exists_haarBlock_sum_decay :
    ∀ {δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [ENNReal.HolderConjugate p p'],
      0 < δ → 1 < p → p < ⊤ →
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (d : ℕ) {μ : ℝ} (ν : ℕ), 0 < μ → ∃ C : ℝ,
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (B : ℝ≥0) (S : LpFamily d p) (S' : LpFamily d p'), IsSubordinate K ν B S S' →
          ∀ h : Fin d → ℤ, ∃ A A' : LpSpace d p →L[ℂ] LpSpace d p,
            (∀ f, HasSum (fun n => haarBlock n (S (n + h) f)) (A f)) ∧
            (∀ f, HasSum (fun n => S (n + h) (haarBlock n f)) (A' f)) ∧
            ‖A‖ + ‖A'‖ ≤ C * B * γ ^ ∑ j, |h j| :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.exists_haarBlock_sum_decay
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
