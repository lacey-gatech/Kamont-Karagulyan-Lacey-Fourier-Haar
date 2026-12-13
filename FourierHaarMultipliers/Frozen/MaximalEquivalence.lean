-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE4-2026-12-12.md),
-- audited in docs/AUDIT-PHASE4-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import FourierHaarMultipliers.Internal.MaximalEquivalence

/-!
# Theorem T1 (frozen)

Source: tex:221-232, pinned in `docs/SOURCE.md`. Rulings R18, R19, R24 and R25.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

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
                C * A * eLpNorm f p volume) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.maximalSum_blockMultiplier_equiv_haar
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
