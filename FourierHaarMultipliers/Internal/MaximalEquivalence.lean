-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm
import FourierHaarMultipliers.BlockMultiplier
import FourierHaarMultipliers.Frozen.HaarResolution
import FourierHaarMultipliers.SharpTransference

/-!
# Provider for Theorem T1

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/MaximalEquivalence.lean`
(tex:221-232, proof tex:670-711). It is `maximalSum_sharpBlock_equiv`, which applies both parts
of Theorem T2 to the sharp blocks, read through `isBlockMultiplier_iff_hasSymbol`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Theorem T1 (tex:221-232). The constant `C` depends on `d` and `p` only. Provider of the
frozen `FourierHaarMultipliers.maximalSum_blockMultiplier_equiv_haar`. -/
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
                C * A * eLpNorm f p volume) := by
  intro d p _ hp hp'
  obtain ⟨C, hC⟩ := maximalSum_sharpBlock_equiv d hp hp'
  refine ⟨C, fun T hT Λ hΛ => ?_⟩
  obtain ⟨h1, h2⟩ := hC T (fun n => (isBlockMultiplier_iff_hasSymbol hp hp' n).1 (hT n)) Λ hΛ
  exact ⟨h1, fun k f => (FourierHaarMultipliers.hasSum_haarBlock d hp hp' f).2.2 (Λ k) (hΛ k),
    h2⟩

end FourierHaarMultipliers.Internal
