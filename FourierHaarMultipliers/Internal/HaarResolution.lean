-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import FourierHaarMultipliers.HaarBlockEstimates
import FourierHaarMultipliers.TensorHaarKernel
import FourierHaarMultipliers.TransferenceSeries

/-!
# Provider for `∑ ΔH_𝐧 = I`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/HaarResolution.lean`
(tex:211-214). `ΔH_𝐧` agrees with the bounded operator `haarL` of `TensorHaarKernel`; the
unconditional convergence `∑ ΔH_𝐧 f = f` is `hasSum_haarL` (blueprint section 4), and the
summability of `∑ λ_𝐧 ΔH_𝐧 f` for `|λ| ≤ 1` is the uniform multiplier bound of
`HaarBlockEstimates`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal

/-- **`∑ ΔH_𝐧 = I` in `L^p(ℝ^d)`** (tex:211-214), provider of the frozen
`FourierHaarMultipliers.hasSum_haarBlock`. -/
theorem hasSum_haarBlock :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ f : LpSpace d p,
      (∀ n, (haarBlock n f : LpSpace d p) =ᵐ[volume] tensorHaarDifference n f) ∧
      HasSum (fun n => haarBlock n f) f ∧
      ∀ lam : (Fin d → ℤ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) → Summable fun n => lam n • haarBlock n f := by
  intro d p _ hp hp' f
  refine ⟨fun n => ?_, ?_, fun lam hlam => ?_⟩
  · rw [haarBlock_eq_haarL hp hp']
    exact coeFn_haarL hp hp' n f
  · simpa only [haarBlock_eq_haarL hp hp'] using hasSum_haarL hp hp' f
  · obtain ⟨_, _, h⟩ := norm_tsum_smul_haarL_le d hp hp'
    simpa only [haarBlock_eq_haarL hp hp'] using (h lam hlam f).1

end FourierHaarMultipliers.Internal
