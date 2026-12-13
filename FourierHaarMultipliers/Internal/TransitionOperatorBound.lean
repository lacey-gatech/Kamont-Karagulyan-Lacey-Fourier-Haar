-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.MaximalFunction
public import FourierHaarMultipliers.Frozen.PointwiseLemma
public import FourierHaarMultipliers.Frozen.TransitionKernel
public import FourierHaarMultipliers.Frozen.TransitionOperator
public import FourierHaarMultipliers.KernelFamily

import FourierHaarMultipliers.KernelRepresentation
import FourierHaarMultipliers.MaximalFunctionAPI

/-!
# Provider for the operator bound of Lemma 2.3

The proof of the frozen theorem `FourierHaarMultipliers.eNorm_transitionOperator_le` in
`FourierHaarMultipliers/Frozen/TransitionOperatorBound.lean` (tex:411-413, the sentence
"In particular") is developed here.

If `M_q g(x) = ⊤` the right-hand side is `⊤`. Otherwise `M_1 g(x) ≤ M_q g(x) < ⊤`, so the
representation (repn) of tex:301-304 holds (`transitionOperator_eq_integral`), and the bound
follows from the kernel bound `transitionKernel_lintegral_le` of Lemma 2.3 with the same
constant.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal

/-- Provider of the frozen operator bound `|T_{h,n} g(x)| ≲ γ^{|h|} M_q(g)(x)` of Lemma 2.3
(tex:411-413), with the same constant `C` as the kernel bound (tex:405-414). -/
theorem eNorm_transitionOperator_le :
    ∀ {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ), AEMeasurable g →
          ∀ (n h : ℤ) (x : ℝ),
            ‖transitionOperator K h n g x‖ₑ ≤
              C * (2 : ℝ≥0∞) ^ (-(min (δ / 2) (min 1 ((q - 1) / q))) * |(h : ℝ)|) *
                maximalFunction q g x := by
  intro μ δ q hμ hδ hq hqδ
  obtain ⟨C, hC0, hCt, hC⟩ :=
    FourierHaarMultipliers.transitionKernel_lintegral_le hμ hδ hq hqδ
  refine ⟨C, hC0, hCt, fun K hK g hg n h x => ?_⟩
  by_cases htop : maximalFunction q g x = ⊤
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero hC0 (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hw := lintegral_weight_ne_top_of_maximalFunction_ne_top hδ
    (ne_top_of_le_ne_top htop (maximalFunction_one_le hq.le hg x))
  rw [transitionOperator_eq_integral hK hμ hδ hg hw n h x]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp only [eNorm_mul]
  exact hC K hK g hg n h x

end FourierHaarMultipliers.Internal
