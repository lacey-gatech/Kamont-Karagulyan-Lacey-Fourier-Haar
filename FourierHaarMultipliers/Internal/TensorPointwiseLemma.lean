-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.PointwiseLemma
public import FourierHaarMultipliers.Frozen.StrongMaximalFunction
public import FourierHaarMultipliers.Frozen.TensorTransitionKernel
public import FourierHaarMultipliers.KernelFamily

import FourierHaarMultipliers.MaximalFunctionENNReal
import FourierHaarMultipliers.StrongMaximalFunctionAPI
import FourierHaarMultipliers.TensorIteration
import Mathlib.Tactic.Linarith

/-!
# Provider for the `d`-dimensional pointwise bound `pointd`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TensorPointwiseLemma.lean`
(tex:487-491, display (pointd)) is proved here. The one-dimensional bound of Lemma 2.3
(`transitionKernel_lintegral_le`, tex:405-414) is upgraded to `ℝ≥0∞`-valued test functions
and iterated over the coordinates by `lintegral_prod_eNorm_mul_le`; the constant is `C ^ d`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal

/-- The exponent of the decay factor splits over the coordinates. -/
private lemma rpow_neg_mul_sum {d : ℕ} (c : ℝ) (a : Fin d → ℝ) :
    (2 : ℝ≥0∞) ^ (-c * ∑ j, a j) = ∏ j, (2 : ℝ≥0∞) ^ (-c * a j) := by
  rw [Finset.mul_sum]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, ENNReal.rpow_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ih]

/-- The extended norm of the product kernel is the product of the extended norms. -/
private lemma enorm_tensorTransitionKernel {d : ℕ} (K : ℤ → ℝ → ℝ → ℂ) (h n : Fin d → ℤ)
    (x t : Fin d → ℝ) :
    ‖tensorTransitionKernel K h n x t‖ₑ = ∏ j, ‖transitionKernel K (h j) (n j) (x j) (t j)‖ₑ := by
  rw [tensorTransitionKernel]
  simp only [← ofReal_norm, norm_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _]

/-- **The `d`-dimensional pointwise bound** (pointd), tex:487-491, provider of the frozen
`FourierHaarMultipliers.tensorTransitionKernel_lintegral_le`: Lemma 2.3 in each coordinate,
iterated, with constant `C ^ d`. -/
theorem tensorTransitionKernel_lintegral_le :
    ∀ (d : ℕ) {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : (Fin d → ℝ) → ℂ), AEMeasurable g →
          ∀ (n h : Fin d → ℤ) (x : Fin d → ℝ),
            (∫⁻ t, ‖tensorTransitionKernel K h n x t‖ₑ * ‖g t‖ₑ) ≤
              C * (2 : ℝ≥0∞) ^
                  (-(min (δ / 2) (min 1 ((q - 1) / q))) * ∑ j, |((h j : ℤ) : ℝ)|) *
                strongMaximalFunction q g x := by
  intro d μ δ q hμ hδ hq hqδ
  obtain ⟨C, hC0, hCt, hC⟩ :=
    FourierHaarMultipliers.transitionKernel_lintegral_le hμ hδ hq hqδ
  refine ⟨C ^ d, pow_ne_zero _ hC0, ENNReal.pow_ne_top hCt, ?_⟩
  intro K hK g hg n h x
  set c := min (δ / 2) (min 1 ((q - 1) / q))
  have hq0 : 0 < q := by linarith
  rw [rpow_neg_mul_sum]
  obtain ⟨φ, hφm, hφ⟩ := hg.eNorm
  have hL : ∫⁻ t, ‖tensorTransitionKernel K h n x t‖ₑ * ‖g t‖ₑ =
      ∫⁻ t, (∏ j, ‖transitionKernel K (h j) (n j) (x j) (t j)‖ₑ) * φ t :=
    lintegral_congr_ae (hφ.mono fun t ht => by
      simp only at ht ⊢
      rw [ht, enorm_tensorTransitionKernel])
  rw [hL, strongMaximalFunction_eq_eStrongMaximalFunction,
    eStrongMaximalFunction_congr_ae hφ x]
  refine lintegral_prod_eNorm_mul_le hq0 C
    (fun j => hK.measurable_transitionKernel (h j) (n j) (x j))
    (fun j => (2 : ℝ≥0∞) ^ (-c * |(h j : ℝ)|)) x (fun j ψ hψ => ?_) hφm
  refine lintegral_eNorm_mul_le_eMaximalFunction (mul_ne_zero hC0 ?_) hq0
    (fun g hg => hC K hK g hg _ _ _) hψ
  exact (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'

end FourierHaarMultipliers.Internal
