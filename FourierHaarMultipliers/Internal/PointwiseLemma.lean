-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.MaximalFunction
public import FourierHaarMultipliers.Frozen.TransitionKernel
public import FourierHaarMultipliers.KernelFamily

import FourierHaarMultipliers.Internal.PointwiseFar
import FourierHaarMultipliers.Internal.PointwiseNear
import FourierHaarMultipliers.Internal.PointwiseNeg
import FourierHaarMultipliers.MaximalFunctionAPI
import FourierHaarMultipliers.NearField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Provider for Lemma 2.3 `pointwise`

The proof of the frozen theorem
`FourierHaarMultipliers.transitionKernel_lintegral_le` (tex:405-414, proof
tex:415-458) is proved here and assembled into the frozen anchor
`FourierHaarMultipliers.Frozen.PointwiseLemma`, whose statement may not
change.

The proof assembles the four case bounds: near field for every `h`
(`PointwiseNear`, `PointwiseNeg`) and far field for `h < 0` and `0 ≤ h` (`PointwiseNeg`,
`PointwiseFar`), upgraded from `M₁` to `M_q`, into the single decay rate
`2^{-c|h|}`, `c = min (δ/2) (min 1 ((q-1)/q))`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal

private lemma add_le_mul_mul {a b C₁ C₂ C p p₁ p₂ m m₁ m₂ : ℝ≥0∞}
    (ha : a ≤ C₁ * p₁ * m₁)
    (hb : b ≤ C₂ * p₂ * m₂) (hp₁ : p₁ ≤ p) (hp₂ : p₂ ≤ p)
    (hm₁ : m₁ ≤ m) (hm₂ : m₂ ≤ m) (hC : C₁ + C₂ ≤ C) : a + b ≤ C * p * m :=
  calc a + b ≤ C₁ * p * m + C₂ * p * m :=
        add_le_add (ha.trans (by gcongr)) (hb.trans (by gcongr))
    _ = (C₁ + C₂) * p * m := by rw [add_mul, add_mul]
    _ ≤ C * p * m := by gcongr

/-- **Lemma 2.3** (`pointwise`, tex:405-414, proof tex:415-458): assembly of the four case bounds
(near field for every `h`, far field for `h < 0` and for `0 ≤ h`) into the decay rate
`2^{-c|h|}`, `c = min (δ/2) (min 1 ((q-1)/q))`. -/
theorem transitionKernel_lintegral_le :
    ∀ {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ), AEMeasurable g →
          ∀ (n h : ℤ) (x : ℝ),
            (∫⁻ t, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ) ≤
              C * (2 : ℝ≥0∞) ^ (-(min (δ / 2) (min 1 ((q - 1) / q))) * |(h : ℝ)|) *
                maximalFunction q g x := by
  intro μ δ q hμ hδ hq hqδ
  obtain ⟨C₁, hC₁0, hC₁t, hC₁⟩ :=
    setLIntegral_compl_nearField_transitionKernel_le_of_neg hμ hδ
  obtain ⟨C₂, hC₂0, hC₂t, hC₂⟩ :=
    setLIntegral_compl_nearField_transitionKernel_le_of_nonneg hμ hδ
  obtain ⟨C₃, hC₃0, hC₃t, hC₃⟩ :=
    setLIntegral_nearField_transitionKernel_le_rpow hμ hδ hq hqδ
  refine ⟨ENNReal.ofReal (38 * μ) + C₁ + C₂ + C₃, ?_, ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
      (le_self_add.trans (le_self_add.trans le_self_add)))
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, hC₁t⟩, hC₂t⟩, hC₃t⟩
  intro K hK g hg n h x
  have hc1 : min (δ / 2) (min 1 ((q - 1) / q)) ≤ δ / 2 := min_le_left _ _
  have hc2 : min (δ / 2) (min 1 ((q - 1) / q)) ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : min (δ / 2) (min 1 ((q - 1) / q)) ≤ (q - 1) / q :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < min (δ / 2) (min 1 ((q - 1) / q)) :=
    lt_min (by positivity) (lt_min one_pos (div_pos (by linarith) (by linarith)))
  set c := min (δ / 2) (min 1 ((q - 1) / q)) with hc
  have hM : maximalFunction 1 g x ≤ maximalFunction q g x := maximalFunction_one_le hq.le hg x
  have hsplit : (∫⁻ t, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ) =
      (∫⁻ t in nearField n x, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ) +
        ∫⁻ t in (nearField n x)ᶜ, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ :=
    (lintegral_add_compl _ (measurableSet_nearField n x)).symm
  rw [hsplit]
  have hrpow : ∀ {a b : ℝ}, a ≤ b → (2 : ℝ≥0∞) ^ a ≤ (2 : ℝ≥0∞) ^ b :=
    fun hab => ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hab
  rcases lt_or_ge h 0 with hh | hh
  · have hh' : (h : ℝ) < 0 := by exact_mod_cast hh
    have habs : |(h : ℝ)| = -(h : ℝ) := abs_of_neg hh'
    have hA := setLIntegral_nearField_transitionKernel_le hK hμ hδ g n h x
    have hB := hC₁ K hK g n h x hh
    refine add_le_mul_mul hA hB (hrpow ?_) (hrpow ?_) hM hM ?_
    · rw [habs]; nlinarith
    · rw [habs]; nlinarith
    · exact le_self_add.trans le_self_add
  · have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
    have habs : |(h : ℝ)| = (h : ℝ) := abs_of_nonneg hh'
    have hA := hC₃ K hK g hg n h x
    have hB := hC₂ K hK g n h x hh
    refine add_le_mul_mul hA hB (hrpow ?_) (hrpow ?_) le_rfl hM ?_
    · rw [habs]; nlinarith
    · rw [habs]; nlinarith
    · rw [add_comm C₃ C₂]; exact add_le_add le_add_self le_rfl

end FourierHaarMultipliers.Internal
