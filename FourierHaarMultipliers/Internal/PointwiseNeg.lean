-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.KernelEstimates
public import FourierHaarMultipliers.FarFieldBounds
public import FourierHaarMultipliers.ApproxIdentity
public import FourierHaarMultipliers.Annuli
public import FourierHaarMultipliers.MaximalFunctionAPI

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The case `h < 0` of Lemma 2.3 (tex:415-433)

* `setLIntegral_nearField_transitionKernel_le`: the near-field term `A` of display (y15a)
  (tex:423-426): `A ≤ 38 μ 2^h · M₁ g (x)`.
* `setLIntegral_compl_nearField_transitionKernel_le_of_neg`: the far-field term `B` of
  display (y15) (tex:427-432): `B ≤ C 2^{hδ} · M₁ g (x)`, with `C` depending only on `μ, δ`.
-/

public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal

variable {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}

private lemma ofReal_rpow_two (r : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ r) = (2 : ℝ≥0∞) ^ r := by
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma ofReal_zpow_two (m : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ m) = (2 : ℝ≥0∞) ^ (m : ℝ) := by
  rw [← Real.rpow_intCast, ofReal_rpow_two]

private lemma enorm_le_ofReal_of_norm_le {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) :
    ‖z‖ₑ ≤ ENNReal.ofReal r := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h

/-- Near-field term of Lemma 2.3 for `h < 0` (display (y15a), tex:423-426): by the trivial
bound `‖K_{h,n}(x,t)‖ ≤ 2μ 2^{n+h}` and `∫_{J_0} |g| ≤ 19 · 2^{-n} M₁ g (x)`, one gets
`∫_{J_0} |K_{h,n}(x,t)| |g(t)| dt ≤ 38 μ 2^h M₁ g (x)`. -/
theorem setLIntegral_nearField_transitionKernel_le (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) (g : ℝ → ℂ) (n h : ℤ) (x : ℝ) :
    ∫⁻ t in nearField n x, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ ≤
      ENNReal.ofReal (38 * μ) * (2 : ℝ≥0∞) ^ (h : ℝ) * maximalFunction 1 g x := by
  have h1 : ∫⁻ t in nearField n x, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ ≤
      ∫⁻ t in nearField n x, ENNReal.ofReal (2 * μ * (2 : ℝ) ^ (n + h)) * ‖g t‖ₑ :=
    lintegral_mono fun t => by
      gcongr
      exact enorm_le_ofReal_of_norm_le (norm_transitionKernel_le hK hμ hδ h n x t)
  have h2 := setLIntegral_nearFieldDilate_le_maximalFunction 0 n x g
  rw [nearFieldDilate_zero] at h2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  refine h1.trans ?_
  calc ENNReal.ofReal (2 * μ * (2 : ℝ) ^ (n + h)) * ∫⁻ t in nearField n x, ‖g t‖ₑ
      ≤ ENNReal.ofReal (2 * μ * (2 : ℝ) ^ (n + h)) *
        (ENNReal.ofReal (19 * 2 ^ (0 : ℕ) * (2 : ℝ) ^ (-n)) * maximalFunction 1 g x) := by
        gcongr
    _ = ENNReal.ofReal (38 * μ) * (2 : ℝ≥0∞) ^ (h : ℝ) * maximalFunction 1 g x := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_zpow_two,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have : (2 : ℝ) ^ (n + h) * (2 : ℝ) ^ (-n) = (2 : ℝ) ^ h := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      calc 2 * μ * (2 : ℝ) ^ (n + h) * (19 * 2 ^ (0 : ℕ) * (2 : ℝ) ^ (-n))
          = 38 * μ * ((2 : ℝ) ^ (n + h) * (2 : ℝ) ^ (-n)) := by ring
        _ = 38 * μ * (2 : ℝ) ^ h := by rw [this]

/-- Far-field term of Lemma 2.3 for `h < 0` (display (y15), tex:427-432): the kernel is
dominated by an approximate identity of scale `2^{-(n+h)}` with the factor `2^{hδ}`, so that
`∫_{J_0^c} |K_{h,n}(x,t)| |g(t)| dt ≤ C 2^{hδ} M₁ g (x)`, `C` depending only on `μ, δ`. -/
theorem setLIntegral_compl_nearField_transitionKernel_le_of_neg (hμ : 0 < μ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ) (n h : ℤ) (x : ℝ), h < 0 →
          ∫⁻ t in (nearField n x)ᶜ, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ ≤
            C * (2 : ℝ≥0∞) ^ ((h : ℝ) * δ) * maximalFunction 1 g x := by
  obtain ⟨C₀, hC₀0, hC₀top, hC₀⟩ := lintegral_enorm_mul_decay_le_maximalFunction hδ
  have hC2 : 0 < (1 + (2 : ℝ) ^ (1 + δ)) * μ * 2 ^ (1 + 2 * δ) := by positivity
  refine ⟨ENNReal.ofReal ((1 + (2 : ℝ) ^ (1 + δ)) * μ * 2 ^ (1 + 2 * δ)) * C₀,
    ?_, ?_, ?_⟩
  · exact mul_ne_zero (ENNReal.ofReal_pos.mpr hC2).ne' hC₀0
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₀top
  intro K hK g n h x hh
  set C₂ := (1 + (2 : ℝ) ^ (1 + δ)) * μ * 2 ^ (1 + 2 * δ) with hC₂
  set D : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal ((2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ)) with hD
  have hpt : ∀ t ∈ (nearField n x)ᶜ, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ ≤
      ENNReal.ofReal C₂ * (2 : ℝ≥0∞) ^ ((h : ℝ) * δ) * (D t * ‖g t‖ₑ) := by
    intro t ht
    have hb := norm_transitionKernel_le_farField_of_neg hK hμ hδ hh ht
    have h3 : ‖transitionKernel K h n x t‖ₑ ≤
        ENNReal.ofReal C₂ * (2 : ℝ≥0∞) ^ ((h : ℝ) * δ) * D t := by
      refine (enorm_le_ofReal_of_norm_le hb).trans (le_of_eq ?_)
      rw [hD]
      simp only
      rw [mul_assoc, ← ofReal_rpow_two, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hC₂]; ring
    calc _ ≤ (ENNReal.ofReal C₂ * (2 : ℝ≥0∞) ^ ((h : ℝ) * δ) * D t) * ‖g t‖ₑ := by gcongr
      _ = _ := by ring
  calc ∫⁻ t in (nearField n x)ᶜ, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ
      ≤ ∫⁻ t in (nearField n x)ᶜ,
          ENNReal.ofReal C₂ * (2 : ℝ≥0∞) ^ ((h : ℝ) * δ) * (D t * ‖g t‖ₑ) :=
        setLIntegral_mono' (measurableSet_nearField n x).compl hpt
    _ ≤ ∫⁻ t, ENNReal.ofReal C₂ * (2 : ℝ≥0∞) ^ ((h : ℝ) * δ) * (D t * ‖g t‖ₑ) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C₂ * (2 : ℝ≥0∞) ^ ((h : ℝ) * δ) * ∫⁻ t, D t * ‖g t‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (by rw [← ofReal_rpow_two]; exact ENNReal.ofReal_ne_top))
    _ ≤ ENNReal.ofReal C₂ * (2 : ℝ≥0∞) ^ ((h : ℝ) * δ) * (C₀ * maximalFunction 1 g x) := by
        gcongr; exact hC₀ (n + h) x g
    _ = _ := by ring

end FourierHaarMultipliers.Internal
