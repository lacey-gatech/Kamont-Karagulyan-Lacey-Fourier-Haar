-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Annuli
public import FourierHaarMultipliers.FarFieldBounds
public import FourierHaarMultipliers.KernelFamily

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The far field of Lemma 2.3 for `h ≥ 0` (tex:415-443)

For `h ≥ 0` the part of `∫ |K_{h,n}(x,t)| |g(t)| dt` outside the near field
`J_0(n, x)` is at most `C · 2^{-hδ/2} · M g(x)` (display (y7), tex:435-443).
The proof sums over the annuli `J_{k+1} ∖ J_k`: on each, the far-field bound (y12)
and the distance floor give a pointwise bound, the maximal function controls
`∫_{J_{k+1}} |g|`, and the powers of `2^n` cancel to leave the geometric series
`∑ 2^{-kδ}`.
-/

public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal

variable {μ δ : ℝ}

/-- Pointwise bound for the transition kernel on the annulus `J_{k+1} ∖ J_k`. -/
private theorem norm_transitionKernel_le_on_annulus
    (hμ : 0 < μ) (hδ : 0 < δ) {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K)
    {n h : ℤ} (hh : 0 ≤ h) {x t : ℝ} {k : ℕ}
    (ht : t ∈ nearFieldDilate (k + 1) n x \ nearFieldDilate k n x) :
    ‖transitionKernel K h n x t‖ ≤
      (1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 3 * δ / 2) * (2 : ℝ) ^ (-(h : ℝ) * δ / 2) *
        ((2 : ℝ) ^ (-(n : ℝ) * δ) * (2 : ℝ) ^ (-((k : ℝ) - n) * (1 + δ))) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hnot : t ∉ nearField n x := by
    intro h0
    refine ht.2 ?_
    exact nearFieldDilate_mono (Nat.zero_le k) n x (by rw [nearFieldDilate_zero]; exact h0)
  have hfar := norm_transitionKernel_le_farField_of_nonneg hK hμ hδ hh hnot
  have hd := abs_sub_ge_of_mem_annulus ht
  have hz : (2 : ℝ) ^ (-n) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg]
  have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
  have hlow : (2 : ℝ) ^ ((k : ℝ) - n) ≤ |x - t| := by
    have : (2 : ℝ) ^ ((k : ℝ) - n) = (2 : ℝ) ^ k * (2 : ℝ) ^ (-n) := by
      rw [hz, h2k, ← Real.rpow_add h2, sub_eq_add_neg]
    rw [this]
    have hp : (0 : ℝ) < (2 : ℝ) ^ k * (2 : ℝ) ^ (-n) := by positivity
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) - n) := Real.rpow_pos_of_pos h2 _
  have hpow : (2 : ℝ) ^ (((k : ℝ) - n) * (1 + δ)) ≤ |x - t| ^ (1 + δ) := by
    rw [Real.rpow_mul h2.le]
    exact Real.rpow_le_rpow hpos.le hlow (by linarith)
  have hC : 0 ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 3 * δ / 2) * (2 : ℝ) ^ (-(n : ℝ) * δ) *
      (2 : ℝ) ^ (-(h : ℝ) * δ / 2) := by positivity
  refine hfar.trans ?_
  have hdiv : (1 : ℝ) / |x - t| ^ (1 + δ) ≤ (2 : ℝ) ^ (-((k : ℝ) - n) * (1 + δ)) := by
    rw [neg_mul, Real.rpow_neg h2.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos h2 _) hpow
  calc _ = ((1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 3 * δ / 2) * (2 : ℝ) ^ (-(n : ℝ) * δ) *
        (2 : ℝ) ^ (-(h : ℝ) * δ / 2)) * (1 / |x - t| ^ (1 + δ)) := by ring
    _ ≤ ((1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 3 * δ / 2) * (2 : ℝ) ^ (-(n : ℝ) * δ) *
        (2 : ℝ) ^ (-(h : ℝ) * δ / 2)) * (2 : ℝ) ^ (-((k : ℝ) - n) * (1 + δ)) :=
        mul_le_mul_of_nonneg_left hdiv hC
    _ = _ := by ring

/-- The product of the constants on the `k`-th annulus is a term of a geometric series. -/
private theorem const_identity (δ a c : ℝ) (n : ℤ) (k : ℕ) :
    c * a * ((2 : ℝ) ^ (-(n : ℝ) * δ) * (2 : ℝ) ^ (-((k : ℝ) - n) * (1 + δ))) *
        (19 * 2 ^ (k + 1) * (2 : ℝ) ^ (-n)) =
      38 * c * a * ((2 : ℝ) ^ (-δ)) ^ k := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hz : (2 : ℝ) ^ (-n) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg]
  have key : (2 : ℝ) ^ (-(n : ℝ) * δ) * (2 : ℝ) ^ (-((k : ℝ) - n) * (1 + δ)) *
      (2 ^ (k + 1) * (2 : ℝ) ^ (-n)) = 2 * ((2 : ℝ) ^ (-δ)) ^ k := by
    rw [hz, pow_succ, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_mul h2.le]
    have h1 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    calc _ = (2 : ℝ) ^ (-(n : ℝ) * δ + -((k : ℝ) - n) * (1 + δ) + (k : ℝ) + -(n : ℝ)) *
          2 := by
          rw [Real.rpow_add h2, Real.rpow_add h2, Real.rpow_add h2]; ring
      _ = _ := by
          rw [mul_comm]
          congr 2
          ring_nf
  calc _ = 19 * c * a * ((2 : ℝ) ^ (-(n : ℝ) * δ) * (2 : ℝ) ^ (-((k : ℝ) - n) * (1 + δ)) *
        (2 ^ (k + 1) * (2 : ℝ) ^ (-n))) := by ring
    _ = _ := by rw [key]; ring

/-- Bridge from the real bound to the extended-real bound. -/
private theorem enorm_le_ofReal {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) :
    ‖z‖ₑ ≤ ENNReal.ofReal r := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- **Far field for `h ≥ 0`** (display (y7), tex:435-443): outside the near field,
`∫ ‖K_{h,n}(x,t)‖ₑ ‖g(t)‖ₑ dt ≤ C · 2^{-hδ/2} · M g(x)`. -/
theorem setLIntegral_compl_nearField_transitionKernel_le_of_nonneg (hμ : 0 < μ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ) (n h : ℤ) (x : ℝ), 0 ≤ h →
          ∫⁻ t in (nearField n x)ᶜ, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ ≤
            C * (2 : ℝ≥0∞) ^ (-((h : ℝ) * (δ / 2))) * maximalFunction 1 g x := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  set c1 : ℝ := (1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 3 * δ / 2) with hc1
  have hc1pos : 0 < c1 := by positivity
  have hρ1 : ENNReal.ofReal ((2 : ℝ) ^ (-δ)) < 1 :=
    ENNReal.ofReal_lt_one.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ))
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ≠ 0 := fun h =>
    not_le.mpr hρ1 (tsub_eq_zero_iff_le.mp h)
  refine ⟨ENNReal.ofReal (38 * c1) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-δ)))⁻¹, ?_, ?_, ?_⟩
  · exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hsub)
  intro K hK g n h x hh
  have ha : (2 : ℝ≥0∞) ^ (-((h : ℝ) * (δ / 2))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(h : ℝ) * δ / 2)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.ofReal_rpow_of_pos h2]
    congr 2
    ring
  set a : ℝ := (2 : ℝ) ^ (-(h : ℝ) * δ / 2) with hadef
  have key : ∀ k : ℕ,
      (∫⁻ t in nearFieldDilate (k + 1) n x \ nearFieldDilate k n x,
        ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ) ≤
      ENNReal.ofReal (38 * c1 * a) * ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ^ k *
        maximalFunction 1 g x := by
    intro k
    set P : ℝ := c1 * a * ((2 : ℝ) ^ (-(n : ℝ) * δ) *
      (2 : ℝ) ^ (-((k : ℝ) - n) * (1 + δ))) with hP
    have hPnn : 0 ≤ P := by positivity
    calc (∫⁻ t in nearFieldDilate (k + 1) n x \ nearFieldDilate k n x,
          ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ)
        ≤ ∫⁻ t in nearFieldDilate (k + 1) n x \ nearFieldDilate k n x,
            ENNReal.ofReal P * ‖g t‖ₑ :=
          setLIntegral_mono' ((measurableSet_nearFieldDilate (k + 1) n x).diff
            (measurableSet_nearFieldDilate k n x)) fun t ht =>
            mul_le_mul_left (enorm_le_ofReal
              (norm_transitionKernel_le_on_annulus hμ hδ hK hh ht)) _
      _ = ENNReal.ofReal P *
            ∫⁻ t in nearFieldDilate (k + 1) n x \ nearFieldDilate k n x, ‖g t‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal P * ∫⁻ t in nearFieldDilate (k + 1) n x, ‖g t‖ₑ :=
          mul_le_mul_right (lintegral_mono_set Set.sdiff_subset) _
      _ ≤ ENNReal.ofReal P * (ENNReal.ofReal (19 * 2 ^ (k + 1) * (2 : ℝ) ^ (-n)) *
            maximalFunction 1 g x) :=
          mul_le_mul_right (setLIntegral_nearFieldDilate_le_maximalFunction (k + 1) n x g) _
      _ = ENNReal.ofReal (P * (19 * 2 ^ (k + 1) * (2 : ℝ) ^ (-n))) * maximalFunction 1 g x := by
          rw [ENNReal.ofReal_mul hPnn]
          ring
      _ = _ := by
          rw [hP, const_identity δ a c1 n k, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (Real.rpow_nonneg h2.le _)]
  rw [← iUnion_annulus_eq_compl_nearField n x]
  calc (∫⁻ t in ⋃ k : ℕ, nearFieldDilate (k + 1) n x \ nearFieldDilate k n x,
        ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ)
      ≤ ∑' k : ℕ, ∫⁻ t in nearFieldDilate (k + 1) n x \ nearFieldDilate k n x,
          ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (38 * c1 * a) * ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ^ k *
          maximalFunction 1 g x := tsum_le_tsum key
    _ = (∑' k : ℕ, ENNReal.ofReal (38 * c1 * a) *
          ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ^ k) * maximalFunction 1 g x :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (38 * c1 * a) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-δ)))⁻¹ * maximalFunction 1 g x := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = _ := by
        rw [ha, ENNReal.ofReal_mul (by positivity)]
        ring

end FourierHaarMultipliers.Internal
