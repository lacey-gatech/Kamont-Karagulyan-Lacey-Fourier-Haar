-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.MaximalFunction
public import FourierHaarMultipliers.Frozen.TransitionKernel
public import FourierHaarMultipliers.KernelFamily
public import FourierHaarMultipliers.NearField

import FourierHaarMultipliers.GridCounting
import FourierHaarMultipliers.KernelGridBound
import FourierHaarMultipliers.MaximalFunctionAPI
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The near field of the transition kernel via Hölder (tex:443-458)

Display (u56) in the proof of Lemma 2.3 (case `h ≥ 0`, term `A`). With `q' = q/(q-1)`:

* the grid bound `‖K_{h,n}(x,t)‖ ≲ 2^n (1 + 2^{n+h} d_n(t))^{-δ}` (y13) is used as a pointwise
  majorant, and Hölder's inequality is applied on `J_0 = nearField n x`;
* `(∫_{J_0} |g|^q)^{1/q} ≲ 2^{-n/q} M_q g(x)` since `J_0` lies in an interval of length
  `≤ 19 · 2^{-n}` containing `x`;
* `∫_{J_0} (1 + 2^{n+h} d_n)^{-q'δ} ≲ 2^{-(n+h)}` because `q'δ ≥ 2 > 1`;
* the powers combine, using `1/q + 1/q' = 1`, to `2^{-h/q'}`.
-/

public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal

variable {μ δ q : ℝ}

/-- `M_q`-bound on the near field. -/
private theorem lintegral_rpow_nearField_le (hq : 0 < q) (g : ℝ → ℂ) (n : ℤ) (x : ℝ) :
    (∫⁻ t in nearField n x, ‖g t‖ₑ ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (19 * (2 : ℝ) ^ (-n)) ^ (1 / q) * maximalFunction q g x := by
  obtain ⟨a, b, hax, hxb, hsub, hlen⟩ := exists_Ioo_nearField_subset n x
  have hab : 0 < b - a := sub_pos.mpr (hax.trans hxb)
  have h0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hab).ne'
  have havg := rpow_avg_le_maximalFunction q g hax hxb
  have hq1 : 0 ≤ 1 / q := by positivity
  calc (∫⁻ t in nearField n x, ‖g t‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono_set hsub) hq1
    _ = ENNReal.ofReal (b - a) ^ (1 / q) *
        ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ q) ^ (1 / q) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq1, ← mul_assoc,
          ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (19 * (2 : ℝ) ^ (-n)) ^ (1 / q) * maximalFunction q g x := by
        gcongr

/-- Real-number power identity. -/
private theorem power_identity (hq : 1 < q) (n h : ℤ) :
    (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(n + h))) ^ (1 / (q / (q - 1))) *
      ((2 : ℝ) ^ (-n)) ^ (1 / q) = (2 : ℝ) ^ (-((h : ℝ) * ((q - 1) / q))) := by
  have hq0 : q ≠ 0 := by positivity
  have hq1 : q - 1 ≠ 0 := by linarith
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  field_simp
  ring

/-- Near-field bound (u56, tex:443-458): Hölder on `J_0` against `M_q g (x)`. -/
theorem setLIntegral_nearField_transitionKernel_le_rpow (hμ : 0 < μ) (hδ : 0 < δ) (hq : 1 < q)
    (hqδ : 2 * (q - 1) ≤ δ * q) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ), AEMeasurable g → ∀ (n h : ℤ) (x : ℝ),
          ∫⁻ t in nearField n x, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ ≤
            C * (2 : ℝ≥0∞) ^ (-((h : ℝ) * ((q - 1) / q))) * maximalFunction q g x := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hrq : (q / (q - 1)).HolderConjugate q := hpq.symm
  have hr0 : 0 < q / (q - 1) := by positivity
  have hρ : 2 ≤ δ * (q / (q - 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hq1]
    exact hqδ
  have h36 : (0 : ℝ) < 36 ^ (1 / (q / (q - 1))) := by positivity
  have h19 : (0 : ℝ) < 19 ^ (1 / q) := by positivity
  refine ⟨ENNReal.ofReal (3 * μ / δ * 19 ^ (1 / q) * 36 ^ (1 / (q / (q - 1)))),
    (ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.ofReal_ne_top, ?_⟩
  intro K hK g hg n h x
  set r : ℝ := q / (q - 1) with hr
  have hA : 0 ≤ 3 * μ / δ * (2 : ℝ) ^ n := by positivity
  set G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (3 * μ / δ * (2 : ℝ) ^ n) *
    ENNReal.ofReal ((1 + (2 : ℝ) ^ (n + h) * gridDist n t) ^ (-δ)) with hG
  have hGm : Measurable G := by
    have := measurable_gridDist n
    rw [hG]
    fun_prop
  have step1 : ∀ t, ‖transitionKernel K h n x t‖ₑ ≤ G t := by
    intro t
    have hb := norm_transitionKernel_le_gridDist hK hμ hδ h n x t
    have hpos : 0 ≤ 1 + (2 : ℝ) ^ (n + h) * gridDist n t := by
      have := gridDist_nonneg n t
      positivity
    rw [← ofReal_norm, hG]
    simp only
    rw [← ENNReal.ofReal_mul hA, Real.rpow_neg hpos, ← div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal hb
  have step2 : ∫⁻ t in nearField n x, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ ≤
      ∫⁻ t in nearField n x, G t * ‖g t‖ₑ :=
    lintegral_mono fun t => by gcongr; exact step1 t
  have step3 : ∫⁻ t in nearField n x, G t * ‖g t‖ₑ ≤
      (∫⁻ t in nearField n x, G t ^ r) ^ (1 / r) *
        (∫⁻ t in nearField n x, ‖g t‖ₑ ^ q) ^ (1 / q) := by
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (nearField n x)) hrq
      hGm.aemeasurable hg.restrict.eNorm
    simpa only [Pi.mul_apply] using H
  have step4 : ∫⁻ t in nearField n x, G t ^ r ≤
      ENNReal.ofReal (3 * μ / δ * (2 : ℝ) ^ n) ^ r *
        ENNReal.ofReal (36 * (2 : ℝ) ^ (-(n + h))) := by
    have hpt : ∀ t, G t ^ r = ENNReal.ofReal (3 * μ / δ * (2 : ℝ) ^ n) ^ r *
        ENNReal.ofReal ((1 + (2 : ℝ) ^ (n + h) * gridDist n t) ^ (-(δ * r))) := by
      intro t
      have hpos : 0 ≤ 1 + (2 : ℝ) ^ (n + h) * gridDist n t := by
        have := gridDist_nonneg n t
        positivity
      rw [hG]
      simp only
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
      congr 1
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos _) hr0.le,
        ← Real.rpow_mul hpos, neg_mul]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)]
    gcongr
    refine (setLIntegral_nearField_one_add_gridDist_rpow_neg_le n (n + h) x
      (ρ := δ * r) (by linarith)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [div_le_iff₀ (by linarith)]
    linarith
  have step5 : (∫⁻ t in nearField n x, G t ^ r) ^ (1 / r) ≤
      ENNReal.ofReal (3 * μ / δ * (2 : ℝ) ^ n) *
        ENNReal.ofReal (36 * (2 : ℝ) ^ (-(n + h))) ^ (1 / r) := by
    calc (∫⁻ t in nearField n x, G t ^ r) ^ (1 / r)
        ≤ (ENNReal.ofReal (3 * μ / δ * (2 : ℝ) ^ n) ^ r *
          ENNReal.ofReal (36 * (2 : ℝ) ^ (-(n + h)))) ^ (1 / r) :=
          ENNReal.rpow_le_rpow step4 (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  have step6 := lintegral_rpow_nearField_le hq0 g n x
  calc ∫⁻ t in nearField n x, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ
      ≤ (ENNReal.ofReal (3 * μ / δ * (2 : ℝ) ^ n) *
          ENNReal.ofReal (36 * (2 : ℝ) ^ (-(n + h))) ^ (1 / r)) *
        (ENNReal.ofReal (19 * (2 : ℝ) ^ (-n)) ^ (1 / q) * maximalFunction q g x) :=
        step2.trans (step3.trans (mul_le_mul step5 step6 bot_le bot_le))
    _ = _ := by
        have e2 : (2 : ℝ≥0∞) ^ (-((h : ℝ) * ((q - 1) / q))) =
            ENNReal.ofReal ((2 : ℝ) ^ (-((h : ℝ) * ((q - 1) / q)))) := by
          rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        have hpi := power_identity hq n h
        rw [← hr] at hpi
        rw [e2, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity), ← hpi,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end FourierHaarMultipliers.Internal
