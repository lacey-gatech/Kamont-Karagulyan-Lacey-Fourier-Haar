-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.MaximalFunction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# API for the maximal function `M_q`

Basic estimates for the frozen definition
`FourierHaarMultipliers.maximalFunction` (tex:381-385, display (r24)):

* `rpow_avg_le_maximalFunction`: each `q`-average of `‖g‖` over an open
  interval containing `x` is dominated by `M_q g x`;
* `setLIntegral_le_maximalFunction` and
  `setLIntegral_le_maximalFunction_of_subset`: the `q = 1` workhorse bounds
  `∫⁻ ‖g‖ₑ ≤ |I| * M g x` for intervals (and subsets of intervals)
  containing `x`;
* `maximalFunction_one_le` and `maximalFunction_mono_exponent`:
  monotonicity of `M_q` in the exponent `q`, via Hölder's inequality applied
  to each interval average.

The frozen definition itself is in
`FourierHaarMultipliers/Frozen/MaximalFunction.lean` and is not modified
here.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

/-- Any `q`-average of `‖g‖` over an open interval containing `x` is
dominated by the maximal function `M_q g x` (tex:381-385). -/
theorem rpow_avg_le_maximalFunction (q : ℝ) (g : ℝ → ℂ) {x a b : ℝ}
    (hax : a < x) (hxb : x < b) :
    ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ q) ^ (1 / q) ≤
      maximalFunction q g x := by
  unfold maximalFunction
  exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hax <|
    le_iSup_of_le hxb le_rfl

/-- The `q = 1` workhorse estimate: the integral of `‖g‖ₑ` over an open
interval containing `x` is at most the interval length times the
Hardy–Littlewood maximal function `M g x = maximalFunction 1 g x`. -/
theorem setLIntegral_le_maximalFunction (g : ℝ → ℂ) {x a b : ℝ}
    (hax : a < x) (hxb : x < b) :
    ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ≤
      ENNReal.ofReal (b - a) * maximalFunction 1 g x := by
  have h0 : ENNReal.ofReal (b - a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hax.trans hxb))).ne'
  have h := rpow_avg_le_maximalFunction 1 g hax hxb
  simp only [ENNReal.rpow_one, one_div_one] at h
  calc ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ
      = ENNReal.ofReal (b - a) *
        ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ ENNReal.ofReal (b - a) * maximalFunction 1 g x :=
        mul_le_mul_right h _

/-- Monotone extension of `setLIntegral_le_maximalFunction`: the integral of
`‖g‖ₑ` over any subset of an open interval containing `x` is at most the
interval length times the Hardy–Littlewood maximal function. -/
theorem setLIntegral_le_maximalFunction_of_subset (g : ℝ → ℂ) {x a b : ℝ}
    {J : Set ℝ} (hJ : J ⊆ Set.Ioo a b) (hax : a < x) (hxb : x < b) :
    ∫⁻ t in J, ‖g t‖ₑ ≤ ENNReal.ofReal (b - a) * maximalFunction 1 g x :=
  (lintegral_mono_set hJ).trans (setLIntegral_le_maximalFunction g hax hxb)

/-- Power-mean inequality for interval averages of an `ℝ≥0∞`-valued
function: the plain average over `Set.Ioo a b` is at most the `r`-average,
for `1 ≤ r`. Hölder's inequality with the constant function `1`. -/
private theorem avg_le_avg_rpow {r : ℝ} (hr : 1 ≤ r) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Set.Ioo a b))) :
    (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, f t ≤
      ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, f t ^ r) ^ (1 / r) := by
  rcases hr.eq_or_lt with rfl | hr1
  · simp
  have h0 : ENNReal.ofReal (b - a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have htop : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrr' : r.HolderConjugate (Real.conjExponent r) :=
    Real.HolderConjugate.conjExponent hr1
  have hcon : 1 / Real.conjExponent r = 1 - 1 / r := by
    have h1 := hrr'.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have hholder :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (g := fun _ => (1 : ℝ≥0∞))
      (volume.restrict (Set.Ioo a b)) hrr' hf aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ, Real.volume_Ioo] at hholder
  calc (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, f t
      ≤ (ENNReal.ofReal (b - a))⁻¹ *
        ((∫⁻ t in Set.Ioo a b, f t ^ r) ^ (1 / r) *
          ENNReal.ofReal (b - a) ^ (1 / Real.conjExponent r)) :=
        mul_le_mul_right hholder _
    _ = (∫⁻ t in Set.Ioo a b, f t ^ r) ^ (1 / r) *
        ((ENNReal.ofReal (b - a))⁻¹ *
          ENNReal.ofReal (b - a) ^ (1 / Real.conjExponent r)) := by ring
    _ = (∫⁻ t in Set.Ioo a b, f t ^ r) ^ (1 / r) *
        (ENNReal.ofReal (b - a))⁻¹ ^ (1 / r) := by
        rw [hcon, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          ← ENNReal.rpow_neg_one (ENNReal.ofReal (b - a)),
          ← ENNReal.rpow_add _ _ h0 htop]
        have hexp : (-1 : ℝ) + (1 - 1 / r) = -(1 / r) := by ring
        rw [hexp]
    _ = ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, f t ^ r) ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hrr'.one_div_nonneg, mul_comm]

/-- The Hardy–Littlewood maximal function `M = M_1` is dominated by `M_q`
for every exponent `1 ≤ q` (tex:381-385): each plain interval average is at
most the corresponding `q`-average, by the power-mean inequality. -/
theorem maximalFunction_one_le {q : ℝ} (hq : 1 ≤ q) {g : ℝ → ℂ}
    (hg : AEMeasurable g) (x : ℝ) :
    maximalFunction 1 g x ≤ maximalFunction q g x := by
  unfold maximalFunction
  refine iSup_mono fun a => iSup_mono fun b => iSup_mono fun hax =>
    iSup_mono fun hxb => ?_
  simp only [ENNReal.rpow_one, one_div_one]
  exact avg_le_avg_rpow hq (hax.trans hxb) hg.restrict.eNorm

/-- Monotonicity of the maximal function in the exponent: `M_p ≤ M_q` for
`0 < p ≤ q` (in the source only `1 ≤ p ≤ q` is consumed). Follows from the
power-mean inequality applied to `‖g‖ₑ ^ p` with exponent `q / p`. -/
theorem maximalFunction_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {g : ℝ → ℂ} (hg : AEMeasurable g) (x : ℝ) :
    maximalFunction p g x ≤ maximalFunction q g x := by
  have hp' : p ≠ 0 := hp.ne'
  have hq' : q ≠ 0 := (hp.trans_le hpq).ne'
  unfold maximalFunction
  refine iSup_mono fun a => iSup_mono fun b => iSup_mono fun hax =>
    iSup_mono fun hxb => ?_
  have hab : a < b := hax.trans hxb
  have hr : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have key := avg_le_avg_rpow hr hab (f := fun t => ‖g t‖ₑ ^ p)
    (hg.restrict.eNorm.pow_const p)
  have hqp : ∀ t : ℝ, (‖g t‖ₑ ^ p) ^ (q / p) = ‖g t‖ₑ ^ q := fun t => by
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  simp only [hqp, one_div_div] at key
  calc ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ p) ^ (1 / p)
      ≤ (((ENNReal.ofReal (b - a))⁻¹ *
          ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ q) ^ (p / q)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow key (one_div_nonneg.mpr hp.le)
    _ = ((ENNReal.ofReal (b - a))⁻¹ *
          ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp

end FourierHaarMultipliers
