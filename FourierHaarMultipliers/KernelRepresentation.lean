-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.KernelOperator
public import FourierHaarMultipliers.Frozen.MaximalFunction
public import FourierHaarMultipliers.Frozen.TransitionKernel
public import FourierHaarMultipliers.Frozen.TransitionOperator
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import FourierHaarMultipliers.ApproxIdentity
import FourierHaarMultipliers.DyadicIntervalAPI
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The kernel representation (repn)

Source: display (repn), tex:301-304, asserted in the paper without proof; the operators are
those of tex:277-293. Author ruling R12 (docs/PROPOSAL-PHASE2-2026-12-12.md).

For a kernel family satisfying K1)-K4) and an a.e. measurable `f` with
`∫ (1 + |y|)^(-(1+δ)) |f(y)| dy < ∞`, every integral defining `𝒰_m f(u)` and the transition
kernel converges absolutely, `𝒰_m f` is locally integrable, and
`T_{h,n} f(x) = ∫ K_{h,n}(x,t) f(t) dt` for every `x`. The weighted hypothesis holds at
every `f` with `M_1 f(x₀) < ∞` for one point `x₀`, and for every `f ∈ L^p`, `1 ≤ p ≤ ∞`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

section Weight

/-- The weighted integrability hypothesis holds whenever the Hardy-Littlewood maximal function
`M_1 f` is finite at a single point `x₀` (tex:381-385 and tex:301-304). -/
theorem lintegral_weight_ne_top_of_maximalFunction_ne_top {δ : ℝ} {f : ℝ → ℂ} (hδ : 0 < δ)
    {x₀ : ℝ} (h : maximalFunction 1 f x₀ ≠ ⊤) :
    ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤ := by
  obtain ⟨C, -, hCt, hC⟩ := lintegral_enorm_mul_decay_le_maximalFunction hδ
  have h0 := hC 0 x₀ f
  simp only [zpow_zero, one_mul] at h0
  have hc : (0 : ℝ) < 1 + |x₀| := by positivity
  refine ne_top_of_le_ne_top
    (b := ENNReal.ofReal ((1 + |x₀|) ^ (1 + δ)) * (C * maximalFunction 1 f x₀))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hCt h)) ?_
  refine le_trans ?_ (mul_le_mul_right h0 _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  have hy : (0 : ℝ) < 1 + |y| := by positivity
  have hx : (0 : ℝ) < 1 + |x₀ - y| := by positivity
  have hle : 1 + |x₀ - y| ≤ (1 + |x₀|) * (1 + |y|) := by
    have := abs_sub (a := x₀) (b := y)
    nlinarith [abs_nonneg x₀, abs_nonneg y, mul_nonneg (abs_nonneg x₀) (abs_nonneg y)]
  have hp : (1 + |x₀ - y|) ^ (1 + δ) ≤ (1 + |x₀|) ^ (1 + δ) * (1 + |y|) ^ (1 + δ) := by
    rw [← Real.mul_rpow hc.le hy.le]
    exact Real.rpow_le_rpow hx.le hle (by linarith)
  have hy' : (0 : ℝ) < (1 + |y|) ^ (1 + δ) := Real.rpow_pos_of_pos hy _
  have hx' : (0 : ℝ) < (1 + |x₀ - y|) ^ (1 + δ) := Real.rpow_pos_of_pos hx _
  rw [Real.rpow_neg hy.le, mul_one_div, inv_eq_one_div, div_le_div_iff₀ hy' hx']
  linarith

/-- An `L^p` function, `1 ≤ p < ∞` given through finiteness of `∫ ‖f‖ₑ ^ p`, is integrable
against the weight. -/
private lemma lintegral_weight_ne_top_of_lintegral_rpow {δ p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : ∫⁻ y, ‖f y‖ₑ ^ p ≠ ⊤) :
    ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤ := by
  have hwi : ∫⁻ y : ℝ, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) ≠ ⊤ := by
    have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1 + δ)
      (by simp only [Module.finrank_self, Nat.cast_one]; linarith)).lintegral_lt_top
    simpa only [Real.norm_eq_abs] using this.ne
  have hwm : Measurable fun y : ℝ => ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) := by fun_prop
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hwi, hf⟩) ?_
  rw [← lintegral_add_left hwm]
  refine lintegral_mono fun y => ?_
  have hw1 : ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg y]) (by linarith)
  rcases le_total ‖f y‖ₑ 1 with h1 | h1
  · exact (mul_le_of_le_one_right' h1).trans le_self_add
  · refine (mul_le_of_le_one_left' hw1).trans (le_trans ?_ le_add_self)
    calc ‖f y‖ₑ = ‖f y‖ₑ ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le h1 hp

/-- Every `f ∈ L^p(ℝ)`, `1 ≤ p ≤ ∞`, satisfies the weighted integrability hypothesis of
(repn) (tex:301-304). -/
theorem lintegral_weight_ne_top_of_memLp {δ : ℝ} {f : ℝ → ℂ} (hδ : 0 < δ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : MemLp f p volume) :
    ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤ := by
  by_cases hpt : p = ⊤
  · subst hpt
    have hwi : ∫⁻ y : ℝ, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) ≠ ⊤ := by
      have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1 + δ)
        (by simp only [Module.finrank_self, Nat.cast_one]; linarith)).lintegral_lt_top
      simpa only [Real.norm_eq_abs] using this.ne
    have hb : eLpNormEssSup f volume ≠ ⊤ := by
      rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
      exact hf.eLpNorm_lt_top.ne
    refine ne_top_of_le_ne_top (b := (eLpNormEssSup f volume) *
      ∫⁻ y : ℝ, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))))
      (ENNReal.mul_ne_top hb hwi) ?_
    rw [← lintegral_const_mul' _ _ hb]
    refine lintegral_mono_ae ?_
    filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with y hy
    rw [mul_comm]
    gcongr
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hreal : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hpt hp
      simpa only [ENNReal.toReal_one] using this
    exact lintegral_weight_ne_top_of_lintegral_rpow hδ hreal
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hpt hf.eLpNorm_lt_top).ne

end Weight

section Representation

variable {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} {f : ℝ → ℂ}

/-- Uniform bound: under the weighted hypothesis, `∫ |K_m(u,y)| |f(y)| dy` is bounded uniformly
for `u` in a bounded neighbourhood of `x` (tex:301-304). -/
private lemma exists_bound (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ) (hδ : 0 < δ)
    (hw : ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤) (m : ℤ) (x r : ℝ)
    (hr : 0 ≤ r) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ u, |x - u| ≤ r → ∫⁻ y, ‖K m u y‖ₑ * ‖f y‖ₑ ≤ B := by
  have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  set A : ℝ := (1 + |x| + r) * (1 + ((2 : ℝ) ^ m)⁻¹) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨ENNReal.ofReal (μ * 2 ^ m * A ^ (1 + δ)) *
    ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw, fun u hu => ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((hK.norm_le m u y).trans ?_)
  have hD : (0 : ℝ) < 1 + 2 ^ m * |u - y| := by positivity
  have hY : (0 : ℝ) < 1 + |y| := by positivity
  have hle : 1 + |y| ≤ A * (1 + 2 ^ m * |u - y|) := by
    have h1 : |y| ≤ |x| + r + |u - y| := by
      have a1 : |y| ≤ |u| + |u - y| := by
        have := abs_sub_abs_le_abs_sub y u
        rw [abs_sub_comm y u] at this
        linarith
      have a2 : |u| ≤ |x| + |x - u| := by
        have := abs_sub_abs_le_abs_sub u x
        rw [abs_sub_comm u x] at this
        linarith
      linarith
    have h2 : |u - y| ≤ ((2 : ℝ) ^ m)⁻¹ * (1 + 2 ^ m * |u - y|) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
      have : 0 ≤ ((2 : ℝ) ^ m)⁻¹ * 1 := by positivity
      linarith
    have h3 : 1 ≤ 1 + 2 ^ m * |u - y| := by
      have : 0 ≤ (2 : ℝ) ^ m * |u - y| := by positivity
      linarith
    set T := 1 + (2 : ℝ) ^ m * |u - y|
    set I := ((2 : ℝ) ^ m)⁻¹
    have hI : 0 < I := by positivity
    have hc : 1 ≤ 1 + |x| + r := by
      have := abs_nonneg x
      linarith
    have e1 : 1 + |x| + r ≤ (1 + |x| + r) * T := le_mul_of_one_le_right (by linarith) h3
    have e2 : I * T ≤ (1 + |x| + r) * (I * T) := le_mul_of_one_le_left (by positivity) hc
    rw [hA]
    nlinarith
  have hp : (1 + |y|) ^ (1 + δ) ≤ A ^ (1 + δ) * (1 + 2 ^ m * |u - y|) ^ (1 + δ) := by
    rw [← Real.mul_rpow hA0.le hD.le]
    exact Real.rpow_le_rpow hY.le hle (by linarith)
  have hD' : (0 : ℝ) < (1 + 2 ^ m * |u - y|) ^ (1 + δ) := Real.rpow_pos_of_pos hD _
  have hY' : (0 : ℝ) < (1 + |y|) ^ (1 + δ) := Real.rpow_pos_of_pos hY _
  rw [Real.rpow_neg hY.le, ← div_eq_mul_inv, div_le_div_iff₀ hD' hY']
  calc μ * 2 ^ m * (1 + |y|) ^ (1 + δ)
      ≤ μ * 2 ^ m * (A ^ (1 + δ) * (1 + 2 ^ m * |u - y|) ^ (1 + δ)) := by gcongr
    _ = _ := by ring

/-- Joint integrability of `(u, y) ↦ K_m(u,y) f(y)` over `s × ℝ` for a bounded `s`. -/
private lemma integrable_prod_of_bound (hK : IsAdaptedKernelFamily μ δ K) (hf : AEMeasurable f)
    (m : ℤ) {s : Set ℝ} (hsm : MeasurableSet s) (hs : volume s ≠ ⊤) {B : ℝ≥0∞} (hBt : B ≠ ⊤)
    (hB : ∀ u ∈ s, ∫⁻ y, ‖K m u y‖ₑ * ‖f y‖ₑ ≤ B) :
    Integrable (fun p : ℝ × ℝ => K m p.1 p.2 * f p.2) ((volume.restrict s).prod volume) := by
  have hjoint : AEStronglyMeasurable (fun p : ℝ × ℝ => K m p.1 p.2 * f p.2)
      ((volume.restrict s).prod volume) :=
    (hK.measurable m).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  refine ⟨hjoint, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hjoint.eNorm]
  simp only [eNorm_mul]
  calc ∫⁻ u in s, ∫⁻ y, ‖K m u y‖ₑ * ‖f y‖ₑ ≤ ∫⁻ _ in s, B :=
        setLIntegral_mono' hsm hB
    _ = B * volume s := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top hBt.lt_top hs.lt_top

/-- Joint integrability over `s × ℝ` for a measurable `s ⊆ I_{n-1}(x)`. -/
private lemma integrable_prod_dyadic (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (hf : AEMeasurable f)
    (hw : ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤) (m n : ℤ) (x : ℝ)
    {s : Set ℝ} (hs : s ⊆ dyadicInterval (n - 1) x) (hsm : MeasurableSet s) :
    Integrable (fun p : ℝ × ℝ => K m p.1 p.2 * f p.2) ((volume.restrict s).prod volume) := by
  obtain ⟨B, hBt, hB⟩ := exists_bound hK hμ hδ hw m x ((2 : ℝ) ^ (-(n - 1))) (by positivity)
  refine integrable_prod_of_bound hK hf m hsm ?_ hBt fun u hu =>
    hB u (abs_sub_lt_of_mem_dyadicInterval (hs hu)).le
  exact ne_top_of_le_ne_top (by rw [volume_dyadicInterval]; exact ENNReal.ofReal_ne_top)
    (measure_mono hs)

/-- `y ↦ (∫_s K_m(a,y) da) f(y)` is integrable for a measurable `s ⊆ I_{n-1}(x)`. -/
private lemma integrable_setIntegral_mul (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (hf : AEMeasurable f)
    (hw : ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤) (m n : ℤ) (x : ℝ)
    {s : Set ℝ} (hs : s ⊆ dyadicInterval (n - 1) x) (hsm : MeasurableSet s) :
    Integrable fun y => (∫ a in s, K m a y) * f y := by
  have := (integrable_prod_dyadic hK hμ hδ hf hw m n x hs hsm).integral_prod_right
  simpa only [integral_mul_const] using this

/-- For fixed `u`, integrability of `y ↦ K_m(u,y) f(y)`. -/
theorem IsAdaptedKernelFamily.integrable_mul (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (hf : AEMeasurable f)
    (hw : ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤) (m : ℤ) (u : ℝ) :
    Integrable fun y => K m u y * f y := by
  obtain ⟨B, hBt, hB⟩ := exists_bound hK hμ hδ hw m u 0 le_rfl
  refine ⟨((hK.measurable m).comp measurable_prodMk_left).aestronglyMeasurable.mul
    hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [eNorm_mul]
  exact (hB u (by simp only [sub_self, abs_zero, le_refl])).trans_lt hBt.lt_top

/-- The operator `𝒰_m f` is integrable on every dyadic interval (tex:277-280, tex:301-304). -/
theorem IsAdaptedKernelFamily.integrableOn_kernelOperator (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) (hf : AEMeasurable f)
    (hw : ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤) (m n : ℤ) (x : ℝ) :
    IntegrableOn (kernelOperator K m f) (dyadicInterval n x) :=
  (integrable_prod_dyadic hK hμ hδ hf hw m n x (dyadicInterval_subset n x)
    (measurableSet_dyadicInterval n x)).integral_prod_left

/-- The transition kernel against `f` is integrable (tex:301-309). -/
theorem IsAdaptedKernelFamily.integrable_transitionKernel_mul
    (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ) (hδ : 0 < δ) (hf : AEMeasurable f)
    (hw : ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤) (n h : ℤ) (x : ℝ) :
    Integrable fun t => transitionKernel K h n x t * f t := by
  have j1 := (integrable_setIntegral_mul hK hμ hδ hf hw (n + h) n x
    (dyadicInterval_subset n x) (measurableSet_dyadicInterval n x)).smul ((2 : ℝ) ^ n)
  have j2 := (integrable_setIntegral_mul hK hμ hδ hf hw (n + h) n x subset_rfl
    (measurableSet_dyadicInterval (n - 1) x)).smul ((2 : ℝ) ^ (n - 1))
  refine (j1.sub j2).congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [transitionKernel, sub_mul, smul_mul_assoc, Pi.sub_apply, Pi.smul_apply]

/-- **(repn)**, tex:301-304: `T_{h,n} f(x) = ∫ K_{h,n}(x,t) f(t) dt`, under the weighted
integrability of `f` (ruling R12). -/
theorem transitionOperator_eq_integral (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (hf : AEMeasurable f)
    (hw : ∫⁻ y, ENNReal.ofReal ((1 + |y|) ^ (-(1 + δ))) * ‖f y‖ₑ ≠ ⊤) (n h : ℤ) (x : ℝ) :
    transitionOperator K h n f x = ∫ t, transitionKernel K h n x t * f t := by
  have hI1 := integrable_prod_dyadic hK hμ hδ hf hw (n + h) n x (dyadicInterval_subset n x)
    (measurableSet_dyadicInterval n x)
  have hI2 := integrable_prod_dyadic hK hμ hδ hf hw (n + h) n x subset_rfl
    (measurableSet_dyadicInterval (n - 1) x)
  have e1 := integral_integral_swap (f := fun u y => K (n + h) u y * f y) hI1
  have e2 := integral_integral_swap (f := fun u y => K (n + h) u y * f y) hI2
  have i1 := hI1.integral_prod_right
  have i2 := hI2.integral_prod_right
  simp only [integral_mul_const] at e1 e2 i1 i2
  change (2 : ℝ) ^ n • (∫ u in dyadicInterval n x, ∫ t, K (n + h) u t * f t) -
    (2 : ℝ) ^ (n - 1) • (∫ u in dyadicInterval (n - 1) x, ∫ t, K (n + h) u t * f t) = _
  have j1 : Integrable fun y =>
      (2 : ℝ) ^ n • ((∫ a in dyadicInterval n x, K (n + h) a y) * f y) :=
    i1.smul ((2 : ℝ) ^ n)
  have j2 : Integrable fun y =>
      (2 : ℝ) ^ (n - 1) • ((∫ a in dyadicInterval (n - 1) x, K (n + h) a y) * f y) :=
    i2.smul ((2 : ℝ) ^ (n - 1))
  rw [e1, e2, ← integral_smul, ← integral_smul, ← integral_sub j1 j2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [transitionKernel, sub_mul, smul_mul_assoc]

end Representation

end FourierHaarMultipliers
