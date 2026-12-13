-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.KernelEstimates
public import FourierHaarMultipliers.NearField

import FourierHaarMultipliers.DecayIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid-distance decay of the transition kernel (tex:352-379)

Source: Section 2 of the paper, item 5 of the preliminary estimates.

* `IsAdaptedKernelFamily.integrable_fst`: `K_m(·,t)` is integrable on `ℝ` (consequence of K1));
* `norm_setIntegral_Ico_le_decay`: the interval bound (y22), tex:359-373, for `I = [a,b)`;
* `gridDist_le_abs_sub_dyadicLeft` and relatives: `d_n(t)` is at most the distance from `t`
  to each endpoint of `I_n(x)` and of `I_{n-1}(x)` (all endpoints lie in `2^{-n} ℤ`);
* `norm_transitionKernel_le_gridDist`: the bound (y13), tex:374-379.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory

variable {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}

/-! ### One-dimensional tail integrals -/

/-- Translation `u = s + t` of a half-line lintegral. -/
private lemma lintegral_Ioi_comp_sub (G : ℝ → ENNReal) (a t : ℝ) :
    ∫⁻ u in Set.Ioi a, G (u - t) = ∫⁻ s in Set.Ioi (a - t), G s := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self _ t]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.Ioi (a - t)
  · have hs' : s + t ∈ Set.Ioi a := by
      simp only [Set.mem_Ioi] at hs ⊢; linarith
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs', add_sub_cancel_right]
  · have hs' : s + t ∉ Set.Ioi a := by
      simp only [Set.mem_Ioi, not_lt] at hs ⊢; linarith
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

/-- Reflection `u = t - s` of a half-line lintegral. -/
private lemma lintegral_Iio_comp_sub (G : ℝ → ENNReal) (b t : ℝ) :
    ∫⁻ u in Set.Iio b, G (t - u) = ∫⁻ s in Set.Ioi (t - b), G s := by
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_sub_left_eq_self (Set.indicator (Set.Ioi (t - b)) G) t]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.Iio b
  · have hs' : t - s ∈ Set.Ioi (t - b) := by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hs ⊢; linarith
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
  · have hs' : t - s ∉ Set.Ioi (t - b) := by
      simp only [Set.mem_Iio, Set.mem_Ioi, not_lt] at hs ⊢; linarith
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

/-- The tail integral of the K1) majorant profile. -/
private lemma lintegral_tail_majorant (hμ : 0 < μ) (hδ : 0 < δ) (m : ℤ) {d : ℝ} (hd : 0 ≤ d) :
    ∫⁻ s in Set.Ioi d, ENNReal.ofReal (μ * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * s) ^ (-(1 + δ))) =
      ENNReal.ofReal (μ / δ / (1 + (2 : ℝ) ^ m * d) ^ δ) := by
  have hc : 0 < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hρ : (1 : ℝ) < 1 + δ := by linarith
  have hmul : ∀ s : ℝ, ENNReal.ofReal (μ * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * s) ^ (-(1 + δ))) =
      ENNReal.ofReal (μ * (2 : ℝ) ^ m) * ENNReal.ofReal ((1 + (2 : ℝ) ^ m * s) ^ (-(1 + δ))) :=
    fun s => ENNReal.ofReal_mul (mul_nonneg hμ.le hc.le)
  simp_rw [hmul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioi_one_add_mul_rpow_neg hc hρ hd, ← ENNReal.ofReal_mul (mul_nonneg hμ.le hc.le)]
  congr 1
  have hp : 0 < 1 + (2 : ℝ) ^ m * d := by positivity
  have h1 : (1 + (2 : ℝ) ^ m * d) ^ (1 - (1 + δ)) = ((1 + (2 : ℝ) ^ m * d) ^ δ)⁻¹ := by
    rw [← Real.rpow_neg hp.le]; congr 1; ring
  have hq : 0 < (1 + (2 : ℝ) ^ m * d) ^ δ := Real.rpow_pos_of_pos hp δ
  rw [h1]
  have : (1 + δ - 1) = δ := by ring
  rw [this]
  field_simp

/-- K1) in the `ofReal`-majorant form. -/
private lemma ofReal_norm_le (hK : IsAdaptedKernelFamily μ δ K) (m : ℤ)
    (u t : ℝ) :
    ENNReal.ofReal ‖K m u t‖ ≤
      ENNReal.ofReal (μ * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * |u - t|) ^ (-(1 + δ))) := by
  refine ENNReal.ofReal_le_ofReal ((hK.norm_le m u t).trans (le_of_eq ?_))
  rw [Real.rpow_neg (by positivity), div_eq_mul_inv]

/-- Right tail of the K1) bound: `∫_{[a,∞)} ‖K_m(u,t)‖ du ≲ (1 + 2^m (a-t))^(-δ)` for `t ≤ a`. -/
private lemma lintegral_Ici_norm_le (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (m : ℤ) {a t : ℝ} (hta : t ≤ a) :
    ∫⁻ u in Set.Ici a, ENNReal.ofReal ‖K m u t‖ ≤
      ENNReal.ofReal (μ / δ / (1 + (2 : ℝ) ^ m * (a - t)) ^ δ) := by
  calc ∫⁻ u in Set.Ici a, ENNReal.ofReal ‖K m u t‖
      ≤ ∫⁻ u in Set.Ici a, ENNReal.ofReal
          (μ * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * (u - t)) ^ (-(1 + δ))) := by
        refine setLIntegral_mono' measurableSet_Ici fun u hu => ?_
        have hu' : 0 ≤ u - t := by simp only [Set.mem_Ici] at hu; linarith
        have := ofReal_norm_le hK m u t
        rwa [abs_of_nonneg hu'] at this
    _ = ∫⁻ u in Set.Ioi a, ENNReal.ofReal
          (μ * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * (u - t)) ^ (-(1 + δ))) :=
        (setLIntegral_congr Ioi_ae_eq_Ici).symm
    _ = _ := by
        rw [lintegral_Ioi_comp_sub
          (fun s => ENNReal.ofReal (μ * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * s) ^ (-(1 + δ)))) a t,
          lintegral_tail_majorant hμ hδ m (by linarith)]

/-- Left tail of the K1) bound: `∫_{(-∞,b)} ‖K_m(u,t)‖ du ≲ (1 + 2^m (t-b))^(-δ)` for `b ≤ t`. -/
private lemma lintegral_Iio_norm_le (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (m : ℤ) {b t : ℝ} (hbt : b ≤ t) :
    ∫⁻ u in Set.Iio b, ENNReal.ofReal ‖K m u t‖ ≤
      ENNReal.ofReal (μ / δ / (1 + (2 : ℝ) ^ m * (t - b)) ^ δ) := by
  calc ∫⁻ u in Set.Iio b, ENNReal.ofReal ‖K m u t‖
      ≤ ∫⁻ u in Set.Iio b, ENNReal.ofReal
          (μ * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * (t - u)) ^ (-(1 + δ))) := by
        refine setLIntegral_mono' measurableSet_Iio fun u hu => ?_
        have hu' : 0 ≤ t - u := by simp only [Set.mem_Iio] at hu; linarith
        have := ofReal_norm_le hK m u t
        rwa [abs_sub_comm, abs_of_nonneg hu'] at this
    _ = _ := by
        rw [lintegral_Iio_comp_sub
          (fun s => ENNReal.ofReal (μ * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ m * s) ^ (-(1 + δ)))) b t,
          lintegral_tail_majorant hμ hδ m (by linarith)]

/-- Norm of a set integral against the lintegral of the norm. -/
private lemma norm_setIntegral_le_lintegral {f : ℝ → ℂ} (S : Set ℝ) :
    ‖∫ u in S, f u‖ ≤ (∫⁻ u in S, ENNReal.ofReal ‖f u‖).toReal :=
  norm_integral_le_lintegral_norm f

/-- Real tail bounds from lintegral tail bounds. -/
private lemma norm_setIntegral_le_of_lintegral {f : ℝ → ℂ} {S : Set ℝ} {B : ℝ}
    (h : ∫⁻ u in S, ENNReal.ofReal ‖f u‖ ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    ‖∫ u in S, f u‖ ≤ B :=
  (norm_setIntegral_le_lintegral S).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB))

/-- Measurability of `u ↦ K m u t`. -/
private lemma measurable_fst (hK : IsAdaptedKernelFamily μ δ K) (m : ℤ) (t : ℝ) :
    Measurable fun u => K m u t :=
  (hK.measurable m).comp (measurable_id.prodMk measurable_const)

/-- `K_m(·,t)` is integrable on `ℝ`: it is measurable and dominated by the integrable K1)
profile `μ 2^m (1 + 2^m |u-t|)^(-(1+δ))` (used at tex:362-373). -/
theorem IsAdaptedKernelFamily.integrable_fst (hK : IsAdaptedKernelFamily μ δ K)
    (hδ : 0 < δ) (m : ℤ) (t : ℝ) : Integrable (fun u => K m u t) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · have hzero : (fun u => K m u t) = fun _ => 0 := by
      funext u
      have h1 := hK.norm_le m u t
      have h2 : μ * (2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |u - t|) ^ (1 + δ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hμ (by positivity))
          (by positivity)
      exact norm_le_zero_iff.mp (h1.trans h2)
    rw [hzero]
    exact integrable_zero _ _ _
  · have hmeas := (measurable_fst hK m t).aestronglyMeasurable (μ := volume)
    have hR : IntegrableOn (fun u => K m u t) (Set.Ici t) := by
      refine ⟨hmeas.restrict, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simp only [← ofReal_norm]
      exact lt_of_le_of_lt (by simpa using lintegral_Ici_norm_le hK hμ hδ m (le_refl t))
        ENNReal.ofReal_lt_top
    have hL : IntegrableOn (fun u => K m u t) (Set.Iio t) := by
      refine ⟨hmeas.restrict, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simp only [← ofReal_norm]
      exact lt_of_le_of_lt (lintegral_Iio_norm_le hK hμ hδ m (le_refl t)) ENNReal.ofReal_lt_top
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := t)]
    exact hL.union hR

/-! ### The interval bound (y22) -/

/-- Monotonicity of the decay factor in the distance. -/
private lemma div_rpow_le {c d M : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hd : 0 ≤ M) (hMd : M ≤ d)
    (C : ℝ) (hC : 0 ≤ C) : C / (1 + c * d) ^ δ ≤ C / (1 + c * M) ^ δ := by
  have hp : 0 < (1 + c * M) ^ δ := Real.rpow_pos_of_pos (by positivity) δ
  refine div_le_div_of_nonneg_left hC hp ?_
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) hδ.le

/-- The interval bound (y22), tex:359-373, for `I = [a,b)`: the integral of `K_m(·,t)` over `I`
decays like `(1 + 2^m min{|t-a|,|t-b|})^(-δ)`. -/
theorem norm_setIntegral_Ico_le_decay (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (m : ℤ) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    ‖∫ u in Set.Ico a b, K m u t‖ ≤
      2 * μ / δ / (1 + (2 : ℝ) ^ m * min |t - a| |t - b|) ^ δ := by
  have hc : 0 < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hμδ : 0 ≤ μ / δ := by positivity
  have hM0 : 0 ≤ min |t - a| |t - b| := le_min (abs_nonneg _) (abs_nonneg _)
  have hpos : 0 < (1 + (2 : ℝ) ^ m * min |t - a| |t - b|) ^ δ :=
    Real.rpow_pos_of_pos (by positivity) δ
  have hhalf : μ / δ / (1 + (2 : ℝ) ^ m * min |t - a| |t - b|) ^ δ ≤
      2 * μ / δ / (1 + (2 : ℝ) ^ m * min |t - a| |t - b|) ^ δ := by
    refine div_le_div_of_nonneg_right ?_ hpos.le
    rw [mul_div_assoc]; nlinarith
  -- right tail bound for `t ≤ a`
  have hRt : ∀ {a' : ℝ} (S : Set ℝ), S ⊆ Set.Ici a' → t ≤ a' →
      ‖∫ u in S, K m u t‖ ≤ μ / δ / (1 + (2 : ℝ) ^ m * (a' - t)) ^ δ := by
    intro a' S hS hta
    refine norm_setIntegral_le_of_lintegral ((lintegral_mono_set hS).trans
      (lintegral_Ici_norm_le hK hμ hδ m hta)) (by positivity)
  have hLt : ∀ {b' : ℝ} (S : Set ℝ), S ⊆ Set.Iio b' → b' ≤ t →
      ‖∫ u in S, K m u t‖ ≤ μ / δ / (1 + (2 : ℝ) ^ m * (t - b')) ^ δ := by
    intro b' S hS hbt
    refine norm_setIntegral_le_of_lintegral ((lintegral_mono_set hS).trans
      (lintegral_Iio_norm_le hK hμ hδ m hbt)) (by positivity)
  rcases le_or_gt t a with hta | hat
  · have h1 := hRt (Set.Ico a b) Set.Ico_subset_Ici_self hta
    have hMle : min |t - a| |t - b| ≤ a - t := by
      refine (min_le_left _ _).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h1.trans ((div_rpow_le hc hδ hM0 hMle _ hμδ).trans hhalf)
  rcases le_or_gt b t with hbt | htb
  · have h1 := hLt (Set.Ico a b) Set.Ico_subset_Iio_self hbt
    have hMle : min |t - a| |t - b| ≤ t - b := by
      refine (min_le_right _ _).trans ?_
      rw [abs_of_nonneg (by linarith)]
    exact h1.trans ((div_rpow_le hc hδ hM0 hMle _ hμδ).trans hhalf)
  -- `a < t < b`: use cancellation in the first variable
  have hint := hK.integrable_fst hδ m t
  have hIio : ∫ u in Set.Iio a ∪ Set.Ico a b, K m u t =
      (∫ u in Set.Iio a, K m u t) + ∫ u in Set.Ico a b, K m u t :=
    setIntegral_union (Set.disjoint_left.mpr fun u hu hu' => by
      simp only [Set.mem_Iio, Set.mem_Ico] at hu hu'; linarith) measurableSet_Ico
      hint.integrableOn hint.integrableOn
  have hall : ∫ u in Set.Iio b ∪ Set.Ici b, K m u t =
      (∫ u in Set.Iio b, K m u t) + ∫ u in Set.Ici b, K m u t :=
    setIntegral_union (Set.disjoint_left.mpr fun u hu hu' => by
      simp only [Set.mem_Iio, Set.mem_Ici] at hu hu'; linarith) measurableSet_Ici
      hint.integrableOn hint.integrableOn
  rw [Set.Iio_union_Ici, Measure.restrict_univ, hK.integral_fst_eq_zero m t,
    ← Set.Iio_union_Ico_eq_Iio hab, hIio] at hall
  have heq : ∫ u in Set.Ico a b, K m u t =
      -((∫ u in Set.Iio a, K m u t) + ∫ u in Set.Ici b, K m u t) := by
    linear_combination -hall
  have h1 := hLt (Set.Iio a) subset_rfl hat.le
  have h2 := hRt (Set.Ici b) subset_rfl htb.le
  have hM1 : min |t - a| |t - b| ≤ t - a := by
    refine (min_le_left _ _).trans ?_
    rw [abs_of_nonneg (by linarith)]
  have hM2 : min |t - a| |t - b| ≤ b - t := by
    refine (min_le_right _ _).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have h1' := h1.trans (div_rpow_le hc hδ hM0 hM1 _ hμδ)
  have h2' := h2.trans (div_rpow_le hc hδ hM0 hM2 _ hμδ)
  rw [heq, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add h1' h2').trans (le_of_eq ?_))
  ring

/-! ### Grid endpoints -/

/-- `d_n(t)` is at most the distance from `t` to the left endpoint of `I_n(x)`
(its endpoints lie in `2^{-n} ℤ`, tex:374-376). -/
theorem gridDist_le_abs_sub_dyadicLeft (n : ℤ) (x t : ℝ) :
    gridDist n t ≤ |t - dyadicLeft n x| := by
  obtain ⟨k, hk⟩ := exists_int_dyadicLeft n x
  rw [hk]
  exact gridDist_le n t k

/-- `d_n(t)` is at most the distance from `t` to the right endpoint of `I_n(x)`
(tex:374-376). -/
theorem gridDist_le_abs_sub_dyadicRight (n : ℤ) (x t : ℝ) :
    gridDist n t ≤ |t - (dyadicLeft n x + (2 : ℝ) ^ (-n))| := by
  obtain ⟨k, hk⟩ := exists_int_dyadicLeft n x
  have := gridDist_le n t (k + 1)
  rw [hk]
  push_cast at this
  rwa [add_mul, one_mul] at this

private lemma zpow_neg_pred (n : ℤ) : (2 : ℝ) ^ (-(n - 1)) = 2 * (2 : ℝ) ^ (-n) := by
  have hexp : -(n - 1) = 1 + -n := by ring
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- `d_n(t)` is at most the distance from `t` to the left endpoint of `I_{n-1}(x)`
(tex:374-376). -/
theorem gridDist_le_abs_sub_dyadicLeft_pred (n : ℤ) (x t : ℝ) :
    gridDist n t ≤ |t - dyadicLeft (n - 1) x| := by
  obtain ⟨k, hk⟩ := exists_int_dyadicLeft (n - 1) x
  have := gridDist_le n t (2 * k)
  rw [hk, zpow_neg_pred]
  push_cast at this
  have e : 2 * (k : ℝ) * (2 : ℝ) ^ (-n) = (k : ℝ) * (2 * (2 : ℝ) ^ (-n)) := by ring
  rwa [e] at this

/-- `d_n(t)` is at most the distance from `t` to the right endpoint of `I_{n-1}(x)`
(tex:374-376). -/
theorem gridDist_le_abs_sub_dyadicRight_pred (n : ℤ) (x t : ℝ) :
    gridDist n t ≤ |t - (dyadicLeft (n - 1) x + (2 : ℝ) ^ (-(n - 1)))| := by
  obtain ⟨k, hk⟩ := exists_int_dyadicLeft (n - 1) x
  have := gridDist_le n t (2 * k + 2)
  rw [hk, zpow_neg_pred]
  push_cast at this
  have e : (2 * (k : ℝ) + 2) * (2 : ℝ) ^ (-n) =
      (k : ℝ) * (2 * (2 : ℝ) ^ (-n)) + 2 * (2 : ℝ) ^ (-n) := by ring
  rwa [e] at this

/-! ### The bound (y13) -/

/-- The bound (y13), tex:374-379: `|K_{h,n}(x,t)| ≲ 2^n (1 + 2^{n+h} d_n(t))^(-δ)`, with
explicit constant `3μ/δ`. -/
theorem norm_transitionKernel_le_gridDist (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (h n : ℤ) (x t : ℝ) :
    ‖transitionKernel K h n x t‖ ≤
      3 * μ / δ * (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ (n + h) * gridDist n t) ^ δ := by
  have hc : 0 < (2 : ℝ) ^ (n + h) := zpow_pos (by norm_num) _
  have hn : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hn2 : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hg : 0 ≤ gridDist n t := gridDist_nonneg n t
  have hpos : 0 < (1 + (2 : ℝ) ^ (n + h) * gridDist n t) ^ δ :=
    Real.rpow_pos_of_pos (by positivity) δ
  have hμδ : 0 ≤ μ / δ := by positivity
  have hmin : ∀ (L : ℝ) (k : ℤ), gridDist n t ≤ |t - L| →
      gridDist n t ≤ |t - (L + (2 : ℝ) ^ (-k))| →
      ‖∫ u in Set.Ico L (L + (2 : ℝ) ^ (-k)), K (n + h) u t‖ ≤
        2 * μ / δ / (1 + (2 : ℝ) ^ (n + h) * gridDist n t) ^ δ := by
    intro L k h1 h2
    have hk : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) _
    refine (norm_setIntegral_Ico_le_decay hK hμ hδ (n + h) (by linarith) t).trans ?_
    exact div_rpow_le hc hδ hg (le_min h1 h2) _ (by positivity)
  have hA := hmin _ n (gridDist_le_abs_sub_dyadicLeft n x t)
    (gridDist_le_abs_sub_dyadicRight n x t)
  have hB := hmin _ (n - 1) (gridDist_le_abs_sub_dyadicLeft_pred n x t)
    (gridDist_le_abs_sub_dyadicRight_pred n x t)
  rw [transitionKernel_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hn.le,
    Real.norm_of_nonneg (zpow_pos (by norm_num) _).le]
  rw [dyadicInterval_eq] at *
  have hA' := mul_le_mul_of_nonneg_left (hA) hn.le
  have hB' := mul_le_mul_of_nonneg_left (hB) (zpow_pos (by norm_num : (0 : ℝ) < 2) (n - 1)).le
  refine (add_le_add hA' hB').trans (le_of_eq ?_)
  rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp
  ring

end FourierHaarMultipliers
