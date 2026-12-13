-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsMartingaleDifference
public import FourierHaarMultipliers.Frozen.IsSmoothSpace

import FourierHaarMultipliers.MartingaleDifference
import FourierHaarMultipliers.MartingaleMaximal
import FourierHaarMultipliers.SmoothSpace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Product Littlewood-Paley inequality for martingales, one variable

Source: the product Littlewood-Paley inequality for martingales cited at tex:1127-1128 (no proof
in the paper; blueprint `docs/BLUEPRINT-PHASE6-2026-12-12.md`, section 4, "Theorem B"). For a
martingale difference sequence `g` in `L^p` with values in a `1`-smooth space `H` (that is, a
space with the parallelogram law) and `1 < p < ∞`, the square function is controlled by the
martingale:
`∫ (∑_{n ∈ s} ‖g_n‖²)^{p/2} ≤ C_p ∫ ‖∑_{n ∈ s} g_n‖^p`.

* `exists_lintegral_square_le_of_le_two` (`1 < p ≤ 2`): the two-point inequality, Jensen's
  inequality (Lemma J) and a telescoping sum give `∫ S² (M^*)^{p-2} ≲ ∫ ‖M‖^p`; Hölder and Doob
  finish.
* `exists_lintegral_square_le_of_two_le` (`p ≥ 2`): the weights `w_j = S_j^{p-2} - S_{j-1}^{p-2}`,
  the tail estimate `∫ w ∑_{n>j} ‖g_n‖² ≤ 2 ∫ w ‖∑_{n>j} g_n‖²` and Abel summation give
  `∫ S^p ≲ ∫ S^{p-2} (M^*)²`; Hölder, absorption and Doob finish.

The constants depend on `p` only.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace FourierHaarMultipliers

section Basic

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  {g : ℤ → Ω → H}

/-- Running maximum of the partial sums. -/
private noncomputable def runMax (g : ℤ → Ω → H) (s : Finset ℤ) (x : Ω) : ℝ≥0∞ :=
  ⨆ b : ℤ, ‖∑ n ∈ s with n ≤ b, g n x‖ₑ

private theorem runMax_le_sum (s : Finset ℤ) (x : Ω) : runMax g s x ≤ ∑ n ∈ s, ‖g n x‖ₑ := by
  refine iSup_le fun b => (eNorm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem runMax_ne_top (s : Finset ℤ) (x : Ω) : runMax g s x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => eNorm_ne_top) (runMax_le_sum s x)

private theorem enorm_partial_le_runMax (s : Finset ℤ) (b : ℤ) (x : Ω) :
    ‖∑ n ∈ s with n ≤ b, g n x‖ₑ ≤ runMax g s x := le_iSup (fun b => ‖∑ n ∈ s with n ≤ b, g n x‖ₑ) b

private theorem enorm_sum_le_runMax (s : Finset ℤ) (x : Ω) :
    ‖∑ n ∈ s, g n x‖ₑ ≤ runMax g s x := by
  obtain ⟨b, hb⟩ := s.exists_le
  have : (s.filter fun n => n ≤ b) = s := Finset.filter_true_of_mem hb
  have h := enorm_partial_le_runMax (g := g) s b x
  rwa [this] at h

private theorem sum_filter_le_add_sum_filter_lt (s : Finset ℤ) (j : ℤ) (x : Ω) :
    ∑ n ∈ s with n ≤ j, g n x + ∑ n ∈ s with j < n, g n x = ∑ n ∈ s, g n x := by
  have := Finset.sum_filter_add_sum_filter_not s (fun n => n ≤ j) (fun n => g n x)
  simpa only [not_le] using this

private theorem enorm_sum_gt_le (s : Finset ℤ) (j : ℤ) (x : Ω) :
    ‖∑ n ∈ s with j < n, g n x‖ₑ ≤ 2 * runMax g s x := by
  have h := sum_filter_le_add_sum_filter_lt (g := g) s j x
  have : ∑ n ∈ s with j < n, g n x = ∑ n ∈ s, g n x - ∑ n ∈ s with n ≤ j, g n x := by
    rw [← h]; abel
  rw [this, two_mul]
  exact eNorm_sub_le.trans (add_le_add (enorm_sum_le_runMax s x) (enorm_partial_le_runMax s j x))

private theorem enorm_le_two_runMax {s : Finset ℤ} {n : ℤ} (hn : n ∈ s) (x : Ω) :
    ‖g n x‖ₑ ≤ 2 * runMax g s x := by
  have h1 : ∑ i ∈ s with i ≤ n, g i x = ∑ i ∈ s with i ≤ n - 1, g i x + g n x := by
    have : (s.filter fun i => i ≤ n) = insert n (s.filter fun i => i ≤ n - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
      · rintro ⟨hi, hin⟩
        rcases hin.lt_or_eq with h | h
        · exact Or.inr ⟨hi, by omega⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hi, hin⟩)
        · exact ⟨hn, le_rfl⟩
        · exact ⟨hi, by omega⟩
    rw [this, Finset.sum_insert (by simp), add_comm]
  have : g n x = ∑ i ∈ s with i ≤ n, g i x - ∑ i ∈ s with i ≤ n - 1, g i x := by
    rw [h1]; abel
  rw [this, two_mul]
  exact eNorm_sub_le.trans (add_le_add (enorm_partial_le_runMax s n x)
    (enorm_partial_le_runMax s (n - 1) x))

private theorem runMax_mono_insert {s : Finset ℤ} {a : ℤ} (ha : ∀ n ∈ s, n < a) (x : Ω) :
    runMax g s x ≤ runMax g (insert a s) x := by
  refine iSup_le fun b => ?_
  by_cases hb : b < a
  · have : (s.filter fun n => n ≤ b) = (insert a s).filter fun n => n ≤ b := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, h⟩; exact ⟨Or.inr hi, h⟩
      · rintro ⟨hi | hi, h⟩
        · omega
        · exact ⟨hi, h⟩
    rw [this]; exact enorm_partial_le_runMax _ _ x
  · have : (s.filter fun n => n ≤ b) = (insert a s).filter fun n => n ≤ a - 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, h⟩; exact ⟨Or.inr hi, by have := ha i hi; omega⟩
      · rintro ⟨hi | hi, h⟩
        · omega
        · exact ⟨hi, by omega⟩
    rw [this]; exact enorm_partial_le_runMax _ _ x

private theorem enorm_sum_le_runMax_insert {s : Finset ℤ} {a : ℤ} (ha : ∀ n ∈ s, n < a) (x : Ω) :
    ‖∑ n ∈ s, g n x‖ₑ ≤ runMax g (insert a s) x :=
  (enorm_sum_le_runMax s x).trans (runMax_mono_insert ha x)

variable [NormedSpace ℝ H] {ℱ : Filtration ℤ m}

/-- A martingale difference sequence has a version with genuinely measurable terms. -/
private theorem exists_stronglyMeasurable_version (hg : IsMartingaleDifference ℱ μ g) :
    ∃ g' : ℤ → Ω → H, (∀ n, StronglyMeasurable[ℱ n] (g' n)) ∧ (∀ n, g' n =ᵐ[μ] g n) ∧
      IsMartingaleDifference ℱ μ g' := by
  refine ⟨fun n => (hg n).1.mk (g n), fun n => (hg n).1.stronglyMeasurable_mk,
    fun n => (hg n).1.ae_eq_mk.symm, fun n => ⟨(hg n).1.stronglyMeasurable_mk.aestronglyMeasurable,
    fun s hs hμ => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hg n).2 s hs hμ
  have he : (hg n).1.mk (g n) =ᵐ[μ.restrict s] g n :=
    ae_restrict_of_ae (hg n).1.ae_eq_mk.symm
  exact ⟨h1.congr_fun_ae he.symm, by rw [integral_congr_ae he]; exact h2⟩

end Basic

section Finite

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  {ℱ : Filtration ℤ m} {g : ℤ → Ω → H}

private theorem sm_of_sm (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) (n : ℤ) :
    StronglyMeasurable (g n) := (hsm n).mono (ℱ.le n)

private theorem measurable_enorm_sum (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) (s : Finset ℤ) :
    Measurable fun x => ‖∑ n ∈ s, g n x‖ₑ := by
  have : StronglyMeasurable fun x => ∑ n ∈ s, g n x :=
    Finset.stronglyMeasurable_fun_sum _ fun n _ => sm_of_sm hsm n
  exact this.eNorm

private theorem measurable_runMax (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) (s : Finset ℤ) :
    Measurable (runMax g s) := by
  refine Measurable.iSup fun b => ?_
  have : StronglyMeasurable fun x => ∑ n ∈ s with n ≤ b, g n x :=
    Finset.stronglyMeasurable_fun_sum _ fun n _ => sm_of_sm hsm n
  exact this.eNorm

private theorem measurable_sum_sq (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) (s : Finset ℤ) :
    Measurable fun x => ∑ n ∈ s, ‖g n x‖ₑ ^ 2 :=
  Finset.measurable_sum _ fun n _ => ((sm_of_sm hsm n).eNorm).pow_const 2

private theorem lintegral_sum_rpow_lt_top {p : ℝ} (hp : 1 ≤ p)
    (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤)
    (s : Finset ℤ) : ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ < ⊤ := by
  have h1 : ∀ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ≤
      (s.card : ℝ≥0∞) ^ (p - 1) * ∑ n ∈ s, ‖g n x‖ₑ ^ p := fun x =>
    (ENNReal.rpow_le_rpow (eNorm_sum_le _ _) (by linarith)).trans
      (ENNReal.rpow_sum_le_const_mul_sum_rpow s _ hp)
  calc ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ
      ≤ ∫⁻ x, (s.card : ℝ≥0∞) ^ (p - 1) * ∑ n ∈ s, ‖g n x‖ₑ ^ p ∂μ := lintegral_mono h1
    _ = (s.card : ℝ≥0∞) ^ (p - 1) * ∑ n ∈ s, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          (by simp)), lintegral_finsetSum]
        exact fun n _ => ((sm_of_sm hsm n).eNorm.pow_const p)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
        (ENNReal.sum_lt_top.2 fun n _ => hfin n)

private theorem lintegral_square_rpow_lt_top {p : ℝ} (hp : 2 ≤ p)
    (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤)
    (s : Finset ℤ) : ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ < ⊤ := by
  have hq : (1 : ℝ) ≤ p / 2 := by linarith
  have h1 : ∀ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ≤
      (s.card : ℝ≥0∞) ^ (p / 2 - 1) * ∑ n ∈ s, ‖g n x‖ₑ ^ p := fun x => by
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow s _ hq).trans ?_
    refine mul_le_mul_right (le_of_eq ?_) _
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1; push_cast; ring
  calc ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ
      ≤ ∫⁻ x, (s.card : ℝ≥0∞) ^ (p / 2 - 1) * ∑ n ∈ s, ‖g n x‖ₑ ^ p ∂μ := lintegral_mono h1
    _ = (s.card : ℝ≥0∞) ^ (p / 2 - 1) * ∑ n ∈ s, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          (by simp)), lintegral_finsetSum]
        exact fun n _ => ((sm_of_sm hsm n).eNorm.pow_const p)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
        (ENNReal.sum_lt_top.2 fun n _ => hfin n)

end Finite

section TwoPoint

open Set

/-- Normalized form of the Taylor lower bound for `x ↦ x ^ p`, `1 < p ≤ 2`. -/
private theorem normalized_ineq {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    p * (p - 1) / 2 * r ^ 2 ≤ 1 - (1 - r) ^ p - p * r * (1 - r) ^ (p - 1) := by
  set g : ℝ → ℝ := fun r =>
    1 - (1 - r) ^ p - p * r * (1 - r) ^ (p - 1) - p * (p - 1) / 2 * r ^ 2 with hg
  have hcont : ContinuousOn g (Icc 0 1) := by
    have h1 : Continuous fun r : ℝ => (1 - r) ^ p :=
      (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith))
    have h2 : Continuous fun r : ℝ => (1 - r) ^ (p - 1) :=
      (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith))
    exact (by fun_prop : Continuous g).continuousOn
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g
      (p * (p - 1) * r * ((1 - r) ^ (p - 2) - 1)) r := by
    intro r hr
    have hw : (1 - r) ≠ 0 := by linarith [hr.2]
    have hd1 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub 1
    have hA : HasDerivAt (fun r : ℝ => (1 - r) ^ p) (-1 * p * (1 - r) ^ (p - 1)) r :=
      hd1.rpow_const (Or.inl hw)
    have hB : HasDerivAt (fun r : ℝ => (1 - r) ^ (p - 1))
        (-1 * (p - 1) * (1 - r) ^ (p - 1 - 1)) r := hd1.rpow_const (Or.inl hw)
    have hC := ((hasDerivAt_id r).const_mul p).mul hB
    have := ((hA.const_sub 1).sub hC).sub ((hasDerivAt_pow 2 r).const_mul (p * (p - 1) / 2))
    convert this using 1
    · ext y; simp [hg]
    · have e : (1 - r) ^ (p - 1 - 1) = (1 - r) ^ (p - 2) := by ring_nf
      rw [e]
      have e2 : (1 - r) ^ (p - 1) = (1 - r) ^ (p - 2) * (1 - r) := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hw]
      simp only [id]
      push_cast
      rw [e2]
      ring
  have hmono : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    · rw [interior_Icc]
      exact fun r hr => (hderiv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hderiv r hr).deriv]
      have : 1 ≤ (1 - r) ^ (p - 2) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hr.2]) (by linarith [hr.1])
          (by linarith)
      have h0 : 0 ≤ p * (p - 1) * r := by
        have := hr.1; have : 0 < p - 1 := by linarith
        positivity
      exact mul_nonneg h0 (by linarith)
  have h0 : g 0 = 0 := by simp [hg]
  have := hmono (left_mem_Icc.2 zero_le_one) ⟨hr0, hr1⟩ hr0
  simp only [hg] at this h0
  linarith

/-- Taylor lower bound
`(α + δ) ^ p ≥ α ^ p + p α ^ (p - 1) δ + (p (p - 1) / 2) δ² (α + δ) ^ (p - 2)`. -/
private theorem taylor_lower {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {α δ : ℝ} (hα : 0 ≤ α)
    (hδ : 0 ≤ δ) (hs : 0 < α + δ) :
    α ^ p + p * α ^ (p - 1) * δ + p * (p - 1) / 2 * (δ ^ 2 * (α + δ) ^ (p - 2)) ≤ (α + δ) ^ p := by
  set s := α + δ with hsdef
  have hr0 : 0 ≤ δ / s := by positivity
  have hr1 : δ / s ≤ 1 := by rw [div_le_one hs]; linarith
  have h := normalized_ineq hp hp2 hr0 hr1
  have h1 : 1 - δ / s = α / s := by
    rw [eq_div_iff hs.ne', sub_mul, one_mul, div_mul_cancel₀ _ hs.ne']; rw [hsdef]; ring
  rw [h1, Real.div_rpow hα hs.le, Real.div_rpow hα hs.le] at h
  have hu : 0 < s ^ (p - 2) := Real.rpow_pos_of_pos hs _
  have e1 : s ^ p = s ^ (p - 2) * s ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]; norm_num
  have e2 : s ^ (p - 1) = s ^ (p - 2) * s := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hs.ne']
  rw [e1, e2] at h
  have hs0 : s ≠ 0 := hs.ne'
  have hu0 : s ^ (p - 2) ≠ 0 := hu.ne'
  have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg hu.le (sq_nonneg s))
  have h3 : s ^ (p - 2) * s ^ 2 * (p * (p - 1) / 2 * (δ / s) ^ 2) =
      p * (p - 1) / 2 * (δ ^ 2 * s ^ (p - 2)) := by field_simp
  have h4 : s ^ (p - 2) * s ^ 2 * (1 - α ^ p / (s ^ (p - 2) * s ^ 2) -
      p * (δ / s) * (α ^ (p - 1) / (s ^ (p - 2) * s))) =
      s ^ (p - 2) * s ^ 2 - α ^ p - p * α ^ (p - 1) * δ := by field_simp
  rw [h3, h4, ← e1] at h2
  linarith

/-- Tangent-line (convexity) bound for `|α - δ| ^ p`. -/
private theorem rpow_sub_ge {p : ℝ} (hp : 1 < p) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    α ^ p - p * α ^ (p - 1) * δ ≤ |α - δ| ^ p := by
  rcases hα.eq_or_lt with h0 | hpos
  · subst h0
    simp only [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0),
      zero_sub, abs_neg, zero_mul, mul_zero, sub_zero]
    exact Real.rpow_nonneg (abs_nonneg _) _
  · have hap : 0 < α ^ p := Real.rpow_pos_of_pos hpos _
    have e2 : α ^ p = α ^ (p - 1) * α := by
      rw [← Real.rpow_add_one hpos.ne']; ring_nf
    by_cases hd : δ ≤ α
    · have hs : -1 ≤ -(δ / α) := by
        have : δ / α ≤ 1 := by rw [div_le_one hpos]; exact hd
        linarith
      have h := one_add_mul_self_le_rpow_one_add hs hp.le
      have e : (α - δ) / α = 1 + -(δ / α) := by field_simp; ring
      rw [← e] at h
      have h' := mul_le_mul_of_nonneg_left h hap.le
      have h5 : α ^ p * (1 + p * -(δ / α)) = α ^ p - p * α ^ (p - 1) * δ := by
        rw [e2]; field_simp; ring
      rw [h5, Real.div_rpow (by linarith) hpos.le, mul_div_cancel₀ _ hap.ne'] at h'
      rwa [abs_of_nonneg (by linarith : 0 ≤ α - δ)]
    · have hd' : α < δ := not_le.1 hd
      have : α ^ p - p * α ^ (p - 1) * δ ≤ 0 := by
        have hq : 0 < α ^ (p - 1) := Real.rpow_pos_of_pos hpos _
        have h6 : α - p * δ < 0 := by nlinarith
        have := mul_neg_of_pos_of_neg hq h6
        rw [e2]
        nlinarith
      exact this.trans (Real.rpow_nonneg (abs_nonneg _) _)

/-- Scalar two-point inequality with constant `p (p - 1) / 4`. -/
private theorem two_point_real {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {α δ : ℝ} (hα : 0 ≤ α)
    (hδ : 0 ≤ δ) :
    α ^ p + p * (p - 1) / 4 * (δ ^ 2 * (α + δ) ^ (p - 2)) ≤ ((α + δ) ^ p + |α - δ| ^ p) / 2 := by
  rcases (add_nonneg hα hδ).eq_or_lt with h0 | hs
  · have ha : α = 0 := by linarith
    have hd : δ = 0 := by linarith
    subst ha hd
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have h1 := taylor_lower hp hp2 hα hδ hs
    have h2 := rpow_sub_ge hp hα hδ
    nlinarith

/-- For a concave power function, `f lo + f hi ≤ f x + f y` when `x + y = lo + hi`. -/
private theorem concave_pair {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {lo hi x y : ℝ} (hlo : 0 ≤ lo)
    (hlx : lo ≤ x) (hxh : x ≤ hi) (hly : lo ≤ y) (hyh : y ≤ hi) (hsum : x + y = lo + hi) :
    lo ^ q + hi ^ q ≤ x ^ q + y ^ q := by
  rcases (hlx.trans hxh).eq_or_lt with h | h
  · have hx : x = lo := by linarith
    have hy : y = lo := by linarith
    have hh : hi = lo := by linarith
    rw [hx, hy, hh]
  · have hpos : 0 < hi - lo := by linarith
    set t := (x - lo) / (hi - lo) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hpos]; linarith
    have hxe : x = t * hi + (1 - t) * lo := by rw [ht]; field_simp; ring
    have hye : y = (1 - t) * hi + t * lo := by nlinarith
    have hc := Real.concaveOn_rpow hq0 hq1
    have hhi : hi ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (hlo.trans h.le)
    have hlo' : lo ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hlo
    have c1 := hc.2 hhi hlo' ht0 (sub_nonneg.2 ht1) (by ring)
    have c2 := hc.2 hhi hlo' (sub_nonneg.2 ht1) ht0 (by ring)
    simp only [smul_eq_mul] at c1 c2
    rw [← hxe] at c1
    rw [← hye] at c2
    nlinarith

/-- `(t ^ 2) ^ (p / 2) = t ^ p` for `t ≥ 0`. -/
private theorem sq_rpow_half (p : ℝ) {t : ℝ} (ht : 0 ≤ t) : (t ^ 2) ^ (p / 2) = t ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; push_cast; ring

/-- Two-point inequality when the parallelogram law holds, with constant `p (p - 1) / 4`
(Blueprint Section 4, case `1 < p ≤ 2`). -/
private theorem two_point_norm {H : Type*} [NormedAddCommGroup H]
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) {p : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2) (a d : H) :
    ‖a‖ ^ p + p * (p - 1) / 4 * (‖d‖ ^ 2 * (‖a‖ + ‖d‖) ^ (p - 2)) ≤
      (‖a + d‖ ^ p + ‖a - d‖ ^ p) / 2 := by
  refine (two_point_real hp hp2 (norm_nonneg a) (norm_nonneg d)).trans ?_
  have hq0 : 0 ≤ p / 2 := by linarith
  have hq1 : p / 2 ≤ 1 := by linarith
  have par := hpar a d
  have u1 : ‖a + d‖ ≤ ‖a‖ + ‖d‖ := norm_add_le a d
  have u2 : ‖a - d‖ ≤ ‖a‖ + ‖d‖ := norm_sub_le a d
  have l1 : |‖a‖ - ‖d‖| ≤ ‖a + d‖ := by
    have := abs_norm_sub_norm_le a (-d)
    simpa [sub_neg_eq_add] using this
  have l2 : |‖a‖ - ‖d‖| ≤ ‖a - d‖ := abs_norm_sub_norm_le a d
  have hc := concave_pair (q := p / 2) hq0 hq1 (lo := (‖a‖ - ‖d‖) ^ 2)
    (hi := (‖a‖ + ‖d‖) ^ 2)
    (x := ‖a + d‖ ^ 2) (y := ‖a - d‖ ^ 2) (sq_nonneg _)
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) l1 2)
    (pow_le_pow_left₀ (norm_nonneg _) u1 2)
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) l2 2)
    (pow_le_pow_left₀ (norm_nonneg _) u2 2) (by nlinarith)
  rw [sq_rpow_half p (norm_nonneg _), sq_rpow_half p (norm_nonneg _),
    ← sq_abs (‖a‖ - ‖d‖), sq_rpow_half p (abs_nonneg _), sq_rpow_half p (by positivity)] at hc
  linarith

/-- The two-point inequality for `‖·‖ₑ`: with `M ≥ ‖a‖ₑ + ‖d‖ₑ` finite,
`‖a‖ₑ ^ p + c ‖d‖ₑ ^ 2 M ^ (p - 2) ≤ (‖a + d‖ₑ ^ p + ‖a - d‖ₑ ^ p) / 2`
with `c = p (p - 1) / 4` (Blueprint Section 4, case `1 < p ≤ 2`). -/
private theorem enorm_two_point {H : Type*} [NormedAddCommGroup H]
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) {p : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2) (a d : H) {M : ℝ≥0∞} (hM : ‖a‖ₑ + ‖d‖ₑ ≤ M) (hMt : M ≠ ⊤) :
    ‖a‖ₑ ^ p + ENNReal.ofReal (p * (p - 1) / 4) * (‖d‖ₑ ^ (2 : ℝ) * M ^ (p - 2)) ≤
      (‖a + d‖ₑ ^ p + ‖a - d‖ₑ ^ p) / 2 := by
  have hc : 0 ≤ p * (p - 1) / 4 := by
    have : 0 < p - 1 := by linarith
    positivity
  have hp0 : 0 ≤ p := by linarith
  have hA : ∀ b : H, ENNReal.ofReal (‖b‖ ^ p) = ‖b‖ₑ ^ p := fun b => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0, ofReal_norm]
  by_cases hd : d = 0
  · subst hd
    simp only [eNorm_zero, add_zero, sub_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      zero_mul, mul_zero]
    rw [ENNReal.add_div, ENNReal.add_halves]
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  set Mr := M.toReal with hMr
  have hMe : M = ENNReal.ofReal Mr := (ENNReal.ofReal_toReal hMt).symm
  have hRM : ‖a‖ + ‖d‖ ≤ Mr := by
    have := ENNReal.toReal_mono hMt hM
    rwa [ENNReal.toReal_add (eNorm_ne_top) (eNorm_ne_top), toReal_eNorm, toReal_eNorm] at this
  have hRpos : 0 < ‖a‖ + ‖d‖ := by positivity
  have hMpos : 0 < Mr := hRpos.trans_le hRM
  have hreal : ‖a‖ ^ p + p * (p - 1) / 4 * (‖d‖ ^ 2 * Mr ^ (p - 2)) ≤
      (‖a + d‖ ^ p + ‖a - d‖ ^ p) / 2 := by
    refine le_trans ?_ (two_point_norm hpar hp hp2 a d)
    have := Real.rpow_le_rpow_of_nonpos hRpos hRM (by linarith : p - 2 ≤ 0)
    have h2 : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this h2]
  have key := ENNReal.ofReal_le_ofReal hreal
  have hD : ENNReal.ofReal (‖d‖ ^ 2) = ‖d‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
  have hMM : ENNReal.ofReal (Mr ^ (p - 2)) = M ^ (p - 2) := by
    rw [hMe, ENNReal.ofReal_rpow_of_pos hMpos]
  have e1 : ENNReal.ofReal (‖a‖ ^ p + p * (p - 1) / 4 * (‖d‖ ^ 2 * Mr ^ (p - 2))) =
      ‖a‖ₑ ^ p + ENNReal.ofReal (p * (p - 1) / 4) * (‖d‖ₑ ^ (2 : ℝ) * M ^ (p - 2)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (by positivity), hA, hD, hMM]
  have e2 : ENNReal.ofReal ((‖a + d‖ ^ p + ‖a - d‖ ^ p) / 2) =
      (‖a + d‖ₑ ^ p + ‖a - d‖ₑ ^ p) / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_add (by positivity)
      (by positivity), hA, hA]
    simp
  rwa [e1, e2] at key


end TwoPoint

section Small

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [NormedSpace ℝ H] {ℱ : Filtration ℤ m} {g : ℤ → Ω → H}

private theorem rpow_anti {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) : y ^ z ≤ x ^ z := by
  have h := ENNReal.rpow_le_rpow hxy (neg_nonneg.2 hz)
  have e : ∀ w : ℝ≥0∞, w ^ z = (w ^ (-z))⁻¹ := fun w => by rw [← ENNReal.rpow_neg, neg_neg]
  rw [e x, e y]
  exact ENNReal.inv_le_inv.2 h

private theorem ofReal_two_inv : ENNReal.ofReal 2⁻¹ = 2⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private theorem enorm_half_rpow_two (G : H) : ‖(2⁻¹ : ℝ) • G‖ₑ ^ (2 : ℝ) = 4⁻¹ * ‖G‖ₑ ^ 2 := by
  rw [eNorm_smul, ENNReal.rpow_two, mul_pow, Real.eNorm_eq_ofReal (by norm_num), ofReal_two_inv]
  congr 1
  rw [← ENNReal.inv_pow]
  norm_num

private theorem enorm_eq_two_mul_half (G : H) : ‖G‖ₑ = 2 * ‖(2⁻¹ : ℝ) • G‖ₑ := by
  rw [eNorm_smul, Real.eNorm_eq_ofReal (by norm_num), ofReal_two_inv, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

omit [NormedSpace ℝ H] in
private theorem sm_sum_le (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) {s : Finset ℤ} {j : ℤ}
    (hj : ∀ n ∈ s, n ≤ j) : StronglyMeasurable[ℱ j] fun x => ∑ n ∈ s, g n x :=
  Finset.stronglyMeasurable_fun_sum _ fun n hn => (hsm n).mono (ℱ.mono (hj n hn))

/-- One step of Jensen's inequality (Lemma J), for the step `c • g a`. -/
private theorem jensen_step [CompleteSpace H]
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) {a : ℤ}
    {u : Ω → H} (hu : AEStronglyMeasurable[ℱ (a - 1)] u μ)
    (hσ : HasSigmaFiniteSupport (ℱ (a - 1)) μ u) {w : Ω → ℝ≥0∞}
    (hw : AEMeasurable[ℱ (a - 1)] w (μ.trim (ℱ.le (a - 1)))) {r : ℝ} (hr : 1 ≤ r) (c : ℝ) :
    ∫⁻ x, w x * ‖u x‖ₑ ^ r ∂μ ≤ ∫⁻ x, w x * ‖u x + c • g a x‖ₑ ^ r ∂μ := by
  refine lintegral_mul_enorm_rpow_le_add (ℱ.le (a - 1)) hu hσ ?_ ?_ hw hr
  · exact (((hsm a).mono (ℱ.le a)).aestronglyMeasurable).const_smul c
  · intro s hs hμ
    obtain ⟨h1, h2⟩ := (hg a).2 s hs hμ
    exact ⟨h1.smul c, by rw [integral_smul, h2, smul_zero]⟩

end Small

section LeTwo

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℤ m} {g : ℤ → Ω → H}

private theorem step_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n))
    (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) {s : Finset ℤ} {a : ℤ} (ha : ∀ n ∈ s, n < a) :
    ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ +
      2 * ENNReal.ofReal (p * (p - 1) / 4) *
        ∫⁻ x, ‖(2⁻¹ : ℝ) • g a x‖ₑ ^ (2 : ℝ) * (3 * runMax g (insert a s) x) ^ (p - 2) ∂μ ≤
    ∫⁻ x, ‖∑ n ∈ insert a s, g n x‖ₑ ^ p ∂μ := by
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  set R : Ω → ℝ≥0∞ := runMax g (insert a s) with hR
  set M : Ω → H := fun x => ∑ n ∈ s, g n x with hM
  set d : Ω → H := fun x => (2⁻¹ : ℝ) • g a x with hd
  have hsum : ∀ x, ∑ n ∈ insert a s, g n x = M x + g a x := fun x => by
    rw [Finset.sum_insert has, add_comm]
  have hdd : ∀ x, d x + d x = g a x := fun x => by
    simp only [hd]; rw [← add_smul]; norm_num
  have hpt : ∀ x, ‖M x + d x‖ₑ ^ p + ENNReal.ofReal (p * (p - 1) / 4) *
      (‖d x‖ₑ ^ (2 : ℝ) * (3 * R x) ^ (p - 2)) ≤ (‖∑ n ∈ insert a s, g n x‖ₑ ^ p +
        ‖M x‖ₑ ^ p) / 2 := by
    intro x
    have hRx := enorm_sum_le_runMax_insert (g := g) ha x
    have hGx : ‖g a x‖ₑ ≤ 2 * R x := enorm_le_two_runMax (Finset.mem_insert_self a s) x
    have hdx : ‖d x‖ₑ ≤ R x := by
      have := enorm_eq_two_mul_half (g a x)
      have h2 : 2 * ‖d x‖ₑ ≤ 2 * R x := this ▸ hGx
      exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).1 h2
    have hbound : ‖M x + d x‖ₑ + ‖d x‖ₑ ≤ 3 * R x := by
      calc _ ≤ (‖M x‖ₑ + ‖d x‖ₑ) + ‖d x‖ₑ := add_le_add (eNorm_add_le _ _) le_rfl
        _ ≤ (R x + R x) + R x := add_le_add (add_le_add hRx hdx) hdx
        _ = 3 * R x := by ring
    have := enorm_two_point hpar hp hp2 (M x + d x) (d x) hbound
      (ENNReal.mul_ne_top (by simp) (runMax_ne_top _ x))
    have e1 : M x + d x + d x = ∑ n ∈ insert a s, g n x := by
      rw [add_assoc, hdd, hsum]
    have e2 : M x + d x - d x = M x := add_sub_cancel_right _ _
    rwa [e1, e2] at this
  have hmM : StronglyMeasurable M := Finset.stronglyMeasurable_fun_sum _ fun n _ => sm_of_sm hsm n
  have hmd : StronglyMeasurable d := (sm_of_sm hsm a).const_smul _
  have hmF : Measurable fun x => ‖M x + d x‖ₑ ^ p := (hmM.add hmd).eNorm.pow_const p
  have hmA : Measurable fun x => ‖∑ n ∈ insert a s, g n x‖ₑ ^ p :=
    (measurable_enorm_sum hsm _).pow_const p
  have hmB : Measurable fun x => ‖M x‖ₑ ^ p := (measurable_enorm_sum hsm s).pow_const p
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (p * (p - 1) / 4) with hc₀
  have h2 : ∀ x, 2 * (‖M x + d x‖ₑ ^ p + c₀ * (‖d x‖ₑ ^ (2 : ℝ) * (3 * R x) ^ (p - 2))) ≤
      ‖∑ n ∈ insert a s, g n x‖ₑ ^ p + ‖M x‖ₑ ^ p := fun x => by
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).1 (hpt x)
  have hI : 2 * (∫⁻ x, ‖M x + d x‖ₑ ^ p ∂μ + c₀ * ∫⁻ x, ‖d x‖ₑ ^ (2 : ℝ) *
      (3 * R x) ^ (p - 2) ∂μ) ≤ ∫⁻ x, ‖∑ n ∈ insert a s, g n x‖ₑ ^ p ∂μ +
        ∫⁻ x, ‖M x‖ₑ ^ p ∂μ := by
    rw [← lintegral_add_left hmA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hmF, ← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono h2
  have hJ : ∫⁻ x, ‖M x‖ₑ ^ p ∂μ ≤ ∫⁻ x, ‖M x + d x‖ₑ ^ p ∂μ := by
    have := jensen_step hg hsm (u := M) (w := fun _ => 1)
      ((sm_sum_le hsm (j := a - 1) fun n hn => by have := ha n hn; omega).aestronglyMeasurable)
      (hg.hasSigmaFiniteSupport (by linarith : 0 < p) hfin (s := s)
        (fun n hn => by have := ha n hn; omega) fun x hx => Finset.sum_eq_zero hx)
      aemeasurable_const (r := p) hp.le (2⁻¹ : ℝ)
    simpa only [one_mul] using this
  have hB : ∫⁻ x, ‖M x‖ₑ ^ p ∂μ ≠ ⊤ := (lintegral_sum_rpow_lt_top hp.le hsm hfin s).ne
  set X := ∫⁻ x, ‖d x‖ₑ ^ (2 : ℝ) * (3 * R x) ^ (p - 2) ∂μ
  refine (ENNReal.add_le_add_iff_left hB).1 ?_
  calc ∫⁻ x, ‖M x‖ₑ ^ p ∂μ + (∫⁻ x, ‖M x‖ₑ ^ p ∂μ + 2 * c₀ * X)
      = 2 * ∫⁻ x, ‖M x‖ₑ ^ p ∂μ + 2 * (c₀ * X) := by ring
    _ ≤ 2 * ∫⁻ x, ‖M x + d x‖ₑ ^ p ∂μ + 2 * (c₀ * X) := by gcongr
    _ = 2 * (∫⁻ x, ‖M x + d x‖ₑ ^ p ∂μ + c₀ * X) := by ring
    _ ≤ _ := hI
    _ = _ := add_comm _ _

end LeTwo

section LeTwo2

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℤ m} {g : ℤ → Ω → H}

/-- The constant of the telescoping inequality for `1 < p ≤ 2`. -/
private noncomputable def ccLeTwo (p : ℝ) : ℝ≥0∞ := 2 * ENNReal.ofReal (p * (p - 1) / 4) * 4⁻¹

private theorem ccLeTwo_ne_zero {p : ℝ} (hp : 1 < p) : ccLeTwo p ≠ 0 := by
  have : 0 < p * (p - 1) / 4 := by
    have : 0 < p - 1 := by linarith
    positivity
  unfold ccLeTwo
  refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (by simp)
  simpa using this

private theorem ccLeTwo_ne_top (p : ℝ) : ccLeTwo p ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (by norm_num)

private theorem sum_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n))
    (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) (s : Finset ℤ) :
    ccLeTwo p * ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) * (3 * runMax g s x) ^ (p - 2) ∂μ ≤
      ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hst := step_le_two hp hp2 hpar hg hsm hfin ha
    set R' : Ω → ℝ≥0∞ := runMax g (insert a s) with hR'
    have hW : Measurable fun x => (3 * R' x) ^ (p - 2) :=
      ((measurable_runMax hsm _).const_mul 3).pow_const _
    have hTs : Measurable fun x => ∑ n ∈ s, ‖g n x‖ₑ ^ 2 := measurable_sum_sq hsm s
    have hTW : Measurable fun x => (∑ n ∈ s, ‖g n x‖ₑ ^ 2) * (3 * R' x) ^ (p - 2) :=
      hTs.mul hW
    have e1 : ∀ x, (∑ n ∈ insert a s, ‖g n x‖ₑ ^ 2) * (3 * R' x) ^ (p - 2) =
        ‖g a x‖ₑ ^ 2 * (3 * R' x) ^ (p - 2) +
          (∑ n ∈ s, ‖g n x‖ₑ ^ 2) * (3 * R' x) ^ (p - 2) := fun x => by
      rw [Finset.sum_insert has, add_mul]
    have hD : ∀ x, ‖(2⁻¹ : ℝ) • g a x‖ₑ ^ (2 : ℝ) * (3 * R' x) ^ (p - 2) =
        4⁻¹ * (‖g a x‖ₑ ^ 2 * (3 * R' x) ^ (p - 2)) := fun x => by
      rw [enorm_half_rpow_two, mul_assoc]
    have hmono : ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) * (3 * R' x) ^ (p - 2) ∂μ ≤
        ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) * (3 * runMax g s x) ^ (p - 2) ∂μ := by
      refine lintegral_mono fun x => ?_
      refine mul_le_mul_right (rpow_anti ?_ (by linarith)) _
      exact mul_le_mul_right (runMax_mono_insert ha x) 3
    have hmZ : Measurable fun x => ‖g a x‖ₑ ^ 2 * (3 * R' x) ^ (p - 2) :=
      ((sm_of_sm hsm a).eNorm.pow_const 2).mul hW
    set Z := ∫⁻ x, ‖g a x‖ₑ ^ 2 * (3 * R' x) ^ (p - 2) ∂μ with hZ
    have hX : ∫⁻ x, ‖(2⁻¹ : ℝ) • g a x‖ₑ ^ (2 : ℝ) * (3 * R' x) ^ (p - 2) ∂μ = 4⁻¹ * Z := by
      rw [lintegral_congr hD, lintegral_const_mul' _ _ (by norm_num)]
    rw [hX] at hst
    calc ccLeTwo p * ∫⁻ x, (∑ n ∈ insert a s, ‖g n x‖ₑ ^ 2) * (3 * R' x) ^ (p - 2) ∂μ
        = ccLeTwo p * Z + ccLeTwo p * ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) * (3 * R' x) ^ (p - 2) ∂μ := by
          rw [lintegral_congr e1, lintegral_add_left hmZ, mul_add]
      _ ≤ 2 * ENNReal.ofReal (p * (p - 1) / 4) * (4⁻¹ * Z) + ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ := by
          refine add_le_add (le_of_eq ?_) ((mul_le_mul_right hmono _).trans ih)
          unfold ccLeTwo; ring
      _ ≤ _ := by rw [add_comm]; exact hst

end LeTwo2

section LeTwo3

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]

/-- Hölder step for `1 < p < 2`: `∫ T ^ (p / 2) ≤ (∫ T M ^ (p - 2)) ^ (p / 2)
(∫ M ^ p) ^ ((2 - p) / 2)`, when `T` vanishes where `M` does. -/
private theorem holder_step {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {T M : Ω → ℝ≥0∞}
    (hT : Measurable T) (hM : Measurable M) (hMt : ∀ x, M x ≠ ⊤)
    (hT0 : ∀ x, M x = 0 → T x = 0) :
    ∫⁻ x, T x ^ (p / 2) ∂μ ≤
      (∫⁻ x, T x * M x ^ (p - 2) ∂μ) ^ (p / 2) * (∫⁻ x, M x ^ p ∂μ) ^ ((2 - p) / 2) := by
  have hp0 : 0 < p / 2 := by linarith
  have hq0 : 0 < p * (2 - p) / 2 := by nlinarith
  have hP : (2 / p).HolderConjugate (2 / (2 - p)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
    field_simp; ring
  have hf : AEMeasurable (fun x => (T x * M x ^ (p - 2)) ^ (p / 2)) μ :=
    ((hT.mul (hM.pow_const _)).pow_const _).aemeasurable
  have hg : AEMeasurable (fun x => M x ^ (p * (2 - p) / 2)) μ :=
    (hM.pow_const _).aemeasurable
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hP hf hg
  have e1 : ∀ x, T x ^ (p / 2) =
      ((T x * M x ^ (p - 2)) ^ (p / 2)) * M x ^ (p * (2 - p) / 2) := by
    intro x
    by_cases h0 : M x = 0
    · rw [hT0 x h0, h0, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos hq0, mul_zero]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ h0 (hMt x)]
      have : (p - 2) * (p / 2) + p * (2 - p) / 2 = 0 := by ring
      rw [this, ENNReal.rpow_zero, mul_one]
  have e2 : ∀ x, ((T x * M x ^ (p - 2)) ^ (p / 2)) ^ (2 / p) = T x * M x ^ (p - 2) := by
    intro x
    rw [← ENNReal.rpow_mul]
    have : p / 2 * (2 / p) = 1 := by field_simp
    rw [this, ENNReal.rpow_one]
  have e3 : ∀ x, (M x ^ (p * (2 - p) / 2)) ^ (2 / (2 - p)) = M x ^ p := by
    intro x
    rw [← ENNReal.rpow_mul]
    have : p * (2 - p) / 2 * (2 / (2 - p)) = p := by field_simp
    rw [this]
  simp only [Pi.mul_apply, e2, e3, one_div_div] at key
  calc ∫⁻ x, T x ^ (p / 2) ∂μ
      = ∫⁻ x, (T x * M x ^ (p - 2)) ^ (p / 2) * M x ^ (p * (2 - p) / 2) ∂μ :=
        lintegral_congr e1
    _ ≤ _ := key

end LeTwo3

section LeTwo4

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℤ m} {g : ℤ → Ω → H}

/-- The core of the case `1 < p ≤ 2`, with the Doob constant as a hypothesis. -/
private theorem core_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n))
    (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) {CD : ℝ≥0}
    (hDoob : ∀ s : Finset ℤ, ∫⁻ x, (runMax g s x) ^ p ∂μ ≤ CD * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ)
    (s : Finset ℤ) :
    ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ ≤
      ((ccLeTwo p)⁻¹ ^ (p / 2) * (3 ^ p * CD) ^ ((2 - p) / 2) + 1) *
        ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ := by
  have hcc0 := ccLeTwo_ne_zero hp
  have hcct := ccLeTwo_ne_top p
  have hp0 : 0 < p / 2 := by linarith
  set Y := ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ with hYdef
  set T : Ω → ℝ≥0∞ := fun x => ∑ n ∈ s, ‖g n x‖ₑ ^ 2 with hT
  set M : Ω → ℝ≥0∞ := fun x => 3 * runMax g s x with hM
  set D' : ℝ≥0∞ := 3 ^ p * CD with hD'
  have hD't : D' ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (by simp)
  set C0 : ℝ≥0∞ := (ccLeTwo p)⁻¹ ^ (p / 2) * D' ^ ((2 - p) / 2) with hC0
  have hC0t : C0 ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.inv_ne_top.2 hcc0))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hD't)
  change ∫⁻ x, T x ^ (p / 2) ∂μ ≤ (C0 + 1) * Y
  by_cases hY : Y = ⊤
  · rw [hY, ENNReal.mul_top (by simp)]
    exact le_top
  have hTm : Measurable T := measurable_sum_sq hsm s
  have hMm : Measurable M := (measurable_runMax hsm s).const_mul 3
  have hMt : ∀ x, M x ≠ ⊤ := fun x => ENNReal.mul_ne_top (by simp) (runMax_ne_top s x)
  have hT0 : ∀ x, M x = 0 → T x = 0 := by
    intro x h0
    have hm0 : runMax g s x = 0 := by simpa [hM] using h0
    refine Finset.sum_eq_zero fun n hn => ?_
    have := enorm_le_two_runMax (g := g) hn x
    rw [hm0, mul_zero] at this
    rw [le_zero_iff.1 this]; simp
  have hJ : ∫⁻ x, T x * M x ^ (p - 2) ∂μ ≤ (ccLeTwo p)⁻¹ * Y := by
    calc _ = (ccLeTwo p)⁻¹ * (ccLeTwo p * ∫⁻ x, T x * M x ^ (p - 2) ∂μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcc0 hcct, one_mul]
      _ ≤ _ := by
          gcongr
          exact sum_le_two hp hp2 hpar hg hsm hfin s
  rcases hp2.lt_or_eq with hlt | heq
  · have hH := holder_step (μ := μ) hp hlt hTm hMm hMt hT0
    have hMp : ∫⁻ x, M x ^ p ∂μ ≤ D' * Y := by
      have h1 : ∀ x, M x ^ p = 3 ^ p * runMax g s x ^ p := fun x => by
        rw [hM]; exact ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
      calc ∫⁻ x, M x ^ p ∂μ = ∫⁻ x, 3 ^ p * runMax g s x ^ p ∂μ := lintegral_congr h1
        _ = 3 ^ p * ∫⁻ x, runMax g s x ^ p ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
        _ ≤ 3 ^ p * (CD * Y) := by gcongr; exact hDoob s
        _ = D' * Y := by rw [hD', mul_assoc]
    calc ∫⁻ x, T x ^ (p / 2) ∂μ ≤
          (∫⁻ x, T x * M x ^ (p - 2) ∂μ) ^ (p / 2) * (∫⁻ x, M x ^ p ∂μ) ^ ((2 - p) / 2) := hH
      _ ≤ ((ccLeTwo p)⁻¹ * Y) ^ (p / 2) * (D' * Y) ^ ((2 - p) / 2) := by gcongr
      _ = C0 * Y := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ (2 - p) / 2), hC0]
          have : Y = Y ^ (p / 2) * Y ^ ((2 - p) / 2) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hp0.le (by linarith)]
            have : p / 2 + (2 - p) / 2 = 1 := by ring
            rw [this, ENNReal.rpow_one]
          conv_rhs => rw [this]
          ring
      _ ≤ (C0 + 1) * Y := by gcongr; exact le_self_add
  · subst heq
    have hJ' : ∫⁻ x, T x ∂μ ≤ (ccLeTwo 2)⁻¹ * Y := by
      simpa [hM, sub_self, ENNReal.rpow_zero] using hJ
    calc ∫⁻ x, T x ^ ((2 : ℝ) / 2) ∂μ = ∫⁻ x, T x ∂μ := by simp
      _ ≤ _ := hJ'
      _ ≤ (C0 + 1) * Y := by
          gcongr
          have : C0 = (ccLeTwo 2)⁻¹ := by simp [hC0]
          rw [this]; exact le_self_add

end LeTwo4

section PublicLeTwo

universe u v

private noncomputable def constLeTwo (p : ℝ) (CD : ℝ≥0) : ℝ≥0∞ :=
  (ccLeTwo p)⁻¹ ^ (p / 2) * (3 ^ p * CD) ^ ((2 - p) / 2) + 1

private theorem constLeTwo_ne_top {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (CD : ℝ≥0) :
    constLeTwo p CD ≠ ⊤ := by
  have hcc0 := ccLeTwo_ne_zero hp
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.inv_ne_top.2 hcc0))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) (by simp))), ENNReal.one_ne_top⟩

/-- Transfer of the integrals along an a.e. equal family. -/
private theorem lintegral_congr_family {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] {g g' : ℤ → Ω → H} (hae : ∀ n, g' n =ᵐ[μ] g n) {p : ℝ}
    (s : Finset ℤ) :
    (∫⁻ x, (∑ n ∈ s, ‖g' n x‖ₑ ^ 2) ^ (p / 2) ∂μ = ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ) ∧
    (∫⁻ x, ‖∑ n ∈ s, g' n x‖ₑ ^ p ∂μ = ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ) ∧
    (∀ n, ∫⁻ x, ‖g' n x‖ₑ ^ p ∂μ = ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ) := by
  have hall : ∀ᵐ x ∂μ, ∀ n, g' n x = g n x := ae_all_iff.2 hae
  refine ⟨lintegral_congr_ae ?_, lintegral_congr_ae ?_, fun n => lintegral_congr_ae ?_⟩
  · filter_upwards [hall] with x hx
    simp only [hx]
  · filter_upwards [hall] with x hx
    simp only [hx]
  · filter_upwards [hall] with x hx
    simp only [hx]

private theorem exists_le_two_aux {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {μ : Measure Ω}
      [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H], IsSmoothSpace 1 H →
      ∀ {ℱ : Filtration ℤ m} {g : ℤ → Ω → H},
        IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
          ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ ≤
            C * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ := by
  obtain ⟨CD, hCD⟩ := exists_lintegral_iSup_partialSum_le.{u, v} hp
  refine ⟨(constLeTwo p CD).toNNReal, ?_⟩
  intro Ω H m μ _ _ _ hsmooth ℱ g hg hfin s
  obtain ⟨g', hsm, hae, hg'⟩ := exists_stronglyMeasurable_version hg
  obtain ⟨e1, e2, e3⟩ := lintegral_congr_family (p := p) hae s
  rw [← e1, ← e2, ENNReal.coe_toNNReal (constLeTwo_ne_top hp hp2 CD)]
  have hfin' : ∀ n, ∫⁻ x, ‖g' n x‖ₑ ^ p ∂μ < ⊤ := fun n => by rw [e3 n]; exact hfin n
  exact core_le_two hp hp2 hsmooth.parallelogram hg' hsm hfin' (fun t => hCD hg' hfin' t) s

/-- **Product Littlewood-Paley for martingales, `1 < p ≤ 2`** (tex:1127-1128): in a Hilbert space
(a `1`-smooth space) the square function is bounded by the martingale, for
martingale differences in `L^p`. -/
theorem exists_lintegral_square_le_of_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
      [NormedSpace ℝ H] [CompleteSpace H], IsSmoothSpace 1 H →
      ∀ {ℱ : Filtration ℤ m} {g : ℤ → Ω → H},
        IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
          ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ ≤
            C * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ :=
  exists_le_two_aux hp hp2

end PublicLeTwo

section GeTwo

private theorem telescope_filter {F : Finset ℤ → ℝ≥0∞} (hmono : ∀ t t', t ⊆ t' → F t ≤ F t')
    (h0 : F ∅ = 0) (s : Finset ℤ) :
    ∑ j ∈ s, (F (s.filter fun i => i ≤ j) - F (s.filter fun i => i < j)) = F s := by
  induction s using Finset.induction_on_max with
  | empty => simp [h0]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert has]
    have h1 : ((insert a s).filter fun i => i ≤ a) = insert a s :=
      Finset.filter_true_of_mem fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact le_rfl
        · exact (ha i hi).le
    have h2 : ((insert a s).filter fun i => i < a) = s := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hi, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hi
      · intro hi; exact ⟨Or.inr hi, ha i hi⟩
    have h3 : ∀ j ∈ s, ((insert a s).filter fun i => i ≤ j) = s.filter fun i => i ≤ j := by
      intro j hj
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hi, h⟩
        · exact absurd (ha j hj) (not_lt.2 h)
        · exact ⟨hi, h⟩
      · rintro ⟨hi, h⟩; exact ⟨Or.inr hi, h⟩
    have h4 : ∀ j ∈ s, ((insert a s).filter fun i => i < j) = s.filter fun i => i < j := by
      intro j hj
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hi, h⟩
        · exact absurd (ha j hj) (not_lt.2 h.le)
        · exact ⟨hi, h⟩
      · rintro ⟨hi, h⟩; exact ⟨Or.inr hi, h⟩
    rw [Finset.sum_congr rfl fun j hj => by rw [h3 j hj, h4 j hj], ih, h1, h2]
    exact tsub_add_cancel_of_le (hmono _ _ (Finset.subset_insert a s))

/-- Partial telescoping up to `n`. -/
private theorem telescope_filter_le {F : Finset ℤ → ℝ≥0∞}
    (hmono : ∀ t t', t ⊆ t' → F t ≤ F t') (h0 : F ∅ = 0) (s : Finset ℤ) (n : ℤ) :
    ∑ j ∈ s with j ≤ n, (F (s.filter fun i => i ≤ j) - F (s.filter fun i => i < j)) =
      F (s.filter fun i => i ≤ n) := by
  have := telescope_filter hmono h0 (s.filter fun i => i ≤ n)
  rw [← this]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.1 hj).2
  have e1 : (s.filter fun i => i ≤ j) = (s.filter fun i => i ≤ n).filter fun i => i ≤ j := by
    ext i; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hi, h⟩; exact ⟨⟨hi, h.trans hj'⟩, h⟩
    · rintro ⟨⟨hi, _⟩, h⟩; exact ⟨hi, h⟩
  have e2 : (s.filter fun i => i < j) = (s.filter fun i => i ≤ n).filter fun i => i < j := by
    ext i; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hi, h⟩; exact ⟨⟨hi, (h.trans_le hj').le⟩, h⟩
    · rintro ⟨⟨hi, _⟩, h⟩; exact ⟨hi, h⟩
  rw [e1, e2]

/-- `(t + h) ^ q ≤ t ^ q + q (t + h) ^ (q - 1) h` (convexity of `x ^ q`). -/
private theorem rpow_add_le_ennreal {q : ℝ} (hq : 1 < q) {t h : ℝ≥0∞} (ht : t ≠ ⊤) (hh : h ≠ ⊤) :
    (t + h) ^ q ≤ t ^ q + ENNReal.ofReal q * ((t + h) ^ (q - 1) * h) := by
  lift t to ℝ≥0 using ht
  lift h to ℝ≥0 using hh
  have h1 := rpow_sub_ge hq (α := (t : ℝ) + h) (δ := h) (by positivity) (by positivity)
  rw [add_sub_cancel_right, abs_of_nonneg (by positivity)] at h1
  have hq0 : 0 ≤ q := by linarith
  have h2 : ((t : ℝ) + h) ^ q ≤ (t : ℝ) ^ q + q * (((t : ℝ) + h) ^ (q - 1) * h) := by linarith
  have h3 := ENNReal.ofReal_le_ofReal h2
  have e : ENNReal.ofReal ((t : ℝ) + h) = (t : ℝ≥0∞) + h := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]; simp
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hq0,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith : 0 ≤ q - 1),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, e] at h3
  simpa using h3

end GeTwo

section Tail

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℤ m} {g : ℤ → Ω → H}

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem enorm_sq_eq (z : H) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem enorm_parallelogram_sq
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) (x y : H) :
    ‖x + y‖ₑ ^ 2 + ‖x - y‖ₑ ^ 2 = 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have two : ∀ a : ℝ, 0 ≤ a → (2 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2 * a) :=
    fun a ha => by rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [enorm_sq_eq, enorm_sq_eq, enorm_sq_eq, enorm_sq_eq, two _ (by positivity),
    two _ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), hpar]

/-- For a weight `w` measurable for `ℱ_j`, tail square sums are controlled by the tail martingale
(blueprint section 4, case `p ≥ 2`, (i)). -/
private theorem square_tail_le
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) {p : ℝ}
    (hp0 : 0 < p) (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) {j : ℤ}
    {w : Ω → ℝ≥0∞} (hw : Measurable[ℱ j] w) (t : Finset ℤ) (ht : ∀ n ∈ t, j < n) :
    ∫⁻ x, w x * ∑ n ∈ t, ‖g n x‖ₑ ^ 2 ∂μ ≤ 2 * ∫⁻ x, w x * ‖∑ n ∈ t, g n x‖ₑ ^ 2 ∂μ := by
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a t ha ih =>
    have hat : a ∉ t := fun h => lt_irrefl a (ha a h)
    have hja : j < a := ht a (Finset.mem_insert_self _ _)
    have ih' := ih fun n hn => ht n (Finset.mem_insert_of_mem hn)
    have hwm : Measurable w := hw.mono (ℱ.le j) le_rfl
    have hwa : AEMeasurable[ℱ (a - 1)] w (μ.trim (ℱ.le (a - 1))) :=
      (hw.mono (ℱ.mono (by omega)) le_rfl).aemeasurable
    set M : Ω → H := fun x => ∑ n ∈ t, g n x with hM
    have hu : AEStronglyMeasurable[ℱ (a - 1)] M μ :=
      (sm_sum_le hsm (j := a - 1) fun n hn => by have := ha n hn; omega).aestronglyMeasurable
    have hσ : HasSigmaFiniteSupport (ℱ (a - 1)) μ M :=
      hg.hasSigmaFiniteSupport hp0 hfin (s := t) (fun n hn => by have := ha n hn; omega)
        fun x hx => Finset.sum_eq_zero hx
    have J1 := jensen_step hg hsm hu hσ hwa (r := 2) (by norm_num) (2⁻¹ : ℝ)
    have J2 := jensen_step hg hsm hu hσ hwa (r := 2) (by norm_num) (1 : ℝ)
    simp only [ENNReal.rpow_two, one_smul] at J1 J2
    have hmM : StronglyMeasurable M := Finset.stronglyMeasurable_fun_sum _ fun n _ => sm_of_sm hsm n
    have hmg : StronglyMeasurable (g a) := sm_of_sm hsm a
    have hsum : ∀ x, ∑ n ∈ insert a t, g n x = M x + g a x := fun x => by
      rw [Finset.sum_insert hat, add_comm]
    simp only [hsum]
    set A := ∫⁻ x, w x * ‖M x + g a x‖ₑ ^ 2 ∂μ with hA
    set B := ∫⁻ x, w x * ‖M x‖ₑ ^ 2 ∂μ with hB
    set Cd := ∫⁻ x, w x * ‖M x + (2⁻¹ : ℝ) • g a x‖ₑ ^ 2 ∂μ with hCd
    set G := ∫⁻ x, w x * ‖g a x‖ₑ ^ 2 ∂μ with hG
    have hmeasG : Measurable fun x => w x * ‖g a x‖ₑ ^ 2 := hwm.mul (hmg.eNorm.pow_const 2)
    have hmeasA : Measurable fun x => w x * ‖M x + g a x‖ₑ ^ 2 :=
      hwm.mul ((hmM.add hmg).eNorm.pow_const 2)
    have hmeasB : Measurable fun x => w x * ‖M x‖ₑ ^ 2 := hwm.mul (hmM.eNorm.pow_const 2)
    have hmeasC : Measurable fun x => w x * ‖M x + (2⁻¹ : ℝ) • g a x‖ₑ ^ 2 :=
      hwm.mul ((hmM.add (hmg.const_smul _)).eNorm.pow_const 2)
    have hpt : ∀ x, ‖g a x‖ₑ ^ 2 + 4 * ‖M x + (2⁻¹ : ℝ) • g a x‖ₑ ^ 2 =
        2 * ‖M x + g a x‖ₑ ^ 2 + 2 * ‖M x‖ₑ ^ 2 := fun x => by
      have hh := enorm_parallelogram_sq hpar (M x + (2⁻¹ : ℝ) • g a x) ((2⁻¹ : ℝ) • g a x)
      have hdd : M x + (2⁻¹ : ℝ) • g a x + (2⁻¹ : ℝ) • g a x = M x + g a x := by
        rw [add_assoc, ← add_smul]; norm_num
      rw [hdd, add_sub_cancel_right] at hh
      have h4 := enorm_half_rpow_two (g a x)
      rw [ENNReal.rpow_two] at h4
      have h5 : ‖g a x‖ₑ ^ 2 = 4 * ‖(2⁻¹ : ℝ) • g a x‖ₑ ^ 2 := by
        rw [h4, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
      calc _ = 4 * ‖(2⁻¹ : ℝ) • g a x‖ₑ ^ 2 + 4 * ‖M x + (2⁻¹ : ℝ) • g a x‖ₑ ^ 2 := by rw [← h5]
        _ = 2 * (2 * ‖M x + (2⁻¹ : ℝ) • g a x‖ₑ ^ 2 + 2 * ‖(2⁻¹ : ℝ) • g a x‖ₑ ^ 2) := by ring
        _ = _ := by rw [← hh]; ring
    have hint : G + 4 * Cd = 2 * A + 2 * B := by
      calc G + 4 * Cd = ∫⁻ x, (w x * ‖g a x‖ₑ ^ 2 +
            4 * (w x * ‖M x + (2⁻¹ : ℝ) • g a x‖ₑ ^ 2)) ∂μ := by
            rw [lintegral_add_left hmeasG, lintegral_const_mul' _ _ (by norm_num)]
        _ = ∫⁻ x, (2 * (w x * ‖M x + g a x‖ₑ ^ 2) + 2 * (w x * ‖M x‖ₑ ^ 2)) ∂μ :=
            lintegral_congr fun x => by
              have := congrArg (fun z => w x * z) (hpt x)
              simp only [mul_add] at this
              calc _ = w x * ‖g a x‖ₑ ^ 2 + 4 * (w x * ‖M x + (2⁻¹ : ℝ) • g a x‖ₑ ^ 2) := rfl
                _ = w x * (‖g a x‖ₑ ^ 2 + 4 * ‖M x + (2⁻¹ : ℝ) • g a x‖ₑ ^ 2) := by ring
                _ = w x * (2 * ‖M x + g a x‖ₑ ^ 2 + 2 * ‖M x‖ₑ ^ 2) := by rw [hpt x]
                _ = _ := by ring
        _ = 2 * A + 2 * B := by
            rw [lintegral_add_left (hmeasA.const_mul 2), lintegral_const_mul' _ _ (by norm_num),
              lintegral_const_mul' _ _ (by norm_num)]
    have hsplit : ∫⁻ x, w x * ∑ n ∈ insert a t, ‖g n x‖ₑ ^ 2 ∂μ =
        G + ∫⁻ x, w x * ∑ n ∈ t, ‖g n x‖ₑ ^ 2 ∂μ := by
      rw [← lintegral_add_left hmeasG]
      refine lintegral_congr fun x => ?_
      rw [Finset.sum_insert hat, mul_add]
    rw [hsplit]
    by_cases hBt : B = ⊤
    · have : A = ⊤ := top_unique (hBt ▸ J2)
      rw [this]; simp
    · have hB2 : 2 * B ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hBt
      have h4 : 4 * B ≤ 4 * Cd := by gcongr
      have h5 : G + 2 * B ≤ 2 * A := by
        refine (ENNReal.add_le_add_iff_right hB2).1 ?_
        calc G + 2 * B + 2 * B = G + 4 * B := by ring
          _ ≤ G + 4 * Cd := by gcongr
          _ = _ := hint
      exact (add_le_add le_rfl ih').trans h5

end Tail

section Big

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  {ℱ : Filtration ℤ m} {g : ℤ → Ω → H}

/-- Square sum over a finite set of indices. -/
private noncomputable def sqS (g : ℤ → Ω → H) (t : Finset ℤ) (x : Ω) : ℝ≥0∞ :=
  ∑ i ∈ t, ‖g i x‖ₑ ^ 2

private theorem sqS_def (t : Finset ℤ) (x : Ω) : sqS g t x = ∑ i ∈ t, ‖g i x‖ₑ ^ 2 := rfl

private theorem sqS_ne_top (t : Finset ℤ) (x : Ω) : sqS g t x ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.pow_ne_top eNorm_ne_top

private theorem sqS_mono {t t' : Finset ℤ} (h : t ⊆ t') (x : Ω) : sqS g t x ≤ sqS g t' x :=
  Finset.sum_le_sum_of_subset h

private theorem sqS_insert {a : ℤ} {t : Finset ℤ} (h : a ∉ t) (x : Ω) :
    sqS g (insert a t) x = sqS g t x + ‖g a x‖ₑ ^ 2 := by
  unfold sqS; rw [Finset.sum_insert h, add_comm]

private theorem measurable_sqS (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) (t : Finset ℤ) :
    Measurable (sqS g t) := measurable_sum_sq hsm t

private theorem filter_insert_self {a : ℤ} {s : Finset ℤ} (ha : ∀ n ∈ s, n < a) :
    ((insert a s).filter fun i => i ≤ a) = insert a s :=
  Finset.filter_true_of_mem fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_rfl
    · exact (ha i hi).le

private theorem filter_insert_of_mem {a : ℤ} {s : Finset ℤ} (ha : ∀ n ∈ s, n < a) {j : ℤ}
    (hj : j ∈ s) : ((insert a s).filter fun i => i ≤ j) = s.filter fun i => i ≤ j := by
  ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
  · rintro ⟨rfl | hi, h⟩
    · exact absurd (ha j hj) (not_lt.2 h)
    · exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩; exact ⟨Or.inr hi, h⟩

private theorem lintegral_pow_le_sum {p : ℝ} (hp : 2 < p)
    (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) (s : Finset ℤ) :
    ∫⁻ x, sqS g s x ^ (p / 2) ∂μ ≤ ENNReal.ofReal (p / 2) *
      ∑ n ∈ s, ∫⁻ x, sqS g (s.filter fun i => i ≤ n) x ^ (p / 2 - 1) * ‖g n x‖ₑ ^ 2 ∂μ := by
  induction s using Finset.induction_on_max with
  | empty => simp [sqS, ENNReal.zero_rpow_of_pos (by linarith : 0 < p / 2)]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert has, filter_insert_self ha,
      Finset.sum_congr rfl fun j hj => by rw [filter_insert_of_mem ha hj]]
    have hq : 1 < p / 2 := by linarith
    have hmeas : Measurable fun x => sqS g s x ^ (p / 2) := (measurable_sqS hsm s).pow_const _
    have hpt : ∀ x, sqS g (insert a s) x ^ (p / 2) ≤ sqS g s x ^ (p / 2) +
        ENNReal.ofReal (p / 2) * (sqS g (insert a s) x ^ (p / 2 - 1) * ‖g a x‖ₑ ^ 2) := by
      intro x
      rw [sqS_insert has]
      exact rpow_add_le_ennreal hq (sqS_ne_top s x) (ENNReal.pow_ne_top eNorm_ne_top)
    calc ∫⁻ x, sqS g (insert a s) x ^ (p / 2) ∂μ
        ≤ ∫⁻ x, (sqS g s x ^ (p / 2) + ENNReal.ofReal (p / 2) *
            (sqS g (insert a s) x ^ (p / 2 - 1) * ‖g a x‖ₑ ^ 2)) ∂μ := lintegral_mono hpt
      _ = ∫⁻ x, sqS g s x ^ (p / 2) ∂μ + ENNReal.ofReal (p / 2) *
            ∫⁻ x, sqS g (insert a s) x ^ (p / 2 - 1) * ‖g a x‖ₑ ^ 2 ∂μ := by
          rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (p / 2) * ∑ n ∈ s, ∫⁻ x, sqS g (s.filter fun i => i ≤ n) x ^ (p / 2 - 1) *
            ‖g n x‖ₑ ^ 2 ∂μ + ENNReal.ofReal (p / 2) *
            ∫⁻ x, sqS g (insert a s) x ^ (p / 2 - 1) * ‖g a x‖ₑ ^ 2 ∂μ := add_le_add ih le_rfl
      _ = _ := by rw [mul_add]; exact add_comm _ _


variable [NormedSpace ℝ H] [CompleteSpace H]

/-- The weight `S_j ^ q' - S_{j-1} ^ q'` (with respect to the index set `s`). -/
private noncomputable def wt (g : ℤ → Ω → H) (q' : ℝ) (s : Finset ℤ) (j : ℤ) (x : Ω) : ℝ≥0∞ :=
  sqS g (s.filter fun i => i ≤ j) x ^ q' - sqS g (s.filter fun i => i < j) x ^ q'

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem measurable_wt {q' : ℝ} (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n))
    (s : Finset ℤ) (j : ℤ) : Measurable[ℱ j] (wt g q' s j) := by
  have key : ∀ t : Finset ℤ, (∀ i ∈ t, i ≤ j) → Measurable[ℱ j] (sqS g t) := by
    intro t ht
    unfold sqS
    exact Finset.measurable_sum _ fun i hi =>
      (((hsm i).mono (ℱ.mono (ht i hi))).eNorm).pow_const 2
  have h1 := (key (s.filter fun i => i ≤ j) fun i hi => (Finset.mem_filter.1 hi).2).pow_const q'
  have h2 := (key (s.filter fun i => i < j) fun i hi => (Finset.mem_filter.1 hi).2.le).pow_const q'
  exact h1.sub h2

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem sum_wt_le {q' : ℝ} (hq' : 0 < q') (s : Finset ℤ) (n : ℤ) (x : Ω) :
    ∑ j ∈ s with j ≤ n, wt g q' s j x = sqS g (s.filter fun i => i ≤ n) x ^ q' :=
  telescope_filter_le (F := fun t => sqS g t x ^ q')
    (fun t t' h => ENNReal.rpow_le_rpow (sqS_mono h x) hq'.le)
    (by simp [sqS, ENNReal.zero_rpow_of_pos hq']) s n

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem sum_wt {q' : ℝ} (hq' : 0 < q') (s : Finset ℤ) (x : Ω) :
    ∑ j ∈ s, wt g q' s j x = sqS g s x ^ q' :=
  telescope_filter (F := fun t => sqS g t x ^ q')
    (fun t t' h => ENNReal.rpow_le_rpow (sqS_mono h x) hq'.le)
    (by simp [sqS, ENNReal.zero_rpow_of_pos hq']) s

private theorem bound_tail
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) {q' : ℝ}
    {p : ℝ} (hp0 : 0 < p)
    (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) (s : Finset ℤ) {j : ℤ} (hj : j ∈ s) :
    ∫⁻ x, wt g q' s j x * ∑ n ∈ s with j ≤ n, ‖g n x‖ₑ ^ 2 ∂μ ≤
      12 * ∫⁻ x, wt g q' s j x * runMax g s x ^ 2 ∂μ := by
  have hw := measurable_wt (q' := q') hsm s j
  have hwm : Measurable (wt g q' s j) := hw.mono (ℱ.le j) le_rfl
  have hmR : Measurable (runMax g s) := measurable_runMax hsm s
  set w := wt g q' s j with hwdef
  set I := ∫⁻ x, w x * runMax g s x ^ 2 ∂μ with hI
  have hnot : j ∉ s.filter fun n => j < n := by simp
  have hset : (s.filter fun n => j ≤ n) = insert j (s.filter fun n => j < n) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
    · rintro ⟨hi, h⟩
      rcases h.lt_or_eq with h | h
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl h.symm
    · rintro (rfl | ⟨hi, h⟩)
      · exact ⟨hj, le_rfl⟩
      · exact ⟨hi, h.le⟩
  have hmg : Measurable fun x => w x * ‖g j x‖ₑ ^ 2 := hwm.mul ((sm_of_sm hsm j).eNorm.pow_const 2)
  have h1 : ∫⁻ x, w x * ‖g j x‖ₑ ^ 2 ∂μ ≤ 4 * I := by
    calc _ ≤ ∫⁻ x, 4 * (w x * runMax g s x ^ 2) ∂μ := by
          refine lintegral_mono fun x => ?_
          have : ‖g j x‖ₑ ^ 2 ≤ (2 * runMax g s x) ^ 2 := by
            gcongr; exact enorm_le_two_runMax hj x
          calc _ ≤ w x * (2 * runMax g s x) ^ 2 := by gcongr
            _ = _ := by ring
      _ = 4 * I := lintegral_const_mul' _ _ (by norm_num)
  have h2 : ∫⁻ x, w x * ∑ n ∈ s with j < n, ‖g n x‖ₑ ^ 2 ∂μ ≤ 2 * (4 * I) := by
    refine (square_tail_le hpar hg hsm hp0 hfin hw (s.filter fun n => j < n)
      fun n hn => (Finset.mem_filter.1 hn).2).trans ?_
    gcongr
    calc _ ≤ ∫⁻ x, 4 * (w x * runMax g s x ^ 2) ∂μ := by
          refine lintegral_mono fun x => ?_
          have : ‖∑ n ∈ s with j < n, g n x‖ₑ ^ 2 ≤ (2 * runMax g s x) ^ 2 := by
            gcongr; exact enorm_sum_gt_le s j x
          calc _ ≤ w x * (2 * runMax g s x) ^ 2 := by gcongr
            _ = _ := by ring
      _ = 4 * I := lintegral_const_mul' _ _ (by norm_num)
  have hsplit : ∫⁻ x, w x * ∑ n ∈ s with j ≤ n, ‖g n x‖ₑ ^ 2 ∂μ =
      ∫⁻ x, w x * ‖g j x‖ₑ ^ 2 ∂μ + ∫⁻ x, w x * ∑ n ∈ s with j < n, ‖g n x‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_add_left hmg]
    refine lintegral_congr fun x => ?_
    rw [hset, Finset.sum_insert hnot, mul_add]
  rw [hsplit]
  calc _ ≤ 4 * I + 2 * (4 * I) := add_le_add h1 h2
    _ = 12 * I := by ring

private theorem main_bound
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n)) {q' : ℝ}
    (hq' : 0 < q') {p : ℝ} (hp0 : 0 < p)
    (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) (s : Finset ℤ) :
    ∑ n ∈ s, ∫⁻ x, sqS g (s.filter fun i => i ≤ n) x ^ q' * ‖g n x‖ₑ ^ 2 ∂μ ≤
      12 * ∫⁻ x, sqS g s x ^ q' * runMax g s x ^ 2 ∂μ := by
  have hwm : ∀ j, Measurable (wt g q' s j) := fun j =>
    (measurable_wt (q' := q') hsm s j).mono (ℱ.le j) le_rfl
  have hgm : ∀ n, Measurable fun x => ‖g n x‖ₑ ^ 2 := fun n => (sm_of_sm hsm n).eNorm.pow_const 2
  have hmR : Measurable (runMax g s) := measurable_runMax hsm s
  have e1 : ∀ n, ∫⁻ x, sqS g (s.filter fun i => i ≤ n) x ^ q' * ‖g n x‖ₑ ^ 2 ∂μ =
      ∑ j ∈ s with j ≤ n, ∫⁻ x, wt g q' s j x * ‖g n x‖ₑ ^ 2 ∂μ := by
    intro n
    calc _ = ∫⁻ x, ∑ j ∈ s with j ≤ n, wt g q' s j x * ‖g n x‖ₑ ^ 2 ∂μ :=
          lintegral_congr fun x => by rw [← sum_wt_le hq' s n x, Finset.sum_mul]
      _ = _ := lintegral_finsetSum _ fun j _ => (hwm j).mul (hgm n)
  have e2 : ∀ j ∈ s, ∑ n ∈ s with j ≤ n, ∫⁻ x, wt g q' s j x * ‖g n x‖ₑ ^ 2 ∂μ =
      ∫⁻ x, wt g q' s j x * ∑ n ∈ s with j ≤ n, ‖g n x‖ₑ ^ 2 ∂μ := by
    intro j _
    rw [← lintegral_finsetSum (f := fun n x => wt g q' s j x * ‖g n x‖ₑ ^ 2) _
      fun n _ => (hwm j).mul (hgm n)]
    exact lintegral_congr fun x => by rw [Finset.mul_sum]
  calc _ = ∑ n ∈ s, ∑ j ∈ s with j ≤ n, ∫⁻ x, wt g q' s j x * ‖g n x‖ₑ ^ 2 ∂μ :=
        Finset.sum_congr rfl fun n _ => e1 n
    _ = ∑ j ∈ s, ∑ n ∈ s with j ≤ n, ∫⁻ x, wt g q' s j x * ‖g n x‖ₑ ^ 2 ∂μ := by
        refine Finset.sum_comm' fun n j => ?_
        simp only [Finset.mem_filter]; tauto
    _ = ∑ j ∈ s, ∫⁻ x, wt g q' s j x * ∑ n ∈ s with j ≤ n, ‖g n x‖ₑ ^ 2 ∂μ :=
        Finset.sum_congr rfl e2
    _ ≤ ∑ j ∈ s, 12 * ∫⁻ x, wt g q' s j x * runMax g s x ^ 2 ∂μ :=
        Finset.sum_le_sum fun j hj => bound_tail hpar hg hsm hp0 hfin s hj
    _ = 12 * ∫⁻ x, ∑ j ∈ s, wt g q' s j x * runMax g s x ^ 2 ∂μ := by
        rw [← Finset.mul_sum,
          lintegral_finsetSum (f := fun j x => wt g q' s j x * runMax g s x ^ 2) _
          fun j _ => (hwm j).mul (hmR.pow_const 2)]
    _ = _ := by
        congr 1
        exact lintegral_congr fun x => by rw [← Finset.sum_mul, sum_wt hq' s x]


private theorem absorb_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {X Y K : ℝ≥0∞} (hX : X ≠ ⊤) (h : X ≤ K * (X ^ a * Y ^ b)) : X ≤ K ^ (1 / b) * Y := by
  by_cases hX0 : X = 0
  · simp [hX0]
  have hXa0 : X ^ a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hX0) hX).ne'
  have hXat : X ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le hX
  have e : X = X ^ a * X ^ b := by rw [← ENNReal.rpow_add _ _ hX0 hX, hab, ENNReal.rpow_one]
  have h2 : X ^ a * X ^ b ≤ X ^ a * (K * Y ^ b) := by
    calc X ^ a * X ^ b = X := e.symm
      _ ≤ K * (X ^ a * Y ^ b) := h
      _ = _ := by ring
  have h3 : X ^ b ≤ K * Y ^ b := (ENNReal.mul_le_mul_iff_right hXa0 hXat).1 h2
  have h4 := ENNReal.rpow_le_rpow h3 (by positivity : 0 ≤ 1 / b)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hb.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hb.ne', ENNReal.rpow_one] at h4
  exact h4

/-- The core of the case `p > 2`, with Doob's constant as a hypothesis. -/
private theorem core_gt_two {p : ℝ} (hp : 2 < p)
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n))
    (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) {CD : ℝ≥0}
    (hDoob : ∀ s : Finset ℤ, ∫⁻ x, (runMax g s x) ^ p ∂μ ≤ CD * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ)
    (s : Finset ℤ) :
    ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ ≤
      ((12 * ENNReal.ofReal (p / 2)) ^ (p / 2) * CD) * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ := by
  have hq : 1 < p / 2 := by linarith
  have hq' : 0 < p / 2 - 1 := by linarith
  set q' := p / 2 - 1 with hq'def
  set X := ∫⁻ x, sqS g s x ^ (p / 2) ∂μ with hXdef
  set Y := ∫⁻ x, runMax g s x ^ p ∂μ with hYdef
  set Z := ∫⁻ x, sqS g s x ^ q' * runMax g s x ^ 2 ∂μ with hZdef
  have hXfin : X ≠ ⊤ := (lintegral_square_rpow_lt_top hp.le hsm hfin s).ne
  have h1 : X ≤ ENNReal.ofReal (p / 2) * (12 * Z) :=
    (lintegral_pow_le_sum hp hsm s).trans
      (mul_le_mul_right (main_bound hpar hg hsm hq' (by linarith : 0 < p) hfin s) _)
  have hP : (p / 2 / q').HolderConjugate (p / 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hq']; linarith, ?_⟩
    field_simp; ring
  have hf : AEMeasurable (fun x => sqS g s x ^ q') μ :=
    ((measurable_sqS hsm s).pow_const _).aemeasurable
  have hgm : AEMeasurable (fun x => runMax g s x ^ 2) μ :=
    ((measurable_runMax hsm s).pow_const _).aemeasurable
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hP hf hgm
  have e2 : ∀ x, (sqS g s x ^ q') ^ (p / 2 / q') = sqS g s x ^ (p / 2) := fun x => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  have e3 : ∀ x, (runMax g s x ^ 2) ^ (p / 2) = runMax g s x ^ p := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; push_cast; ring
  simp only [Pi.mul_apply, e2, e3] at key
  have hZ : Z ≤ X ^ (q' / (p / 2)) * Y ^ (1 / (p / 2)) := by
    have : 1 / (p / 2 / q') = q' / (p / 2) := one_div_div _ _
    rw [this] at key
    exact key
  have h2 : X ≤ (12 * ENNReal.ofReal (p / 2)) * (X ^ (q' / (p / 2)) * Y ^ (1 / (p / 2))) :=
    h1.trans (by
      calc ENNReal.ofReal (p / 2) * (12 * Z) ≤ ENNReal.ofReal (p / 2) *
            (12 * (X ^ (q' / (p / 2)) * Y ^ (1 / (p / 2)))) := by gcongr
        _ = _ := by ring)
  have hab : q' / (p / 2) + 1 / (p / 2) = 1 := by field_simp; ring
  have h3 := absorb_rpow (div_pos hq' (by linarith)) (one_div_pos.2 (by linarith : 0 < p / 2))
    hab hXfin h2
  rw [one_div_one_div] at h3
  calc X ≤ (12 * ENNReal.ofReal (p / 2)) ^ (p / 2) * Y := h3
    _ ≤ (12 * ENNReal.ofReal (p / 2)) ^ (p / 2) * (CD * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ) := by
        gcongr; exact hDoob s
    _ = _ := by ring

/-- The case `p = 2`. -/
private theorem core_two
    (hpar : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (hg : IsMartingaleDifference ℱ μ g) (hsm : ∀ n, StronglyMeasurable[ℱ n] (g n))
    (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ (2 : ℝ) ∂μ < ⊤) (s : Finset ℤ) :
    ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ ((2 : ℝ) / 2) ∂μ ≤
      2 * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ (2 : ℝ) ∂μ := by
  obtain ⟨M, hM⟩ := (s.image fun n => -n).exists_le
  have hj : ∀ n ∈ s, (-M - 1) < n := fun n hn => by
    have := hM (-n) (Finset.mem_image_of_mem _ hn); omega
  have := square_tail_le hpar hg hsm two_pos hfin (j := -M - 1) (w := fun _ => 1)
    measurable_const s hj
  simpa only [one_mul, ENNReal.rpow_two, div_self (two_ne_zero' ℝ), ENNReal.rpow_one] using this

end Big

section PublicGeTwo

universe u v

private noncomputable def constGeTwo (p : ℝ) (CD : ℝ≥0) : ℝ≥0∞ :=
  (12 * ENNReal.ofReal (p / 2)) ^ (p / 2) * CD

private theorem constGeTwo_ne_top {p : ℝ} (hp : 2 ≤ p) (CD : ℝ≥0) : constGeTwo p CD ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)) (by simp)

private theorem exists_two_le_aux {p : ℝ} (hp2 : 2 ≤ p) :
    ∃ C : ℝ≥0, ∀ {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {μ : Measure Ω}
      [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H], IsSmoothSpace 1 H →
      ∀ {ℱ : Filtration ℤ m} {g : ℤ → Ω → H},
        IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
          ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ ≤
            C * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ := by
  rcases hp2.lt_or_eq with hlt | heq
  · obtain ⟨CD, hCD⟩ := exists_lintegral_iSup_partialSum_le.{u, v} (by linarith : 1 < p)
    refine ⟨(constGeTwo p CD).toNNReal, ?_⟩
    intro Ω H m μ _ _ _ hsmooth ℱ g hg hfin s
    obtain ⟨g', hsm, hae, hg'⟩ := exists_stronglyMeasurable_version hg
    obtain ⟨e1, e2, e3⟩ := lintegral_congr_family (p := p) hae s
    rw [← e1, ← e2, ENNReal.coe_toNNReal (constGeTwo_ne_top hp2 CD)]
    have hfin' : ∀ n, ∫⁻ x, ‖g' n x‖ₑ ^ p ∂μ < ⊤ := fun n => by rw [e3 n]; exact hfin n
    exact core_gt_two hlt hsmooth.parallelogram hg' hsm hfin' (fun t => hCD hg' hfin' t) s
  · subst heq
    refine ⟨2, ?_⟩
    intro Ω H m μ _ _ _ hsmooth ℱ g hg hfin s
    obtain ⟨g', hsm, hae, hg'⟩ := exists_stronglyMeasurable_version hg
    obtain ⟨e1, e2, e3⟩ := lintegral_congr_family (p := 2) hae s
    rw [← e1, ← e2]
    exact core_two hsmooth.parallelogram hg' hsm (fun n => by rw [e3 n]; exact hfin n) s

/-- **Product Littlewood-Paley for martingales, `p ≥ 2`** (tex:1127-1128): in a Hilbert space
(a `1`-smooth space) the square function is bounded by the martingale, for martingale differences
in `L^p`. -/
theorem exists_lintegral_square_le_of_two_le {p : ℝ} (hp2 : 2 ≤ p) :
    ∃ C : ℝ≥0, ∀ {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
      [NormedSpace ℝ H] [CompleteSpace H], IsSmoothSpace 1 H →
      ∀ {ℱ : Filtration ℤ m} {g : ℤ → Ω → H},
        IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
          ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ ≤
            C * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ :=
  exists_two_le_aux hp2

end PublicGeTwo

end FourierHaarMultipliers
