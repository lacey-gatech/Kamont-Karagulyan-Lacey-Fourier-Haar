-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The two-point inequality for `1 < p ≤ 2`

Groundwork for the Haar square function bounds (blueprint section 4b, with the referee's
repair in `docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md`, section 4; no tex pin, a classical
inequality). For `1 < p ≤ 2` and `a d` in a complex inner product space,
`‖a‖ ^ p + c ‖d‖ ^ 2 (‖a‖ + ‖d‖) ^ (p - 2) ≤ (‖a + d‖ ^ p + ‖a - d‖ ^ p) / 2`
with `c = p (p - 1) / 4`, and an `ℝ≥0∞` version for `‖·‖ₑ`.
-/

public section

open scoped ENNReal
open Set

namespace FourierHaarMultipliers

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

/-- Two-point inequality in a complex inner product space, with constant `p (p - 1) / 4`
(blueprint section 4b, referee report section 4). -/
theorem two_point_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2) (a d : H) :
    ‖a‖ ^ p + p * (p - 1) / 4 * (‖d‖ ^ 2 * (‖a‖ + ‖d‖) ^ (p - 2)) ≤
      (‖a + d‖ ^ p + ‖a - d‖ ^ p) / 2 := by
  refine (two_point_real hp hp2 (norm_nonneg a) (norm_nonneg d)).trans ?_
  have hq0 : 0 ≤ p / 2 := by linarith
  have hq1 : p / 2 ≤ 1 := by linarith
  have par := parallelogram_law_with_norm ℂ a d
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
with `c = p (p - 1) / 4` (blueprint section 4b). -/
theorem enorm_two_point {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p : ℝ}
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
    refine le_trans ?_ (two_point_norm hp hp2 a d)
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

/-- `‖b‖ₑ ^ 2` (real exponent) is `ENNReal.ofReal (‖b‖ ^ 2)`. -/
theorem enorm_rpow_two_eq {H : Type*} [NormedAddCommGroup H] (b : H) :
    ‖b‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖b‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

/-- The parallelogram law for `‖·‖ₑ ^ 2`: the mean of `‖a + d‖ₑ ^ 2` and `‖a - d‖ₑ ^ 2` is
`‖a‖ₑ ^ 2 + ‖d‖ₑ ^ 2` (the case `p = 2` of the two-point inequality, with equality). -/
theorem enorm_parallelogram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a d : H) :
    (‖a + d‖ₑ ^ (2 : ℝ) + ‖a - d‖ₑ ^ (2 : ℝ)) / 2 = ‖a‖ₑ ^ (2 : ℝ) + ‖d‖ₑ ^ (2 : ℝ) := by
  have par := parallelogram_law_with_norm ℂ a d
  rw [enorm_rpow_two_eq, enorm_rpow_two_eq, enorm_rpow_two_eq, enorm_rpow_two_eq,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have h : ENNReal.ofReal ((‖a + d‖ ^ 2 + ‖a - d‖ ^ 2) / 2) =
      ENNReal.ofReal (‖a‖ ^ 2 + ‖d‖ ^ 2) := by
    congr 1
    linarith
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at h
  simpa using h

end FourierHaarMultipliers
