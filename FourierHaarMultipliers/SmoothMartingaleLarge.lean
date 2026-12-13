-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsMartingaleDifference
public import FourierHaarMultipliers.Frozen.IsSmoothSpace
import FourierHaarMultipliers.MartingaleDifference
import FourierHaarMultipliers.MartingaleMaximal
import FourierHaarMultipliers.SmoothMartingale
import FourierHaarMultipliers.SmoothSpace
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Theorem A for `p ≥ 2` (replacement of `(bdg)`, tex:1053-1059)

In a `D`-smooth space, `∫ ‖∑ g_n‖^p ≤ C_p D^p ∫ (∑ ‖g_n‖²)^{p/2}` for martingale difference
sequences and `p ≥ 2` (Blueprint Section 3, case `p ≥ 2`). The proof uses the pointwise inequality
`(‖x+g‖^p + ‖x-g‖^p)/2 ≤ ‖x‖^p + K_p D² ‖g‖² (‖x‖ + D‖g‖)^{p-2}` (proved by two tangent line
estimates for `t ↦ t^p` and `t ↦ t^{p-1}`), the weighted conditional Jensen inequality, Doob's
inequality and a pointwise Young-type estimate, followed by absorption of the finite quantity
`∫ ‖∑ g_n‖^p`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace FourierHaarMultipliers


private lemma rpow_sq_half {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- Tangent line inequality for `t ↦ t ^ q`, `q ≥ 1`. -/
private lemma tangent_rpow {q : ℝ} (hq : 1 ≤ q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ q + q * x ^ (q - 1) * (y - x) ≤ y ^ q := by
  rcases hx.eq_or_lt with rfl | hx'
  · rcases hq.eq_or_lt with rfl | hq'
    · simp
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      simp [Real.rpow_nonneg hy]
  · have hs : -1 ≤ y / x - 1 := by
      have : 0 ≤ y / x := by positivity
      linarith
    have hb := one_add_mul_self_le_rpow_one_add hs hq
    have e : 1 + (y / x - 1) = y / x := by ring
    rw [e, Real.div_rpow hy hx'.le] at hb
    have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx' q
    have hxq1 : x ^ (q - 1) * x = x ^ q := by
      rw [← Real.rpow_add_one hx'.ne']; ring_nf
    have := mul_le_mul_of_nonneg_left hb hxq.le
    rw [mul_div_cancel₀ _ hxq.ne'] at this
    have h3 : x ^ q * (q * (y / x - 1)) = q * x ^ (q - 1) * (y - x) := by
      rw [← hxq1]; field_simp
    nlinarith [this, h3]

private lemma rpow_sub_le {q : ℝ} (hq : 1 ≤ q) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x ^ q - y ^ q ≤ q * (x - y) * x ^ (q - 1) := by
  have := tangent_rpow hq (by linarith : 0 ≤ x) hy
  nlinarith [this]

/-- The second difference of `t ↦ t ^ p`, `p ≥ 2`. -/
private lemma rpow_second_diff {p : ℝ} (hp : 2 ≤ p) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ p + b ^ p ≤ 2 * ((a + b) / 2) ^ p +
      2 * p * (p - 1) * 2 ^ (p - 2) * ((a - b) / 2) ^ 2 * ((a + b) / 2) ^ (p - 2) := by
  set c := (a + b) / 2 with hc
  set e := (a - b) / 2 with he
  have hac : a = c + e := by rw [hc, he]; ring
  have hbc : b = c - e := by rw [hc, he]; ring
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hec : e ≤ c := by rw [he, hc]; linarith
  have hc0 : 0 ≤ c := by linarith
  have t1 := tangent_rpow (q := p) (by linarith) (x := a) (by linarith) (y := c) hc0
  have t2 := tangent_rpow (q := p) (by linarith) (x := b) hb (y := c) hc0
  have s1 : (a ^ (p - 1) - b ^ (p - 1)) ≤ (p - 1) * (a - b) * a ^ (p - 1 - 1) :=
    rpow_sub_le (q := p - 1) (by linarith) hb hba
  have hcc : a - c = e := by rw [hac]; ring
  have hcb : c - b = e := by rw [hbc]; ring
  have a2 : a ^ (p - 1 - 1) ≤ (2 * c) ^ (p - 2) := by
    have : p - 1 - 1 = p - 2 := by ring
    rw [this]
    apply Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) hc0] at a2
  have hp1 : 0 ≤ p - 1 := by linarith
  have hcp : 0 ≤ c ^ (p - 2) := Real.rpow_nonneg hc0 _
  have h2p : 0 ≤ (2 : ℝ) ^ (p - 2) := Real.rpow_nonneg (by norm_num) _
  have key : (p - 1) * (a - b) * a ^ (p - 1 - 1) ≤
      (p - 1) * (2 * e) * (2 ^ (p - 2) * c ^ (p - 2)) := by
    have : a - b = 2 * e := by rw [hac, hbc]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left a2 (by positivity)
  have hca : c - a = -e := by linarith
  rw [hca] at t1
  rw [hcb] at t2
  have hmain : a ^ p + b ^ p - 2 * c ^ p ≤ p * e * (a ^ (p - 1) - b ^ (p - 1)) := by
    nlinarith [t1, t2]
  have hpe : 0 ≤ p * e := by positivity
  have := mul_le_mul_of_nonneg_left (s1.trans key) hpe
  nlinarith [this, hmain]

/-- Pointwise inequality for `p ≥ 2`. -/
private lemma pw_ge_two {p : ℝ} (hp : 2 ≤ p) {a b X G D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : 0 ≤ X) (hG : 0 ≤ G) (hD : 1 ≤ D) (hsq : a ^ 2 + b ^ 2 ≤ 2 * (X ^ 2 + D ^ 2 * G ^ 2))
    (hab : |a - b| ≤ 2 * G) :
    a ^ p + b ^ p ≤ 2 * X ^ p +
      (p + 2 * p * (p - 1) * 2 ^ (p - 2)) * (D ^ 2 * G ^ 2) * (X + D * G) ^ (p - 2) := by
  have hD0 : 0 ≤ D := by linarith
  set T := X + D * G with hT
  have hT0 : 0 ≤ T := by positivity
  set Q := X ^ 2 + D ^ 2 * G ^ 2 with hQ
  have hQT : Q ≤ T ^ 2 := by
    rw [hQ, hT]; nlinarith [mul_nonneg hX (mul_nonneg hD0 hG)]
  set c := (a + b) / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcQ : c ^ 2 ≤ Q := by
    rw [hc]; nlinarith [sq_nonneg (a - b)]
  have hcT : c ≤ T := by
    apply le_of_sq_le_sq (hcQ.trans hQT) hT0
  have hp0 : 0 ≤ p - 2 := by linarith
  -- the second difference
  have hsd : a ^ p + b ^ p ≤ 2 * c ^ p +
      2 * p * (p - 1) * 2 ^ (p - 2) * ((|a - b|) / 2) ^ 2 * c ^ (p - 2) := by
    rcases le_total b a with h | h
    · have := rpow_second_diff hp hb h
      rw [abs_of_nonneg (by linarith)]
      exact this
    · have := rpow_second_diff hp ha h
      rw [abs_of_nonpos (by linarith), show (-(a - b)) / 2 = (b - a) / 2 by ring]
      have e2 : c = (b + a) / 2 := by rw [hc]; ring
      rw [e2]
      linarith [this]
  have he2 : ((|a - b|) / 2) ^ 2 ≤ G ^ 2 := by
    have : |a - b| / 2 ≤ G := by linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have hcp : c ^ (p - 2) ≤ T ^ (p - 2) := Real.rpow_le_rpow hc0 hcT hp0
  have hG2 : G ^ 2 ≤ D ^ 2 * G ^ 2 := by
    have h1 : (1 : ℝ) ≤ D ^ 2 := by nlinarith
    calc G ^ 2 = 1 * G ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg G)
  -- c ^ p ≤ Q ^ (p / 2)
  have hcpQ : c ^ p ≤ Q ^ (p / 2) := by
    rw [← rpow_sq_half hc0]
    exact Real.rpow_le_rpow (by positivity) hcQ (by linarith)
  have hQr : Q ^ (p / 2) - (X ^ 2) ^ (p / 2) ≤ p / 2 * (Q - X ^ 2) * Q ^ (p / 2 - 1) :=
    rpow_sub_le (by linarith) (by positivity) (by rw [hQ]; nlinarith [sq_nonneg (D * G)])
  rw [rpow_sq_half hX] at hQr
  have hQ1 : Q ^ (p / 2 - 1) ≤ T ^ (p - 2) := by
    have : p / 2 - 1 = (p - 2) / 2 := by ring
    rw [this, ← rpow_sq_half hT0 (p - 2)]
    exact Real.rpow_le_rpow (by positivity) hQT (by linarith)
  have hQX : Q - X ^ 2 = D ^ 2 * G ^ 2 := by rw [hQ]; ring
  rw [hQX] at hQr
  have hTp : 0 ≤ T ^ (p - 2) := Real.rpow_nonneg hT0 _
  have hDG : 0 ≤ D ^ 2 * G ^ 2 := by positivity
  have s1 : p / 2 * (D ^ 2 * G ^ 2) * Q ^ (p / 2 - 1) ≤ p / 2 * (D ^ 2 * G ^ 2) * T ^ (p - 2) :=
    mul_le_mul_of_nonneg_left hQ1 (by positivity)
  have s2 : 2 * p * (p - 1) * 2 ^ (p - 2) * ((|a - b|) / 2) ^ 2 * c ^ (p - 2) ≤
      2 * p * (p - 1) * 2 ^ (p - 2) * (D ^ 2 * G ^ 2) * T ^ (p - 2) := by
    have h2p : 0 ≤ 2 * p * (p - 1) * (2:ℝ) ^ (p - 2) := by
      have : 0 ≤ (2:ℝ) ^ (p - 2) := Real.rpow_nonneg (by norm_num) _
      have : 0 ≤ p - 1 := by linarith
      positivity
    have hcp0 : 0 ≤ c ^ (p - 2) := Real.rpow_nonneg hc0 _
    calc _ ≤ 2 * p * (p - 1) * 2 ^ (p - 2) * (D ^ 2 * G ^ 2) * c ^ (p - 2) := by
          apply mul_le_mul_of_nonneg_right _ hcp0
          exact mul_le_mul_of_nonneg_left (he2.trans hG2) h2p
      _ ≤ _ := mul_le_mul_of_nonneg_left hcp (by positivity)
  nlinarith [hsd, hcpQ, hQr, s1, s2]


private lemma young_enn {p : ℝ} (hp : 2 ≤ p) (a b : ℝ≥0∞) {l : ℝ≥0∞} (hl0 : l ≠ 0)
    (hlt : l ≠ ⊤) : a ^ 2 * b ^ (p - 2) ≤ l ^ (p - 2) * a ^ p + (l ^ 2)⁻¹ * b ^ p := by
  have hp0 : 0 ≤ p - 2 := by linarith
  rcases le_or_gt b (l * a) with h | h
  · have h1 : b ^ (p - 2) ≤ l ^ (p - 2) * a ^ (p - 2) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]; exact ENNReal.rpow_le_rpow h hp0
    calc a ^ 2 * b ^ (p - 2) ≤ a ^ 2 * (l ^ (p - 2) * a ^ (p - 2)) := by gcongr
      _ = l ^ (p - 2) * a ^ p := by
          rw [mul_left_comm, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hp0]
          congr 2; push_cast; ring
      _ ≤ _ := le_self_add
  · have h2 : a ≤ l⁻¹ * b := by
      calc a = l⁻¹ * (l * a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hl0 hlt, one_mul]
        _ ≤ l⁻¹ * b := by gcongr
    calc a ^ 2 * b ^ (p - 2) ≤ (l⁻¹ * b) ^ 2 * b ^ (p - 2) := by gcongr
      _ = (l ^ 2)⁻¹ * b ^ p := by
          rw [mul_pow, ENNReal.inv_pow, mul_assoc, ← ENNReal.rpow_natCast b 2,
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hp0]
          congr 3; push_cast; ring
      _ ≤ _ := le_add_self

private lemma absorb {I α U β : ℝ≥0∞} (hI : I ≠ ⊤) (hβ : β ≤ 2⁻¹)
    (h : I ≤ α * U + β * I) : I ≤ 2 * (α * U) := by
  have h1 : I ≤ α * U + 2⁻¹ * I := h.trans (by gcongr)
  have h2 : 2⁻¹ * I ≠ ⊤ := ENNReal.mul_ne_top (by simp) hI
  have h3 : 2⁻¹ * I + 2⁻¹ * I ≤ α * U + 2⁻¹ * I := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]; exact h1
  have h4 := (ENNReal.add_le_add_iff_right h2).1 h3
  calc I = 2 * (2⁻¹ * I) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * (α * U) := by gcongr

section largep

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

private lemma pw_enn {p : ℝ} (hp : 2 ≤ p) {D : ℝ≥0} (hD : IsSmoothSpace D X) (hD1 : 1 ≤ (D : ℝ))
    (y z : X) :
    ‖y + z‖ₑ ^ p + ‖y - z‖ₑ ^ p ≤ 2 * ‖y‖ₑ ^ p +
      ENNReal.ofReal (p + 2 * p * (p - 1) * 2 ^ (p - 2)) *
        ENNReal.ofReal ((D : ℝ) ^ 2 * ‖z‖ ^ 2 * (‖y‖ + D * ‖z‖) ^ (p - 2)) := by
  have hp0 : 0 ≤ p := by linarith
  have hK : 0 ≤ p + 2 * p * (p - 1) * (2 : ℝ) ^ (p - 2) := by
    have : 0 ≤ (2 : ℝ) ^ (p - 2) := Real.rpow_nonneg (by norm_num) _
    have : 0 ≤ p - 1 := by linarith
    positivity
  have hD0 : (0 : ℝ) ≤ D := D.2
  have key := pw_ge_two hp (a := ‖y + z‖) (b := ‖y - z‖) (X := ‖y‖) (G := ‖z‖) (D := D)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hD1
    (by have := hD y z; linarith) (by
      have h := abs_norm_sub_norm_le (y + z) (y - z)
      have e : y + z - (y - z) = (2 : ℝ) • z := by rw [two_smul]; abel
      rw [e, norm_smul] at h
      simpa using h)
  have hW : 0 ≤ (D : ℝ) ^ 2 * ‖z‖ ^ 2 * (‖y‖ + D * ‖z‖) ^ (p - 2) := by positivity
  rw [enorm_rpow_eq_ofReal' _ hp0, enorm_rpow_eq_ofReal' _ hp0, enorm_rpow_eq_ofReal' _ hp0,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : (D : ℝ) ^ 2 * ‖z‖ ^ 2 = (D : ℝ) ^ 2 * ‖z‖ ^ 2 := rfl
  nlinarith [key]

end largep

section largep2

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

private lemma lintegral_sum_lt_top {p : ℝ} (hp : 1 ≤ p) (hg : IsMartingaleDifference ℱ μ g)
    (hint : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) (s : Finset ℤ) :
    ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, eNorm_zero]
    rw [ENNReal.zero_rpow_of_pos (by linarith)]
    simp
  | insert a s ha ih =>
    have hm : AEMeasurable (fun x => ‖g a x‖ₑ ^ p) μ :=
      (hg.aestronglyMeasurable_top a).eNorm.pow_const p
    calc ∫⁻ x, ‖∑ n ∈ insert a s, g n x‖ₑ ^ p ∂μ
        ≤ ∫⁻ x, 2 ^ (p - 1) * (‖g a x‖ₑ ^ p + ‖∑ n ∈ s, g n x‖ₑ ^ p) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [Finset.sum_insert ha]
          exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) (by linarith)).trans
            (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
      _ = 2 ^ (p - 1) * (∫⁻ x, ‖g a x‖ₑ ^ p ∂μ + ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
            lintegral_add_left' hm]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
          (ENNReal.add_lt_top.2 ⟨hint a, ih⟩)

end largep2

section largep3

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

/-- The inductive step for `p ≥ 2`. -/
private lemma step_ge_two {p : ℝ} (hp : 2 ≤ p) {D : ℝ≥0} (hD : IsSmoothSpace D X)
    (hD1 : 1 ≤ (D : ℝ)) (hg : IsMartingaleDifference ℱ μ g)
    (hint : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) {a : ℤ} {s : Finset ℤ} (hlt : ∀ n ∈ s, n < a)
    (hfin : ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ ≠ ⊤) :
    ∫⁻ x, ‖∑ n ∈ insert a s, g n x‖ₑ ^ p ∂μ ≤ ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ +
      ENNReal.ofReal (p + 2 * p * (p - 1) * 2 ^ (p - 2)) *
        ∫⁻ x, ENNReal.ofReal ((D : ℝ) ^ 2 * ‖g a x‖ ^ 2 *
          (‖∑ n ∈ s, g n x‖ + D * ‖g a x‖) ^ (p - 2)) ∂μ := by
  have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
  have hMs : AEStronglyMeasurable[ℱ (a - 1)] (fun x => ∑ n ∈ s, g n x) μ :=
    hg.aestronglyMeasurable_sum_lt hlt
  have hMs' : AEStronglyMeasurable (fun x => ∑ n ∈ s, g n x) μ := hMs.mono (ℱ.le _)
  have hga : AEStronglyMeasurable (g a) μ := hg.aestronglyMeasurable_top a
  have hF0 : AEMeasurable (fun x => ‖∑ n ∈ s, g n x‖ₑ ^ p) μ := hMs'.eNorm.pow_const p
  let L : X →L[ℝ] X := -(ContinuousLinearMap.id ℝ X)
  have hgL := hg.clm_comp L
  have h0 := fun t ht ht' => (hgL a).2 t ht ht'
  have hgL' : AEStronglyMeasurable (fun x => L (g a x)) μ :=
    L.continuous.comp_aestronglyMeasurable hga
  have hJ := lintegral_mul_enorm_rpow_le_add (ℱ.le (a - 1)) hMs
    (hg.hasSigmaFiniteSupport (by linarith : 0 < p) hint (s := s)
      (fun n hn => by have := hlt n hn; omega) fun x hx => Finset.sum_eq_zero hx) hgL' h0
    (w := fun _ => 1) aemeasurable_const (by linarith : 1 ≤ p)
  simp only [one_mul] at hJ
  have hLx : ∀ x, (∑ n ∈ s, g n x) + L (g a x) = ∑ n ∈ s, g n x - g a x := by
    intro x; simp [L, sub_eq_add_neg]
  simp only [hLx] at hJ
  have hpt : ∀ x, ‖∑ n ∈ insert a s, g n x‖ₑ ^ p + ‖∑ n ∈ s, g n x - g a x‖ₑ ^ p ≤
      2 * ‖∑ n ∈ s, g n x‖ₑ ^ p + ENNReal.ofReal (p + 2 * p * (p - 1) * 2 ^ (p - 2)) *
        ENNReal.ofReal ((D : ℝ) ^ 2 * ‖g a x‖ ^ 2 *
          (‖∑ n ∈ s, g n x‖ + D * ‖g a x‖) ^ (p - 2)) := by
    intro x
    rw [Finset.sum_insert ha, add_comm (g a x)]
    exact pw_enn hp hD hD1 _ _
  have hmain : ∫⁻ x, ‖∑ n ∈ insert a s, g n x‖ₑ ^ p ∂μ +
      ∫⁻ x, ‖∑ n ∈ s, g n x - g a x‖ₑ ^ p ∂μ ≤
      2 * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ +
      ENNReal.ofReal (p + 2 * p * (p - 1) * 2 ^ (p - 2)) *
        ∫⁻ x, ENNReal.ofReal ((D : ℝ) ^ 2 * ‖g a x‖ ^ 2 *
          (‖∑ n ∈ s, g n x‖ + D * ‖g a x‖) ^ (p - 2)) ∂μ := by
    calc _ ≤ ∫⁻ x, (‖∑ n ∈ insert a s, g n x‖ₑ ^ p + ‖∑ n ∈ s, g n x - g a x‖ₑ ^ p) ∂μ :=
          le_lintegral_add _ _
      _ ≤ ∫⁻ x, (2 * ‖∑ n ∈ s, g n x‖ₑ ^ p + ENNReal.ofReal (p + 2 * p * (p - 1) * 2 ^ (p - 2)) *
        ENNReal.ofReal ((D : ℝ) ^ 2 * ‖g a x‖ ^ 2 *
          (‖∑ n ∈ s, g n x‖ + D * ‖g a x‖) ^ (p - 2))) ∂μ := lintegral_mono hpt
      _ = _ := by
          rw [lintegral_add_left' (hF0.const_mul 2), lintegral_const_mul'' _ hF0,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have := ennreal_cancel (C := 0) hfin
    (le_trans (by simpa using add_le_add (le_refl (∫⁻ x, ‖∑ n ∈ insert a s, g n x‖ₑ ^ p ∂μ)) hJ)
      hmain)
  simpa using this

end largep3

section largep4

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

/-- The weight of the `b`-th increment against the partial sum over `t`. -/
private noncomputable def Wf (D p : ℝ) (g : ℤ → Ω → X) (b : ℤ) (t : Finset ℤ) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (D ^ 2 * ‖g b x‖ ^ 2 * (‖∑ n ∈ t, g n x‖ + D * ‖g b x‖) ^ (p - 2))

omit [CompleteSpace X] in
private lemma Wf_aemeasurable (hg : IsMartingaleDifference ℱ μ g) (D p : ℝ) (b : ℤ)
    (t : Finset ℤ) : AEMeasurable (Wf D p g b t) μ := by
  have h1 : AEStronglyMeasurable (fun x => ∑ n ∈ t, g n x) μ :=
    aestronglyMeasurable_fun_sum' t fun n _ => hg.aestronglyMeasurable_top n
  have h2 : AEStronglyMeasurable (fun x => ‖g b x‖) μ := (hg.aestronglyMeasurable_top b).norm
  exact ENNReal.measurable_ofReal.comp_aemeasurable
    (((h2.aemeasurable.pow_const 2).const_mul _).mul
      ((h1.norm.aemeasurable.add (h2.aemeasurable.const_mul _)).pow_const _))

private lemma sum_le_Wf {p : ℝ} (hp : 2 ≤ p) {D : ℝ≥0} (hD : IsSmoothSpace D X)
    (hD1 : 1 ≤ (D : ℝ)) (hg : IsMartingaleDifference ℱ μ g)
    (hint : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) (s : Finset ℤ) :
    ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (p + 2 * p * (p - 1) * 2 ^ (p - 2)) *
        ∑ b ∈ s, ∫⁻ x, Wf D p g b (s.filter (· < b)) x ∂μ := by
  refine Finset.induction_on_max s ?_ ?_
  · simp only [Finset.sum_empty, eNorm_zero]
    rw [ENNReal.zero_rpow_of_pos (by linarith)]
    simp
  · intro a s hlt ih
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hfin := (lintegral_sum_lt_top (by linarith) hg hint s).ne
    have hst := step_ge_two hp hD hD1 hg hint hlt hfin
    have e1 : (insert a s).filter (· < a) = s := by
      rw [Finset.filter_insert]
      simp only [lt_self_iff_false, ↓reduceIte]
      exact Finset.filter_true_of_mem fun n hn => hlt n hn
    have e2 : ∀ b ∈ s, (insert a s).filter (· < b) = s.filter (· < b) := by
      intro b hb
      have h : ¬ a < b := not_lt.2 (hlt b hb).le
      rw [Finset.filter_insert]
      simp only [h, ↓reduceIte]
    rw [Finset.sum_insert ha, e1, Finset.sum_congr rfl fun b hb => by rw [e2 b hb]]
    calc _ ≤ _ := hst
      _ ≤ ENNReal.ofReal (p + 2 * p * (p - 1) * 2 ^ (p - 2)) *
            ∑ b ∈ s, ∫⁻ x, Wf D p g b (s.filter (· < b)) x ∂μ +
          ENNReal.ofReal (p + 2 * p * (p - 1) * 2 ^ (p - 2)) *
            ∫⁻ x, Wf D p g a s x ∂μ := by
          gcongr
          exact le_rfl
      _ = _ := by rw [mul_add, add_comm]

end largep4

section largep5

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma Wf_eq {p : ℝ} (hp : 2 ≤ p) (D : ℝ≥0) (b : ℤ) (t : Finset ℤ) (x : Ω) :
    Wf (D : ℝ) p g b t x = (D : ℝ≥0∞) ^ 2 * ‖g b x‖ₑ ^ 2 *
      (‖∑ n ∈ t, g n x‖ₑ + D * ‖g b x‖ₑ) ^ (p - 2) := by
  have hp0 : 0 ≤ p - 2 := by linarith
  have hD0 : (0 : ℝ) ≤ D := D.2
  unfold Wf
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hD0, ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
    ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul hD0,
    ENNReal.ofReal_coe_nnreal, ofReal_norm, ofReal_norm]

end largep5

section largep6

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

/-- The core estimate for `p ≥ 2`, with the Doob constant and the Young parameter as inputs. -/
private lemma core_ge_two {p : ℝ} (hp : 2 ≤ p) {Cd D : ℝ≥0} (hD : IsSmoothSpace D X)
    (hD1 : 1 ≤ (D : ℝ)) (hg : IsMartingaleDifference ℱ μ g)
    (hint : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) (s : Finset ℤ)
    (hdoob : ∫⁻ x, (⨆ b : ℤ, ‖∑ n ∈ s with n ≤ b, g n x‖ₑ) ^ p ∂μ ≤
      Cd * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ) {lam : ℝ} (hlam : 0 < lam)
    (hβ : (p + 2 * p * (p - 1) * 2 ^ (p - 2)) * (lam ^ 2)⁻¹ * 2 ^ (p - 1) * Cd ≤ 1 / 2) :
    ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (2 * ((p + 2 * p * (p - 1) * 2 ^ (p - 2)) * lam ^ (p - 2) +
        (p + 2 * p * (p - 1) * 2 ^ (p - 2)) * (lam ^ 2)⁻¹ * 2 ^ (p - 1))) *
      ((D : ℝ≥0∞) ^ p * ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  have hp20 : 0 ≤ p - 2 := by linarith
  have hDe0 : (D : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ) < D := by linarith
    exact_mod_cast this.ne'
  set K : ℝ := p + 2 * p * (p - 1) * 2 ^ (p - 2) with hKdef
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (2 : ℝ) ^ (p - 2) := Real.rpow_nonneg (by norm_num) _
    have : 0 ≤ p - 1 := by linarith
    rw [hKdef]; positivity
  set I := ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ with hI
  have hIfin : I ≠ ⊤ := (lintegral_sum_lt_top (by linarith) hg hint s).ne
  have hQ := sum_le_Wf hp hD hD1 hg hint s
  -- notation
  set S2 : Ω → ℝ≥0∞ := fun x => ∑ n ∈ s, ‖g n x‖ₑ ^ 2 with hS2
  set Sx : Ω → ℝ≥0∞ := fun x => S2 x ^ (1 / 2 : ℝ) with hSx
  set Mst : Ω → ℝ≥0∞ := fun x => ⨆ b : ℤ, ‖∑ n ∈ s with n ≤ b, g n x‖ₑ with hMst
  set Aa : Ω → ℝ≥0∞ := fun x => (D : ℝ≥0∞) * Sx x with hAa
  have hSx2 : ∀ x, Sx x ^ 2 = S2 x := by
    intro x
    rw [hSx]; dsimp only
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hSxp : ∀ x, Sx x ^ p = S2 x ^ (p / 2) := by
    intro x
    rw [hSx]; dsimp only
    rw [← ENNReal.rpow_mul]; congr 1; ring
  have hgS : ∀ b ∈ s, ∀ x, ‖g b x‖ₑ ≤ Sx x := by
    intro b hb x
    have h1 : ‖g b x‖ₑ ^ 2 ≤ S2 x :=
      Finset.single_le_sum (f := fun n => ‖g n x‖ₑ ^ 2) (fun _ _ => zero_le) hb
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h2
    norm_num at h2
    exact h2
  have hMM : ∀ b ∈ s, ∀ x, ‖∑ n ∈ s.filter (· < b), g n x‖ₑ ≤ Mst x := by
    intro b hb x
    have : s.filter (· < b) = s.filter (· ≤ b - 1) := by
      ext n; simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [this]
    exact le_iSup (fun c : ℤ => ‖∑ n ∈ s with n ≤ c, g n x‖ₑ) (b - 1)
  -- pointwise bound for the weights
  have hW1 : ∀ x, ∑ b ∈ s, Wf (D : ℝ) p g b (s.filter (· < b)) x ≤
      Aa x ^ 2 * (Mst x + Aa x) ^ (p - 2) := by
    intro x
    calc ∑ b ∈ s, Wf (D : ℝ) p g b (s.filter (· < b)) x
        ≤ ∑ b ∈ s, (D : ℝ≥0∞) ^ 2 * ‖g b x‖ₑ ^ 2 * (Mst x + Aa x) ^ (p - 2) := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [Wf_eq hp]
          gcongr
          · exact hMM b hb x
          · exact mul_le_mul_right (hgS b hb x) _
      _ = Aa x ^ 2 * (Mst x + Aa x) ^ (p - 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hAa]
          dsimp only
          rw [mul_pow, hSx2]
  -- the constants in `ℝ≥0∞`
  have hle0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have hL1 : ENNReal.ofReal lam ^ (p - 2) = ENNReal.ofReal (lam ^ (p - 2)) :=
    ENNReal.ofReal_rpow_of_nonneg hlam.le hp20
  have hL2 : ((ENNReal.ofReal lam) ^ 2)⁻¹ = ENNReal.ofReal ((lam ^ 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hlam.le]
  have hPe : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith), ENNReal.ofReal_ofNat]
  -- pointwise bound
  have hAp : ∀ x, Aa x ^ p = (D : ℝ≥0∞) ^ p * S2 x ^ (p / 2) := by
    intro x
    rw [hAa]; dsimp only
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, hSxp]
  have hpt : ∀ x, ∑ b ∈ s, Wf (D : ℝ) p g b (s.filter (· < b)) x ≤
      ENNReal.ofReal lam ^ (p - 2) * Aa x ^ p + ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1)) *
        (Mst x ^ p + Aa x ^ p) := by
    intro x
    calc _ ≤ Aa x ^ 2 * (Mst x + Aa x) ^ (p - 2) := hW1 x
      _ ≤ ENNReal.ofReal lam ^ (p - 2) * Aa x ^ p + ((ENNReal.ofReal lam) ^ 2)⁻¹ *
          (Mst x + Aa x) ^ p := young_enn hp _ _ hle0 ENNReal.ofReal_ne_top
      _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith)
  -- measurability
  have hS2m : AEMeasurable S2 μ := by
    refine Finset.aemeasurable_fun_sum s fun n _ => ?_
    exact ((hg.aestronglyMeasurable_top n).eNorm).pow_const 2
  have hAm : AEMeasurable (fun x => Aa x ^ p) μ := by
    simp only [hAp]
    exact (hS2m.pow_const _).const_mul _
  have hMm : AEMeasurable (fun x => Mst x ^ p) μ := by
    refine (AEMeasurable.iSup fun b => ?_).pow_const p
    have : AEStronglyMeasurable (fun x => ∑ n ∈ s with n ≤ b, g n x) μ :=
      aestronglyMeasurable_fun_sum' _ fun n _ => hg.aestronglyMeasurable_top n
    exact this.eNorm
  have hsum : AEMeasurable (fun x => Mst x ^ p + Aa x ^ p) μ := hMm.add hAm
  have hU : ∫⁻ x, Aa x ^ p ∂μ = (D : ℝ≥0∞) ^ p * ∫⁻ x, S2 x ^ (p / 2) ∂μ := by
    simp only [hAp]
    exact lintegral_const_mul'' _ (hS2m.pow_const _)
  have hSum : ∑ b ∈ s, ∫⁻ x, Wf (D : ℝ) p g b (s.filter (· < b)) x ∂μ =
      ∫⁻ x, ∑ b ∈ s, Wf (D : ℝ) p g b (s.filter (· < b)) x ∂μ :=
    (lintegral_finsetSum' _ fun b _ => Wf_aemeasurable hg _ _ _ _).symm
  have hI2 : ∫⁻ x, ∑ b ∈ s, Wf (D : ℝ) p g b (s.filter (· < b)) x ∂μ ≤
      ENNReal.ofReal lam ^ (p - 2) * ((D : ℝ≥0∞) ^ p * ∫⁻ x, S2 x ^ (p / 2) ∂μ) +
        ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1)) *
          (Cd * I + (D : ℝ≥0∞) ^ p * ∫⁻ x, S2 x ^ (p / 2) ∂μ) := by
    calc _ ≤ ∫⁻ x, (ENNReal.ofReal lam ^ (p - 2) * Aa x ^ p +
          ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1)) * (Mst x ^ p + Aa x ^ p)) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal lam ^ (p - 2) * ∫⁻ x, Aa x ^ p ∂μ +
          ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1)) *
            (∫⁻ x, Mst x ^ p ∂μ + ∫⁻ x, Aa x ^ p ∂μ) := by
          rw [lintegral_add_left' (hAm.const_mul _), lintegral_const_mul'' _ hAm,
            lintegral_const_mul'' _ hsum, lintegral_add_left' hMm]
      _ ≤ _ := by
          rw [hU]
          gcongr
  have h2 : I ≤ (ENNReal.ofReal K * ENNReal.ofReal lam ^ (p - 2) +
      ENNReal.ofReal K * ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1))) *
        ((D : ℝ≥0∞) ^ p * ∫⁻ x, S2 x ^ (p / 2) ∂μ) +
      (ENNReal.ofReal K * ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1)) * (Cd : ℝ≥0∞)) * I := by
    calc I ≤ ENNReal.ofReal K * ∑ b ∈ s, ∫⁻ x, Wf (D : ℝ) p g b (s.filter (· < b)) x ∂μ := hQ
      _ = ENNReal.ofReal K * ∫⁻ x, ∑ b ∈ s, Wf (D : ℝ) p g b (s.filter (· < b)) x ∂μ := by
          rw [hSum]
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal lam ^ (p - 2) *
          ((D : ℝ≥0∞) ^ p * ∫⁻ x, S2 x ^ (p / 2) ∂μ) +
        ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1)) *
          (Cd * I + (D : ℝ≥0∞) ^ p * ∫⁻ x, S2 x ^ (p / 2) ∂μ)) := by gcongr
      _ = _ := by ring
  have hβ' : ENNReal.ofReal K * ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1)) * (Cd : ℝ≥0∞) ≤ 2⁻¹ := by
    have e : ENNReal.ofReal K * ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1)) * (Cd : ℝ≥0∞) =
        ENNReal.ofReal (K * (lam ^ 2)⁻¹ * 2 ^ (p - 1) * Cd) := by
      rw [hL2, hPe, ← ENNReal.ofReal_coe_nnreal (p := Cd), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [e]
    refine (ENNReal.ofReal_le_ofReal hβ).trans ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h3 := absorb hIfin hβ' h2
  have hα : ENNReal.ofReal (2 * (K * lam ^ (p - 2) + K * (lam ^ 2)⁻¹ * 2 ^ (p - 1))) =
      2 * (ENNReal.ofReal K * ENNReal.ofReal lam ^ (p - 2) +
        ENNReal.ofReal K * ((ENNReal.ofReal lam ^ 2)⁻¹ * 2 ^ (p - 1))) := by
    rw [hL1, hL2, hPe, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hK0,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK0, mul_assoc]
  rw [hα, mul_assoc]
  exact h3

end largep6

/-- Theorem A (the `(bdg)` replacement, tex:1053-1059) for `p ≥ 2`: in a `D`-smooth space,
`∫ ‖∑ g_n‖^p ≤ C_p D^p ∫ (∑ ‖g_n‖²)^{p/2}` for martingale difference sequences. -/
theorem exists_lintegral_smooth_sum_le_of_two_le {p : ℝ} (hp2 : 2 ≤ p) :
    ∃ C : ℝ≥0, ∀ {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
      [NormedSpace ℝ X] [CompleteSpace X] {D : ℝ≥0}, IsSmoothSpace D X →
      ∀ {ℱ : Filtration ℤ m} {g : ℤ → Ω → X},
        IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
          ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ ≤
            C * (D : ℝ≥0∞) ^ p * ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ := by
  have hp1 : 1 < p := by linarith
  obtain ⟨Cd, hCd⟩ := exists_lintegral_iSup_partialSum_le hp1
  have hK : 0 < p + 2 * p * (p - 1) * (2 : ℝ) ^ (p - 2) := by
    have : 0 ≤ (2 : ℝ) ^ (p - 2) := Real.rpow_nonneg (by norm_num) _
    have : 0 ≤ p - 1 := by linarith
    positivity
  have hP : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * (p + 2 * p * (p - 1) * (2 : ℝ) ^ (p - 2)) *
      (2 : ℝ) ^ (p - 1) * (Cd + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hlam : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hlam2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hβ : (p + 2 * p * (p - 1) * 2 ^ (p - 2)) * (Real.sqrt t ^ 2)⁻¹ * 2 ^ (p - 1) * Cd ≤
      1 / 2 := by
    rw [hlam2]
    have h1 : (p + 2 * p * (p - 1) * (2 : ℝ) ^ (p - 2)) * (2 : ℝ) ^ (p - 1) * Cd ≤ 1 / 2 * t := by
      rw [ht]
      have := mul_pos hK hP
      nlinarith [Cd.2]
    calc _ = ((p + 2 * p * (p - 1) * (2 : ℝ) ^ (p - 2)) * (2 : ℝ) ^ (p - 1) * Cd) / t := by
          field_simp
      _ ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; exact h1
  refine ⟨Real.toNNReal (2 * ((p + 2 * p * (p - 1) * 2 ^ (p - 2)) * Real.sqrt t ^ (p - 2) +
    (p + 2 * p * (p - 1) * 2 ^ (p - 2)) * (Real.sqrt t ^ 2)⁻¹ * 2 ^ (p - 1))), ?_⟩
  intro Ω X m μ _ _ _ D hD ℱ g hg hint s
  by_cases hX : ∀ y : X, y = 0
  · have hz : ∀ n x, g n x = 0 := fun n x => hX _
    simp only [hz, Finset.sum_const_zero, eNorm_zero]
    rw [ENNReal.zero_rpow_of_pos (by linarith)]
    simp
  · obtain ⟨y, hy⟩ := not_forall.1 hX
    have hD1 : 1 ≤ (D : ℝ) := IsSmoothSpace.one_le hD D.2 hy
    have := core_ge_two hp2 hD hD1 hg hint s (hCd hg hint s) hlam hβ
    rw [mul_assoc]
    exact this

end FourierHaarMultipliers
