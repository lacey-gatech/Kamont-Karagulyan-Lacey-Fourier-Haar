-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.WeakNorm

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Averaging operators on `L^p` and weak `L^p`

Support for the proof of Theorem T3 (tex:717-1006), blueprint section on the averaging step: the
operators `S ↦ ∫ k(x,z) S(Φ(x,z)) dρ(z)` are bounded in `L^p` and in weak `L^p` for `1 < p < ∞`
when the rows of `k` have mass at most `M` and the averages are bounded by `K` on `L^1`. The
strong bound is Hölder's inequality on each row. The weak bound subtracts a level `s` from `S`,
bounds `S - s` by a dyadic sum of indicator functions, and applies Markov's inequality.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal

section Averaging

variable {ζ : Type*} [MeasurableSpace ζ]

/-- Hölder's inequality for a nonnegative kernel row: `(∫ k T)^r ≤ (∫ k)^(r-1) ∫ k T^r`. -/
private theorem lintegral_mul_rpow_le {ρ : Measure ζ} {k T : ζ → ℝ≥0∞} (hk : Measurable k)
    (hT : Measurable T) {r : ℝ} (hr : 1 < r) :
    (∫⁻ z, k z * T z ∂ρ) ^ r ≤ (∫⁻ z, k z ∂ρ) ^ (r - 1) * ∫⁻ z, k z * T z ^ r ∂ρ := by
  have hr0 : 0 < r := by linarith
  have hq : r.HolderConjugate (Real.conjExponent r) := Real.HolderConjugate.conjExponent hr
  set q := Real.conjExponent r with hqdef
  have hq0 : 0 < q := hq.symm.pos
  have h1r : 0 ≤ 1 / r := by positivity
  have h1q : 0 ≤ 1 / q := by positivity
  have hsum : 1 / r + 1 / q = 1 := by
    rw [one_div, one_div]; exact hq.inv_add_inv_eq_one
  have hmul : ∀ z, k z * T z = (k z ^ (1 / r) * T z) * k z ^ (1 / q) := by
    intro z
    calc k z * T z = (k z ^ (1 / r) * k z ^ (1 / q)) * T z := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h1r h1q, hsum, ENNReal.rpow_one]
      _ = _ := by ring
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hq
    (f := fun z => k z ^ (1 / r) * T z) (g := fun z => k z ^ (1 / q))
    ((hk.pow_const _).mul hT).aemeasurable (hk.pow_const _).aemeasurable
  have e1 : ∀ z, (k z ^ (1 / r) * T z) ^ r = k z * T z ^ r := by
    intro z
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul]
    simp [one_div, hr0.ne']
  have e2 : ∀ z, (k z ^ (1 / q)) ^ q = k z := by
    intro z
    rw [← ENNReal.rpow_mul]
    simp [one_div, hq0.ne']
  simp only [Pi.mul_apply, e1, e2] at hH
  have hlhs : (∫⁻ z, k z * T z ∂ρ) = ∫⁻ z, (k z ^ (1 / r) * T z) * k z ^ (1 / q) ∂ρ :=
    lintegral_congr hmul
  rw [hlhs]
  refine (ENNReal.rpow_le_rpow hH hr0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have e3 : 1 / r * r = 1 := by field_simp
  have e4 : 1 / q * r = r - 1 := by
    have : 1 / q = 1 - 1 / r := by linarith
    rw [this]; field_simp
  rw [e3, e4, ENNReal.rpow_one, mul_comm]

variable {γ : Type*} [MeasurableSpace γ]

/-- The dyadic majorant of `S - s`. -/
private noncomputable def dyadicMajorant (S : γ → ℝ≥0∞) (s : ℝ≥0) (y : γ) : ℝ≥0∞ :=
  ∑' i : ℕ, ((2 : ℝ≥0∞) ^ (i + 1) * s) * {y | ((2 ^ i * s : ℝ≥0) : ℝ≥0∞) < S y}.indicator 1 y

private theorem measurable_dyadicMajorant {S : γ → ℝ≥0∞} (hS : Measurable S) (s : ℝ≥0) :
    Measurable (dyadicMajorant S s) := by
  refine Measurable.tsum fun i => ?_
  refine Measurable.const_mul (Measurable.indicator measurable_const ?_) _
  exact measurableSet_lt measurable_const hS

omit [MeasurableSpace γ] in
private theorem le_add_dyadicMajorant {S : γ → ℝ≥0∞} {s : ℝ≥0} (hs : s ≠ 0) (y : γ) :
    S y ≤ s + dyadicMajorant S s y := by
  by_contra hcon
  rw [not_le] at hcon
  have hterm : ∀ i : ℕ, ((2 ^ i * s : ℝ≥0) : ℝ≥0∞) < S y →
      (2 : ℝ≥0∞) ^ (i + 1) * s ≤ dyadicMajorant S s y := by
    intro i hi
    unfold dyadicMajorant
    refine le_trans ?_ (le_tsum _ i)
    simp only [Set.indicator_of_mem (show y ∈ {y | ((2 ^ i * s : ℝ≥0) : ℝ≥0∞) < S y} from hi),
      Pi.one_apply, mul_one, le_refl]
  have hH : dyadicMajorant S s y < S y := lt_of_le_of_lt le_add_self hcon
  have hall : ∀ i : ℕ, ((2 ^ i * s : ℝ≥0) : ℝ≥0∞) < S y := by
    intro i
    induction i with
    | zero => simpa using lt_of_le_of_lt le_self_add hcon
    | succ n ih =>
      have h1 := hterm n ih
      have : ((2 ^ (n + 1) * s : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (n + 1) * s := by push_cast; rfl
      rw [this]
      exact lt_of_le_of_lt h1 hH
  have htop : dyadicMajorant S s y = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / s) (one_lt_two (α := ℝ≥0))
    have h1 : c ≤ 2 ^ n * s := by
      rw [div_lt_iff₀ (pos_iff_ne_zero.2 hs)] at hn
      exact hn.le
    refine le_trans ?_ (hterm n (hall n))
    have h2 : (c : ℝ≥0∞) ≤ ((2 ^ n * s : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h1
    refine h2.trans ?_
    push_cast
    gcongr
    · exact one_le_two
    · exact Nat.le_succ n
  rw [htop] at hH
  exact absurd hH (not_lt_of_ge le_top)

private theorem term_eq {r : ℝ} (hr : 0 < r) (N : ℝ≥0∞) (s : ℝ≥0) (hs : s ≠ 0) (i : ℕ) :
    (2 : ℝ≥0∞) ^ (i + 1) * s * (N / ((2 ^ i * s : ℝ≥0) : ℝ≥0∞)) ^ r =
      2 * (s * (N / s) ^ r) * (2 * ((2 : ℝ≥0∞) ^ r)⁻¹) ^ i := by
  have ha0 : ((2 : ℝ≥0∞) ^ i) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hat : ((2 : ℝ≥0∞) ^ i) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hs0 : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs
  have h1 : N / ((2 ^ i * s : ℝ≥0) : ℝ≥0∞) = N / s * ((2 : ℝ≥0∞) ^ i)⁻¹ := by
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
    ring
  have e : (((2 : ℝ≥0∞) ^ i)⁻¹) ^ r = (((2 : ℝ≥0∞) ^ r)⁻¹) ^ i := by
    rw [ENNReal.inv_rpow, ← ENNReal.inv_pow]
    congr 1
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast ((2 : ℝ≥0∞) ^ r),
      ← ENNReal.rpow_mul, mul_comm]
  rw [h1, ENNReal.mul_rpow_of_nonneg _ _ hr.le, e, mul_pow, pow_succ]
  ring

private theorem lintegral_dyadicMajorant_le {ν : Measure γ} {S : γ → ℝ≥0∞} (hS : Measurable S)
    {r : ℝ} (hr : 0 < r) {N : ℝ≥0∞} {s : ℝ≥0} (hs : s ≠ 0)
    (hlev : ∀ u : ℝ≥0, u ≠ 0 → ν {y | (u : ℝ≥0∞) < S y} ≤ (N / u) ^ r) :
    ∫⁻ y, dyadicMajorant S s y ∂ν ≤
      2 * (s * (N / s) ^ r) * (1 - 2 * ((2 : ℝ≥0∞) ^ r)⁻¹)⁻¹ := by
  unfold dyadicMajorant
  have hmeas : ∀ i : ℕ, MeasurableSet {y | ((2 ^ i * s : ℝ≥0) : ℝ≥0∞) < S y} := fun i =>
    measurableSet_lt measurable_const hS
  rw [lintegral_tsum fun i => ((measurable_one.indicator (hmeas i)).const_mul _).aemeasurable]
  have hi : ∀ i : ℕ, ∫⁻ y, ((2 : ℝ≥0∞) ^ (i + 1) * s) *
      {y | ((2 ^ i * s : ℝ≥0) : ℝ≥0∞) < S y}.indicator 1 y ∂ν ≤
        2 * (s * (N / s) ^ r) * (2 * ((2 : ℝ≥0∞) ^ r)⁻¹) ^ i := by
    intro i
    rw [lintegral_const_mul _ (measurable_one.indicator (hmeas i)),
      lintegral_indicator_one (hmeas i), ← term_eq hr N s hs i]
    refine mul_le_mul_right (hlev _ ?_) _
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hs
  refine (tsum_le_tsum hi).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

variable {α : Type*} [MeasurableSpace α] {p : ℝ≥0∞}

/-- The strong bound with an explicit constant. -/
private theorem strong_aux (hp : 1 < p) (hp' : p < ⊤) {m K : ℝ≥0∞} (hm : m ≠ ⊤)
    (μ : Measure α) (ρ : Measure ζ) (ν : Measure γ) [SFinite ρ]
    (k : α → ζ → ℝ≥0∞) (Φ : α → ζ → γ) (hk : Measurable (Function.uncurry k))
    (hΦ : Measurable (Function.uncurry Φ)) (hmass : ∀ x, ∫⁻ z, k x z ∂ρ ≤ m)
    (hyp : ∀ H : γ → ℝ≥0∞, Measurable H →
        ∫⁻ x, ∫⁻ z, k x z * H (Φ x z) ∂ρ ∂μ ≤ K * ∫⁻ y, H y ∂ν)
    (S : γ → ℝ≥0∞) (hS : Measurable S) :
    eLpNorm (fun x => ∫⁻ z, k x z * S (Φ x z) ∂ρ) p μ ≤
      (m ^ (p.toReal - 1) * K) ^ (1 / p.toReal) * eLpNorm S p ν := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hr : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'.ne).2 hp
    simpa using this
  have hr0 : 0 < p.toReal := by linarith
  have hF : Measurable (fun x => ∫⁻ z, k x z * S (Φ x z) ∂ρ) :=
    Measurable.lintegral_prod_right' (f := fun q : α × ζ => k q.1 q.2 * S (Φ q.1 q.2))
      (hk.mul (hS.comp hΦ))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hS.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  simp only [eNorm_eq_self]
  have hx : ∀ x, (∫⁻ z, k x z * S (Φ x z) ∂ρ) ^ p.toReal ≤
      m ^ (p.toReal - 1) * ∫⁻ z, k x z * S (Φ x z) ^ p.toReal ∂ρ := by
    intro x
    have hkx : Measurable (k x) := hk.comp measurable_prodMk_left
    have hTx : Measurable (fun z => S (Φ x z)) := hS.comp (hΦ.comp measurable_prodMk_left)
    refine (lintegral_mul_rpow_le hkx hTx hr).trans ?_
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (hmass x) (by linarith)) _
  calc ∫⁻ x, (∫⁻ z, k x z * S (Φ x z) ∂ρ) ^ p.toReal ∂μ
      ≤ ∫⁻ x, m ^ (p.toReal - 1) * ∫⁻ z, k x z * S (Φ x z) ^ p.toReal ∂ρ ∂μ :=
        lintegral_mono hx
    _ = m ^ (p.toReal - 1) * ∫⁻ x, ∫⁻ z, k x z * S (Φ x z) ^ p.toReal ∂ρ ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hm)
    _ ≤ m ^ (p.toReal - 1) * (K * ∫⁻ y, S y ^ p.toReal ∂ν) :=
        mul_le_mul_right (hyp (fun y => S y ^ p.toReal) (hS.pow_const _)) _
    _ = _ := by ring

/-- The level-set bound for the averages. -/
private theorem measure_lt_avg_le (hp : 1 < p) (hp' : p < ⊤) {m : ℝ≥0} (hm : 1 ≤ m) {K : ℝ≥0∞}
    (μ : Measure α) (ρ : Measure ζ) (ν : Measure γ) [SFinite ρ]
    (k : α → ζ → ℝ≥0∞) (Φ : α → ζ → γ) (hk : Measurable (Function.uncurry k))
    (hΦ : Measurable (Function.uncurry Φ)) (hmass : ∀ x, ∫⁻ z, k x z ∂ρ ≤ m)
    (hyp : ∀ H : γ → ℝ≥0∞, Measurable H →
        ∫⁻ x, ∫⁻ z, k x z * H (Φ x z) ∂ρ ∂μ ≤ K * ∫⁻ y, H y ∂ν)
    (S : γ → ℝ≥0∞) (hS : Measurable S) {t : ℝ≥0} (ht : t ≠ 0) :
    μ {x | (t : ℝ≥0∞) < ∫⁻ z, k x z * S (Φ x z) ∂ρ} ≤
      2 * K * (m : ℝ≥0∞)⁻¹ * (2 * m) ^ p.toReal * (1 - 2 * ((2 : ℝ≥0∞) ^ p.toReal)⁻¹)⁻¹ *
        (weakNorm S p ν / t) ^ p.toReal := by
  have hr : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'.ne).2 hp
    simpa using this
  have hr0 : 0 < p.toReal := by linarith
  have hm0 : m ≠ 0 := by positivity
  set N := weakNorm S p ν with hN
  set h : ℝ≥0 := t / 2 with hh
  have hh0 : h ≠ 0 := by positivity
  set s : ℝ≥0 := h / m with hs
  have hs0 : s ≠ 0 := by positivity
  set H := dyadicMajorant S s with hH
  have hHm : Measurable H := measurable_dyadicMajorant hS s
  have hlev : ∀ u : ℝ≥0, u ≠ 0 → ν {y | (u : ℝ≥0∞) < S y} ≤ (N / u) ^ p.toReal :=
    fun u hu => measure_lt_le_of_weakNorm hp.le hp' S hu
  have hint := lintegral_dyadicMajorant_le (ν := ν) hS hr0 hs0 hlev
  set G : α → ℝ≥0∞ := fun x => ∫⁻ z, k x z * H (Φ x z) ∂ρ with hG
  have hGm : Measurable G :=
    Measurable.lintegral_prod_right' (f := fun q : α × ζ => k q.1 q.2 * H (Φ q.1 q.2))
      (hk.mul (hHm.comp hΦ))
  have hsm : (s : ℝ≥0∞) * m = h := by
    have := div_mul_cancel₀ h hm0
    rw [← hs] at this
    exact_mod_cast this
  have hFG : ∀ x, ∫⁻ z, k x z * S (Φ x z) ∂ρ ≤ h + G x := by
    intro x
    have hkx : Measurable (k x) := hk.comp measurable_prodMk_left
    calc ∫⁻ z, k x z * S (Φ x z) ∂ρ
        ≤ ∫⁻ z, (k x z * s + k x z * H (Φ x z)) ∂ρ := by
          refine lintegral_mono fun z => ?_
          rw [← mul_add]
          exact mul_le_mul_right (le_add_dyadicMajorant hs0 _) _
      _ = (∫⁻ z, k x z ∂ρ) * s + G x := by
          rw [lintegral_add_left (hkx.mul_const _), lintegral_mul_const _ hkx]
      _ ≤ m * s + G x := by
          gcongr
          exact hmass x
      _ = h + G x := by rw [mul_comm, hsm]
  have hht : (h : ℝ≥0∞) + h = t := by
    rw [← ENNReal.coe_add, hh, add_halves]
  have hsub : {x | (t : ℝ≥0∞) < ∫⁻ z, k x z * S (Φ x z) ∂ρ} ⊆ {x | (h : ℝ≥0∞) ≤ G x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_contra hcon
    rw [not_le] at hcon
    have h1 : (h : ℝ≥0∞) + G x < h + h := ENNReal.add_lt_add_left ENNReal.coe_ne_top hcon
    rw [hht] at h1
    exact lt_irrefl _ (hx.trans_le ((hFG x).trans h1.le))
  have hmark := mul_meas_ge_le_lintegral₀ (μ := μ) hGm.aemeasurable (h : ℝ≥0∞)
  have hhE0 : (h : ℝ≥0∞) ≠ 0 := by exact_mod_cast hh0
  have hGint : ∫⁻ x, G x ∂μ ≤ K * (2 * ((s : ℝ≥0∞) * (N / s) ^ p.toReal) *
      (1 - 2 * ((2 : ℝ≥0∞) ^ p.toReal)⁻¹)⁻¹) :=
    (hyp H hHm).trans (mul_le_mul_right hint _)
  have hμ : μ {x | (t : ℝ≥0∞) < ∫⁻ z, k x z * S (Φ x z) ∂ρ} ≤
      (h : ℝ≥0∞)⁻¹ * (K * (2 * ((s : ℝ≥0∞) * (N / s) ^ p.toReal) *
        (1 - 2 * ((2 : ℝ≥0∞) ^ p.toReal)⁻¹)⁻¹)) := by
    calc _ ≤ μ {x | (h : ℝ≥0∞) ≤ G x} := measure_mono hsub
      _ = (h : ℝ≥0∞)⁻¹ * ((h : ℝ≥0∞) * μ {x | (h : ℝ≥0∞) ≤ G x}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hhE0 ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_right (hmark.trans hGint) _
  refine hμ.trans (le_of_eq ?_)
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht
  have htt : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hmE0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm0
  have hmEt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hhE : (h : ℝ≥0∞) = t * 2⁻¹ := by
    rw [hh, ENNReal.coe_div two_ne_zero, div_eq_mul_inv]
    simp only [ENNReal.coe_ofNat]
  have hsE : (s : ℝ≥0∞) = t * 2⁻¹ * (m : ℝ≥0∞)⁻¹ := by
    rw [hs, ENNReal.coe_div hm0, div_eq_mul_inv, hhE]
  have hi2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h2
  have hi2' : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 h2t
  have hhinv : (h : ℝ≥0∞)⁻¹ = (t : ℝ≥0∞)⁻¹ * 2 := by
    rw [hhE, ENNReal.mul_inv (Or.inl ht0) (Or.inl htt), inv_inv]
  have hsinv : (s : ℝ≥0∞)⁻¹ = (t : ℝ≥0∞)⁻¹ * (2 * m) := by
    rw [hsE, ENNReal.mul_inv (Or.inl (mul_ne_zero ht0 hi2'))
        (Or.inl (ENNReal.mul_ne_top htt hi2)),
      ENNReal.mul_inv (Or.inl ht0) (Or.inl htt), inv_inv, inv_inv]
    ring
  have hNs : N / (s : ℝ≥0∞) = N / t * (2 * m) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hsinv]
    ring
  have hti : (t : ℝ≥0∞)⁻¹ * t = 1 := ENNReal.inv_mul_cancel ht0 htt
  have h2i : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel h2 h2t
  rw [hNs, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, hhinv, hsE]
  calc (t : ℝ≥0∞)⁻¹ * 2 * (K * (2 * (t * 2⁻¹ * (m : ℝ≥0∞)⁻¹ *
        ((N / t) ^ p.toReal * (2 * m) ^ p.toReal)) *
        (1 - 2 * ((2 : ℝ≥0∞) ^ p.toReal)⁻¹)⁻¹))
      = ((t : ℝ≥0∞)⁻¹ * t) * (2 * 2⁻¹) * (2 * K * (m : ℝ≥0∞)⁻¹ * (2 * m) ^ p.toReal *
        (1 - 2 * ((2 : ℝ≥0∞) ^ p.toReal)⁻¹)⁻¹ * (N / t) ^ p.toReal) := by ring
    _ = _ := by rw [hti, h2i, one_mul, one_mul]


end Averaging

section Final

variable {p : ℝ≥0∞}

/-- Averages `∫ k(x,z) S(Φ(x,z)) dρ(z)` are bounded in `L^p` and in weak `L^p`, `1 < p < ∞`, when
the rows of `k` have mass at most `M` and averages are bounded by `K` on `L^1`
(tex:717-1006, the averaging step of Theorem T3). -/
theorem exists_averaging_bounds (hp : 1 < p) (hp' : p < ⊤) {M K : ℝ≥0∞} (hM : M ≠ ⊤)
    (hK : K ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {α ζ γ : Type} [MeasurableSpace α] [MeasurableSpace ζ] [MeasurableSpace γ]
      (μ : Measure α) (ρ : Measure ζ) (ν : Measure γ) [SFinite μ] [SFinite ρ]
      (k : α → ζ → ℝ≥0∞) (Φ : α → ζ → γ), Measurable (Function.uncurry k) →
      Measurable (Function.uncurry Φ) → (∀ x, ∫⁻ z, k x z ∂ρ ≤ M) →
      (∀ H : γ → ℝ≥0∞, Measurable H →
        ∫⁻ x, ∫⁻ z, k x z * H (Φ x z) ∂ρ ∂μ ≤ K * ∫⁻ y, H y ∂ν) →
      ∀ S : γ → ℝ≥0∞, Measurable S →
        eLpNorm (fun x => ∫⁻ z, k x z * S (Φ x z) ∂ρ) p μ ≤ C * eLpNorm S p ν ∧
        weakNorm (fun x => ∫⁻ z, k x z * S (Φ x z) ∂ρ) p μ ≤ C * weakNorm S p ν := by
  have hr : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'.ne).2 hp
    simpa using this
  have hr0 : 0 < p.toReal := by linarith
  set m : ℝ≥0 := max M.toNNReal 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : m ≠ 0 := by positivity
  have hMm : M ≤ m := by
    rw [← ENNReal.coe_toNNReal hM]
    exact_mod_cast le_max_left _ _
  have h2r : (2 : ℝ≥0∞) < 2 ^ p.toReal := by
    calc (2 : ℝ≥0∞) = 2 ^ (1 : ℝ) := by simp
      _ < 2 ^ p.toReal :=
        ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) ENNReal.ofNat_ne_top hr
  have hρ : 2 * ((2 : ℝ≥0∞) ^ p.toReal)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by positivity))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofNat_ne_top)), one_mul]
    exact h2r
  have hρ' : (1 - 2 * ((2 : ℝ≥0∞) ^ p.toReal)⁻¹)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne'
  set A : ℝ≥0∞ := 2 * K * (m : ℝ≥0∞)⁻¹ * (2 * m) ^ p.toReal *
    (1 - 2 * ((2 : ℝ≥0∞) ^ p.toReal)⁻¹)⁻¹ with hA
  have hAt : A ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK) ?_) ?_) hρ'
    · exact ENNReal.inv_ne_top.2 (by exact_mod_cast hm0)
    · exact ENNReal.rpow_ne_top_of_nonneg hr0.le
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
  set Cs : ℝ≥0∞ := ((m : ℝ≥0∞) ^ (p.toReal - 1) * K) ^ (1 / p.toReal) with hCs
  have hCst : Cs ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top) hK)
  set Cw : ℝ≥0∞ := A ^ (1 / p.toReal) with hCw
  have hCwt : Cw ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hAt
  have hCt : max (max Cs Cw) 1 ≠ ⊤ := by
    exact (max_lt (max_lt hCst.lt_top hCwt.lt_top) ENNReal.one_lt_top).ne
  refine ⟨(max (max Cs Cw) 1).toNNReal,
    fun {α ζ γ} _ _ _ μ ρ ν _ _ k Φ hk hΦ hmass hyp S hS => ?_⟩
  have hC : (((max (max Cs Cw) 1).toNNReal : ℝ≥0) : ℝ≥0∞) = max (max Cs Cw) 1 :=
    ENNReal.coe_toNNReal hCt
  have hmass' : ∀ x, ∫⁻ z, k x z ∂ρ ≤ m := fun x => (hmass x).trans hMm
  refine ⟨?_, ?_⟩
  · refine (strong_aux hp hp' ENNReal.coe_ne_top μ ρ ν k Φ hk hΦ hmass' hyp S hS).trans ?_
    rw [hC]
    exact mul_le_mul_left ((le_max_left _ _).trans (le_max_left _ _)) _
  · by_cases hN : weakNorm S p ν = ⊤
    · rw [hN, ENNReal.mul_top]
      · exact le_top
      · rw [hC]; exact (zero_lt_one.trans_le (le_max_right _ _)).ne'
    · rw [hC]
      have key : weakNorm (fun x => ∫⁻ z, k x z * S (Φ x z) ∂ρ) p μ ≤ Cw * weakNorm S p ν := by
        unfold weakNorm
        refine iSup_le fun t => ?_
        by_cases ht : t = 0
        · simp only [ht, ENNReal.coe_zero, zero_mul, zero_le]
        · have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht
          have hkey : μ {x | (t : ℝ≥0∞) < ∫⁻ z, k x z * S (Φ x z) ∂ρ} ≤
              A * (weakNorm S p ν / t) ^ p.toReal :=
            measure_lt_avg_le hp hp' hm1 μ ρ ν k Φ hk hΦ hmass' hyp S hS ht
          calc (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ∫⁻ z, k x z * S (Φ x z) ∂ρ} ^ (1 / p.toReal)
              ≤ t * (A * (weakNorm S p ν / t) ^ p.toReal) ^ (1 / p.toReal) :=
                mul_le_mul_right (ENNReal.rpow_le_rpow hkey (by positivity)) _
            _ = Cw * weakNorm S p ν := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  mul_one_div_cancel hr0.ne', ENNReal.rpow_one, ← mul_assoc,
                  mul_comm (t : ℝ≥0∞), mul_assoc, ENNReal.mul_div_cancel ht0
                    ENNReal.coe_ne_top]
      exact key.trans (mul_le_mul_left ((le_max_right Cs Cw).trans (le_max_left _ 1)) _)

end Final

end FourierHaarMultipliers
