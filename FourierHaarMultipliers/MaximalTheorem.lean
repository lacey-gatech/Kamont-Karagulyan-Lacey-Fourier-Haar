-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.MaximalFunctionENNReal

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Hardy-Littlewood maximal theorem in one dimension

Source: blueprint section 1 (`docs/BLUEPRINT-PHASE3-2026-12-12.md`), the scalar maximal theorem
used for the vector bounds (tex:415-458 is the proof of Lemma 2.3, whose maximal function
`eMaximalFunction` this is about).

* `measurable_eMaximalFunction`: `M_q φ` is measurable;
* `lintegral_eMaximalFunction_rpow_le`: for `0 < q < s`, `∫ (M_q φ)^s ≤ C(q,s) ∫ φ^s`.

The proof reduces to `q = 1`, proves the weak type `(1,1)` bound with the Vitali covering lemma,
and integrates it with the layer cake formula (Tonelli in `(t, x)`).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Metric
open scoped ENNReal Topology

private theorem eMax_one_eq (ψ : ℝ → ℝ≥0∞) (x : ℝ) :
    eMaximalFunction 1 ψ x = ⨆ (a : ℝ) (b : ℝ) (_ : a < x) (_ : x < b),
      (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ψ t := by
  simp only [eMaximalFunction, ENNReal.rpow_one, div_one]

private theorem exists_interval_of_lt {ψ : ℝ → ℝ≥0∞} {l : ℝ≥0∞} {x : ℝ}
    (h : l < eMaximalFunction 1 ψ x) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ l * ENNReal.ofReal (b - a) < ∫⁻ t in Set.Ioo a b, ψ t := by
  rw [eMax_one_eq] at h
  simp only [lt_iSup_iff] at h
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  have h0 : ENNReal.ofReal (b - a) ≠ 0 := by
    simpa using (by linarith : a < b)
  calc l * ENNReal.ofReal (b - a) = ENNReal.ofReal (b - a) * l := mul_comm _ _
    _ < ENNReal.ofReal (b - a) * ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ψ t) :=
        ENNReal.mul_lt_mul_right h0 ENNReal.ofReal_ne_top h
    _ = ∫⁻ t in Set.Ioo a b, ψ t := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

private theorem weak_type (ψ : ℝ → ℝ≥0∞) {l : ℝ≥0∞} (hl0 : l ≠ 0) (hlt : l ≠ ⊤) :
    l * volume {x | l < eMaximalFunction 1 ψ x} ≤ 4 * ∫⁻ t, ψ t := by
  by_cases hI : ∫⁻ t, ψ t = ⊤
  · rw [hI, ENNReal.mul_top (by norm_num)]; exact le_top
  set T : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ l * ENNReal.ofReal (p.2 - p.1) <
    ∫⁻ t in Set.Ioo p.1 p.2, ψ t} with hT
  set R : ℝ := (∫⁻ t, ψ t).toReal / l.toReal with hR
  have hlpos : 0 < l.toReal := ENNReal.toReal_pos hl0 hlt
  have hbd : ∀ p ∈ T, (p.2 - p.1) / 2 ≤ R := by
    intro p hp
    have h1 : l * ENNReal.ofReal (p.2 - p.1) ≤ ∫⁻ t, ψ t :=
      hp.2.le.trans (setLIntegral_le_lintegral _ _)
    have h2 := ENNReal.toReal_mono hI h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hp.1])] at h2
    have h3 : p.2 - p.1 ≤ R := by
      rw [hR, le_div_iff₀ hlpos]; linarith
    linarith [hp.1]
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    T (fun p => (p.1 + p.2) / 2) (fun p => (p.2 - p.1) / 2) R hbd 4 (by norm_num)
  have hcount : u.Countable :=
    hdisj.countable_of_nonempty_interior fun p hp => by
      have := (huT hp).1
      rw [interior_closedBall _ (by linarith)]
      exact Metric.nonempty_ball.2 (by linarith)
  have hsub : {x | l < eMaximalFunction 1 ψ x} ⊆
      ⋃ p ∈ u, closedBall ((p.1 + p.2) / 2) (4 * ((p.2 - p.1) / 2)) := by
    intro y hy
    obtain ⟨a, b, ha, hb, hab⟩ := exists_interval_of_lt hy
    obtain ⟨p, hp, hpp⟩ := hcov (a, b) ⟨by linarith, hab⟩
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, hpp (by
      rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> simp only <;> linarith)⟩
  have hmeas : ∀ p ∈ u, MeasurableSet (closedBall ((p.1 + p.2) / 2) ((p.2 - p.1) / 2)) :=
    fun p _ => measurableSet_closedBall
  calc l * volume {x | l < eMaximalFunction 1 ψ x}
      ≤ l * ∑' p : u, volume (closedBall ((p.1.1 + p.1.2) / 2) (4 * ((p.1.2 - p.1.1) / 2))) := by
        gcongr
        exact (measure_mono hsub).trans (measure_biUnion_le _ hcount _)
    _ ≤ ∑' p : u, 4 * ∫⁻ t in closedBall ((p.1.1 + p.1.2) / 2) ((p.1.2 - p.1.1) / 2), ψ t := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun p => ?_
        have hp := huT p.2
        rw [Real.volume_closedBall]
        have e : 2 * (4 * ((p.1.2 - p.1.1) / 2)) = 4 * (p.1.2 - p.1.1) := by ring
        rw [e, ENNReal.ofReal_mul (by norm_num)]
        have h4 : ENNReal.ofReal 4 = 4 := by norm_num
        rw [h4, mul_left_comm]
        gcongr
        refine hp.2.le.trans (lintegral_mono_set ?_)
        intro t ht
        rw [mem_closedBall, Real.dist_eq, abs_le]
        simp only [Set.mem_Ioo] at ht
        constructor <;> linarith [ht.1, ht.2]
    _ = 4 * ∫⁻ t in ⋃ p ∈ u, closedBall ((p.1 + p.2) / 2) ((p.2 - p.1) / 2), ψ t := by
        rw [ENNReal.tsum_mul_left, lintegral_biUnion hcount hmeas hdisj]
    _ ≤ 4 * ∫⁻ t, ψ t := by
        exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

/-- `∫_0^b t^(s-2) dt = b^(s-1)/(s-1)` as a Lebesgue integral. -/
private theorem lintegral_Ioo_rpow {s : ℝ} (hs : 1 < s) {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ t in Set.Ioo 0 b, ENNReal.ofReal (t ^ (s - 2)) = ENNReal.ofReal (b ^ (s - 1) / (s - 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (s - 2)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hI : IntegrableOn (fun t : ℝ => t ^ (s - 2)) (Set.Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 hint
  have h1 : ∫ t in (0:ℝ)..b, t ^ (s - 2) = b ^ (s - 1) / (s - 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have e : s - 2 + 1 = s - 1 := by ring
    rw [e, Real.zero_rpow (by linarith), sub_zero]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hI, ← h1,
    intervalIntegral.integral_of_le hb]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg ht.1.le _

/-- The inner `t`-integral of the layer-cake computation. -/
private theorem lintegral_inner_le {s : ℝ} (hs : 1 < s) (p : ℝ≥0∞) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        (if ENNReal.ofReal (t / 2) < p then ENNReal.ofReal (t ^ (s - 2)) * p else 0) ≤
      ENNReal.ofReal (2 ^ (s - 1) / (s - 1)) * p ^ s := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top]
    · exact le_top
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have : 0 < s - 1 := by linarith
      positivity
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ p = ENNReal.ofReal r :=
    ⟨p.toReal, ENNReal.toReal_pos hp0 hpt, (ENNReal.ofReal_toReal hpt).symm⟩
  have hset : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (t / 2) < ENNReal.ofReal r ↔ t < 2 * r := by
    intro t ht
    have : (0 : ℝ) < t := ht
    rw [ENNReal.ofReal_lt_ofReal_iff hr]
    constructor <;> intro h <;> linarith
  have e1 : ∫⁻ t in Set.Ioi (0 : ℝ), (if ENNReal.ofReal (t / 2) < ENNReal.ofReal r then
      ENNReal.ofReal (t ^ (s - 2)) * ENNReal.ofReal r else 0) =
      ∫⁻ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Iio (2 * r))
        (fun t => ENNReal.ofReal (t ^ (s - 2)) * ENNReal.ofReal r) t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [Set.indicator_apply, Set.mem_Iio, hset t ht]
  rw [e1, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi, lintegral_mul_const _ (by fun_prop), lintegral_Ioo_rpow hs (by linarith)]
  rw [mul_comm, ← ENNReal.ofReal_mul hr.le, ENNReal.ofReal_rpow_of_nonneg hr.le (by linarith),
    ← ENNReal.ofReal_mul (by have : 0 < s - 1 := by linarith
                             positivity)]
  apply le_of_eq
  congr 1
  have h2 : (2 * r) ^ (s - 1) = 2 ^ (s - 1) * r ^ (s - 1) := Real.mul_rpow (by norm_num) hr.le
  have h3 : r ^ s = r * r ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add hr, Real.rpow_one]
  rw [h2, h3]
  ring

/-- Layer cake for a truncation of `G`, dominated by the level-set bound `h`. -/
private theorem lintegral_trunc_rpow_le {s : ℝ} (hs : 1 < s) {G ψ : ℝ → ℝ≥0∞}
    (hG : Measurable G) (hψ : Measurable ψ)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * volume {x | ENNReal.ofReal t < G x} ≤
      8 * ∫⁻ x in {x | ENNReal.ofReal (t / 2) < ψ x}, ψ x) (N : ℕ) :
    ∫⁻ x, (min (G x) N) ^ s ≤
      8 * ENNReal.ofReal s * (ENNReal.ofReal (2 ^ (s - 1) / (s - 1)) * ∫⁻ x, ψ x ^ s) := by
  set F : ℝ → ℝ := fun x => (min (G x) N).toReal with hF
  have hFm : Measurable F := (hG.min measurable_const).ennreal_toReal
  have hg : ∀ t > 0, IntervalIntegrable (fun t : ℝ => s * t ^ (s - 1)) volume 0 t := fun t _ =>
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul s
  have hg0 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ s * t ^ (s - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt ht) _)
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul (volume : Measure ℝ)
    (Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg) hFm.aemeasurable hg hg0
  have hinner : ∀ x, ENNReal.ofReal (∫ t in (0 : ℝ)..(min (G x) N).toReal, s * t ^ (s - 1)) =
      (min (G x) N) ^ s := by
    intro x
    have hFx : 0 ≤ (min (G x) N).toReal := ENNReal.toReal_nonneg
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    have e : s - 1 + 1 = s := by ring
    have hs0 : s ≠ 0 := by linarith
    rw [e, Real.zero_rpow hs0, sub_zero, mul_div_cancel₀ _ hs0,
      ← ENNReal.ofReal_rpow_of_nonneg hFx (by linarith)]
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))]
  simp_rw [hinner] at hlc
  rw [hlc]
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun t x =>
    if ENNReal.ofReal (t / 2) < ψ x then ENNReal.ofReal (t ^ (s - 2)) * ψ x else 0 with hΦ
  have hΦm : Measurable (Function.uncurry Φ) := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) (hψ.comp measurable_snd)) ?_
      measurable_const
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ (s - 2))).mul
      (hψ.comp measurable_snd)
  have hslice : ∀ t : ℝ, ∫⁻ x, Φ t x = ENNReal.ofReal (t ^ (s - 2)) *
      ∫⁻ x in {x | ENNReal.ofReal (t / 2) < ψ x}, ψ x := by
    intro t
    have hS : MeasurableSet {x | ENNReal.ofReal (t / 2) < ψ x} :=
      measurableSet_lt measurable_const hψ
    rw [← lintegral_const_mul _ hψ, ← lintegral_indicator hS]
    refine lintegral_congr fun x => ?_
    simp only [hΦ, Set.indicator_apply, Set.mem_ofPred_eq]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), volume {a | t < (min (G a) N).toReal} *
      ENNReal.ofReal (s * t ^ (s - 1)) ≤ 8 * ENNReal.ofReal s * ∫⁻ x, Φ t x := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hsub : {a | t < (min (G a) N).toReal} ⊆ {x | ENNReal.ofReal t < G x} := by
      intro a ha
      have ha' : t < (min (G a) N).toReal := ha
      have hne : min (G a) N ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
      have : ENNReal.ofReal t < min (G a) N := by
        rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ha'
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hexp : ENNReal.ofReal (s * t ^ (s - 1)) =
        ENNReal.ofReal s * ENNReal.ofReal t * ENNReal.ofReal (t ^ (s - 2)) := by
      have : t ^ (s - 1) = t * t ^ (s - 2) := by
        conv_lhs => rw [show s - 1 = 1 + (s - 2) by ring, Real.rpow_add ht0, Real.rpow_one]
      rw [ENNReal.ofReal_mul (by linarith), this, ENNReal.ofReal_mul ht0.le]
      ring
    calc volume {a | t < (min (G a) N).toReal} * ENNReal.ofReal (s * t ^ (s - 1))
        ≤ volume {x | ENNReal.ofReal t < G x} * ENNReal.ofReal (s * t ^ (s - 1)) :=
          mul_le_mul' (measure_mono hsub) le_rfl
      _ = ENNReal.ofReal s * ENNReal.ofReal (t ^ (s - 2)) *
            (ENNReal.ofReal t * volume {x | ENNReal.ofReal t < G x}) := by rw [hexp]; ring
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal (t ^ (s - 2)) *
            (8 * ∫⁻ x in {x | ENNReal.ofReal (t / 2) < ψ x}, ψ x) :=
          mul_le_mul' le_rfl (h t ht0)
      _ = 8 * ENNReal.ofReal s * ∫⁻ x, Φ t x := by rw [hslice]; ring
  calc ∫⁻ t in Set.Ioi (0 : ℝ), volume {a | t < (min (G a) N).toReal} *
        ENNReal.ofReal (s * t ^ (s - 1))
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), 8 * ENNReal.ofReal s * ∫⁻ x, Φ t x :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = 8 * ENNReal.ofReal s * ∫⁻ x, ∫⁻ t in Set.Ioi (0 : ℝ), Φ t x := by
        rw [lintegral_const_mul' _ _
          (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),
          lintegral_lintegral_swap hΦm.aemeasurable]
    _ ≤ 8 * ENNReal.ofReal s * ∫⁻ x, ENNReal.ofReal (2 ^ (s - 1) / (s - 1)) * ψ x ^ s := by
        gcongr with x
        exact lintegral_inner_le hs (ψ x)
    _ = 8 * ENNReal.ofReal s * (ENNReal.ofReal (2 ^ (s - 1) / (s - 1)) * ∫⁻ x, ψ x ^ s) := by
        rw [lintegral_const_mul _ (hψ.pow_const s)]


/-- Pointwise domination up to a constant gives domination of the maximal functions. -/
private theorem eMax_one_le_add {ψ φ : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ t, ψ t ≤ φ t + c) (x : ℝ) :
    eMaximalFunction 1 ψ x ≤ eMaximalFunction 1 φ x + c := by
  rw [eMax_one_eq, eMax_one_eq]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => iSup_le fun hb => ?_
  have h0 : ENNReal.ofReal (b - a) ≠ 0 := by simpa using (by linarith : a < b)
  have h1 : ∫⁻ t in Set.Ioo a b, ψ t ≤
      (∫⁻ t in Set.Ioo a b, φ t) + c * ENNReal.ofReal (b - a) := by
    calc ∫⁻ t in Set.Ioo a b, ψ t ≤ ∫⁻ t in Set.Ioo a b, (φ t + c) := lintegral_mono h
      _ = (∫⁻ t in Set.Ioo a b, φ t) + c * ENNReal.ofReal (b - a) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo]
  calc (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ψ t
      ≤ (ENNReal.ofReal (b - a))⁻¹ *
          ((∫⁻ t in Set.Ioo a b, φ t) + c * ENNReal.ofReal (b - a)) := mul_le_mul' le_rfl h1
    _ = (ENNReal.ofReal (b - a))⁻¹ * (∫⁻ t in Set.Ioo a b, φ t) + c := by
        rw [mul_add, mul_left_comm, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, mul_one]
    _ ≤ (⨆ (a : ℝ) (b : ℝ) (_ : a < x) (_ : x < b),
          (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, φ t) + c :=
        add_le_add (le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le ha <|
          le_iSup_of_le hb le_rfl) le_rfl

/-- Weak type bound at level `ofReal t`, in the form needed for the layer cake formula. -/
private theorem weak_type_level {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * volume {x | ENNReal.ofReal t < eMaximalFunction 1 ψ x} ≤
      8 * ∫⁻ x in {x | ENNReal.ofReal (t / 2) < ψ x}, ψ x := by
  set S : Set ℝ := {x | ENNReal.ofReal (t / 2) < ψ x} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hψ
  have hl0 : ENNReal.ofReal (t / 2) ≠ 0 := by simpa using (by linarith : 0 < t / 2)
  have hdom : ∀ y, ψ y ≤ S.indicator ψ y + ENNReal.ofReal (t / 2) := by
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]; exact le_self_add
    · rw [Set.indicator_of_notMem hy, zero_add]; exact not_lt.1 hy
  have hsub : {x | ENNReal.ofReal t < eMaximalFunction 1 ψ x} ⊆
      {x | ENNReal.ofReal (t / 2) < eMaximalFunction 1 (S.indicator ψ) x} := by
    intro x hx
    have hx' : ENNReal.ofReal t < eMaximalFunction 1 ψ x := hx
    have h1 := lt_of_lt_of_le hx' (eMax_one_le_add hdom x)
    have e : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    rw [e] at h1
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hw := weak_type (S.indicator ψ) hl0 ENNReal.ofReal_ne_top
  rw [lintegral_indicator hSm] at hw
  have e2 : ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  calc ENNReal.ofReal t * volume {x | ENNReal.ofReal t < eMaximalFunction 1 ψ x}
      ≤ (2 * ENNReal.ofReal (t / 2)) * volume
          {x | ENNReal.ofReal (t / 2) < eMaximalFunction 1 (S.indicator ψ) x} := by
        rw [e2]; exact mul_le_mul' le_rfl (measure_mono (by rw [← e2]; exact hsub))
    _ = 2 * (ENNReal.ofReal (t / 2) * volume
          {x | ENNReal.ofReal (t / 2) < eMaximalFunction 1 (S.indicator ψ) x}) := by ring
    _ ≤ 2 * (4 * ∫⁻ x in S, ψ x) := mul_le_mul' le_rfl hw
    _ = 8 * ∫⁻ x in S, ψ x := by rw [← mul_assoc]; norm_num

/-- Integral of the `s`-th power of `G`, from the level-set bounds of `G`. -/
private theorem lintegral_rpow_le_of_level {s : ℝ} (hs : 1 < s) {G ψ : ℝ → ℝ≥0∞}
    (hG : Measurable G) (hψ : Measurable ψ)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * volume {x | ENNReal.ofReal t < G x} ≤
      8 * ∫⁻ x in {x | ENNReal.ofReal (t / 2) < ψ x}, ψ x) :
    ∫⁻ x, G x ^ s ≤
      8 * ENNReal.ofReal s * (ENNReal.ofReal (2 ^ (s - 1) / (s - 1)) * ∫⁻ x, ψ x ^ s) := by
  have hpt : ∀ x, ⨆ N : ℕ, (min (G x) N) ^ s = G x ^ s := by
    intro x
    rw [← ENNReal.iSup_rpow_of_pos (by linarith), ← inf_iSup_eq, ENNReal.iSup_natCast,
      inf_top_eq]
  calc ∫⁻ x, G x ^ s = ∫⁻ x, ⨆ N : ℕ, (min (G x) N) ^ s := by simp_rw [hpt]
    _ = ⨆ N : ℕ, ∫⁻ x, (min (G x) N) ^ s := by
        refine lintegral_iSup (fun N => (hG.min measurable_const).pow_const s) ?_
        intro M N hMN x
        have : (M : ℝ≥0∞) ≤ N := by exact_mod_cast hMN
        exact ENNReal.rpow_le_rpow (min_le_min le_rfl this) (by linarith)
    _ ≤ _ := iSup_le fun N => lintegral_trunc_rpow_le hs hG hψ h N

/-- `M_q φ` is measurable (tex:381-385). -/
theorem measurable_eMaximalFunction {q : ℝ} (hq : 0 < q) (φ : ℝ → ℝ≥0∞) :
    Measurable (eMaximalFunction q φ) := by
  have : eMaximalFunction q φ = fun x => ⨆ (a : ℚ) (b : ℚ),
      if (a : ℝ) < x ∧ x < (b : ℝ) then
        ((ENNReal.ofReal ((b : ℝ) - a))⁻¹ * ∫⁻ t in Set.Ioo (a : ℝ) b, φ t ^ q) ^ (1 / q)
      else 0 := funext fun x => eMaximalFunction_eq_iSup_rat hq φ x
  rw [this]
  refine Measurable.iSup fun a => Measurable.iSup fun b => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)

/-- The maximal theorem for `q = 1` and measurable functions. -/
private theorem lintegral_eMax_one_rpow_le {s : ℝ} (hs : 1 < s) {ψ : ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) :
    ∫⁻ x, eMaximalFunction 1 ψ x ^ s ≤
      8 * ENNReal.ofReal s * (ENNReal.ofReal (2 ^ (s - 1) / (s - 1)) * ∫⁻ x, ψ x ^ s) :=
  lintegral_rpow_le_of_level hs (measurable_eMaximalFunction one_pos ψ) hψ
    fun _ ht => weak_type_level hψ ht

/-- Reduction of `M_q` to `M_1` of the `q`-th power. -/
private theorem eMaximalFunction_eq_rpow_one {q : ℝ} (hq : 0 < q) (φ : ℝ → ℝ≥0∞) (x : ℝ) :
    eMaximalFunction q φ x = eMaximalFunction 1 (fun t => φ t ^ q) x ^ (1 / q) := by
  rw [eMax_one_eq, ENNReal.iSup_rpow_of_pos (by positivity)]
  unfold eMaximalFunction
  refine iSup_congr fun a => ?_
  rw [ENNReal.iSup_rpow_of_pos (by positivity)]
  refine iSup_congr fun b => ?_
  rw [ENNReal.iSup_rpow_of_pos (by positivity)]
  refine iSup_congr fun ha => ?_
  rw [ENNReal.iSup_rpow_of_pos (by positivity)]

/-- Hardy-Littlewood maximal theorem in one dimension (blueprint section 1): for `0 < q < s`,
`∫ (M_q φ)^s ≤ C ∫ φ^s` with `C` depending only on `q` and `s`. -/
theorem lintegral_eMaximalFunction_rpow_le {q s : ℝ} (hq : 0 < q) (hqs : q < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ φ : ℝ → ℝ≥0∞, AEMeasurable φ →
        ∫⁻ x, eMaximalFunction q φ x ^ s ≤ C * ∫⁻ x, φ x ^ s := by
  have hs' : 1 < s / q := by rw [lt_div_iff₀ hq]; linarith
  have hs0 : 0 < s := by linarith
  refine ⟨8 * ENNReal.ofReal (s / q) * ENNReal.ofReal (2 ^ (s / q - 1) / (s / q - 1)),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top, fun φ hφ => ?_⟩
  have hae : φ =ᵐ[volume] hφ.mk φ := hφ.ae_eq_mk
  have hmeas : Measurable (hφ.mk φ) := hφ.measurable_mk
  have e1 : ∀ x, eMaximalFunction q φ x = eMaximalFunction q (hφ.mk φ) x :=
    eMaximalFunction_congr_ae hae
  have e2 : ∫⁻ x, φ x ^ s = ∫⁻ x, hφ.mk φ x ^ s :=
    lintegral_congr_ae (hae.mono fun x hx => by simp only [hx])
  simp_rw [e1]
  rw [e2]
  generalize hφ.mk φ = φ' at hmeas
  have key := lintegral_eMax_one_rpow_le hs' (ψ := fun t => φ' t ^ q) (hmeas.pow_const q)
  have l1 : ∀ x, eMaximalFunction q φ' x ^ s =
      eMaximalFunction 1 (fun t => φ' t ^ q) x ^ (s / q) := by
    intro x
    rw [eMaximalFunction_eq_rpow_one hq, ← ENNReal.rpow_mul]
    congr 1; ring
  have l2 : ∀ x, (φ' x ^ q) ^ (s / q) = φ' x ^ s := by
    intro x
    rw [← ENNReal.rpow_mul]
    congr 1; field_simp
  simp_rw [l1]
  simp_rw [l2] at key
  calc _ ≤ _ := key
    _ = _ := by ring

end FourierHaarMultipliers
