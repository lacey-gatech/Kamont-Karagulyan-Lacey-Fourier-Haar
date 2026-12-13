-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusWeakLpNorm
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Weak `L^p` on a measure space, and Fatou's lemma for maximal functions

Source: tex:228-231 (the weak quasi-norm), used throughout Section 5 (tex:717-1006).
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ} {p : ℝ≥0∞}

section WeakNorm

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The quasi-norm of weak `L^p(μ)`: `sup_t t μ{F > t}^{1/p}`. -/
@[expose] noncomputable def weakNorm (F : α → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < F x} ^ (1 / p.toReal)

/-- `weakLpNorm` is `weakNorm` for Lebesgue measure. -/
theorem weakLpNorm_eq_weakNorm (F : (Fin d → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) :
    weakLpNorm F p = weakNorm F p volume := rfl

/-- `torusWeakLpNorm` is `weakNorm` for the Haar measure of the torus. -/
theorem torusWeakLpNorm_eq_weakNorm (F : UnitAddTorus (Fin d) → ℝ≥0∞) (p : ℝ≥0∞) :
    torusWeakLpNorm F p = weakNorm F p (torusMeasure d) := rfl

variable {μ : Measure α} {ν : Measure β}

/-- Monotonicity of the weak norm under a.e. domination. -/
theorem weakNorm_mono_ae {F G : α → ℝ≥0∞} (p : ℝ≥0∞) (h : ∀ᵐ x ∂μ, F x ≤ G x) :
    weakNorm F p μ ≤ weakNorm G p μ := by
  refine iSup_mono fun t => ?_
  have hm : μ {x | (t : ℝ≥0∞) < F x} ≤ μ {x | (t : ℝ≥0∞) < G x} := by
    refine measure_mono_ae ?_
    filter_upwards [h] with x hx hxt using lt_of_lt_of_le hxt hx
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hm (by positivity))

/-- Monotonicity of the weak norm in the measure. -/
theorem weakNorm_mono_measure {μ' : Measure α} (F : α → ℝ≥0∞) (p : ℝ≥0∞) (h : μ ≤ μ') :
    weakNorm F p μ ≤ weakNorm F p μ' :=
  iSup_mono fun t =>
    mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (h _) (by positivity))

/-- The weak norm is homogeneous. -/
theorem weakNorm_const_mul (hp : 1 ≤ p) (hp' : p < ⊤) {c : ℝ≥0∞} (hc : c ≠ ⊤) (F : α → ℝ≥0∞) :
    weakNorm (fun x => c * F x) p μ = c * weakNorm F p μ := by
  have hq : 0 < 1 / p.toReal :=
    one_div_pos.2 (ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le one_pos hp)) hp'.ne)
  by_cases hc0 : c = 0
  · subst hc0
    simp only [zero_mul, weakNorm, not_lt_zero, Set.ofPred_false, measure_empty,
      ENNReal.zero_rpow_of_pos hq, mul_zero, iSup_const]
  lift c to ℝ≥0 using hc
  have hc0' : c ≠ 0 := by exact_mod_cast hc0
  have hkey : ∀ t : ℝ≥0, {x | (t : ℝ≥0∞) < (c : ℝ≥0∞) * F x} =
      {x | ((t / c : ℝ≥0) : ℝ≥0∞) < F x} := by
    intro t
    ext x
    simp only [Set.mem_ofPred_eq, ENNReal.coe_div hc0']
    rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [hkey t]
    have h1 : (t : ℝ≥0∞) = c * ((t / c : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hc0']
    calc (t : ℝ≥0∞) * μ {x | ((t / c : ℝ≥0) : ℝ≥0∞) < F x} ^ (1 / p.toReal)
        = c * (((t / c : ℝ≥0) : ℝ≥0∞) * μ {x | ((t / c : ℝ≥0) : ℝ≥0∞) < F x} ^ (1 / p.toReal)) := by
          rw [← mul_assoc, ← h1]
      _ ≤ c * weakNorm F p μ := mul_le_mul' le_rfl (le_iSup (fun s : ℝ≥0 =>
          (s : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < F x} ^ (1 / p.toReal)) (t / c))
  · rw [weakNorm, ENNReal.mul_iSup]
    refine iSup_le fun s => ?_
    refine le_trans ?_ (le_iSup _ (c * s))
    rw [hkey (c * s), mul_div_cancel_left₀ _ hc0', ENNReal.coe_mul, mul_assoc]

/-- The weak norm is invariant under measure-preserving maps. -/
theorem weakNorm_comp_measurePreserving {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {F : β → ℝ≥0∞} (hF : AEMeasurable F ν) (p : ℝ≥0∞) :
    weakNorm (fun x => F (φ x)) p μ = weakNorm F p ν := by
  refine iSup_congr fun t => ?_
  have hs : NullMeasurableSet {x | (t : ℝ≥0∞) < F x} ν := hF.nullMeasurable measurableSet_Ioi
  have : μ {x | (t : ℝ≥0∞) < F (φ x)} = ν {x | (t : ℝ≥0∞) < F x} :=
    hφ.measure_preimage hs
  rw [this]

/-- Chebyshev's inequality. -/
theorem weakNorm_le_eLpNorm (hp : 1 ≤ p) (hp' : p < ⊤) {F : α → ℝ≥0∞} (hF : AEMeasurable F μ) :
    weakNorm F p μ ≤ eLpNorm F p μ := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hp)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  refine iSup_le fun t => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hF.aestronglyMeasurable]
  have h1 : (t : ℝ≥0∞) ^ p.toReal * μ {x | (t : ℝ≥0∞) < F x} ≤ ∫⁻ x, ‖F x‖ₑ ^ p.toReal ∂μ := by
    have hm : AEMeasurable (fun x => F x ^ p.toReal) μ := hF.pow_const _
    refine le_trans (mul_le_mul' le_rfl (measure_mono fun x hx => ?_))
      (mul_meas_ge_le_lintegral₀ hm ((t : ℝ≥0∞) ^ p.toReal))
    exact ENNReal.rpow_le_rpow (le_of_lt hx) hq.le
  have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 hq.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h2
  simpa only [eNorm_eq_self] using h2

private lemma finset_rpow_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {q : ℝ} (h0 : 0 < q)
    (h1 : q ≤ 1) : (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, a i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ENNReal.zero_rpow_of_pos h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (add_le_add le_rfl ih)

/-- The weak norm of a finite sum. -/
theorem weakNorm_sum_le (hp : 1 ≤ p) (hp' : p < ⊤) {ι : Type*} (s : Finset ι)
    (F : ι → α → ℝ≥0∞) :
    weakNorm (fun x => ∑ i ∈ s, F i x) p μ ≤ s.card * ∑ i ∈ s, weakNorm (F i) p μ := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hp)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  have hq1 : 1 / p.toReal ≤ 1 := by
    rw [div_le_one hq]
    have := ENNReal.toReal_mono hp'.ne hp
    simpa using this
  refine iSup_le fun t => ?_
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero] at hs
    subst hs
    simp only [Finset.sum_empty, not_lt_zero, Set.ofPred_false, measure_empty,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hq), mul_zero, zero_le]
  set n : ℝ≥0 := (s.card : ℝ≥0) with hn
  have hn0 : n ≠ 0 := by simpa [hn] using hs
  set t' : ℝ≥0 := t / n with ht'
  have ht : (t : ℝ≥0∞) = (s.card : ℝ≥0∞) * (t' : ℝ≥0∞) := by
    rw [ht', ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← hn, mul_div_cancel₀ _ hn0]
  have hsub : {x | (t : ℝ≥0∞) < ∑ i ∈ s, F i x} ⊆ ⋃ i ∈ s, {x | (t' : ℝ≥0∞) < F i x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hx ⊢
    by_contra hcon
    push Not at hcon
    have : ∑ i ∈ s, F i x ≤ ∑ i ∈ s, (t' : ℝ≥0∞) := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul, ← ht] at this
    exact absurd hx (not_lt.2 this)
  have hmu : μ {x | (t : ℝ≥0∞) < ∑ i ∈ s, F i x} ≤ ∑ i ∈ s, μ {x | (t' : ℝ≥0∞) < F i x} :=
    (measure_mono hsub).trans (measure_biUnion_finset_le s _)
  calc (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ∑ i ∈ s, F i x} ^ (1 / p.toReal)
      ≤ (t : ℝ≥0∞) * (∑ i ∈ s, μ {x | (t' : ℝ≥0∞) < F i x}) ^ (1 / p.toReal) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmu (by positivity))
    _ ≤ (t : ℝ≥0∞) * ∑ i ∈ s, μ {x | (t' : ℝ≥0∞) < F i x} ^ (1 / p.toReal) :=
        mul_le_mul' le_rfl (finset_rpow_sum_le s _ (one_div_pos.2 hq) hq1)
    _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, (t' : ℝ≥0∞) * μ {x | (t' : ℝ≥0∞) < F i x} ^ (1 / p.toReal) := by
        rw [Finset.mul_sum, Finset.mul_sum, ht]
        simp only [mul_assoc]
    _ ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, weakNorm (F i) p μ :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => le_iSup (fun r : ℝ≥0 =>
          (r : ℝ≥0∞) * μ {x | (r : ℝ≥0∞) < F i x} ^ (1 / p.toReal)) t')

/-- The level sets of `F` are controlled by the weak norm. -/
theorem measure_lt_le_of_weakNorm (hp : 1 ≤ p) (hp' : p < ⊤) (F : α → ℝ≥0∞) {t : ℝ≥0}
    (ht : t ≠ 0) : μ {x | (t : ℝ≥0∞) < F x} ≤ (weakNorm F p μ / t) ^ p.toReal := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hp)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  have h1 : (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < F x} ^ (1 / p.toReal) ≤ weakNorm F p μ :=
    le_iSup (fun r : ℝ≥0 => (r : ℝ≥0∞) * μ {x | (r : ℝ≥0∞) < F x} ^ (1 / p.toReal)) t
  have h2 : μ {x | (t : ℝ≥0∞) < F x} ^ (1 / p.toReal) ≤ weakNorm F p μ / t := by
    rw [mul_comm] at h1
    exact ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast ht)) (Or.inl ENNReal.coe_ne_top)
      |>.2 h1
  have h3 := ENNReal.rpow_le_rpow h2 hq.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h3


private lemma iSup_eq_iSup_fin (f : ℕ → ℝ≥0∞) : ⨆ k, f k = ⨆ K : ℕ, ⨆ k : Fin K, f k := by
  apply le_antisymm
  · exact iSup_le fun k => le_iSup_of_le (k + 1) (le_iSup_of_le ⟨k, Nat.lt_succ_self k⟩ le_rfl)
  · exact iSup_le fun K => iSup_le fun k => le_iSup _ _

private lemma fin_iSup_mono (f : ℕ → ℝ≥0∞) : Monotone fun K : ℕ => ⨆ k : Fin K, f k :=
  fun _ _ h => iSup_le fun k => le_iSup_of_le (Fin.castLE h k) le_rfl

private lemma eLpNorm_iSup_le_of_fin (hp : 1 ≤ p) (hp' : p < ⊤) {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ k, AEMeasurable (F k) μ) {B : ℝ≥0∞}
    (h : ∀ K : ℕ, eLpNorm (fun x => ⨆ k : Fin K, F k x) p μ ≤ B) :
    eLpNorm (fun x => ⨆ k, F k x) p μ ≤ B := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hp)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  have hH : ∀ K : ℕ, AEMeasurable (fun x => ⨆ k : Fin K, F k x) μ := fun K =>
    AEMeasurable.iSup fun k => hF k
  have hG : AEMeasurable (fun x => ⨆ k, F k x) μ := AEMeasurable.iSup hF
  have hmeas : ∀ K : ℕ, AEMeasurable (fun x => (⨆ k : Fin K, F k x) ^ p.toReal) μ :=
    fun K => (hH K).pow_const _
  have hdir : Directed (· ≤ ·) (fun K : ℕ => fun x => (⨆ k : Fin K, F k x) ^ p.toReal) := by
    refine Monotone.directed_le fun K K' hKK' x => ?_
    exact ENNReal.rpow_le_rpow (fin_iSup_mono (fun k => F k x) hKK') hq.le
  have hsup : ∀ x, (⨆ k, F k x) ^ p.toReal = ⨆ K : ℕ, (⨆ k : Fin K, F k x) ^ p.toReal := by
    intro x
    rw [iSup_eq_iSup_fin (fun k => F k x), ENNReal.iSup_rpow_of_pos hq]
  have hbd : ∀ K : ℕ, ∫⁻ x, (⨆ k : Fin K, F k x) ^ p.toReal ∂μ ≤ B ^ p.toReal := fun K => by
    have h1 := h K
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne (hH K).aestronglyMeasurable] at h1
    have h3 := ENNReal.rpow_le_rpow h1 hq.le
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at h3
    simpa only [eNorm_eq_self] using h3
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hG.aestronglyMeasurable]
  have h4 : ∫⁻ x, ‖⨆ k, F k x‖ₑ ^ p.toReal ∂μ ≤ B ^ p.toReal := by
    simp only [eNorm_eq_self, hsup]
    rw [lintegral_iSup_directed hmeas hdir]
    exact iSup_le hbd
  have h5 := ENNReal.rpow_le_rpow h4 (one_div_nonneg.2 hq.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h5

private lemma weakNorm_iSup_le_of_fin (hp : 1 ≤ p) (hp' : p < ⊤) {F : ℕ → α → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ K : ℕ, weakNorm (fun x => ⨆ k : Fin K, F k x) p μ ≤ B) :
    weakNorm (fun x => ⨆ k, F k x) p μ ≤ B := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hp)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  refine iSup_le fun t => ?_
  have hset : {x | (t : ℝ≥0∞) < ⨆ k, F k x} =
      ⋃ K : ℕ, {x | (t : ℝ≥0∞) < ⨆ k : Fin K, F k x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, iSup_eq_iSup_fin (fun k => F k x)]
    exact lt_iSup_iff
  have hmono : Monotone fun K : ℕ => {x | (t : ℝ≥0∞) < ⨆ k : Fin K, F k x} :=
    fun K K' hKK' x hx => lt_of_lt_of_le hx (fin_iSup_mono (fun k => F k x) hKK')
  rw [hset, hmono.measure_iUnion, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hq), ENNReal.mul_iSup]
  exact iSup_le fun K => (le_iSup (fun r : ℝ≥0 =>
    (r : ℝ≥0∞) * μ {x | (r : ℝ≥0∞) < ⨆ k : Fin K, F k x} ^ (1 / p.toReal)) t).trans (h K)

section Fatou

variable [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private lemma ae_iSup_fin_le (K N : ℕ) (u : ℕ → ℕ → Lp ℂ p μ) (v : ℕ → Lp ℂ p μ) :
    ∀ᵐ x ∂μ, (⨆ k : Fin K, ‖v k x‖ₑ) ≤
      (⨆ k, ‖u N k x‖ₑ) + ∑ k : Fin K, ‖(v k - u N k : Lp ℂ p μ) x‖ₑ := by
  have h : ∀ᵐ x ∂μ, ∀ k : Fin K, (v k - u N k : Lp ℂ p μ) x = v k x - u N k x :=
    ae_all_iff.2 fun k => Lp.coeFn_sub _ _
  filter_upwards [h] with x hx
  refine iSup_le fun k => ?_
  have h1 : ‖v k x‖ₑ ≤ ‖u N k x‖ₑ + ‖v k x - u N k x‖ₑ := by
    simpa only [add_sub_cancel] using eNorm_add_le (u N k x) (v k x - u N k x)
  have h2 : ‖(v k - u N k : Lp ℂ p μ) x‖ₑ ≤ ∑ k : Fin K, ‖(v k - u N k : Lp ℂ p μ) x‖ₑ :=
    Finset.single_le_sum (f := fun k : Fin K => ‖(v k - u N k : Lp ℂ p μ) x‖ₑ)
      (fun _ _ => bot_le) (Finset.mem_univ k)
  rw [hx k] at h2
  exact h1.trans (add_le_add (le_iSup (fun j => ‖u N j x‖ₑ) (k : ℕ)) h2)

private lemma eLpNorm_sum_eNorm_le (K : ℕ) (w : Fin K → Lp ℂ p μ) :
    eLpNorm (fun x => ∑ k : Fin K, ‖w k x‖ₑ) p μ ≤ ∑ k, ‖w k‖ₑ := by
  have e : (fun x => ∑ k : Fin K, ‖w k x‖ₑ) = ∑ k : Fin K, (fun x => ‖w k x‖ₑ) := by
    ext x; simp only [Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (s := Finset.univ) Fact.out).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable _), Lp.eNorm_def]

omit [Fact (1 ≤ p)] in
private lemma aemeasurable_sum_eNorm (K : ℕ) (w : Fin K → Lp ℂ p μ) :
    AEMeasurable (fun x => ∑ k : Fin K, ‖w k x‖ₑ) μ :=
  Finset.aemeasurable_fun_sum _ fun _ _ => (Lp.aestronglyMeasurable _).eNorm

private lemma tendsto_sum_eNorm_sub {u : ℕ → ℕ → Lp ℂ p μ} {v : ℕ → Lp ℂ p μ}
    (h : ∀ k, Tendsto (fun N => u N k) atTop (𝓝 (v k))) (K : ℕ) :
    Tendsto (fun N => ∑ k : Fin K, ‖v k - u N k‖ₑ) atTop (𝓝 0) := by
  have : ∀ k : Fin K, Tendsto (fun N => ‖v k - u N k‖ₑ) atTop (𝓝 0) := fun k => by
    have h1 := ((continuous_eNorm (E := Lp ℂ p μ)).tendsto (v k - v k)).comp
      ((tendsto_const_nhds (x := v k)).sub (h k))
    simpa only [sub_self, eNorm_zero, Function.comp_def] using h1
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (Fin K))
    fun k _ => this k

/-- Fatou's lemma for maximal functions of sequences that converge in `L^p`, strong norm. -/
theorem eLpNorm_iSup_le_of_tendsto (hp' : p < ⊤) {u : ℕ → ℕ → Lp ℂ p μ} {v : ℕ → Lp ℂ p μ}
    (h : ∀ k, Tendsto (fun N => u N k) atTop (𝓝 (v k))) {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 B)) (hu : ∀ N, eLpNorm (fun x => ⨆ k, ‖u N k x‖ₑ) p μ ≤ b N) :
    eLpNorm (fun x => ⨆ k, ‖v k x‖ₑ) p μ ≤ B := by
  have hp1 : 1 ≤ p := Fact.out
  refine eLpNorm_iSup_le_of_fin hp1 hp' (F := fun k x => ‖v k x‖ₑ)
    (fun k => (Lp.aestronglyMeasurable (v k)).eNorm) fun K => ?_
  have hle : ∀ N, eLpNorm (fun x => ⨆ k : Fin K, ‖v k x‖ₑ) p μ ≤
      b N + ∑ k : Fin K, ‖v k - u N k‖ₑ := fun N => by
    calc eLpNorm (fun x => ⨆ k : Fin K, ‖v k x‖ₑ) p μ
        ≤ eLpNorm ((fun x => ⨆ k, ‖u N k x‖ₑ) +
            fun x => ∑ k : Fin K, ‖(v k - u N k : Lp ℂ p μ) x‖ₑ) p μ := by
          refine eLpNorm_mono_eNorm_ae (AEMeasurable.iSup (ι := Fin K) fun k =>
            (Lp.aestronglyMeasurable (v k)).eNorm).aestronglyMeasurable ?_
          filter_upwards [ae_iSup_fin_le K N u v] with x hx
          simpa only [Pi.add_apply, eNorm_eq_self] using hx
      _ ≤ eLpNorm (fun x => ⨆ k, ‖u N k x‖ₑ) p μ +
          eLpNorm (fun x => ∑ k : Fin K, ‖(v k - u N k : Lp ℂ p μ) x‖ₑ) p μ :=
          eLpNorm_add_le hp1
      _ ≤ b N + ∑ k : Fin K, ‖v k - u N k‖ₑ :=
          add_le_add (hu N) (eLpNorm_sum_eNorm_le K fun k => v k - u N k)
  have hlim := hb.add (tendsto_sum_eNorm_sub h K)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hle


/-- Fatou's lemma for maximal functions of sequences that converge in `L^p`, weak norm. -/
theorem weakNorm_iSup_le_of_tendsto (hp' : p < ⊤) {u : ℕ → ℕ → Lp ℂ p μ} {v : ℕ → Lp ℂ p μ}
    (h : ∀ k, Tendsto (fun N => u N k) atTop (𝓝 (v k))) {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 B)) (hu : ∀ N, weakNorm (fun x => ⨆ k, ‖u N k x‖ₑ) p μ ≤ b N) :
    weakNorm (fun x => ⨆ k, ‖v k x‖ₑ) p μ ≤ B := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hp1)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  refine weakNorm_iSup_le_of_fin hp1 hp' (F := fun k x => ‖v k x‖ₑ) fun K => ?_
  refine iSup_le fun t => ?_
  set m := μ {x | (t : ℝ≥0∞) < ⨆ k : Fin K, ‖v k x‖ₑ} with hm
  have hδ := tendsto_sum_eNorm_sub h K
  have hP : ∀ s : ℝ≥0, s < t → (s : ℝ≥0∞) * m ^ (1 / p.toReal) ≤ B := by
    intro s hst
    rcases eq_or_ne s 0 with hs | hs0
    · subst hs; simp
    have hs0' : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs0
    set r : ℝ≥0 := t - s with hr
    have hr0 : r ≠ 0 := (tsub_pos_of_lt hst).ne'
    have hr0' : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr0
    have hsr : (s : ℝ≥0∞) + r = t := by rw [← ENNReal.coe_add, add_tsub_cancel_of_le hst.le]
    have hN : ∀ N, m ≤ (b N / s) ^ p.toReal +
        ((∑ k : Fin K, ‖v k - u N k‖ₑ) / r) ^ p.toReal := fun N => by
      have hsub : m ≤ μ ({x | (s : ℝ≥0∞) < ⨆ k, ‖u N k x‖ₑ} ∪
          {x | (r : ℝ≥0∞) < ∑ k : Fin K, ‖(v k - u N k : Lp ℂ p μ) x‖ₑ}) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_iSup_fin_le K N u v] with x hx hxt
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon hxt
        have := lt_of_lt_of_le hxt (hx.trans (add_le_add hcon.1 hcon.2))
        rw [hsr] at this
        exact lt_irrefl _ this
      refine hsub.trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · refine (measure_lt_le_of_weakNorm hp1 hp' _ hs0).trans ?_
        exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (hu N) _) hq.le
      · refine (measure_lt_le_of_weakNorm hp1 hp' _ hr0).trans ?_
        refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right ?_ _) hq.le
        exact (weakNorm_le_eLpNorm hp1 hp'
          (aemeasurable_sum_eNorm K fun k => v k - u N k)).trans
          (eLpNorm_sum_eNorm_le K fun k => v k - u N k)
    have hl1 : Tendsto (fun N => (b N / s) ^ p.toReal) atTop (𝓝 ((B / s) ^ p.toReal)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.Tendsto.div_const hb (Or.inr hs0'))
    have hl2 : Tendsto (fun N => ((∑ k : Fin K, ‖v k - u N k‖ₑ) / r) ^ p.toReal) atTop
        (𝓝 ((0 / (r : ℝ≥0∞)) ^ p.toReal)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.Tendsto.div_const hδ (Or.inr hr0'))
    have h3 : m ≤ (B / s) ^ p.toReal + (0 / (r : ℝ≥0∞)) ^ p.toReal :=
      ge_of_tendsto' (hl1.add hl2) hN
    rw [ENNReal.zero_div, ENNReal.zero_rpow_of_pos hq, add_zero] at h3
    have h4 := ENNReal.rpow_le_rpow h3 (one_div_nonneg.2 hq.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h4
    rw [mul_comm]
    exact ((mul_le_mul' h4 le_rfl).trans (by rw [mul_comm]; exact ENNReal.mul_div_le))
  by_cases ht0 : t = 0
  · subst ht0; simp
  have htpos : 0 < t := pos_iff_ne_zero.2 ht0
  by_cases hmt : m ^ (1 / p.toReal) = ⊤
  · have := hP (t / 2) (half_lt_self htpos)
    rw [hmt] at this
    have hne : ((t / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (half_pos htpos).ne'
    rw [ENNReal.mul_top hne] at this
    exact le_top.trans this
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have htend : Tendsto (fun s : ℝ≥0 => (s : ℝ≥0∞) * m ^ (1 / p.toReal)) (𝓝[<] t)
        (𝓝 ((t : ℝ≥0∞) * m ^ (1 / p.toReal))) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds)
        (Or.inr hmt)
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs => hP s hs)

private lemma eLpNorm_iSup_zero (L : ℕ → Lp ℂ p μ →L[ℂ] Lp ℂ p ν) :
    eLpNorm (fun y => ⨆ k, ‖L k 0 y‖ₑ) p ν = 0 := by
  have h : ∀ᵐ y ∂ν, ∀ k, (L k 0 : Lp ℂ p ν) y = 0 :=
    ae_all_iff.2 fun k => by
      rw [map_zero]
      exact Lp.coeFn_zero ℂ p ν
  have : (fun y => ⨆ k, ‖L k 0 y‖ₑ) =ᵐ[ν] fun _ => 0 := by
    filter_upwards [h] with y hy
    simp only [hy, eNorm_zero, iSup_const]
  rw [eLpNorm_congr_ae this]
  exact eLpNorm_zero

/-- A maximal inequality on a dense set holds everywhere, strong norm. `A = ⊤` is allowed. -/
theorem eLpNorm_iSup_le_of_dense (hp' : p < ⊤) {D : Set (Lp ℂ p μ)} (hD : Dense D)
    (L : ℕ → Lp ℂ p μ →L[ℂ] Lp ℂ p ν) {A : ℝ≥0∞}
    (h : ∀ f ∈ D, eLpNorm (fun y => ⨆ k, ‖L k f y‖ₑ) p ν ≤ A * eLpNorm f p μ) (f : Lp ℂ p μ) :
    eLpNorm (fun y => ⨆ k, ‖L k f y‖ₑ) p ν ≤ A * eLpNorm f p μ := by
  by_cases hA : A = ⊤
  · by_cases hf : f = 0
    · subst hf
      rw [eLpNorm_iSup_zero]
      exact bot_le
    · have : eLpNorm f p μ ≠ 0 := by
        rw [← Lp.eNorm_def]
        exact (eNorm_ne_zero.2 hf)
      rw [hA, ENNReal.top_mul this]
      exact le_top
  · obtain ⟨fs, hfs, hlim⟩ := mem_closure_iff_seq_limit.1 (hD f)
    have hb : Tendsto (fun N => A * eLpNorm (fs N) p μ) atTop (𝓝 (A * eLpNorm f p μ)) := by
      simp only [← Lp.eNorm_def]
      exact ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto f).comp hlim) (Or.inr hA)
    exact eLpNorm_iSup_le_of_tendsto hp' (u := fun N k => L k (fs N)) (v := fun k => L k f)
      (fun k => ((L k).continuous.tendsto f).comp hlim) hb fun N => h _ (hfs N)

/-- A maximal inequality on a dense set holds everywhere, weak norm. `A = ⊤` is allowed. -/
theorem weakNorm_iSup_le_of_dense (hp' : p < ⊤) {D : Set (Lp ℂ p μ)} (hD : Dense D)
    (L : ℕ → Lp ℂ p μ →L[ℂ] Lp ℂ p ν) {A : ℝ≥0∞}
    (h : ∀ f ∈ D, weakNorm (fun y => ⨆ k, ‖L k f y‖ₑ) p ν ≤ A * eLpNorm f p μ) (f : Lp ℂ p μ) :
    weakNorm (fun y => ⨆ k, ‖L k f y‖ₑ) p ν ≤ A * eLpNorm f p μ := by
  have hp1 : 1 ≤ p := Fact.out
  by_cases hA : A = ⊤
  · by_cases hf : f = 0
    · subst hf
      refine (weakNorm_le_eLpNorm hp1 hp' ?_).trans ?_
      · exact AEMeasurable.iSup fun k => (Lp.aestronglyMeasurable _).eNorm
      · rw [eLpNorm_iSup_zero]
        exact bot_le
    · have : eLpNorm f p μ ≠ 0 := by
        rw [← Lp.eNorm_def]
        exact (eNorm_ne_zero.2 hf)
      rw [hA, ENNReal.top_mul this]
      exact le_top
  · obtain ⟨fs, hfs, hlim⟩ := mem_closure_iff_seq_limit.1 (hD f)
    have hb : Tendsto (fun N => A * eLpNorm (fs N) p μ) atTop (𝓝 (A * eLpNorm f p μ)) := by
      simp only [← Lp.eNorm_def]
      exact ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto f).comp hlim) (Or.inr hA)
    exact weakNorm_iSup_le_of_tendsto hp' (u := fun N k => L k (fs N)) (v := fun k => L k f)
      (fun k => ((L k).continuous.tendsto f).comp hlim) hb fun N => h _ (hfs N)

end Fatou

end WeakNorm

end FourierHaarMultipliers
