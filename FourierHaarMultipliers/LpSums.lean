-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Sums in `L^p` and weak `L^p`

Support for the proof of Theorem T2 (tex:587-643): a geometric series over `ℤ^d`, a pointwise
bound for unconditional `L^p` sums, measurability of `maximalSum`, the triangle inequality for
countable sums of `ℝ≥0∞`-valued functions, and the corresponding weak `L^p` statements.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ} {p : ℝ≥0∞}

private lemma tsum_pi_prod_ennreal (f : ℤ → ℝ≥0∞) (d : ℕ) :
    ∑' h : Fin d → ℤ, ∏ j, f (h j) = (∑' z, f z) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod' (f := fun c : ℤ × (Fin d → ℤ) => f c.1 * ∏ j : Fin d, f (c.2 j)), pow_succ']
    simp only [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

private lemma tsum_int_two_rpow_ne_top {c : ℝ} (hc : 0 < c) :
    ∑' z : ℤ, (2 : ℝ≥0∞) ^ (-c * |(z : ℝ)|) ≠ ⊤ := by
  have hr : (2 : ℝ≥0∞) ^ (-c) < 1 := by
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have key : ∀ z : ℤ, (2 : ℝ≥0∞) ^ (-c * |(z : ℝ)|) = ((2 : ℝ≥0∞) ^ (-c)) ^ z.natAbs := by
    intro z
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 2
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [key]
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
  have h2 : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := by intro n; omega
  simp only [Int.natAbs_natCast, h2, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 - (2 : ℝ≥0∞) ^ (-c))⁻¹ ≠ ⊤ := by
    rw [Ne, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
    exact hr
  exact ENNReal.add_ne_top.2 ⟨h1, ENNReal.mul_ne_top (ne_top_of_lt hr) h1⟩

/-- The geometric series `∑_{h ∈ ℤ^d} 2^(-c ∑ |h_j|)` is finite for `c > 0` (tex:617). -/
theorem tsum_two_rpow_neg_abs_ne_top (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑' h : Fin d → ℤ, (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) ≠ ⊤ := by
  have key : ∀ h : Fin d → ℤ, (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) =
      ∏ j, (2 : ℝ≥0∞) ^ (-c * |((h j : ℤ) : ℝ)|) := by
    intro h
    rw [Finset.mul_sum]
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha,
        ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ih]
  simp only [key]
  rw [tsum_pi_prod_ennreal (fun z : ℤ => (2 : ℝ≥0∞) ^ (-c * |(z : ℝ)|)) d]
  exact ENNReal.pow_ne_top (tsum_int_two_rpow_ne_top hc)

private lemma coeFn_finset_sum_ae {ι : Type*} (u : ι → LpSpace d p) (s : Finset ι) :
    ⇑(∑ i ∈ s, u i) =ᵐ[volume] fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure (Fin d → ℝ))] with x hx
    simp only [Finset.sum_empty, hx, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- The sum of an unconditionally convergent series in `L^p` is bounded almost everywhere by the
sum of the absolute values of its terms (as in (y17), tex:600-603). -/
theorem enorm_le_tsum_of_hasSum {ι : Type*} [Countable ι] [Fact (1 ≤ p)] {u : ι → LpSpace d p}
    {U : LpSpace d p} (h : HasSum u U) : ∀ᵐ x, ‖U x‖ₑ ≤ ∑' i, ‖u i x‖ₑ := by
  obtain ⟨s, hs⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset ι))
  have h1 : Tendsto (fun n => ∑ i ∈ s n, u i) atTop (𝓝 U) := h.comp hs
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h2 : ∀ᵐ x, ∀ n, ⇑(∑ i ∈ s n, u i) x = ∑ i ∈ s n, u i x :=
    ae_all_iff.2 fun n => coeFn_finset_sum_ae u (s n)
  filter_upwards [hae, h2] with x hx1 hx2
  refine le_of_tendsto' ((continuous_eNorm.tendsto _).comp hx1) fun n => ?_
  simp only [Function.comp_apply, hx2]
  calc ‖∑ i ∈ s (φ n), u i x‖ₑ ≤ ∑ i ∈ s (φ n), ‖u i x‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑' i, ‖u i x‖ₑ := sum_le_tsum _

/-- Triangle inequality for countable sums of `ℝ≥0∞`-valued functions in `L^p`, `p ≥ 1`
(tex:611-617). -/
theorem eLpNorm_tsum_le {ι : Type*} [Countable ι] (hp : 1 ≤ p) {X : ι → (Fin d → ℝ) → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable (X i) volume) :
    eLpNorm (fun x => ∑' i, X i x) p volume ≤ ∑' i, eLpNorm (X i) p volume := by
  have hfin : ∀ s : Finset ι, eLpNorm (fun x => ∑ i ∈ s, X i x) p volume ≤
      ∑' i, eLpNorm (X i) p volume := fun s => by
    have h1 : eLpNorm (fun x => ∑ i ∈ s, X i x) p volume ≤ ∑ i ∈ s, eLpNorm (X i) p volume := by
      have e : (fun x => ∑ i ∈ s, X i x) = ∑ i ∈ s, X i := by
        ext x; simp only [Finset.sum_apply]
      rw [e]
      exact eLpNorm_sum_le (f := X) (s := s) (μ := volume) hp
    exact h1.trans (sum_le_tsum s)
  by_cases hpt : p = ⊤
  · subst hpt
    have hae : ∀ᵐ x, ∀ i, X i x ≤ eLpNormEssSup (X i) volume :=
      ae_all_iff.2 fun i => ENNReal.ae_le_essSup (fun x => ‖X i x‖ₑ)
    have hG : AEStronglyMeasurable (fun x => ∑' i, X i x) volume :=
      (AEMeasurable.tsum hX).aestronglyMeasurable
    simp only [eLpNorm_exponent_top hG, fun i => eLpNorm_exponent_top (hX i).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun x hx => ?_)
    exact tsum_le_tsum hx
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpt
    have hp0 : p ≠ 0 := by positivity
    have hG : AEStronglyMeasurable (fun x => ∑' i, X i x) volume :=
      (AEMeasurable.tsum hX).aestronglyMeasurable
    have hsum : ∀ s : Finset ι, AEMeasurable (fun x => ∑ i ∈ s, X i x) volume := fun s =>
      Finset.aemeasurable_fun_sum s fun i _ => hX i
    have hmeas : ∀ s : Finset ι, AEMeasurable (fun x => (∑ i ∈ s, X i x) ^ p.toReal) volume :=
      fun s => (hsum s).pow_const _
    have hdir : Directed (· ≤ ·) (fun s : Finset ι => fun x => (∑ i ∈ s, X i x) ^ p.toReal) := by
      classical
      intro a b
      refine ⟨a ∪ b, fun x => ?_, fun x => ?_⟩ <;>
        exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (by simp)) hq.le
    have hsup : ∀ x, (∑' i, X i x) ^ p.toReal = ⨆ s : Finset ι, (∑ i ∈ s, X i x) ^ p.toReal := by
      intro x
      rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hq]
    have hbd : ∀ s : Finset ι, ∫⁻ x, (∑ i ∈ s, X i x) ^ p.toReal ≤
        (∑' i, eLpNorm (X i) p volume) ^ p.toReal := fun s => by
      have h1 := hfin s
      have h2 : eLpNorm (fun x => ∑ i ∈ s, X i x) p volume =
          (∫⁻ x, (∑ i ∈ s, X i x) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (hsum s).aestronglyMeasurable]
        rfl
      rw [h2] at h1
      have h3 := ENNReal.rpow_le_rpow h1 hq.le
      rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at h3
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hG]
    have h4 : ∫⁻ x, ‖∑' i, X i x‖ₑ ^ p.toReal ≤ (∑' i, eLpNorm (X i) p volume) ^ p.toReal := by
      simp only [eNorm_eq_self, hsup]
      rw [lintegral_iSup_directed hmeas hdir]
      exact iSup_le hbd
    have h5 := ENNReal.rpow_le_rpow h4 (one_div_nonneg.2 hq.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h5

/-- The maximal function `maximalSum Λ u` is almost everywhere measurable (tex:579). -/
theorem aemeasurable_maximalSum [Fact (1 ≤ p)] (Λ : ℕ → (Fin d → ℤ) → ℂ)
    (u : (Fin d → ℤ) → LpSpace d p) : AEMeasurable (maximalSum Λ u) volume :=
  AEMeasurable.iSup fun _ => (Lp.aestronglyMeasurable _).eNorm

/-- Monotonicity of the weak `L^p` quasi-norm under almost everywhere domination. -/
theorem weakLpNorm_mono_ae {X Y : (Fin d → ℝ) → ℝ≥0∞} (p : ℝ≥0∞) (h : ∀ᵐ x, X x ≤ Y x) :
    weakLpNorm X p ≤ weakLpNorm Y p := by
  refine iSup_mono fun t => ?_
  have hm : volume {x | (t : ℝ≥0∞) < X x} ≤ volume {x | (t : ℝ≥0∞) < Y x} := by
    refine measure_mono_ae ?_
    filter_upwards [h] with x hx hxt using lt_of_lt_of_le hxt hx
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hm (by positivity))

/-- Weak `L^p` triangle inequality for a family decaying geometrically in `∑ |h_j|`
(tex:619-624). -/
theorem weakLpNorm_tsum_le (d : ℕ) (hp : 1 ≤ p) (hp' : p < ⊤) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (X : (Fin d → ℤ) → (Fin d → ℝ) → ℝ≥0∞) (M : ℝ≥0∞),
      (∀ h, weakLpNorm (X h) p ≤ M * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|)) →
      weakLpNorm (fun x => ∑' h, X h x) p ≤ C * M := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le one_pos hp)) hp'.ne
  set q := p.toReal with hqdef
  set a : (Fin d → ℤ) → ℝ≥0∞ := fun h => (2 : ℝ≥0∞) ^ (-(c / 2) * ∑ j, |((h j : ℤ) : ℝ)|)
    with ha
  set Z : ℝ≥0∞ := ∑' h, a h with hZdef
  set W : ℝ≥0∞ := ∑' h : Fin d → ℤ,
    (2 : ℝ≥0∞) ^ (-(c * q / 2) * ∑ j, |((h j : ℤ) : ℝ)|) with hWdef
  have hZ : Z ≠ ⊤ := tsum_two_rpow_neg_abs_ne_top d (half_pos hc)
  have hW : W ≠ ⊤ := tsum_two_rpow_neg_abs_ne_top d (c := c * q / 2) (by positivity)
  have ha0 : ∀ h, a h ≠ 0 := fun h => (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have haT : ∀ h, a h ≠ ⊤ := fun h => ENNReal.rpow_ne_top_of_nonneg' (by norm_num) (by norm_num)
  have hZ0 : Z ≠ 0 := fun h0 => ha0 0 (le_antisymm (h0 ▸ le_tsum a 0) bot_le)
  have haa : ∀ h, (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) = a h * a h := fun h => by
    simp only [ha]
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    congr 1; ring
  have haq : ∀ h, a h ^ q = (2 : ℝ≥0∞) ^ (-(c * q / 2) * ∑ j, |((h j : ℤ) : ℝ)|) := fun h => by
    simp only [ha]
    rw [← ENNReal.rpow_mul]
    congr 1; ring
  refine ⟨Z * W ^ (1 / q), ENNReal.mul_ne_top hZ
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hW), ?_⟩
  intro X M hX
  refine iSup_le fun t => ?_
  set w : (Fin d → ℤ) → ℝ≥0∞ := fun h => a h * Z⁻¹ with hw
  have hw1 : ∑' h, w h = 1 := by
    simp only [hw]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel hZ0 hZ
  have hwT : ∀ h, (t : ℝ≥0∞) * w h ≠ ⊤ := fun h =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top (haT h) (ENNReal.inv_ne_top.2 hZ0))
  have key : ∀ h, (t : ℝ≥0∞) ^ q * volume {x | (t : ℝ≥0∞) * w h < X h x} ≤
      (Z * (M * a h)) ^ q := fun h => by
    have h1 := le_trans (le_iSup (fun s : ℝ≥0 => (s : ℝ≥0∞) *
      volume {x | (s : ℝ≥0∞) < X h x} ^ (1 / q)) ((t : ℝ≥0∞) * w h).toNNReal) (hX h)
    rw [ENNReal.coe_toNNReal (hwT h), haa] at h1
    have h2 : a h * (Z⁻¹ * ((t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) * w h < X h x} ^ (1 / q))) ≤
        a h * (M * a h) := by
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (by ring)))
      simp only [hw]; ring
    have h3 := (ENNReal.mul_le_mul_iff_right (ha0 h) (haT h)).1 h2
    have h4 : (t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) * w h < X h x} ^ (1 / q) ≤ Z * (M * a h) := by
      calc (t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) * w h < X h x} ^ (1 / q)
          = Z * (Z⁻¹ * ((t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) * w h < X h x} ^ (1 / q))) := by
            rw [← mul_assoc Z, ENNReal.mul_inv_cancel hZ0 hZ, one_mul]
        _ ≤ Z * (M * a h) := mul_le_mul' le_rfl h3
    have h5 := ENNReal.rpow_le_rpow h4 hq.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at h5
  have hsub : {x | (t : ℝ≥0∞) < ∑' h, X h x} ⊆
      ⋃ h, {x | (t : ℝ≥0∞) * w h < X h x} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon hx
    have : ∑' h, X h x ≤ t := by
      calc ∑' h, X h x ≤ ∑' h, (t : ℝ≥0∞) * w h := tsum_le_tsum hcon
        _ = t := by rw [ENNReal.tsum_mul_left, hw1, mul_one]
    exact absurd hx (not_lt.2 this)
  have hvol : volume {x | (t : ℝ≥0∞) < ∑' h, X h x} ≤
      ∑' h, volume {x | (t : ℝ≥0∞) * w h < X h x} :=
    (measure_mono hsub).trans (measure_iUnion_le _)
  have hsum : (t : ℝ≥0∞) ^ q * volume {x | (t : ℝ≥0∞) < ∑' h, X h x} ≤ Z ^ q * M ^ q * W := by
    calc (t : ℝ≥0∞) ^ q * volume {x | (t : ℝ≥0∞) < ∑' h, X h x}
        ≤ (t : ℝ≥0∞) ^ q * ∑' h, volume {x | (t : ℝ≥0∞) * w h < X h x} :=
          mul_le_mul' le_rfl hvol
      _ = ∑' h, (t : ℝ≥0∞) ^ q * volume {x | (t : ℝ≥0∞) * w h < X h x} :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' h, Z ^ q * M ^ q * a h ^ q := tsum_le_tsum fun h => by
          refine (key h).trans (le_of_eq ?_)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          ring
      _ = Z ^ q * M ^ q * W := by
          rw [ENNReal.tsum_mul_left]
          simp only [haq, hWdef]
  have h6 := ENNReal.rpow_le_rpow hsum (one_div_nonneg.2 hq.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne'] at h6
  simp only [ENNReal.rpow_one] at h6
  calc (t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) < ∑' h, X h x} ^ (1 / q)
      ≤ Z * M * W ^ (1 / q) := h6
    _ = Z * W ^ (1 / q) * M := by ring

end FourierHaarMultipliers
