-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsMartingaleDifference
public import FourierHaarMultipliers.MartingaleDifference
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Doob's maximal inequality for martingale differences

Doob's `L^p` inequality for the maximal partial sum of a finite sum of martingale differences
(Blueprint Phase 6, Section 1; it replaces the maximal-function input of tex:1053-1059 and
tex:1127-1128). The proof sums the weak type bound, from Lemma J, over the first index at which
the partial sum exceeds a level, integrates over the level with the layer cake formula, and
applies Hölder's inequality; finiteness comes from Lemma J applied with the exponent `p`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

private lemma lintegral_rpow_le_of_weak {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hF : AEMeasurable F μ) (hF0 : ∀ x, 0 ≤ F x) {φ : α → ℝ≥0∞}
    (hφ : AEMeasurable φ μ) {p : ℝ} (hp : 1 < p)
    (hW : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {x | t < F x} ≤ ∫⁻ x in {x | t < F x}, φ x ∂μ) :
    ∫⁻ x, ENNReal.ofReal (F x ^ p) ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, φ x * ENNReal.ofReal (F x ^ (p - 1)) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hFnn : 0 ≤ᵐ[μ] F := Eventually.of_forall hF0
  set ν : Measure α := μ.withDensity φ with hν
  have hFν : AEMeasurable F ν := hF.mono_ac (withDensity_absolutelyContinuous μ φ)
  have hgi : ∀ t > 0, IntervalIntegrable (fun t : ℝ => t ^ (p - 2)) volume 0 t := by
    intro t _
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hgnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ t ^ (p - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (le_of_lt ht) _
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul ν (Eventually.of_forall hF0)
    hFν hgi hgnn
  have hinner : ∀ x, ∫ t in (0 : ℝ)..F x, t ^ (p - 2) = F x ^ (p - 1) / (p - 1) := by
    intro x
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 2))]
    have : p - 2 + 1 = p - 1 := by ring
    rw [this, Real.zero_rpow hp1.ne', sub_zero]
  simp only [hinner] at hlc
  have hnm : ∀ t : ℝ, NullMeasurableSet {x | t < F x} μ := fun t =>
    hF.nullMeasurable measurableSet_Ioi
  have hνt : ∀ t : ℝ, ν {x | t < F x} = ∫⁻ x in {x | t < F x}, φ x ∂μ := fun t =>
    withDensity_apply₀ φ (hnm t)
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hFnn hF hp0]
  have hstep : ∫⁻ t in Ioi (0 : ℝ), μ {a | t < F a} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ν {a | t < F a} * ENNReal.ofReal (t ^ (p - 2)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have e : ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul ht0.le]
      congr 1
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht0, Real.rpow_one]
    rw [e, hνt, ← mul_assoc, mul_comm (μ _)]
    exact mul_le_mul_left (hW t ht0) _
  rw [← hlc] at hstep
  refine (mul_le_mul' le_rfl hstep).trans ?_
  have hGm : AEMeasurable (fun x => ENNReal.ofReal (F x ^ (p - 1) / (p - 1))) μ :=
    ((hF.pow_const _).div_const _).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hφ hGm]
  have e2 : ∀ x, (φ * fun x => ENNReal.ofReal (F x ^ (p - 1) / (p - 1))) x =
      ENNReal.ofReal (1 / (p - 1)) * (φ x * ENNReal.ofReal (F x ^ (p - 1))) := by
    intro x
    simp only [Pi.mul_apply]
    rw [div_eq_mul_inv, mul_comm (F x ^ (p - 1)), ENNReal.ofReal_mul (inv_nonneg.2 hp1.le),
      one_div]
    ring
  simp only [e2]
  have hm2 : AEMeasurable (fun a => φ a * ENNReal.ofReal (F a ^ (p - 1))) μ :=
    hφ.mul ((hF.pow_const _).ennreal_ofReal)
  rw [lintegral_const_mul'' _ hm2, ← mul_assoc,
    ← ENNReal.ofReal_mul hp0.le, mul_one_div]


section Doob

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ℱ : Filtration ℤ m} {g : ℤ → Ω → E}

/-- Partial sums of a martingale difference sequence over indices `≤ b` are `ℱ_b`-measurable. -/
private lemma aesm_sum (hg : IsMartingaleDifference ℱ μ g) {b : ℤ} (t : Finset ℤ)
    (ht : ∀ n ∈ t, n ≤ b) : AEStronglyMeasurable[ℱ b] (fun x => ∑ n ∈ t, g n x) μ := by
  induction t using Finset.cons_induction with
  | empty => simpa using aestronglyMeasurable_const
  | cons a t ha ih =>
    simp only [Finset.sum_cons]
    exact (hg.aestronglyMeasurable (ht a (Finset.mem_cons_self a t))).add
      (ih fun i hi => ht i (Finset.mem_cons_of_mem hi))

/-- The tail `∑_{n > b} g_n` has integral zero over finite-measure sets of `ℱ_b`. -/
private lemma tail_integral (hg : IsMartingaleDifference ℱ μ g) {b : ℤ} (t : Finset ℤ)
    (ht : ∀ n ∈ t, b < n) {A : Set Ω} (hA : MeasurableSet[ℱ b] A) (hμA : μ A < ⊤) :
    IntegrableOn (fun x => ∑ n ∈ t, g n x) A μ ∧ ∫ x in A, ∑ n ∈ t, g n x ∂μ = 0 := by
  have h : ∀ n ∈ t, IntegrableOn (g n) A μ ∧ ∫ x in A, g n x ∂μ = 0 := fun n hn =>
    (hg n).2 A (ℱ.mono (by have := ht n hn; omega) A hA) hμA
  exact ⟨integrable_finsetSum _ fun n hn => (h n hn).1,
    by rw [integral_finsetSum _ fun n hn => (h n hn).1]
       exact Finset.sum_eq_zero fun n hn => (h n hn).2⟩

/-- Lemma J for partial sums: `∫ w ‖M_b‖^r ≤ ∫ w ‖M‖^r` for `ℱ_b`-measurable `w`. -/
private lemma partial_le [CompleteSpace E] {p : ℝ} (hp0 : 0 < p)
    (hg : IsMartingaleDifference ℱ μ g) (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤)
    (s : Finset ℤ) (b : ℤ) {w : Ω → ℝ≥0∞}
    (hw : AEMeasurable[ℱ b] w (μ.trim (ℱ.le b))) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ x, w x * ‖∑ n ∈ s with n ≤ b, g n x‖ₑ ^ r ∂μ ≤ ∫⁻ x, w x * ‖∑ n ∈ s, g n x‖ₑ ^ r ∂μ := by
  have hsum : ∀ x, ∑ n ∈ s, g n x = (∑ n ∈ s with n ≤ b, g n x) + ∑ n ∈ s with ¬ n ≤ b, g n x :=
    fun x => (Finset.sum_filter_add_sum_filter_not s (fun n => n ≤ b) fun n => g n x).symm
  have hgm : ∀ t : Finset ℤ, AEStronglyMeasurable (fun x => ∑ n ∈ t, g n x) μ := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simpa using aestronglyMeasurable_const
    | cons a t ha ih =>
      simp only [Finset.sum_cons]
      exact ((hg a).1.mono (ℱ.le a)).add ih
  have := lintegral_mul_enorm_rpow_le_add (ℱ.le b) (aesm_sum hg (s.filter fun n => n ≤ b)
    fun n hn => (Finset.mem_filter.1 hn).2)
    (hg.hasSigmaFiniteSupport hp0 hfin (s := s.filter fun n => n ≤ b)
      (fun n hn => (Finset.mem_filter.1 hn).2) fun x hx => Finset.sum_eq_zero hx) (hgm _)
    (fun A hA hμA => tail_integral hg (s.filter fun n => ¬ n ≤ b)
      (fun n hn => not_le.1 (Finset.mem_filter.1 hn).2) hA hμA) hw hr
  simpa only [← hsum] using this

private lemma doob_aux [CompleteSpace E] {p : ℝ} (hp : 1 < p)
    (hg : IsMartingaleDifference ℱ μ g) (hfin : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) (s : Finset ℤ) :
    ∫⁻ x, (⨆ b : ℤ, ‖∑ n ∈ s with n ≤ b, g n x‖ₑ) ^ p ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ := by
  classical
  have hp0 : 0 < p := by linarith
  have hMs : ∀ b, AEStronglyMeasurable[ℱ b] (fun x => ∑ n ∈ s with n ≤ b, g n x) μ :=
    fun b => aesm_sum hg _ fun n hn => (Finset.mem_filter.1 hn).2
  set N : ℤ → Ω → E := fun b => (hMs b).mk _ with hN
  have hNsm : ∀ b, StronglyMeasurable[ℱ b] (N b) := fun b => (hMs b).stronglyMeasurable_mk
  have hNae : ∀ b, (fun x => ∑ n ∈ s with n ≤ b, g n x) =ᵐ[μ] N b := fun b => (hMs b).ae_eq_mk
  have hNsm' : ∀ b, StronglyMeasurable (N b) := fun b => (hNsm b).mono (ℱ.le b)
  set Mstar : Ω → ℝ≥0∞ := fun x => s.sup fun b => ‖N b x‖ₑ with hMstar
  have hMstar_meas : Measurable Mstar := by
    have key : ∀ t : Finset ℤ, Measurable fun x => t.sup fun b => ‖N b x‖ₑ := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        simp only [Finset.sup_cons]
        exact (hNsm' a).eNorm.sup ih
    exact key s
  have hMstar_lt : ∀ x, Mstar x < ⊤ := by
    intro x
    exact (Finset.sup_lt_iff (by simp)).2 fun b _ => eNorm_lt_top
  -- step 1
  have hstep1 : ∀ᵐ x ∂μ, (⨆ b : ℤ, ‖∑ n ∈ s with n ≤ b, g n x‖ₑ) ≤ Mstar x := by
    have h1 : ∀ᵐ x ∂μ, ∀ b ∈ s, ∑ n ∈ s with n ≤ b, g n x = N b x := by
      rw [Filter.eventually_all_finset]
      exact fun b _ => hNae b
    filter_upwards [h1] with x hx
    refine iSup_le fun b => ?_
    by_cases h : (s.filter fun n => n ≤ b).Nonempty
    · set b' := (s.filter fun n => n ≤ b).max' h with hb'
      have hb'mem : b' ∈ s.filter fun n => n ≤ b := Finset.max'_mem _ h
      have heq : (s.filter fun n => n ≤ b') = s.filter fun n => n ≤ b := by
        ext n
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hn, hnb⟩
          exact ⟨hn, hnb.trans (Finset.mem_filter.1 hb'mem).2⟩
        · intro hn
          exact ⟨hn.1, Finset.le_max' _ n (Finset.mem_filter.2 hn)⟩
      calc ‖∑ n ∈ s with n ≤ b, g n x‖ₑ = ‖∑ n ∈ s with n ≤ b', g n x‖ₑ := by rw [heq]
        _ = ‖N b' x‖ₑ := by rw [hx b' (Finset.mem_filter.1 hb'mem).1]
        _ ≤ Mstar x := Finset.le_sup (f := fun b => ‖N b x‖ₑ) (Finset.mem_filter.1 hb'mem).1
    · rw [Finset.not_nonempty_iff_eq_empty.1 h]
      simp
  have hI_le : ∫⁻ x, (⨆ b : ℤ, ‖∑ n ∈ s with n ≤ b, g n x‖ₑ) ^ p ∂μ ≤ ∫⁻ x, Mstar x ^ p ∂μ :=
    lintegral_mono_ae (hstep1.mono fun x hx => ENNReal.rpow_le_rpow hx hp0.le)
  refine hI_le.trans ?_
  have hp1 : 0 < p - 1 := by linarith
  have hMsum : AEStronglyMeasurable (fun x => ∑ n ∈ s, g n x) μ := by
    have : ∀ t : Finset ℤ, AEStronglyMeasurable (fun x => ∑ n ∈ t, g n x) μ := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using aestronglyMeasurable_const
      | cons a t ha ih =>
        simp only [Finset.sum_cons]
        exact ((hg a).1.mono (ℱ.le a)).add ih
    exact this s
  set K := ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ with hK
  set c : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1)) with hc
  have hcpos : 0 < c := by
    rw [hc]; exact ENNReal.ofReal_pos.2 (div_pos hp0 hp1)
  have hcp0 : c ^ p ≠ 0 := (ENNReal.rpow_pos hcpos ENNReal.ofReal_ne_top).ne'
  by_cases hKtop : K = ⊤
  · rw [hKtop, ENNReal.mul_top hcp0]; exact le_top
  set I := ∫⁻ x, Mstar x ^ p ∂μ with hI
  have hpt : ∀ x, Mstar x ^ p ≤ ∑ b ∈ s, ‖N b x‖ₑ ^ p := by
    intro x
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hMstar, hs, ENNReal.zero_rpow_of_pos hp0]
    · obtain ⟨b0, hb0, hb0eq⟩ := Finset.exists_mem_eq_sup s hs (fun b => ‖N b x‖ₑ)
      change (s.sup fun b => ‖N b x‖ₑ) ^ p ≤ _
      rw [hb0eq]
      exact Finset.single_le_sum (f := fun b => ‖N b x‖ₑ ^ p) (fun _ _ => zero_le) hb0
  have hterm : ∀ b ∈ s, ∫⁻ x, ‖N b x‖ₑ ^ p ∂μ ≤ K := by
    intro b _
    have := partial_le hp0 hg hfin s b (w := fun _ => 1) measurable_const.aemeasurable hp.le
    simp only [one_mul] at this
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) this
    filter_upwards [hNae b] with x hx
    rw [← hx]
  have hIle : I ≤ s.card * K := by
    calc I ≤ ∫⁻ x, ∑ b ∈ s, ‖N b x‖ₑ ^ p ∂μ := lintegral_mono hpt
      _ = ∑ b ∈ s, ∫⁻ x, ‖N b x‖ₑ ^ p ∂μ :=
          lintegral_finsetSum' _ fun b _ => ((hNsm' b).eNorm.pow_const p).aemeasurable
      _ ≤ ∑ b ∈ s, K := Finset.sum_le_sum hterm
      _ = s.card * K := by simp
  have hItop : I ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hKtop) hIle
  have hW : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {x | t < (Mstar x).toReal} ≤
      ∫⁻ x in {x | t < (Mstar x).toReal}, ‖∑ n ∈ s, g n x‖ₑ ∂μ := by
    intro t ht
    set Aset : ℤ → Set Ω := fun b =>
      {x | t < ‖N b x‖} ∩ ⋂ c ∈ s.filter (fun c => c < b), {x | ‖N c x‖ ≤ t} with hAset
    have hAmeas : ∀ b, MeasurableSet[ℱ b] (Aset b) := by
      intro b
      refine (measurableSet_lt measurable_const (hNsm b).norm.measurable).inter
        (Finset.measurableSet_biInter _ fun c hc => ?_)
      exact measurableSet_le ((hNsm c).mono (ℱ.mono (Finset.mem_filter.1 hc).2.le)).norm.measurable
        measurable_const
    have hAmeas' : ∀ b, MeasurableSet (Aset b) := fun b => ℱ.le b _ (hAmeas b)
    have hS : {x | t < (Mstar x).toReal} = ⋃ b ∈ s, Aset b := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        have hne : s.Nonempty := by
          rcases s.eq_empty_or_nonempty with hs | hs
          · exfalso
            simp [hMstar, hs] at hx
            linarith
          · exact hs
        obtain ⟨b0, hb0, hb0eq⟩ := Finset.exists_mem_eq_sup s hne (fun b => ‖N b x‖ₑ)
        have hT : (s.filter fun b => t < ‖N b x‖).Nonempty := by
          refine ⟨b0, Finset.mem_filter.2 ⟨hb0, ?_⟩⟩
          have : Mstar x = ‖N b0 x‖ₑ := hb0eq
          rw [this, toReal_eNorm] at hx
          exact hx
        set b1 := (s.filter fun b => t < ‖N b x‖).min' hT with hb1
        have hb1mem := Finset.mem_filter.1 (Finset.min'_mem _ hT)
        refine ⟨b1, hb1mem.1, hb1mem.2, ?_⟩
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro c hc
        by_contra hcon
        have hcT : c ∈ s.filter fun b => t < ‖N b x‖ :=
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, not_le.1 hcon⟩
        have := Finset.min'_le _ c hcT
        have := (Finset.mem_filter.1 hc).2
        omega
      · rintro ⟨b, hb, hx1, _⟩
        have h1 : ‖N b x‖ₑ ≤ Mstar x := Finset.le_sup (f := fun b => ‖N b x‖ₑ) hb
        have := ENNReal.toReal_mono (hMstar_lt x).ne h1
        rw [toReal_eNorm] at this
        exact lt_of_lt_of_le hx1 this
    have hdisj : (↑s : Set ℤ).PairwiseDisjoint Aset := by
      intro b hb b' hb' hbb'
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      rcases lt_or_gt_of_ne hbb' with h | h
      · have h2 : ‖N b x‖ ≤ t := Set.mem_iInter₂.1 hx'.2 b (Finset.mem_filter.2 ⟨hb, h⟩)
        exact absurd (show t < ‖N b x‖ from hx.1) (not_lt.2 h2)
      · have h2 : ‖N b' x‖ ≤ t := Set.mem_iInter₂.1 hx.2 b' (Finset.mem_filter.2 ⟨hb', h⟩)
        exact absurd (show t < ‖N b' x‖ from hx'.1) (not_lt.2 h2)
    have hper : ∀ b ∈ s, ENNReal.ofReal t * μ (Aset b) ≤ ∫⁻ x in Aset b, ‖∑ n ∈ s, g n x‖ₑ ∂μ := by
      intro b _
      have h1 : ENNReal.ofReal t * μ (Aset b) = ∫⁻ _ in Aset b, ENNReal.ofReal t ∂μ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      have hw : Measurable[ℱ b] ((Aset b).indicator fun _ => (1 : ℝ≥0∞)) :=
        Measurable.indicator measurable_const (hAmeas b)
      have hJ := partial_le hp0 hg hfin s b (w := (Aset b).indicator fun _ => 1) hw.aemeasurable
        (le_refl (1 : ℝ))
      have conv : ∀ f : Ω → ℝ≥0∞,
          ∫⁻ x, ((Aset b).indicator (fun _ => (1 : ℝ≥0∞)) x) * f x ∂μ = ∫⁻ x in Aset b, f x ∂μ := by
        intro f
        rw [← lintegral_indicator (hAmeas' b)]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ Aset b <;> simp [hx]
      simp only [ENNReal.rpow_one] at hJ
      rw [conv, conv] at hJ
      rw [h1]
      refine le_trans ?_ hJ
      calc ∫⁻ _ in Aset b, ENNReal.ofReal t ∂μ ≤ ∫⁻ x in Aset b, ‖N b x‖ₑ ∂μ := by
            refine setLIntegral_mono' (hAmeas' b) fun x hx => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hx.1.le
        _ = ∫⁻ x in Aset b, ‖∑ n ∈ s with n ≤ b, g n x‖ₑ ∂μ := by
            refine lintegral_congr_ae (ae_restrict_of_ae ?_)
            filter_upwards [hNae b] with x hx
            rw [← hx]
    rw [hS, measure_biUnion_finset hdisj fun b _ => hAmeas' b,
      lintegral_biUnion_finset hdisj (fun b _ => hAmeas' b), Finset.mul_sum]
    exact Finset.sum_le_sum hper
  have hφ : AEMeasurable (fun x => ‖∑ n ∈ s, g n x‖ₑ) μ := hMsum.eNorm
  have hLC := lintegral_rpow_le_of_weak hMstar_meas.ennreal_toReal.aemeasurable
    (fun x => ENNReal.toReal_nonneg) hφ hp hW
  have hconv : ∀ x (q : ℝ), 0 ≤ q → ENNReal.ofReal ((Mstar x).toReal ^ q) = Mstar x ^ q := by
    intro x q hq
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq,
      ENNReal.ofReal_toReal (hMstar_lt x).ne]
  rw [lintegral_congr fun x => hconv x p hp0.le] at hLC
  simp only [hconv _ _ hp1.le] at hLC
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hp)
    hφ (g := fun x => Mstar x ^ (p - 1)) (hMstar_meas.pow_const _).aemeasurable
  have hqp : (p - 1) * Real.conjExponent p = p := by
    unfold Real.conjExponent; field_simp
  simp only [Pi.mul_apply] at hH
  have hg1 : ∀ x, (Mstar x ^ (p - 1)) ^ Real.conjExponent p = Mstar x ^ p := by
    intro x
    rw [← ENNReal.rpow_mul, hqp]
  simp only [hg1] at hH
  have hq : 1 / p + 1 / Real.conjExponent p = 1 := by
    rw [one_div, one_div]; exact (Real.HolderConjugate.conjExponent hp).inv_add_inv_eq_one
  have hmain : I ≤ c * (K ^ (1 / p) * I ^ (1 / Real.conjExponent p)) :=
    hLC.trans (mul_le_mul' le_rfl hH)
  by_cases hI0 : I = 0
  · rw [hI0]; exact zero_le
  have e : I = I ^ (1 / p) * I ^ (1 / Real.conjExponent p) := by
    rw [← ENNReal.rpow_add _ _ hI0 hItop, hq, ENNReal.rpow_one]
  have hqpos : 0 < Real.conjExponent p := div_pos hp0 hp1
  have hq0 : I ^ (1 / Real.conjExponent p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hItop).ne'
  have hqtop : I ^ (1 / Real.conjExponent p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hItop
  have h2 : I ^ (1 / p) ≤ c * K ^ (1 / p) := by
    have h3 : I ^ (1 / p) * I ^ (1 / Real.conjExponent p) ≤
        (c * K ^ (1 / p)) * I ^ (1 / Real.conjExponent p) := by
      rw [← e]
      calc I ≤ c * (K ^ (1 / p) * I ^ (1 / Real.conjExponent p)) := hmain
        _ = (c * K ^ (1 / p)) * I ^ (1 / Real.conjExponent p) := by ring
    exact (ENNReal.mul_le_mul_iff_left hq0 hqtop).1 h3
  calc I = (I ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (c * K ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h2 hp0.le
    _ = c ^ p * K := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

end Doob


/-- Doob's inequality in `L^p`, `1 < p < ∞`, for finite sums of martingale differences
in `L^p` (Blueprint Phase 6, Section 1). -/
theorem exists_lintegral_iSup_partialSum_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℤ m} {g : ℤ → Ω → E},
      IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
        ∫⁻ x, (⨆ b : ℤ, ‖∑ n ∈ s with n ≤ b, g n x‖ₑ) ^ p ∂μ ≤
          C * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  refine ⟨(ENNReal.ofReal (p / (p - 1)) ^ p).toNNReal, ?_⟩
  intro Ω E m μ _ _ _ ℱ g hg hfin s
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
  exact doob_aux hp hg hfin s

end FourierHaarMultipliers
