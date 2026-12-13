-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.LpSpace
public import FourierHaarMultipliers.Frozen.SquareFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# General facts on the square function and `L^p(ℝ^d)` norms

Source: tex:503-506 (the square function `(∑_𝐧 |F_𝐧|²)^{1/2}` of a sequence on `ℝ^d`) and the
`L^p(ℝ^d)` norms of tex:499, used in the proofs of Section 3 (tex:536-667). Pure measure theory,
independent of the Haar system.

* `aemeasurable_squareFunction`, `squareFunction_comp_add`, `eLpNorm_squareFunction_mono`:
  measurability, translation of the index, monotonicity.
* `eLpNorm_squareFunction_le_of_finset`, `lintegral_finset_sq_eq`,
  `tendsto_eLpNorm_squareFunction_tail`: the finite partial square functions determine the norm
  (monotone convergence) and the tails tend to zero (dominated convergence).
* `eLpNorm_squareFunction_le_tsum`: Minkowski's inequality in `L^p(ℓ²)` for countable sums.
* `enorm_sum_integral_mul_le`, `enorm_le_of_forall_integral_mul_le`: the Cauchy-Schwarz/Hölder
  pairing and the converse of Hölder's inequality.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private lemma eLpNorm_rpow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm h p μ ^ p.toReal = ∫⁻ x, h x ^ p.toReal ∂μ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hh.aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
  simp only [eNorm_eq_self]

private lemma eLpNorm_eq_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm h p μ = (∫⁻ x, h x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hh.aestronglyMeasurable]
  simp only [eNorm_eq_self]

private lemma lintegral_rpow_tsum_eq_iSup {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    [Countable κ] {h : κ → α → ℝ≥0∞} (hh : ∀ k, AEMeasurable (h k) μ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, (∑' k, h k x) ^ q ∂μ = ⨆ E : Finset κ, ∫⁻ x, (∑ k ∈ E, h k x) ^ q ∂μ := by
  have key : ∀ x, (∑' k, h k x) ^ q = ⨆ E : Finset κ, (∑ k ∈ E, h k x) ^ q := by
    intro x
    rw [tsum_eq_iSup_sum]
    exact (ENNReal.orderIsoRpow q hq).map_iSup (fun E : Finset κ => ∑ k ∈ E, h k x)
  simp only [key]
  refine lintegral_iSup_directed (fun E => ?_) ?_
  · exact (Finset.aemeasurable_fun_sum E fun k _ => hh k).pow_const q
  · refine Monotone.directed_le fun E E' hE x => ?_
    exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset hE) hq.le


variable {p p' : ℝ≥0∞}

private lemma sq_aemeasurable {F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (n : Fin d → ℤ) :
    AEMeasurable (fun x => ‖F n x‖ₑ ^ (2 : ℝ)) volume :=
  (hF n).eNorm.pow_const _

/-- The square function of a sequence of a.e. strongly measurable functions is a.e. measurable
(tex:503-506). -/
theorem aemeasurable_squareFunction {F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) : AEMeasurable (squareFunction F) volume :=
  (AEMeasurable.tsum fun n => sq_aemeasurable hF n).pow_const _

/-- The square function is invariant under a translation of the index (tex:503-506). -/
theorem squareFunction_comp_add (F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) :
    squareFunction (fun n => F (n + h)) = squareFunction F := by
  funext x
  unfold squareFunction
  congr 1
  exact (Equiv.addRight h).tsum_eq (fun n => ‖F n x‖ₑ ^ (2 : ℝ))

/-- Monotonicity of the `L^p` norm of the square function in the pointwise moduli
(tex:503-506). -/
theorem eLpNorm_squareFunction_mono {F G : (Fin d → ℤ) → (Fin d → ℝ) → ℂ} (p : ℝ≥0∞)
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (h : ∀ n, ∀ᵐ x, ‖F n x‖ₑ ≤ ‖G n x‖ₑ) :
    eLpNorm (squareFunction F) p volume ≤ eLpNorm (squareFunction G) p volume := by
  have hae : ∀ᵐ x, ∀ n, ‖F n x‖ₑ ≤ ‖G n x‖ₑ := ae_all_iff.2 h
  refine eLpNorm_mono_eNorm_ae (aemeasurable_squareFunction hF).aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  simp only [eNorm_eq_self]
  unfold squareFunction
  exact ENNReal.rpow_le_rpow (tsum_le_tsum fun n =>
    ENNReal.rpow_le_rpow (hx n) (by norm_num)) (by norm_num)

private lemma eLpNorm_squareFunction_rpow {F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (hp : 1 ≤ p) (hp' : p < ⊤) :
    eLpNorm (squareFunction F) p volume ^ p.toReal =
      ∫⁻ x, (∑' n, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_rpow_eq (aemeasurable_squareFunction hF) hp0 hp'.ne]
  refine lintegral_congr fun x => ?_
  unfold squareFunction
  rw [← ENNReal.rpow_mul]
  congr 1
  ring

/-- The finite partial square functions determine the norm of the square function (tex:503-506). -/
theorem eLpNorm_squareFunction_le_of_finset (hp : 1 ≤ p) (hp' : p < ⊤)
    {F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ} (hF : ∀ n, AEStronglyMeasurable (F n) volume) {B : ℝ≥0∞}
    (h : ∀ E : Finset (Fin d → ℤ),
      ∫⁻ x, (∑ n ∈ E, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) ≤ B ^ p.toReal) :
    eLpNorm (squareFunction F) p volume ≤ B := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  have hq : 0 < p.toReal / 2 := by positivity
  have h2 : eLpNorm (squareFunction F) p volume ^ p.toReal ≤ B ^ p.toReal := by
    rw [eLpNorm_squareFunction_rpow hF hp hp',
      lintegral_rpow_tsum_eq_iSup (fun n => sq_aemeasurable hF n) hq]
    exact iSup_le h
  exact (ENNReal.rpow_le_rpow_iff hpr).1 h2

private lemma tsum_ite_enorm_sq (F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ) (E : Finset (Fin d → ℤ))
    (x : Fin d → ℝ) :
    ∑' n, ‖(if n ∈ E then F n else 0) x‖ₑ ^ (2 : ℝ) = ∑ n ∈ E, ‖F n x‖ₑ ^ (2 : ℝ) := by
  rw [tsum_eq_sum (s := E)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hn, ite_true]
  · intro n hn
    simp only [hn, ite_false, Pi.zero_apply, eNorm_zero]
    exact ENNReal.zero_rpow_of_pos (by norm_num)

private lemma aestronglyMeasurable_ite {F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (E : Finset (Fin d → ℤ)) (n : Fin d → ℤ) :
    AEStronglyMeasurable (if n ∈ E then F n else 0) volume := by
  split_ifs
  · exact hF n
  · exact aestronglyMeasurable_zero

/-- The `L^p` norm of the square function of a finite subfamily, in integral form (tex:503-506). -/
theorem lintegral_finset_sq_eq (hp : 1 ≤ p) (hp' : p < ⊤) {F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (E : Finset (Fin d → ℤ)) :
    ∫⁻ x, (∑ n ∈ E, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) =
      eLpNorm (squareFunction fun n => if n ∈ E then F n else 0) p volume ^ p.toReal := by
  rw [eLpNorm_squareFunction_rpow (aestronglyMeasurable_ite hF E) hp hp']
  exact lintegral_congr fun x => by rw [tsum_ite_enorm_sq]


private lemma tsum_ite_zero_enorm_sq (F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ)
    (E : Finset (Fin d → ℤ)) (x : Fin d → ℝ) :
    ∑' n, ‖(if n ∈ E then 0 else F n) x‖ₑ ^ (2 : ℝ) =
      ∑' b : {n // n ∉ E}, ‖F b x‖ₑ ^ (2 : ℝ) := by
  have h1 : ∑' b : {n // n ∉ E}, ‖F b x‖ₑ ^ (2 : ℝ) =
      ∑' n, ((↑E : Set (Fin d → ℤ))ᶜ).indicator (fun n => ‖F n x‖ₑ ^ (2 : ℝ)) n :=
    tsum_subtype ((↑E : Set (Fin d → ℤ))ᶜ) (fun n => ‖F n x‖ₑ ^ (2 : ℝ))
  rw [h1]
  refine tsum_congr fun n => ?_
  by_cases hn : n ∈ E
  · simp only [hn, ite_true, Pi.zero_apply, eNorm_zero, Set.indicator_apply,
      Set.mem_compl_iff, Finset.mem_coe, not_true_eq_false, ite_false]
    exact ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)
  · simp [hn]

/-- If the square function lies in `L^p`, `1 ≤ p < ∞`, the `L^p` norms of the square functions of
the tails tend to `0` along the finite subsets of the index set (tex:503-506). -/
theorem tendsto_eLpNorm_squareFunction_tail (hp : 1 ≤ p) (hp' : p < ⊤)
    {F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ} (hF : ∀ n, AEStronglyMeasurable (F n) volume)
    (h : eLpNorm (squareFunction F) p volume ≠ ⊤) :
    Tendsto (fun E : Finset (Fin d → ℤ) =>
      eLpNorm (squareFunction fun n => if n ∈ E then 0 else F n) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  have hq : 0 < p.toReal / 2 := by positivity
  have hFE : ∀ E : Finset (Fin d → ℤ), ∀ n,
      AEStronglyMeasurable (if n ∈ E then 0 else F n) volume :=
    fun E n => by
      split_ifs
      · exact aestronglyMeasurable_zero
      · exact hF n
  have hS : AEMeasurable (fun x => ∑' n, ‖F n x‖ₑ ^ (2 : ℝ)) volume :=
    AEMeasurable.tsum fun n => sq_aemeasurable hF n
  have hfin : ∫⁻ x, (∑' n, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) ≠ ⊤ := by
    rw [← eLpNorm_squareFunction_rpow hF hp hp']
    exact ENNReal.rpow_ne_top_of_nonneg hpr.le h
  have hlim : Tendsto (fun E : Finset (Fin d → ℤ) =>
      ∫⁻ x, (∑' n, ‖(if n ∈ E then 0 else F n) x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2)) atTop (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := (volume : Measure (Fin d → ℝ))) (l := (atTop : Filter (Finset (Fin d → ℤ))))
      (F := fun (E : Finset (Fin d → ℤ)) x =>
        (∑' n, ‖(if n ∈ E then 0 else F n) x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2))
      (f := fun _ => 0)
      (fun x => (∑' n, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2))
      (Eventually.of_forall fun E =>
        (AEMeasurable.tsum fun n => sq_aemeasurable (hFE E) n).pow_const _)
      (Eventually.of_forall fun E => Eventually.of_forall fun x => by
        refine ENNReal.rpow_le_rpow (tsum_le_tsum fun n => ?_) hq.le
        by_cases hn : n ∈ E
        · simp only [hn, ite_true, Pi.zero_apply, eNorm_zero]
          exact (ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)).le.trans bot_le
        · simp only [hn, ite_false, le_refl])
      hfin ?_
    · simpa using this
    · have hlt : ∀ᵐ x, (∑' n, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) < ⊤ :=
        ae_lt_top' (hS.pow_const _) hfin
      filter_upwards [hlt] with x hx
      have hx' : ∑' n, ‖F n x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
        intro h0
        rw [h0, ENNReal.top_rpow_of_pos hq] at hx
        exact lt_irrefl _ hx
      have h1 := ENNReal.tendsto_tsum_compl_atTop_zero hx'
      have h2 : Tendsto (fun E : Finset (Fin d → ℤ) =>
          ∑' n, ‖(if n ∈ E then 0 else F n) x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
        simpa only [tsum_ite_zero_enorm_sq] using h1
      have h3 := ((ENNReal.continuous_rpow_const (y := p.toReal / 2)).tendsto 0).comp h2
      rw [ENNReal.zero_rpow_of_pos hq] at h3
      exact h3
  have hE : ∀ E : Finset (Fin d → ℤ),
      eLpNorm (squareFunction fun n => if n ∈ E then 0 else F n) p volume =
        (∫⁻ x, (∑' n, ‖(if n ∈ E then 0 else F n) x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2)) ^
          (1 / p.toReal) := by
    intro E
    rw [← eLpNorm_squareFunction_rpow (hFE E) hp hp', ← ENNReal.rpow_mul,
      mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
  simp only [hE]
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hpr)] at h3
  exact h3


private lemma eLpNorm_tsum_le_tsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι]
    (hp : 1 ≤ p) {f : ι → α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) :
    eLpNorm (fun x => ∑' i, f i x) p μ ≤ ∑' i, eLpNorm (f i) p μ := by
  have hg : AEMeasurable (fun x => ∑' i, f i x) μ := AEMeasurable.tsum hf
  by_cases hpt : p = ⊤
  · subst hpt
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hall : ∀ᵐ x ∂μ, ∀ i, ‖f i x‖ₑ ≤ eLpNormEssSup (f i) μ :=
      ae_all_iff.2 fun i => ae_le_eLpNormEssSup
    filter_upwards [hall] with x hx
    simp only [eNorm_eq_self] at hx ⊢
    refine (tsum_le_tsum fun i => hx i).trans (le_of_eq ?_)
    exact tsum_congr fun i => (eLpNorm_exponent_top (hf i).aestronglyMeasurable).symm
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hfE : ∀ E : Finset ι, AEMeasurable (fun x => ∑ i ∈ E, f i x) μ := fun E =>
      Finset.aemeasurable_fun_sum E fun i _ => hf i
    have h2 : eLpNorm (fun x => ∑' i, f i x) p μ ^ p.toReal ≤
        (∑' i, eLpNorm (f i) p μ) ^ p.toReal := by
      rw [eLpNorm_rpow_eq hg hp0 hpt, lintegral_rpow_tsum_eq_iSup hf hpr]
      refine iSup_le fun E => ?_
      rw [← eLpNorm_rpow_eq (hfE E) hp0 hpt]
      refine ENNReal.rpow_le_rpow ?_ hpr.le
      have h3 : eLpNorm (fun x => ∑ i ∈ E, f i x) p μ ≤ ∑ i ∈ E, eLpNorm (f i) p μ := by
        have := eLpNorm_sum_le (μ := μ) (p := p) (f := f) (s := E) hp
        simpa only [Finset.sum_fn] using this
      exact h3.trans (sum_le_tsum E)
    exact (ENNReal.rpow_le_rpow_iff hpr).1 h2


private lemma eLpNorm_two_count (a : (Fin d → ℤ) → ℝ≥0∞) :
    eLpNorm a 2 (Measure.count : Measure (Fin d → ℤ)) = (∑' n, a n ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_of_countable a).aemeasurable.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  rw [lintegral_count]

private lemma tsum_sq_rpow_le {ι : Type*} [Countable ι] (a : ι → (Fin d → ℤ) → ℝ≥0∞) :
    (∑' n, (∑' i, a i n) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ∑' i, (∑' n, a i n ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := eLpNorm_tsum_le_tsum (μ := (Measure.count : Measure (Fin d → ℤ))) (p := 2)
    (f := a) (by norm_num) fun i => (measurable_of_countable (a i)).aemeasurable
  rw [eLpNorm_two_count] at h
  simp only [eLpNorm_two_count] at h
  exact h

/-- Minkowski's inequality for `L^p(ℓ²)` norms, countably many summands (tex:503-506). -/
theorem eLpNorm_squareFunction_le_tsum {ι : Type*} [Countable ι] (hp : 1 ≤ p)
    {F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ} {G : ι → (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume)
    (hG : ∀ i n, AEStronglyMeasurable (G i n) volume)
    (h : ∀ n, ∀ᵐ x, ‖F n x‖ₑ ≤ ∑' i, ‖G i n x‖ₑ) :
    eLpNorm (squareFunction F) p volume ≤ ∑' i, eLpNorm (squareFunction (G i)) p volume := by
  have hae : ∀ᵐ x, ∀ n, ‖F n x‖ₑ ≤ ∑' i, ‖G i n x‖ₑ := ae_all_iff.2 h
  calc eLpNorm (squareFunction F) p volume
      ≤ eLpNorm (fun x => ∑' i, squareFunction (G i) x) p volume := by
        refine eLpNorm_mono_eNorm_ae (aemeasurable_squareFunction hF).aestronglyMeasurable ?_
        filter_upwards [hae] with x hx
        simp only [eNorm_eq_self]
        refine le_trans ?_ (tsum_sq_rpow_le fun i n => ‖G i n x‖ₑ)
        unfold squareFunction
        exact ENNReal.rpow_le_rpow (tsum_le_tsum fun n =>
          ENNReal.rpow_le_rpow (hx n) (by norm_num)) (by norm_num)
    _ ≤ ∑' i, eLpNorm (squareFunction (G i)) p volume :=
        eLpNorm_tsum_le_tsum hp fun i => aemeasurable_squareFunction (hG i)


private lemma holderConjugate_toReal [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤) :
    p.toReal.HolderConjugate p'.toReal := by
  have hq : p' ≠ ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp |>.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : p' ≠ 0 := ENNReal.HolderConjugate.ne_zero p' p
  have h1 : p⁻¹ + p'⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one p p'
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hq0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h2
  refine Real.holderConjugate_iff.2 ⟨?_, h2⟩
  have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'.ne).2 hp
  simpa using this

/-- The Cauchy-Schwarz/Hölder pairing of square functions: for conjugate exponents the pairing of
two families is bounded by the product of the `L^p` and `L^{p'}` norms of their square functions
(tex:503-506). -/
theorem enorm_sum_integral_mul_le [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    (E : Finset (Fin d → ℤ))
    {F G : (Fin d → ℤ) → (Fin d → ℝ) → ℂ} (hF : ∀ n, MemLp (F n) p volume)
    (hG : ∀ n, MemLp (G n) p' volume) :
    ‖∑ n ∈ E, ∫ x, F n x * G n x‖ₑ ≤
      eLpNorm (squareFunction fun n => if n ∈ E then F n else 0) p volume *
        eLpNorm (squareFunction G) p' volume := by
  have hq : p' ≠ ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp |>.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : p' ≠ 0 := ENNReal.HolderConjugate.ne_zero p' p
  have hconj := holderConjugate_toReal (p' := p') hp hp'
  have hFm : ∀ n, AEStronglyMeasurable (F n) volume := fun n => (hF n).aestronglyMeasurable
  have hGm : ∀ n, AEStronglyMeasurable (G n) volume := fun n => (hG n).aestronglyMeasurable
  have hA := aemeasurable_squareFunction (aestronglyMeasurable_ite hFm E)
  have hB := aemeasurable_squareFunction hGm
  calc ‖∑ n ∈ E, ∫ x, F n x * G n x‖ₑ
      ≤ ∑ n ∈ E, ‖∫ x, F n x * G n x‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ n ∈ E, ∫⁻ x, ‖F n x * G n x‖ₑ :=
        Finset.sum_le_sum fun n _ => eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x, ∑ n ∈ E, ‖F n x‖ₑ * ‖G n x‖ₑ := by
        rw [lintegral_finsetSum']
        · simp only [eNorm_mul]
        · exact fun n _ => ((hFm n).eNorm.mul (hGm n).eNorm)
    _ ≤ ∫⁻ x, squareFunction (fun n => if n ∈ E then F n else 0) x * squareFunction G x := by
        refine lintegral_mono fun x => ?_
        refine (ENNReal.inner_le_Lp_mul_Lq E (fun n => ‖F n x‖ₑ) (fun n => ‖G n x‖ₑ)
          Real.HolderConjugate.two_two).trans ?_
        unfold squareFunction
        rw [tsum_ite_enorm_sq]
        refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (sum_le_tsum E) (by norm_num))
    _ ≤ (∫⁻ x, squareFunction (fun n => if n ∈ E then F n else 0) x ^ p.toReal) ^ (1 / p.toReal) *
          (∫⁻ x, squareFunction G x ^ p'.toReal) ^ (1 / p'.toReal) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hA hB
    _ = _ := by
        rw [eLpNorm_eq_rpow hA hp0 hp'.ne, eLpNorm_eq_rpow hB hq0 hq]


private lemma mul_phi {pr : ℝ} (hpr : 1 < pr) (z : ℂ) :
    z * (((‖z‖ ^ (pr - 2) : ℝ) : ℂ) * (starRingEnd ℂ) z) = ((‖z‖ ^ pr : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : (0 : ℝ) ^ pr = 0 := Real.zero_rpow (by linarith)
    simp only [zero_mul, norm_zero, h0, Complex.ofReal_zero]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [mul_left_comm, Complex.mul_conj']
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
    congr 1
    push_cast
    ring

private lemma norm_phi {pr : ℝ} (hpr : 1 < pr) (z : ℂ) :
    ‖((‖z‖ ^ (pr - 2) : ℝ) : ℂ) * (starRingEnd ℂ) z‖ = ‖z‖ ^ (pr - 1) := by
  by_cases hz : z = 0
  · subst hz
    simp only [map_zero, mul_zero, norm_zero]
    exact (Real.zero_rpow (by linarith)).symm
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg (by positivity),
      show pr - 1 = (pr - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]

/-- The converse of Hölder's inequality (tex:499). -/
theorem enorm_le_of_forall_integral_mul_le [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤) (F : LpSpace d p) {A : ℝ≥0∞}
    (h : ∀ g : LpSpace d p', ‖∫ x, F x * g x‖ₑ ≤ A * ‖g‖ₑ) : ‖F‖ₑ ≤ A := by
  have hq : p' ≠ ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp |>.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : p' ≠ 0 := ENNReal.HolderConjugate.ne_zero p' p
  have hconj := holderConjugate_toReal (p' := p') hp hp'
  have hpr1 : 1 < p.toReal := hconj.lt
  have hqr : 0 < p'.toReal := hconj.symm.pos
  have hpq : (p.toReal - 1) * p'.toReal = p.toReal := hconj.sub_one_mul_conj
  have hNeq : ‖F‖ₑ = eLpNorm F p volume := Lp.eNorm_def F
  have hNt : ‖F‖ₑ ≠ ⊤ := by
    rw [hNeq]; exact (Lp.memLp F).eLpNorm_ne_top
  by_cases hN0 : ‖F‖ₑ = 0
  · rw [hN0]; exact zero_le
  -- the test function
  set g0 : (Fin d → ℝ) → ℂ := fun x =>
    ((‖F x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * (starRingEnd ℂ) (F x) with hg0
  have hFm : AEMeasurable (F : (Fin d → ℝ) → ℂ) volume := (Lp.aestronglyMeasurable F).aemeasurable
  have hg0m : AEMeasurable g0 volume := by
    have hφ : Measurable fun z : ℂ => ((‖z‖ ^ (p.toReal - 2) : ℝ) : ℂ) * (starRingEnd ℂ) z :=
      (Complex.measurable_ofReal.comp (measurable_norm.pow_const _)).mul
        Complex.continuous_conj.measurable
    exact hφ.comp_aemeasurable hFm
  have hnorm : ∀ x, ‖g0 x‖ₑ ^ p'.toReal = ‖F x‖ₑ ^ p.toReal := by
    intro x
    have h1 : ‖g0 x‖ₑ = ENNReal.ofReal (‖F x‖ ^ (p.toReal - 1)) := by
      rw [← ofReal_norm]
      congr 1
      exact norm_phi hpr1 (F x)
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (by positivity) hqr.le, ← Real.rpow_mul (norm_nonneg _),
      hpq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
  have hint : ∫⁻ x, ‖F x‖ₑ ^ p.toReal = ‖F‖ₑ ^ p.toReal := by
    rw [hNeq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne (Lp.aestronglyMeasurable F),
      ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  have hg0norm : eLpNorm g0 p' volume = ‖F‖ₑ ^ (p.toReal - 1) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hg0m.aestronglyMeasurable]
    simp only [hnorm]
    rw [hint, ← ENNReal.rpow_mul]
    congr 1
    have : p.toReal * (1 / p'.toReal) = p.toReal - 1 := by
      field_simp
      linarith
    exact this
  have hg0mem : MemLp g0 p' volume := by
    rw [memLp_iff, hg0norm]
    exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hNt
  have hgn : ‖hg0mem.toLp g0‖ₑ = ‖F‖ₑ ^ (p.toReal - 1) := by
    rw [Lp.eNorm_toLp, hg0norm]
  have hFint : Integrable (fun x => ‖F x‖ ^ p.toReal) volume :=
    (Lp.memLp F).integrable_norm_rpow hp0 hp'.ne
  have hmain := h (hg0mem.toLp g0)
  rw [hgn] at hmain
  have hI : ∫ x, F x * (hg0mem.toLp g0) x = ((∫ x, ‖F x‖ ^ p.toReal : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun x => ‖F x‖ ^ p.toReal))
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hg0mem] with x hx
    rw [hx]
    exact mul_phi hpr1 (F x)
  rw [hI, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun x => by positivity),
    ofReal_integral_eq_lintegral_ofReal hFint
      (Eventually.of_forall fun x => by positivity)] at hmain
  have hlin : ∫⁻ x, ENNReal.ofReal (‖F x‖ ^ p.toReal) = ‖F‖ₑ ^ p.toReal := by
    rw [← hint]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
  rw [hlin] at hmain
  have hM0 : ‖F‖ₑ ^ (p.toReal - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN0) hNt).ne'
  have hMt : ‖F‖ₑ ^ (p.toReal - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt
  have hsplit : ‖F‖ₑ ^ p.toReal = ‖F‖ₑ * ‖F‖ₑ ^ (p.toReal - 1) := by
    conv_lhs => rw [show p.toReal = 1 + (p.toReal - 1) by ring]
    rw [ENNReal.rpow_add _ _ hN0 hNt, ENNReal.rpow_one]
  rw [hsplit] at hmain
  exact (ENNReal.mul_le_mul_iff_left hM0 hMt).1 hmain

end FourierHaarMultipliers
