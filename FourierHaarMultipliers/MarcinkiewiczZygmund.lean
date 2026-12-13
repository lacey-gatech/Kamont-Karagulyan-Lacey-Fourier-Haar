-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.LpSpace
public import FourierHaarMultipliers.Frozen.SquareFunction
import FourierHaarMultipliers.LpSquareFunction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Marcinkiewicz-Zygmund extension

Source: tex:503-506 (square function on `ℝ^d`) and the vector valued form of the one-dimensional
inequality, which the source uses without proof (tex:702-704). A bounded operator `T` on
`L^p(ℝ^d)`, `1 ≤ p < ∞`, satisfies
`‖(∑_𝐧 |T g_𝐧|²)^{1/2}‖_p ≤ ‖T‖ ‖(∑_𝐧 |g_𝐧|²)^{1/2}‖_p`. Proof: integrate the inequality for
`∑ z_i g_i` over `z` in the unit ball of `ℂ^N`; by unitary invariance `∫ |⟨z, a⟩|^p dz` is a
constant times `|a|^p`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

private lemma mz_enorm_euclid {κ : Type*} [Fintype κ] (a : EuclideanSpace ℂ κ) :
    ‖a‖ₑ = (∑ i, ‖a i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eNorm_eq_nnNorm, EuclideanSpace.nnNorm_eq, NNReal.sqrt_eq_rpow]
  have : ∀ i, ‖a i‖ₑ ^ (2 : ℝ) = ((‖a i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    intro i
    rw [eNorm_eq_nnNorm, ENNReal.rpow_two, ENNReal.coe_pow]
  simp only [this]
  rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_rpow_of_nonneg _ (by norm_num)]

private lemma mz_mp {κ : Type*} [Fintype κ] (U : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    MeasurePreserving U :=
  (LinearIsometryEquiv.measurePreserving
    ({ U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map } :
      EuclideanSpace ℂ κ ≃ₗᵢ[ℝ] EuclideanSpace ℂ κ))

private lemma mz_exists_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (i0 : κ)
    (u : EuclideanSpace ℂ κ) (hu : ‖u‖ = 1) : ∃ U : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ,
      U u = EuclideanSpace.single i0 1 := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := EuclideanSpace ℂ κ) (ι := κ) (by simp) (v := fun _ => u) (s := {i0})
    (by
      have : Subsingleton ({i0} : Set κ) := Set.subsingleton_singleton.coe_sort
      simpa [orthonormal_subsingleton_iff] using hu)
  refine ⟨b.equiv (EuclideanSpace.basisFun κ ℂ) (Equiv.refl κ), ?_⟩
  have h := hb i0 rfl
  rw [← h, OrthonormalBasis.equiv_apply_basis]
  simp [EuclideanSpace.basisFun_apply]

private lemma mz_key {κ : Type*} [Fintype κ] (i0 : κ) {p : ℝ} (hp : 0 < p) (a : κ → ℂ) :
    ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ κ) 1, ‖∑ i, z i * a i‖ₑ ^ p =
      (∑ i, ‖a i‖ₑ ^ (2 : ℝ)) ^ (p / 2) *
        ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ κ) 1, ‖z i0‖ₑ ^ p := by
  classical
  by_cases ha : a = 0
  · subst ha
    simp [ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos (half_pos hp)]
  set w : EuclideanSpace ℂ κ := WithLp.toLp 2 fun i => star (a i) with hw
  have hw0 : w ≠ 0 := by
    intro h
    apply ha
    funext i
    have := congrArg (fun v : EuclideanSpace ℂ κ => v i) h
    simpa [hw] using this
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set u : EuclideanSpace ℂ κ := ((‖w‖ : ℂ)⁻¹) • w with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul]
    simp [hr.ne']
  obtain ⟨U, hU⟩ := mz_exists_unitary i0 u hu1
  have hsum : ∀ z : EuclideanSpace ℂ κ, ∑ i, z i * a i = ‖w‖ * (U z) i0 := by
    intro z
    have h1 : ∑ i, z i * a i = inner ℂ w z := by
      simp [hw, PiLp.inner_apply, mul_comm]
    have h2 : inner ℂ w z = (‖w‖ : ℂ) * inner ℂ u z := by
      rw [hu, inner_smul_left]
      simp [hr.ne']
    have h3 : inner ℂ u z = inner ℂ (U u) (U z) := (U.inner_map_map u z).symm
    rw [h1, h2, h3, hU, EuclideanSpace.inner_single_left]
    simp
  have hmeas : Measurable fun z : EuclideanSpace ℂ κ => ‖z i0‖ₑ ^ p :=
    (((EuclideanSpace.proj i0).continuous.measurable).eNorm).pow_const p
  have e1 : ∀ z : EuclideanSpace ℂ κ,
      ‖∑ i, z i * a i‖ₑ ^ p = ‖w‖ₑ ^ p * ‖(U z) i0‖ₑ ^ p := by
    intro z
    rw [hsum, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    have : ‖((‖w‖ : ℝ) : ℂ)‖ₑ = ‖w‖ₑ := by
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      congr 1
      ext
      simp
    rw [this]
  have e2 : ‖w‖ₑ ^ p = (∑ i, ‖a i‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
    rw [mz_enorm_euclid, ← ENNReal.rpow_mul]
    have : ∀ i, ‖w i‖ₑ = ‖a i‖ₑ := by intro i; simp [hw]
    simp only [this]
    congr 1
    ring
  simp only [e1]
  rw [lintegral_const_mul (f := fun z : EuclideanSpace ℂ κ => ‖(U z) i0‖ₑ ^ p) _
    (hmeas.comp U.continuous.measurable), e2]
  congr 1
  have := (mz_mp U).setLIntegral_comp_emb U.toHomeomorph.measurableEmbedding
    (fun z : EuclideanSpace ℂ κ => ‖z i0‖ₑ ^ p) (Metric.ball 0 1)
  rw [this, U.image_ball, map_zero]

private lemma mz_const_pos_fin {κ : Type*} [Fintype κ] (i0 : κ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ κ) 1, ‖z i0‖ₑ ^ p ≠ 0 ∧
      ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ κ) 1, ‖z i0‖ₑ ^ p ≠ ⊤ := by
  classical
  have hmeas : Measurable fun z : EuclideanSpace ℂ κ => ‖z i0‖ₑ ^ p :=
    (((EuclideanSpace.proj i0).continuous.measurable).eNorm).pow_const p
  constructor
  · rw [← pos_iff_ne_zero, lintegral_pos_iff_support hmeas]
    have hop : IsOpen ({z : EuclideanSpace ℂ κ | z i0 ≠ 0} ∩ Metric.ball 0 1) :=
      ((isClosed_singleton.isOpen_compl).preimage
        (EuclideanSpace.proj (𝕜 := ℂ) i0).continuous).inter Metric.isOpen_ball
    have hne : ({z : EuclideanSpace ℂ κ | z i0 ≠ 0} ∩ Metric.ball 0 1).Nonempty := by
      refine ⟨EuclideanSpace.single i0 (1 / 2 : ℂ), ?_, ?_⟩
      · simp
      · simp [EuclideanSpace.single, PiLp.norm_single]
        norm_num
    have hpos := hop.measure_pos volume hne
    rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
    refine lt_of_lt_of_le hpos (measure_mono ?_)
    intro z hz
    refine ⟨?_, hz.2⟩
    simp only [Function.mem_support]
    have : ‖z i0‖ₑ ≠ 0 := by simpa using hz.1
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 this) (by
      have : ‖z i0‖ₑ ≠ ⊤ := eNorm_ne_top
      exact this)).ne'
  · refine ne_top_of_le_ne_top (b := ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ κ) 1, 1) ?_ ?_
    · rw [setLIntegral_const, one_mul]
      exact (measure_ball_lt_top).ne
    · refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz => ?_
      refine ENNReal.rpow_le_one ?_ hp.le
      have h1 : ‖z i0‖ ≤ ‖z‖ := PiLp.norm_apply_le z i0
      have h2 : ‖z‖ < 1 := by simpa using hz
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (h1.trans h2.le)

private lemma mz_core {κ : Type*} [Fintype κ] {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SFinite ν]
    {p : ℝ} (hp : 0 < p) (H G : κ → X → ℂ) (hH : ∀ i, Measurable (H i))
    (hG : ∀ i, Measurable (G i)) {A : ℝ≥0∞}
    (hA : ∀ z : EuclideanSpace ℂ κ, ∫⁻ x, ‖∑ i, z i * H i x‖ₑ ^ p ∂ν ≤
      A ^ p * ∫⁻ x, ‖∑ i, z i * G i x‖ₑ ^ p ∂ν) :
    ∫⁻ x, (∑ i, ‖H i x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂ν ≤
      A ^ p * ∫⁻ x, (∑ i, ‖G i x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂ν := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i0⟩⟩
  · simp [ENNReal.zero_rpow_of_pos (half_pos hp)]
  set μ : Measure (EuclideanSpace ℂ κ) := volume.restrict (Metric.ball 0 1) with hμ
  have : SFinite μ := by rw [hμ]; infer_instance
  set c := ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ κ) 1, ‖z i0‖ₑ ^ p with hc
  obtain ⟨hc0, hct⟩ := mz_const_pos_fin i0 hp
  have meas : ∀ K : κ → X → ℂ, (∀ i, Measurable (K i)) →
      Measurable (Function.uncurry fun (z : EuclideanSpace ℂ κ) (x : X) =>
        ‖∑ i, z i * K i x‖ₑ ^ p) := by
    intro K hK
    refine Measurable.pow_const (Measurable.eNorm (Finset.measurable_sum _ fun i _ => ?_)) p
    exact (((EuclideanSpace.proj i).continuous.measurable).comp measurable_fst).mul
      ((hK i).comp measurable_snd)
  have swap : ∀ K : κ → X → ℂ, (∀ i, Measurable (K i)) →
      ∫⁻ z, ∫⁻ x, ‖∑ i, z i * K i x‖ₑ ^ p ∂ν ∂μ =
        c * ∫⁻ x, (∑ i, ‖K i x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂ν := by
    intro K hK
    rw [lintegral_lintegral_swap (meas K hK).aemeasurable]
    rw [← lintegral_const_mul' _ _ hct]
    refine lintegral_congr fun x => ?_
    rw [mz_key i0 hp, mul_comm]
  have h1 : c * ∫⁻ x, (∑ i, ‖H i x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂ν ≤
      c * (A ^ p * ∫⁻ x, (∑ i, ‖G i x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂ν) := by
    rw [← swap H hH, mul_left_comm, ← swap G hG]
    calc ∫⁻ z, ∫⁻ x, ‖∑ i, z i * H i x‖ₑ ^ p ∂ν ∂μ
        ≤ ∫⁻ z, A ^ p * ∫⁻ x, ‖∑ i, z i * G i x‖ₑ ^ p ∂ν ∂μ := lintegral_mono fun z => hA z
      _ = A ^ p * ∫⁻ z, ∫⁻ x, ‖∑ i, z i * G i x‖ₑ ^ p ∂ν ∂μ := by
          refine lintegral_const_mul _ ?_
          exact (meas G hG).lintegral_prod_right'
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 h1

private lemma mz_lintegral_rpow_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {h : X → ℂ} (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ = eLpNorm h p μ ^ p.toReal := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hh, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpr.ne', ENNReal.rpow_one]

private lemma mz_lintegral_rpow_eq' {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {h : X → ℝ≥0∞} (hh : AEMeasurable h μ) :
    ∫⁻ x, h x ^ p.toReal ∂μ = eLpNorm h p μ ^ p.toReal := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hh.aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
  simp only [eNorm_eq_self]

private lemma mz_coe_lincomb_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {κ : Type*} [Fintype κ] (f : κ → Lp ℂ p μ) (F : κ → X → ℂ)
    (hF : ∀ i, f i =ᵐ[μ] F i) (z : κ → ℂ) :
    ⇑(∑ i, z i • f i) =ᵐ[μ] fun x => ∑ i, z i * F i x := by
  have h1 := Lp.coeFn_finsetSum Finset.univ (fun i => z i • f i)
  have h2 : ∀ᵐ x ∂μ, ∀ i, (z i • f i : Lp ℂ p μ) x = z i * F i x := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (z i) (f i), hF i] with x hx hx'
    rw [hx]
    simp [hx']
  filter_upwards [h1, h2] with x hx hx'
  rw [hx]
  simp [Finset.sum_apply, hx']

/-- The Marcinkiewicz-Zygmund extension: a bounded operator on `L^p(ℝ^d)` has the same bound on
`L^p(ℓ²)` (tex:503-506, blueprint Section 3). -/
theorem eLpNorm_squareFunction_apply_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p < ⊤)
    (T : LpSpace d p →L[ℂ] LpSpace d p) (g : (Fin d → ℤ) → LpSpace d p) :
    eLpNorm (squareFunction fun n => T (g n)) p volume ≤
      ‖T‖ₑ * eLpNorm (squareFunction fun n => g n) p volume := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'.ne
  set G : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun n => (Lp.aestronglyMeasurable (g n)).mk _
    with hGdef
  set H : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun n =>
    (Lp.aestronglyMeasurable (T (g n))).mk _ with hHdef
  have hGm : ∀ n, Measurable (G n) := fun n =>
    (Lp.aestronglyMeasurable (g n)).stronglyMeasurable_mk.measurable
  have hHm : ∀ n, Measurable (H n) := fun n =>
    (Lp.aestronglyMeasurable (T (g n))).stronglyMeasurable_mk.measurable
  have hGae : ∀ n, g n =ᵐ[volume] G n := fun n => (Lp.aestronglyMeasurable (g n)).ae_eq_mk
  have hHae : ∀ n, T (g n) =ᵐ[volume] H n := fun n =>
    (Lp.aestronglyMeasurable (T (g n))).ae_eq_mk
  refine eLpNorm_squareFunction_le_of_finset hp1 hp' (fun n => Lp.aestronglyMeasurable _) ?_
  intro E
  -- replace by the measurable representatives
  have hae1 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ n, T (g n) x = H n x := by
    rw [ae_all_iff]; exact hHae
  have hae2 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ n, g n x = G n x := by
    rw [ae_all_iff]; exact hGae
  have eqH : ∫⁻ x, (∑ n ∈ E, ‖T (g n) x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) =
      ∫⁻ x, (∑ n ∈ E, ‖H n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae1] with x hx
    simp only [hx]
  have leG : ∫⁻ x, (∑ n ∈ E, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) ≤
      eLpNorm (squareFunction fun n => g n) p volume ^ p.toReal := by
    rw [← mz_lintegral_rpow_eq' hp0 hp'.ne
      (aemeasurable_squareFunction fun n => Lp.aestronglyMeasurable (g n))]
    refine lintegral_mono_ae ?_
    filter_upwards [hae2] with x hx
    unfold squareFunction
    rw [← ENNReal.rpow_mul]
    have : p.toReal / 2 = 1 / 2 * p.toReal := by ring
    rw [this]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    simp only [← hx]
    exact sum_le_tsum E
  have hcore := mz_core (ν := (volume : Measure (Fin d → ℝ))) (κ := E) hpr
    (fun i => H i.1) (fun i => G i.1) (fun i => hHm i.1) (fun i => hGm i.1) (A := ‖T‖ₑ) ?_
  · rw [eqH]
    calc _ ≤ ‖T‖ₑ ^ p.toReal * ∫⁻ x, (∑ n ∈ E, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) := by
          have hs : ∀ (K : (Fin d → ℤ) → (Fin d → ℝ) → ℂ) (x : Fin d → ℝ),
              ∑ i : E, ‖K i.1 x‖ₑ ^ (2 : ℝ) = ∑ n ∈ E, ‖K n x‖ₑ ^ (2 : ℝ) :=
            fun K x => Finset.sum_coe_sort E fun n => ‖K n x‖ₑ ^ (2 : ℝ)
          simpa only [hs] using hcore
      _ ≤ ‖T‖ₑ ^ p.toReal * eLpNorm (squareFunction fun n => g n) p volume ^ p.toReal :=
          mul_le_mul_right leG _
      _ = _ := (ENNReal.mul_rpow_of_nonneg _ _ hpr.le).symm
  · intro z
    have hg : ∀ i : E, g i.1 =ᵐ[volume] G i.1 := fun i => hGae i.1
    have hTg : ∀ i : E, T (g i.1) =ᵐ[volume] H i.1 := fun i => hHae i.1
    have e1 := mz_coe_lincomb_ae (fun i : E => T (g i.1)) (fun i => H i.1) hTg z
    have e2 := mz_coe_lincomb_ae (fun i : E => g i.1) (fun i => G i.1) hg z
    have hlin : (∑ i : E, z i • T (g i.1)) = T (∑ i : E, z i • g i.1) := by
      simp only [map_sum, map_smul]
    have m1 : AEStronglyMeasurable (fun x => ∑ i : E, z i * H i.1 x) volume :=
      (Finset.measurable_sum _ fun i _ => (measurable_const.mul (hHm i.1))).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun x => ∑ i : E, z i * G i.1 x) volume :=
      (Finset.measurable_sum _ fun i _ => (measurable_const.mul (hGm i.1))).aestronglyMeasurable
    rw [mz_lintegral_rpow_eq hp0 hp'.ne m1, mz_lintegral_rpow_eq hp0 hp'.ne m2,
      ← eLpNorm_congr_ae e1, ← eLpNorm_congr_ae e2, hlin]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
    refine ENNReal.rpow_le_rpow ?_ hpr.le
    have := T.le_opENorm (∑ i : E, z i • g i.1)
    simpa only [Lp.eNorm_def] using this

end FourierHaarMultipliers
