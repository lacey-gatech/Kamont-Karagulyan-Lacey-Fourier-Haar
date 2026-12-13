-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusLp
public import FourierHaarMultipliers.StepSymbols
public import FourierHaarMultipliers.TorusFourier
public import FourierHaarMultipliers.WeakNorm

import FourierHaarMultipliers.AveragingOperator
import FourierHaarMultipliers.BandDecomposition
import FourierHaarMultipliers.SchwartzTiles
import FourierHaarMultipliers.TorusCube
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Transference from `𝕋^d` to `ℝ^d` for maximal multipliers

Support for Theorem T3 (tex:734-741): the step from the torus to the line, blueprint
section 5 (c)-(e). The source has no such step. A bound for the maximal operator of
the finite multipliers `a_k` on `𝕋^d` gives the same bound, up to a constant, for the operators
`W_k` on `ℝ^d` whose symbols are the step functions `stepSymbol (a_k)`, both in the
strong and in the weak norm.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate SchwartzMap

variable {d : ℕ} {p : ℝ≥0∞}

/-- The Fourier coefficient `v_j(y) = ∫_Q f^(j+θ) e(y·θ) dθ` of the band decomposition. -/
private noncomputable def vcoef (f : 𝓢(Fin d → ℝ, ℂ)) (j : Fin d → ℤ) (y : Fin d → ℝ) : ℂ :=
  ∫ θ in unitCube d, invFourier f (-fun i => (j i : ℝ) + θ i) * planeWave y θ

private noncomputable def vsum (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (x y : Fin d → ℝ) : ℂ :=
  ∑ j ∈ s, c j * vcoef f j y * planeWave x (fun i => (j i : ℝ))

private noncomputable def vmax (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ))
    (a : ℕ → (Fin d → ℤ) → ℂ) (q : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ k, ‖vsum f s (a k) q.1 q.2‖ₑ

private lemma volume_unitCube : volume (unitCube d) = 1 := by
  have := (measurePreserving_torusMk d).measure_preimage (s := Set.univ)
    MeasurableSet.univ.nullMeasurableSet
  simpa using this

private lemma continuous_cfun (f : 𝓢(Fin d → ℝ, ℂ)) (j : Fin d → ℤ) :
    Continuous fun θ : Fin d → ℝ => invFourier f (-fun i => (j i : ℝ) + θ i) :=
  (continuous_invFourier f.integrable).comp
    (continuous_neg.comp (continuous_pi fun i => continuous_const.add (continuous_apply i)))

private lemma norm_vcoef_le (f : 𝓢(Fin d → ℝ, ℂ)) (j : Fin d → ℤ) (y : Fin d → ℝ) :
    ‖vcoef f j y‖ ≤ ∫ ξ, ‖f ξ‖ := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitCube d)
    (f := fun θ => invFourier f (-fun i => (j i : ℝ) + θ i) * planeWave y θ)
    (C := ∫ ξ, ‖f ξ‖) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    (fun θ _ => by
      rw [norm_mul, norm_planeWave, mul_one]
      exact norm_invFourier_le _)
  simpa [vcoef, measureReal_def, volume_unitCube] using h

private lemma measurable_vcoef (f : 𝓢(Fin d → ℝ, ℂ)) (j : Fin d → ℤ) : Measurable (vcoef f j) := by
  have hc : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
      invFourier f (-fun i => (j i : ℝ) + q.2 i) * planeWave q.1 q.2 :=
    ((continuous_cfun f j).comp continuous_snd).mul continuous_planeWave
  exact (hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (unitCube d))).measurable

private lemma measurable_vsum (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) => vsum f s c q.1 q.2 := by
  unfold vsum
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_const.mul ((measurable_vcoef f j).comp measurable_snd)).mul
    ((measurable_planeWave_left (fun i => (j i : ℝ))).comp measurable_fst))

private lemma measurable_vmax (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ))
    (a : ℕ → (Fin d → ℤ) → ℂ) : Measurable (vmax f s a) :=
  Measurable.iSup fun k => (measurable_vsum f s (a k)).eNorm

private lemma planeWave_add_int (x : Fin d → ℝ) (l j : Fin d → ℤ) :
    planeWave (fun i => x i + l i) (fun i => (j i : ℝ)) = planeWave x (fun i => (j i : ℝ)) := by
  rw [← mFourier_torusMk, ← mFourier_torusMk, torusMk_add_intCast]

private lemma vsum_fract (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (x y : Fin d → ℝ) : vsum f s c (fun i => Int.fract (x i)) y = vsum f s c x y := by
  unfold vsum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← planeWave_add_int (fun i => Int.fract (x i)) (fun i => ⌊x i⌋) j]
  simp only [Int.fract_add_floor]

private lemma vmax_fract (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ))
    (a : ℕ → (Fin d → ℤ) → ℂ) (x y : Fin d → ℝ) :
    vmax f s a ((fun i => Int.fract (x i)), y) = vmax f s a (x, y) := by
  simp only [vmax, vsum_fract]


private instance : IsFiniteMeasure (volume.restrict (unitCube d)) :=
  ⟨by simp [volume_unitCube]⟩

private lemma planeWave_sub_left (x z θ : Fin d → ℝ) :
    planeWave (x - z) θ = planeWave x θ * planeWave z (-θ) := by
  rw [sub_eq_add_neg, planeWave_add_left, planeWave_neg_left]

private lemma continuous_planeWave_sub (x : Fin d → ℝ) :
    Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => planeWave (x - q.1) q.2 := by
  unfold planeWave
  fun_prop

private lemma vcoef_reproducing (f : 𝓢(Fin d → ℝ, ℂ)) (ψ : 𝓢(Fin d → ℝ, ℂ))
    (hψ : ∀ θ : Fin d → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) → ∫ z, ψ z * planeWave z (-θ) = 1)
    (j : Fin d → ℤ) (x : Fin d → ℝ) : vcoef f j x = ∫ z, ψ z * vcoef f j (x - z) := by
  obtain ⟨c, hc⟩ : ∃ c : (Fin d → ℝ) → ℂ,
      c = fun θ => invFourier f (-fun i => (j i : ℝ) + θ i) := ⟨_, rfl⟩
  have hB : ∀ θ, ‖c θ‖ ≤ ∫ ξ, ‖f ξ‖ := fun θ => by rw [hc]; exact norm_invFourier_le _
  have hcc : Continuous c := by rw [hc]; exact continuous_cfun f j
  obtain ⟨F, hF⟩ : ∃ F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ,
      F = fun z θ => ψ z * (c θ * planeWave (x - z) θ) := ⟨_, rfl⟩
  have hint : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (unitCube d))) := by
    have hcont : Continuous (Function.uncurry F) := by
      have h1 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => ψ q.1 :=
        ψ.continuous.comp continuous_fst
      have h2 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => c q.2 :=
        hcc.comp continuous_snd
      have h3 := continuous_planeWave_sub (d := d) x
      rw [hF]
      exact h1.mul (h2.mul h3)
    have hb : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => ‖ψ q.1‖ * ∫ ξ, ‖f ξ‖)
        (volume.prod (volume.restrict (unitCube d))) :=
      (ψ.integrable.norm.comp_fst _).mul_const _
    refine Integrable.mono' hb hcont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry, hF, norm_mul, norm_planeWave, mul_one]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have h1 : ∀ z, ψ z * vcoef f j (x - z) = ∫ θ in unitCube d, F z θ := by
    intro z
    simp only [vcoef, hF, hc]
    rw [← integral_const_mul]
  calc vcoef f j x = ∫ θ in unitCube d, c θ * planeWave x θ := by rw [hc]; rfl
    _ = ∫ θ in unitCube d, ∫ z, F z θ := by
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun θ hθ => ?_
      have hθ' : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1 := fun i => ⟨(hθ i).1, (hθ i).2.le⟩
      have : ∀ z, F z θ = (c θ * planeWave x θ) * (ψ z * planeWave z (-θ)) := by
        intro z
        simp only [hF, planeWave_sub_left]
        ring
      simp only [this]
      rw [integral_const_mul, hψ θ hθ', mul_one]
    _ = ∫ z, ∫ θ in unitCube d, F z θ := (integral_integral_swap hint).symm
    _ = ∫ z, ψ z * vcoef f j (x - z) := by simp only [h1]

private lemma measurable_floorVec : Measurable (floorVec (d := d)) :=
  Measurable.of_eval fun i => Int.measurable_floor.comp (measurable_pi_apply i)

private lemma floorVec_add_eq_iff (j : Fin d → ℤ) (θ : Fin d → ℝ) :
    floorVec (fun i => θ i + (j i : ℝ)) = j ↔ θ ∈ unitCube d := by
  simp only [floorVec, unitCube, Set.mem_ofPred_eq, funext_iff, Int.floor_add_intCast]
  refine forall_congr' fun i => ?_
  rw [add_eq_right, Int.floor_eq_zero_iff]
  simp [Set.mem_Ico]

private lemma invFourier_step (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ j ∉ s, c j = 0) (x : Fin d → ℝ) :
    invFourier (fun ξ => stepSymbol c ξ * invFourier f (-ξ)) x = vsum f s c x x := by
  classical
  have hg : Integrable (fun ξ : Fin d → ℝ => invFourier f (-ξ)) volume :=
    (schwartz_eq_invFourier f).1
  have hint : Integrable (fun ξ => planeWave x ξ * invFourier f (-ξ)) volume :=
    integrable_mul_of_bounded (measurable_planeWave_right x)
      ⟨1, fun ξ => (norm_planeWave x ξ).le⟩ hg
  have hsum : ∀ ξ, planeWave x ξ * (stepSymbol c ξ * invFourier f (-ξ)) =
      ∑ j ∈ s, {ξ : Fin d → ℝ | floorVec ξ = j}.indicator
        (fun ξ => c j * (planeWave x ξ * invFourier f (-ξ))) ξ := by
    intro ξ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_eq]
    by_cases h : floorVec ξ ∈ s
    · simp only [h, ↓reduceIte, stepSymbol]
      ring
    · simp only [h, ↓reduceIte, stepSymbol, hc _ h, zero_mul, mul_zero]
  have hmeas : ∀ j : Fin d → ℤ, MeasurableSet {ξ : Fin d → ℝ | floorVec ξ = j} := fun j =>
    measurable_floorVec (measurableSet_singleton j)
  have e : invFourier (fun ξ => stepSymbol c ξ * invFourier f (-ξ)) x =
      ∫ ξ, planeWave x ξ * (stepSymbol c ξ * invFourier f (-ξ)) := rfl
  rw [e]
  unfold vsum
  simp only [hsum]
  rw [integral_finsetSum _ fun j _ => (hint.const_mul (c j)).indicator (hmeas j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  set jR : Fin d → ℝ := fun i => (j i : ℝ) with hjR
  have h1 := integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
    ({ξ : Fin d → ℝ | floorVec ξ = j}.indicator
        (fun ξ => c j * (planeWave x ξ * invFourier f (-ξ)))) jR
  rw [← h1]
  have h2 : ∀ θ : Fin d → ℝ, ({ξ : Fin d → ℝ | floorVec ξ = j}.indicator
        (fun ξ => c j * (planeWave x ξ * invFourier f (-ξ)))) (θ + jR) =
      (unitCube d).indicator (fun θ => (c j * planeWave x jR) *
        (invFourier f (-fun i => (j i : ℝ) + θ i) * planeWave x θ)) θ := by
    intro θ
    have e1 : θ + jR = fun i => θ i + (j i : ℝ) := rfl
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, e1, floorVec_add_eq_iff]
    refine if_congr Iff.rfl ?_ rfl
    have e2 : (-fun i => θ i + (j i : ℝ)) = -fun i => (j i : ℝ) + θ i := by
      funext i; simp [add_comm]
    have e1' : (fun i => θ i + (j i : ℝ)) = θ + jR := rfl
    rw [e2, e1', planeWave_add_right]
    ring
  simp only [h2]
  rw [integral_indicator (measurableSet_unitCube d), integral_const_mul]
  simp only [vcoef]
  ring

private lemma coeFn_eq_vsum [Fact (1 ≤ p)] {T : LpSpace d p →L[ℂ] LpSpace d p}
    {c : (Fin d → ℤ) → ℂ} (hT : HasSymbol T (stepSymbol c)) (s : Finset (Fin d → ℤ))
    (hc : ∀ j ∉ s, c j = 0) (f : 𝓢(Fin d → ℝ, ℂ)) :
    (T (f.toLp p volume) : (Fin d → ℝ) → ℂ) =ᵐ[volume] fun x => vsum f s c x x := by
  obtain ⟨hint, hinv⟩ := schwartz_eq_invFourier f
  have hF : (f.toLp p volume : LpSpace d p) =ᵐ[volume]
      invFourier fun ξ => invFourier f (-ξ) := by
    filter_upwards [SchwartzMap.coeFn_toLp f p (volume : Measure (Fin d → ℝ))] with x hx
    rw [hx]
    exact hinv x
  filter_upwards [hT.ae_eq _ _ hint hF] with x hx
  rw [hx]
  exact invFourier_step f s c hc x


private lemma lintegral_eq_eLpNorm_rpow {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ContinuousENorm ε] {μ : Measure α} (hp : 1 < p) (hp' : p < ⊤) {F : α → ε}
    (hF : AEStronglyMeasurable F μ) :
    ∫⁻ x, ‖F x‖ₑ ^ p.toReal ∂μ = eLpNorm F p μ ^ p.toReal := by
  have h0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h1 : 0 < p.toReal := ENNReal.toReal_pos h0 hp'.ne
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 hp'.ne hF, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ h1.ne', ENNReal.rpow_one]

private lemma toReal_pos' (hp : 1 < p) (hp' : p < ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp'.ne

/-- Strong norm of `S` on `Q × ℝ^d` from the norms of its slices. -/
private lemma eLpNorm_prod_le (hp : 1 < p) (hp' : p < ⊤)
    {S : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞} (hS : Measurable S)
    {u : (Fin d → ℝ) → (Fin d → ℝ) → ℂ} {A B : ℝ≥0∞} (hA : A ≠ ⊤)
    (hu : ∀ y, AEStronglyMeasurable (u y) (volume.restrict (unitCube d)))
    (hper : ∀ y, eLpNorm (fun x => S (x, y)) p (volume.restrict (unitCube d)) ≤
      A * eLpNorm (u y) p (volume.restrict (unitCube d)))
    (hB : ∫⁻ y, ∫⁻ x in unitCube d, ‖u y x‖ₑ ^ p.toReal ≤ B ^ p.toReal) :
    eLpNorm S p ((volume.restrict (unitCube d)).prod volume) ≤ A * B := by
  have hpr := toReal_pos' hp hp'
  refine (ENNReal.rpow_le_rpow_iff hpr).1 ?_
  rw [← lintegral_eq_eLpNorm_rpow hp hp' hS.aestronglyMeasurable,
    lintegral_prod_symm _ (hS.eNorm.pow_const _).aemeasurable]
  have hAr : A ^ p.toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpr.le hA
  calc ∫⁻ y, ∫⁻ x in unitCube d, ‖S (x, y)‖ₑ ^ p.toReal
      ≤ ∫⁻ y, A ^ p.toReal * ∫⁻ x in unitCube d, ‖u y x‖ₑ ^ p.toReal := by
        refine lintegral_mono fun y => ?_
        have hSy : Measurable fun x => S (x, y) := hS.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_eq_eLpNorm_rpow hp hp' (hu y), ← ENNReal.mul_rpow_of_nonneg _ _ hpr.le,
          show ∫⁻ x in unitCube d, ‖S (x, y)‖ₑ ^ p.toReal = ∫⁻ x in unitCube d,
            ‖(fun x => S (x, y)) x‖ₑ ^ p.toReal from rfl,
          lintegral_eq_eLpNorm_rpow hp hp' hSy.aestronglyMeasurable]
        exact ENNReal.rpow_le_rpow (hper y) hpr.le
    _ = A ^ p.toReal * ∫⁻ y, ∫⁻ x in unitCube d, ‖u y x‖ₑ ^ p.toReal :=
        lintegral_const_mul' _ _ hAr
    _ ≤ A ^ p.toReal * B ^ p.toReal := by gcongr
    _ = (A * B) ^ p.toReal := (ENNReal.mul_rpow_of_nonneg _ _ hpr.le).symm

/-- Weak norm of `S` on `Q × ℝ^d` from the weak norms of its slices. -/
private lemma weakNorm_prod_le (hp : 1 < p) (hp' : p < ⊤)
    {S : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞} (hS : Measurable S)
    {u : (Fin d → ℝ) → (Fin d → ℝ) → ℂ} {A B : ℝ≥0∞} (hA : A ≠ ⊤)
    (hu : ∀ y, AEStronglyMeasurable (u y) (volume.restrict (unitCube d)))
    (hper : ∀ y, weakNorm (fun x => S (x, y)) p (volume.restrict (unitCube d)) ≤
      A * eLpNorm (u y) p (volume.restrict (unitCube d)))
    (hB : ∫⁻ y, ∫⁻ x in unitCube d, ‖u y x‖ₑ ^ p.toReal ≤ B ^ p.toReal) :
    weakNorm S p ((volume.restrict (unitCube d)).prod volume) ≤ A * B := by
  have hpr := toReal_pos' hp hp'
  unfold weakNorm
  refine iSup_le fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht' : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht
  have hAt : A / t ≠ ⊤ := ENNReal.div_ne_top hA ht'
  have hmeas : MeasurableSet {q : (Fin d → ℝ) × (Fin d → ℝ) | (t : ℝ≥0∞) < S q} :=
    measurableSet_lt measurable_const hS
  have h1 : (volume.restrict (unitCube d)).prod volume
      {q : (Fin d → ℝ) × (Fin d → ℝ) | (t : ℝ≥0∞) < S q} ≤ (A * B / t) ^ p.toReal := by
    rw [Measure.prod_apply_symm hmeas]
    calc ∫⁻ y, volume.restrict (unitCube d) {x | (t : ℝ≥0∞) < S (x, y)}
        ≤ ∫⁻ y, (A / t) ^ p.toReal * ∫⁻ x in unitCube d, ‖u y x‖ₑ ^ p.toReal := by
          refine lintegral_mono fun y => ?_
          refine (measure_lt_le_of_weakNorm hp.le hp' (fun x => S (x, y)) ht).trans ?_
          rw [lintegral_eq_eLpNorm_rpow hp hp' (hu y), ← ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
          refine ENNReal.rpow_le_rpow ?_ hpr.le
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
          exact mul_le_mul_right (hper y) _
      _ = (A / t) ^ p.toReal * ∫⁻ y, ∫⁻ x in unitCube d, ‖u y x‖ₑ ^ p.toReal :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr.le hAt)
      _ ≤ (A / t) ^ p.toReal * B ^ p.toReal := by gcongr
      _ = (A * B / t) ^ p.toReal := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul, mul_assoc]
  calc (t : ℝ≥0∞) * ((volume.restrict (unitCube d)).prod volume
        {q : (Fin d → ℝ) × (Fin d → ℝ) | (t : ℝ≥0∞) < S q}) ^ (1 / p.toReal)
      ≤ t * ((A * B / t) ^ p.toReal) ^ (1 / p.toReal) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow h1 (by positivity)) _
    _ = t * (A * B / t) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
    _ = A * B := by
        rw [mul_comm, ENNReal.div_mul_cancel ht' ENNReal.coe_ne_top]


private lemma continuous_bandSplit_right (f : 𝓢(Fin d → ℝ, ℂ)) (y : Fin d → ℝ) :
    Continuous fun x => bandSplit f y x := by
  have h : Continuous ((fun q : (Fin d → ℝ) × (Fin d → ℝ) => bandSplit f q.1 q.2) ∘
      fun x => (y, x)) := (continuous_bandSplit f).comp (Continuous.prodMk_right y)
  exact h

private lemma bandSplit_bound (f : 𝓢(Fin d → ℝ, ℂ)) (y : Fin d → ℝ) :
    ∃ B : ℝ, ∀ x ∈ unitCube d, ‖bandSplit f y x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bandSplit_right f y).continuousOn
  exact ⟨B, fun x hx => hB x ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩⟩

private lemma memLp_bandSplit (f : 𝓢(Fin d → ℝ, ℂ)) (y : Fin d → ℝ) :
    MemLp (fun t => bandSplit f y (torusRep t)) p (torusMeasure d) := by
  obtain ⟨B, hB⟩ := bandSplit_bound f y
  exact MemLp.of_bound (((continuous_bandSplit_right f y).measurable.comp
    measurable_torusRep).aestronglyMeasurable) B (ae_of_all _ fun t => hB _ (torusRep_mem t))

private noncomputable def bandLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : 𝓢(Fin d → ℝ, ℂ))
    (y : Fin d → ℝ) : TorusLp d p :=
  (memLp_bandSplit (p := p) f y).toLp _

private lemma coeFn_bandLp [Fact (1 ≤ p)] (f : 𝓢(Fin d → ℝ, ℂ)) (y : Fin d → ℝ) :
    (bandLp p f y : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusMeasure d]
      fun t => bandSplit f y (torusRep t) :=
  MemLp.coeFn_toLp _

private lemma mFourierCoeff_bandLp [Fact (1 ≤ p)] (f : 𝓢(Fin d → ℝ, ℂ)) (y : Fin d → ℝ)
    (j : Fin d → ℤ) : UnitAddTorus.mFourierCoeff (bandLp p f y) j = vcoef f j y := by
  change _ = ∫ θ in unitCube d, invFourier f (-fun i => (j i : ℝ) + θ i) * planeWave y θ
  rw [← mFourierCoeff_bandSplit f y j]
  unfold UnitAddTorus.mFourierCoeff
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bandLp (p := p) f y] with t ht
  rw [ht]

private lemma coeFn_torusMultiplier_bandLp [Fact (1 ≤ p)] (f : 𝓢(Fin d → ℝ, ℂ))
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (y : Fin d → ℝ) :
    ∀ᵐ t ∂torusMeasure d,
      torusMultiplier p s c (bandLp p f y) t = vsum f s c (torusRep t) y := by
  filter_upwards [coeFn_torusMultiplier s c (bandLp p f y)] with t ht
  rw [ht]
  unfold vsum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mFourierCoeff_bandLp]
  have h := mFourier_torusMk j (torusRep t)
  rw [torusMk_torusRep] at h
  rw [h]

private lemma eLpNorm_slice_le [Fact (1 ≤ p)] (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ))
    (a : ℕ → (Fin d → ℤ) → ℂ) {A : ℝ≥0∞}
    (h : ∀ g : TorusLp d p,
      eLpNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) p (torusMeasure d) ≤
        A * eLpNorm g p (torusMeasure d)) (y : Fin d → ℝ) :
    eLpNorm (fun x => vmax f s a (x, y)) p (volume.restrict (unitCube d)) ≤
      A * eLpNorm (fun x => bandSplit f y x) p (volume.restrict (unitCube d)) := by
  have hmeas : Measurable fun x => vmax f s a (x, y) :=
    (measurable_vmax f s a).comp (measurable_id.prodMk measurable_const)
  have hL : eLpNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) (bandLp p f y) t‖ₑ) p
      (torusMeasure d) = eLpNorm (fun x => vmax f s a (x, y)) p (volume.restrict (unitCube d)) := by
    rw [← eLpNorm_comp_measurePreserving (g := fun x => vmax f s a (x, y))
      hmeas.aestronglyMeasurable (measurePreserving_torusRep d)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun k => coeFn_torusMultiplier_bandLp (p := p) f s (a k) y]
      with t ht
    simp only [vmax, Function.comp_apply, ht]
  have hR : eLpNorm (bandLp p f y : UnitAddTorus (Fin d) → ℂ) p (torusMeasure d) =
      eLpNorm (fun x => bandSplit f y x) p (volume.restrict (unitCube d)) := by
    rw [eLpNorm_congr_ae (coeFn_bandLp (p := p) f y)]
    exact eLpNorm_comp_measurePreserving (g := fun x => bandSplit f y x)
      (continuous_bandSplit_right f y).aestronglyMeasurable (measurePreserving_torusRep d)
  rw [← hL, ← hR]
  exact h _

private lemma weakNorm_slice_le [Fact (1 ≤ p)] (f : 𝓢(Fin d → ℝ, ℂ)) (s : Finset (Fin d → ℤ))
    (a : ℕ → (Fin d → ℤ) → ℂ) {A : ℝ≥0∞}
    (h : ∀ g : TorusLp d p,
      weakNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) p (torusMeasure d) ≤
        A * eLpNorm g p (torusMeasure d)) (y : Fin d → ℝ) :
    weakNorm (fun x => vmax f s a (x, y)) p (volume.restrict (unitCube d)) ≤
      A * eLpNorm (fun x => bandSplit f y x) p (volume.restrict (unitCube d)) := by
  have hmeas : Measurable fun x => vmax f s a (x, y) :=
    (measurable_vmax f s a).comp (measurable_id.prodMk measurable_const)
  have hL : weakNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) (bandLp p f y) t‖ₑ) p
      (torusMeasure d) =
        weakNorm (fun x => vmax f s a (x, y)) p (volume.restrict (unitCube d)) := by
    rw [← weakNorm_comp_measurePreserving (measurePreserving_torusRep d) hmeas.aemeasurable]
    have hae : ∀ᵐ t ∂torusMeasure d, (⨆ k, ‖torusMultiplier p s (a k) (bandLp p f y) t‖ₑ) =
        vmax f s a (torusRep t, y) := by
      filter_upwards [ae_all_iff.2 fun k => coeFn_torusMultiplier_bandLp (p := p) f s (a k) y]
        with t ht
      simp only [vmax, ht]
    exact le_antisymm (weakNorm_mono_ae p (hae.mono fun t ht => ht.le))
      (weakNorm_mono_ae p (hae.mono fun t ht => ht.ge))
  have hR : eLpNorm (bandLp p f y : UnitAddTorus (Fin d) → ℂ) p (torusMeasure d) =
      eLpNorm (fun x => bandSplit f y x) p (volume.restrict (unitCube d)) := by
    rw [eLpNorm_congr_ae (coeFn_bandLp (p := p) f y)]
    exact eLpNorm_comp_measurePreserving (g := fun x => bandSplit f y x)
      (continuous_bandSplit_right f y).aestronglyMeasurable (measurePreserving_torusRep d)
  rw [← hL, ← hR]
  exact h _

private lemma integrable_psi_mul (ψ : 𝓢(Fin d → ℝ, ℂ)) {m : (Fin d → ℝ) → ℂ}
    (hm : Measurable m) {B : ℝ} (hB : ∀ z, ‖m z‖ ≤ B) : Integrable (fun z => ψ z * m z) := by
  have := Integrable.bdd_mul (c := B) (SchwartzMap.integrable ψ : Integrable ψ volume)
    hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)
  simpa only [mul_comm] using this

private lemma vsum_reproducing (f ψ : 𝓢(Fin d → ℝ, ℂ))
    (hψ : ∀ θ : Fin d → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) → ∫ z, ψ z * planeWave z (-θ) = 1)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    vsum f s c x x = ∫ z, ψ z * vsum f s c x (x - z) := by
  have hint : ∀ j ∈ s, Integrable (fun z => ψ z * (c j * vcoef f j (x - z) *
      planeWave x (fun i => (j i : ℝ)))) volume := by
    intro j _
    refine integrable_psi_mul ψ (B := ‖c j‖ * ∫ ξ, ‖f ξ‖) ?_ fun z => ?_
    · exact (measurable_const.mul ((measurable_vcoef f j).comp
        (measurable_const.sub measurable_id))).mul measurable_const
    · rw [norm_mul, norm_mul, norm_planeWave, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_vcoef_le f j _) (norm_nonneg _)
  calc vsum f s c x x
      = ∑ j ∈ s, ∫ z, ψ z * (c j * vcoef f j (x - z) * planeWave x (fun i => (j i : ℝ))) := by
        unfold vsum
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [vcoef_reproducing f ψ hψ j x]
        have h1 : ∀ z, ψ z * (c j * vcoef f j (x - z) * planeWave x (fun i => (j i : ℝ))) =
            (c j * planeWave x (fun i => (j i : ℝ))) * (ψ z * vcoef f j (x - z)) :=
          fun z => by ring
        simp only [h1]
        rw [integral_const_mul]
        ring
    _ = ∫ z, ∑ j ∈ s, ψ z * (c j * vcoef f j (x - z) * planeWave x (fun i => (j i : ℝ))) :=
        (integral_finsetSum s hint).symm
    _ = ∫ z, ψ z * vsum f s c x (x - z) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [vsum, Finset.mul_sum]

private lemma pointwise_le [Fact (1 ≤ p)] (f ψ : 𝓢(Fin d → ℝ, ℂ))
    (hψ : ∀ θ : Fin d → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) → ∫ z, ψ z * planeWave z (-θ) = 1)
    (s : Finset (Fin d → ℤ)) (a : ℕ → (Fin d → ℤ) → ℂ) (ha : ∀ k, ∀ j ∉ s, a k j = 0)
    (W : ℕ → LpSpace d p →L[ℂ] LpSpace d p) (hW : ∀ k, HasSymbol (W k) (stepSymbol (a k))) :
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), (⨆ k, ‖W k (f.toLp p volume) x‖ₑ) ≤
      ∫⁻ z, ‖ψ z‖ₑ * vmax f s a ((fun i => Int.fract (x i)), x - z) := by
  filter_upwards [ae_all_iff.2 fun k => coeFn_eq_vsum (hW k) s (ha k) f] with x hx
  refine iSup_le fun k => ?_
  rw [hx k, vsum_reproducing f ψ hψ s (a k) x]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
  rw [eNorm_mul, vmax_fract]
  exact mul_le_mul_right (le_iSup (fun k => ‖vsum f s (a k) x (x - z)‖ₑ) k) _


private lemma measurable_fractVec : Measurable fun x : Fin d → ℝ => fun i => Int.fract (x i) :=
  Measurable.of_eval fun i => measurable_fract.comp (measurable_pi_apply i)

private lemma fractVec_add_intCast {x : Fin d → ℝ} (hx : x ∈ unitCube d) (l : Fin d → ℤ) :
    (fun i => Int.fract (x i + l i)) = x := by
  funext i
  rw [Int.fract_add_intCast, Int.fract_eq_self.2 ⟨(hx i).1, (hx i).2⟩]

/-- The averaging estimate: a periodic-in-`x` average against `‖ψ‖` is bounded on `L^1`. -/
private lemma lintegral_avg_le (ψ : 𝓢(Fin d → ℝ, ℂ)) (K : ℝ≥0)
    (hK : ∀ x : Fin d → ℝ, ∑' l : Fin d → ℤ, ‖ψ fun i => x i + l i‖ₑ ≤ K)
    (H : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ x, ∫⁻ z, ‖ψ z‖ₑ * H ((fun i => Int.fract (x i)), x - z) ≤
      K * ∫⁻ q, H q ∂((volume.restrict (unitCube d)).prod volume) := by
  have hψ : Measurable fun z => ‖ψ z‖ₑ := ψ.continuous.measurable.eNorm
  have hG : Measurable (Function.uncurry fun x y : Fin d → ℝ =>
      ‖ψ (x - y)‖ₑ * H ((fun i => Int.fract (x i)), y)) :=
    (hψ.comp (measurable_fst.sub measurable_snd)).mul
      (hH.comp ((measurable_fractVec.comp measurable_fst).prodMk measurable_snd))
  have h1 : ∀ x : Fin d → ℝ, ∫⁻ z, ‖ψ z‖ₑ * H ((fun i => Int.fract (x i)), x - z) =
      ∫⁻ y, ‖ψ (x - y)‖ₑ * H ((fun i => Int.fract (x i)), y) := by
    intro x
    rw [← lintegral_sub_left_eq_self
      (fun z => ‖ψ z‖ₑ * H ((fun i => Int.fract (x i)), x - z)) x]
    simp only [sub_sub_cancel]
  simp only [h1]
  rw [lintegral_lintegral_swap hG.aemeasurable,
    lintegral_prod_symm _ hH.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun y => ?_
  rw [lintegral_eq_tsum_unitCube, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have h2 : ∀ l : Fin d → ℤ, ∫⁻ x in unitCube d, ‖ψ ((fun i => x i + l i) - y)‖ₑ *
      H ((fun i => Int.fract (x i + l i)), y) =
      ∫⁻ x in unitCube d, ‖ψ fun i => (x - y) i + l i‖ₑ * H (x, y) := by
    intro l
    refine setLIntegral_congr_fun (measurableSet_unitCube d) fun x hx => ?_
    rw [fractVec_add_intCast hx l]
    congr 3
    funext i
    simp only [Pi.sub_apply]
    ring
  simp only [h2]
  rw [← lintegral_tsum fun l => ?_]
  · refine lintegral_mono fun x => ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hK (x - y)) _
  · have hl : Measurable fun x : Fin d → ℝ => fun i => (x - y) i + (l i : ℝ) :=
      Measurable.of_eval fun i => ((measurable_pi_apply i).sub_const _).add_const _
    exact ((hψ.comp hl).mul (hH.comp (measurable_id.prodMk measurable_const))).aemeasurable


private lemma aemeasurable_max [Fact (1 ≤ p)] (W : ℕ → LpSpace d p →L[ℂ] LpSpace d p)
    (f : LpSpace d p) : AEMeasurable (fun x => ⨆ k, ‖W k f x‖ₑ) volume :=
  AEMeasurable.iSup fun k => (Lp.aestronglyMeasurable (W k f)).eNorm

/-- The strong estimate for a Schwartz function. -/
private lemma main_strong [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) (ψ : 𝓢(Fin d → ℝ, ℂ))
    (hψ : ∀ θ : Fin d → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) → ∫ z, ψ z * planeWave z (-θ) = 1)
    {C₀ : ℝ≥0}
    (hav : ∀ S : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞, Measurable S →
      eLpNorm (fun x => ∫⁻ z, ‖ψ z‖ₑ * S ((fun i => Int.fract (x i)), x - z)) p volume ≤
        C₀ * eLpNorm S p ((volume.restrict (unitCube d)).prod volume))
    {C₁ : ℝ≥0}
    (hC₁ : ∀ f : 𝓢(Fin d → ℝ, ℂ), ∫⁻ y, ∫⁻ x in unitCube d, ‖bandSplit f y x‖ₑ ^ p.toReal ≤
      (C₁ * eLpNorm f p volume) ^ p.toReal)
    (s : Finset (Fin d → ℤ)) (a : ℕ → (Fin d → ℤ) → ℂ) (ha : ∀ k, ∀ j ∉ s, a k j = 0)
    (W : ℕ → LpSpace d p →L[ℂ] LpSpace d p) (hW : ∀ k, HasSymbol (W k) (stepSymbol (a k)))
    {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ g : TorusLp d p,
      eLpNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) p (torusMeasure d) ≤
        A * eLpNorm g p (torusMeasure d))
    (f : 𝓢(Fin d → ℝ, ℂ)) :
    eLpNorm (fun x => ⨆ k, ‖W k (f.toLp p volume) x‖ₑ) p volume ≤
      (C₀ * C₁ : ℝ≥0∞) * A * eLpNorm f p volume := by
  have hS := measurable_vmax f s a
  calc eLpNorm (fun x => ⨆ k, ‖W k (f.toLp p volume) x‖ₑ) p volume
      ≤ eLpNorm (fun x => ∫⁻ z, ‖ψ z‖ₑ * vmax f s a ((fun i => Int.fract (x i)), x - z)) p
          volume :=
        eLpNorm_mono_eNorm_ae (aemeasurable_max W _).aestronglyMeasurable
          ((pointwise_le f ψ hψ s a ha W hW).mono fun x hx => by
            simpa only [eNorm_eq_self] using hx)
    _ ≤ C₀ * eLpNorm (vmax f s a) p ((volume.restrict (unitCube d)).prod volume) :=
        hav _ hS
    _ ≤ C₀ * (A * (C₁ * eLpNorm f p volume)) := by
        gcongr
        exact eLpNorm_prod_le hp hp' hS hA
          (fun y => (continuous_bandSplit_right f y).aestronglyMeasurable)
          (eLpNorm_slice_le f s a h) (hC₁ f)
    _ = (C₀ * C₁ : ℝ≥0∞) * A * eLpNorm f p volume := by ring

/-- The weak estimate for a Schwartz function. -/
private lemma main_weak [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) (ψ : 𝓢(Fin d → ℝ, ℂ))
    (hψ : ∀ θ : Fin d → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) → ∫ z, ψ z * planeWave z (-θ) = 1)
    {C₀ : ℝ≥0}
    (hav : ∀ S : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞, Measurable S →
      weakNorm (fun x => ∫⁻ z, ‖ψ z‖ₑ * S ((fun i => Int.fract (x i)), x - z)) p volume ≤
        C₀ * weakNorm S p ((volume.restrict (unitCube d)).prod volume))
    {C₁ : ℝ≥0}
    (hC₁ : ∀ f : 𝓢(Fin d → ℝ, ℂ), ∫⁻ y, ∫⁻ x in unitCube d, ‖bandSplit f y x‖ₑ ^ p.toReal ≤
      (C₁ * eLpNorm f p volume) ^ p.toReal)
    (s : Finset (Fin d → ℤ)) (a : ℕ → (Fin d → ℤ) → ℂ) (ha : ∀ k, ∀ j ∉ s, a k j = 0)
    (W : ℕ → LpSpace d p →L[ℂ] LpSpace d p) (hW : ∀ k, HasSymbol (W k) (stepSymbol (a k)))
    {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ g : TorusLp d p,
      weakNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) p (torusMeasure d) ≤
        A * eLpNorm g p (torusMeasure d))
    (f : 𝓢(Fin d → ℝ, ℂ)) :
    weakNorm (fun x => ⨆ k, ‖W k (f.toLp p volume) x‖ₑ) p volume ≤
      (C₀ * C₁ : ℝ≥0∞) * A * eLpNorm f p volume := by
  have hS := measurable_vmax f s a
  calc weakNorm (fun x => ⨆ k, ‖W k (f.toLp p volume) x‖ₑ) p volume
      ≤ weakNorm (fun x => ∫⁻ z, ‖ψ z‖ₑ * vmax f s a ((fun i => Int.fract (x i)), x - z)) p
          volume := weakNorm_mono_ae p (pointwise_le f ψ hψ s a ha W hW)
    _ ≤ C₀ * weakNorm (vmax f s a) p ((volume.restrict (unitCube d)).prod volume) := hav _ hS
    _ ≤ C₀ * (A * (C₁ * eLpNorm f p volume)) := by
        gcongr
        exact weakNorm_prod_le hp hp' hS hA
          (fun y => (continuous_bandSplit_right f y).aestronglyMeasurable)
          (weakNorm_slice_le f s a h) (hC₁ f)
    _ = (C₀ * C₁ : ℝ≥0∞) * A * eLpNorm f p volume := by ring


private lemma max_zero [Fact (1 ≤ p)] (W : ℕ → LpSpace d p →L[ℂ] LpSpace d p) :
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), (⨆ k, ‖W k 0 x‖ₑ) = 0 := by
  filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure (Fin d → ℝ))] with x hx
  simp only [map_zero, hx, Pi.zero_apply, eNorm_zero, iSup_const]

private lemma exists_line_le_torus_aux (d : ℕ) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (s : Finset (Fin d → ℤ)) (a : ℕ → (Fin d → ℤ) → ℂ),
      (∀ k, ∀ j ∉ s, a k j = 0) → ∀ W : ℕ → LpSpace d p →L[ℂ] LpSpace d p,
      (∀ k, HasSymbol (W k) (stepSymbol (a k))) → ∀ A : ℝ≥0∞, A ≠ ⊤ →
        ((∀ g : TorusLp d p,
            eLpNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) p (torusMeasure d) ≤
              A * eLpNorm g p (torusMeasure d)) →
          ∀ f : LpSpace d p,
            eLpNorm (fun x => ⨆ k, ‖W k f x‖ₑ) p volume ≤ C * A * eLpNorm f p volume) ∧
        ((∀ g : TorusLp d p,
            weakNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) p (torusMeasure d) ≤
              A * eLpNorm g p (torusMeasure d)) →
          ∀ f : LpSpace d p,
            weakNorm (fun x => ⨆ k, ‖W k f x‖ₑ) p volume ≤ C * A * eLpNorm f p volume) := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_reproducing d
  obtain ⟨K₁, hK₁⟩ := exists_tsum_enorm_schwartz_le ψ
  have hψint : Integrable ψ volume := SchwartzMap.integrable ψ
  have hM : ∫⁻ z, ‖ψ z‖ₑ ≠ ⊤ := hψint.2.ne
  obtain ⟨C₀, hC₀⟩ := exists_averaging_bounds hp hp' hM (ENNReal.coe_ne_top (r := K₁))
  obtain ⟨C₁, hC₁⟩ := exists_lintegral_bandSplit_le d hp hp'
  have hψm : Measurable fun z => ‖ψ z‖ₑ := ψ.continuous.measurable.eNorm
  have hav : ∀ S : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞, Measurable S →
      eLpNorm (fun x => ∫⁻ z, ‖ψ z‖ₑ * S ((fun i => Int.fract (x i)), x - z)) p volume ≤
        C₀ * eLpNorm S p ((volume.restrict (unitCube d)).prod volume) ∧
      weakNorm (fun x => ∫⁻ z, ‖ψ z‖ₑ * S ((fun i => Int.fract (x i)), x - z)) p volume ≤
        C₀ * weakNorm S p ((volume.restrict (unitCube d)).prod volume) := fun S hS =>
    hC₀ (volume : Measure (Fin d → ℝ)) (volume : Measure (Fin d → ℝ))
      ((volume.restrict (unitCube d)).prod volume) (fun _ z => ‖ψ z‖ₑ)
      (fun x z => ((fun i => Int.fract (x i)), x - z)) (hψm.comp measurable_snd)
      ((measurable_fractVec.comp measurable_fst).prodMk (measurable_fst.sub measurable_snd))
      (fun _ => le_rfl) (fun H hH => lintegral_avg_le ψ K₁ hK₁ H hH) S hS
  refine ⟨C₀ * C₁ + 1, by positivity, fun s a ha W hW A hA => ⟨fun h f => ?_, fun h f => ?_⟩⟩
  · have hD : Dense (Set.range (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure (Fin d → ℝ)))) :=
      SchwartzMap.denseRange_toLpCLM hp'.ne
    have key := eLpNorm_iSup_le_of_dense hp' hD W (A := (C₀ * C₁ : ℝ≥0∞) * A) (fun g hg => by
      obtain ⟨φ, rfl⟩ := hg
      simp only [SchwartzMap.toLpCLM_apply]
      rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ p (volume : Measure (Fin d → ℝ)))]
      exact main_strong hp hp' ψ hψ (fun S hS => (hav S hS).1) hC₁ s a ha W hW hA h φ) f
    refine key.trans ?_
    push_cast
    gcongr
    exact le_self_add
  · have hD : Dense (Set.range (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure (Fin d → ℝ)))) :=
      SchwartzMap.denseRange_toLpCLM hp'.ne
    have key := weakNorm_iSup_le_of_dense hp' hD W (A := (C₀ * C₁ : ℝ≥0∞) * A) (fun g hg => by
      obtain ⟨φ, rfl⟩ := hg
      simp only [SchwartzMap.toLpCLM_apply]
      rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ p (volume : Measure (Fin d → ℝ)))]
      exact main_weak hp hp' ψ hψ (fun S hS => (hav S hS).2) hC₁ s a ha W hW hA h φ) f
    refine key.trans ?_
    push_cast
    gcongr
    exact le_self_add


private lemma weakNorm_zero_fun (hp : 1 < p) (hp' : p < ⊤) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) : weakNorm (fun _ : α => (0 : ℝ≥0∞)) p μ = 0 := by
  refine le_antisymm (iSup_le fun t => ?_) zero_le
  have h : {x : α | (t : ℝ≥0∞) < 0} = ∅ := by
    ext x
    simp
  rw [h, measure_empty, ENNReal.zero_rpow_of_pos (by have := toReal_pos' hp hp'; positivity),
    mul_zero]

/-- Transference from `𝕋^d` to `ℝ^d` for maximal multiplier operators (not in the
source; blueprint section 5 (c)-(e)). -/
theorem exists_line_le_torus (d : ℕ) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ (s : Finset (Fin d → ℤ)) (a : ℕ → (Fin d → ℤ) → ℂ),
      (∀ k, ∀ j ∉ s, a k j = 0) → ∀ W : ℕ → LpSpace d p →L[ℂ] LpSpace d p,
      (∀ k, HasSymbol (W k) (stepSymbol (a k))) → ∀ A : ℝ≥0∞,
        ((∀ g : TorusLp d p,
            eLpNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) p (torusMeasure d) ≤
              A * eLpNorm g p (torusMeasure d)) →
          ∀ f : LpSpace d p,
            eLpNorm (fun x => ⨆ k, ‖W k f x‖ₑ) p volume ≤ C * A * eLpNorm f p volume) ∧
        ((∀ g : TorusLp d p,
            weakNorm (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) p (torusMeasure d) ≤
              A * eLpNorm g p (torusMeasure d)) →
          ∀ f : LpSpace d p,
            weakNorm (fun x => ⨆ k, ‖W k f x‖ₑ) p volume ≤ C * A * eLpNorm f p volume) := by
  obtain ⟨C, hC, h⟩ := exists_line_le_torus_aux d hp hp'
  refine ⟨C, fun s a ha W hW A => ?_⟩
  by_cases hA : A = ⊤
  · subst hA
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hC' : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
    have key : ∀ f : LpSpace d p, f ≠ 0 → (C : ℝ≥0∞) * ⊤ * eLpNorm f p volume = ⊤ := by
      intro f hf
      have h0 : eLpNorm f p volume ≠ 0 := fun h0 =>
        hf (Lp.eq_zero_iff_ae_eq_zero.2 ((eLpNorm_eq_zero_iff hp0).1 h0))
      rw [ENNReal.mul_top hC', ENNReal.top_mul h0]
    refine ⟨fun _ f => ?_, fun _ f => ?_⟩
    · by_cases hf : f = 0
      · subst hf
        have : eLpNorm (fun x => ⨆ k, ‖W k 0 x‖ₑ) p volume = 0 :=
          (eLpNorm_congr_ae (max_zero W)).trans eLpNorm_zero
        rw [this]
        exact zero_le
      · rw [key f hf]
        exact le_top
    · by_cases hf : f = 0
      · subst hf
        refine (weakNorm_mono_ae (G := fun _ => (0 : ℝ≥0∞)) p
          ((max_zero W).mono fun x hx => hx.le)).trans ?_
        rw [weakNorm_zero_fun hp hp']
        exact zero_le
      · rw [key f hf]
        exact le_top
  · exact h s a ha W hW A hA

end FourierHaarMultipliers
