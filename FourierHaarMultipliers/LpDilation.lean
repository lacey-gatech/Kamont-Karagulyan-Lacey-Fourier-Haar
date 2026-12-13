-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsDilationCovariant
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import FourierHaarMultipliers.TensorHaarKernel

import FourierHaarMultipliers.Frozen.HaarDifference
import FourierHaarMultipliers.Frozen.TensorHaarDifference
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dilation covariance and the shifted maximal sums

Source: tex:509-514 (dilation covariance, the scaling `‖σ_h f‖_r = 2^{-(h_1+⋯+h_d)/r}‖f‖_r`),
and the shift invariance `‖S*_{Λ_h}‖ = ‖S*_Λ‖` used at tex:591-628. For a dilation covariant
family the maximal sum with the shifted array `Λ_h(k, n) = Λ(k, n + h)` obeys the same strong
and weak `L^p` bounds as the one with `Λ`; and the Haar family `{ΔH_n}` on `L^p(ℝ^d)` is
dilation covariant.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The linear map `x ↦ (2^{h_j} x_j)_j` of `ℝ^d`. -/
private noncomputable def dilL (h : Fin d → ℤ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  Matrix.toLin' (Matrix.diagonal fun j => (2 : ℝ) ^ h j)

private theorem dilL_apply (h : Fin d → ℤ) (x : Fin d → ℝ) :
    dilL h x = fun j => (2 : ℝ) ^ h j * x j := by
  ext j; simp [dilL, Matrix.mulVec_diagonal]

private theorem det_dilL_ne (h : Fin d → ℤ) : LinearMap.det (dilL h) ≠ 0 := by
  rw [dilL, LinearMap.det_toLin', Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by positivity

private noncomputable def dilC (h : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal |(LinearMap.det (dilL h))⁻¹|

private theorem dilC_ne_zero (h : Fin d → ℤ) : dilC h ≠ 0 := by
  rw [dilC, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact abs_pos.2 (inv_ne_zero (det_dilL_ne h))

private theorem dilC_ne_top (h : Fin d → ℤ) : dilC h ≠ ⊤ := ENNReal.ofReal_ne_top

private theorem map_dil (h : Fin d → ℤ) :
    (volume : Measure (Fin d → ℝ)).map (fun x => fun j => (2 : ℝ) ^ h j * x j) =
      dilC h • volume := by
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi (det_dilL_ne h)
  have e : (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) = dilL h := by
    ext x; rw [dilL_apply]
  rw [e]; exact this

private theorem measurable_dil (h : Fin d → ℤ) :
    Measurable fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j := by fun_prop

private theorem qmp_dil (h : Fin d → ℤ) :
    QuasiMeasurePreserving (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j)
      volume volume := by
  refine ⟨(measurable_dil h).aemeasurable, ?_⟩
  rw [map_dil]; exact Measure.smul_absolutelyContinuous

private theorem volume_preimage_dil (h : Fin d → ℤ) (s : Set (Fin d → ℝ)) :
    volume ((fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) ⁻¹' s) = dilC h * volume s := by
  have e : (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) = dilL h := by
    ext x; rw [dilL_apply]
  rw [e]; exact Measure.addHaar_preimage_linearMap volume (det_dilL_ne h) s

private theorem dil_eq (h : Fin d → ℤ) :
    (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) = dilL h := by
  ext x; rw [dilL_apply]

private theorem dil_dil_neg (h : Fin d → ℤ) (x : Fin d → ℝ) :
    (fun j => (2 : ℝ) ^ h j * (fun j => (2 : ℝ) ^ (-h) j * x j) j) = x := by
  ext j
  simp only [Pi.neg_apply]
  rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
  simp

section Norms

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
variable {p : ℝ≥0∞}

private theorem eLpNorm_comp_dil (hp : p ≠ ⊤) (h : Fin d → ℤ) {F : (Fin d → ℝ) → ε}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm (fun x : Fin d → ℝ => F fun j => (2 : ℝ) ^ h j * x j) p volume =
      dilC h ^ (1 / p).toReal * eLpNorm F p volume := by
  have hF' : AEStronglyMeasurable F
      ((volume : Measure (Fin d → ℝ)).map fun x => fun j => (2 : ℝ) ^ h j * x j) := by
    rw [map_dil]; exact hF.smul_measure _
  have := eLpNorm_map_measure (p := p) hF' (measurable_dil h).aemeasurable
  rw [map_dil, eLpNorm_smul_measure_of_ne_top hp F _ hF, smul_eq_mul] at this
  exact this.symm

private theorem memLp_comp_dil [NormedAddCommGroup ε] (h : Fin d → ℤ)
    {F : (Fin d → ℝ) → ε} (hF : MemLp F p volume) :
    MemLp (fun x : Fin d → ℝ => F fun j => (2 : ℝ) ^ h j * x j) p volume := by
  have : MemLp F p ((volume : Measure (Fin d → ℝ)).map fun x => fun j => (2 : ℝ) ^ h j * x j) := by
    rw [map_dil]; exact hF.smul_measure (dilC_ne_top h)
  exact this.comp_of_map (measurable_dil h).aemeasurable

end Norms

private theorem weakLpNorm_comp_dil (p : ℝ≥0∞) (h : Fin d → ℤ) (F : (Fin d → ℝ) → ℝ≥0∞) :
    weakLpNorm (fun x : Fin d → ℝ => F fun j => (2 : ℝ) ^ h j * x j) p =
      dilC h ^ (1 / p.toReal) * weakLpNorm F p := by
  unfold weakLpNorm
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun t => ?_
  have : {x : Fin d → ℝ | (t : ℝ≥0∞) < F fun j => (2 : ℝ) ^ h j * x j} =
      (fun x : Fin d → ℝ => fun j => (2 : ℝ) ^ h j * x j) ⁻¹' {y | (t : ℝ≥0∞) < F y} := rfl
  rw [this, volume_preimage_dil, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  ring

private theorem weakLpNorm_congr_ae (p : ℝ≥0∞) {F G : (Fin d → ℝ) → ℝ≥0∞}
    (hFG : F =ᵐ[volume] G) : weakLpNorm F p = weakLpNorm G p := by
  unfold weakLpNorm
  refine iSup_congr fun t => ?_
  have : volume {x | (t : ℝ≥0∞) < F x} = volume {x | (t : ℝ≥0∞) < G x} := by
    refine measure_congr ?_
    filter_upwards [hFG] with x hx
    simp only [hx]
  rw [this]

section LpOp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem memLp_dilLp (h : Fin d → ℤ) (f : LpSpace d p) :
    MemLp (fun x : Fin d → ℝ => f fun j => (2 : ℝ) ^ h j * x j) p volume :=
  memLp_comp_dil h (Lp.memLp f)

/-- the dilation of an `L^p` class. -/
private noncomputable def dilLp (h : Fin d → ℤ) (f : LpSpace d p) : LpSpace d p :=
  (memLp_dilLp h f).toLp _

omit [Fact (1 ≤ p)] in
private theorem coeFn_dilLp (h : Fin d → ℤ) (f : LpSpace d p) :
    dilLp h f =ᵐ[volume] fun x : Fin d → ℝ => f fun j => (2 : ℝ) ^ h j * x j :=
  (memLp_dilLp h f).coeFn_toLp

omit [Fact (1 ≤ p)] in
private theorem dilLp_add (h : Fin d → ℤ) (f g : LpSpace d p) :
    dilLp h (f + g) = dilLp h f + dilLp h g := by
  refine Lp.ext ?_
  have h1 := (qmp_dil h).ae_eq_comp (Lp.coeFn_add f g)
  filter_upwards [coeFn_dilLp h (f + g), Lp.coeFn_add (dilLp h f) (dilLp h g),
    coeFn_dilLp h f, coeFn_dilLp h g, h1] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx2, Pi.add_apply, hx3, hx4]
  exact hx5

omit [Fact (1 ≤ p)] in
private theorem dilLp_smul (h : Fin d → ℤ) (c : ℂ) (f : LpSpace d p) :
    dilLp h (c • f) = c • dilLp h f := by
  refine Lp.ext ?_
  have h1 := (qmp_dil h).ae_eq_comp (Lp.coeFn_smul c f)
  filter_upwards [coeFn_dilLp h (c • f), Lp.coeFn_smul c (dilLp h f),
    coeFn_dilLp h f, h1] with x hx1 hx2 hx3 hx5
  rw [hx1, hx2, Pi.smul_apply, hx3]
  exact hx5

omit [Fact (1 ≤ p)] in
private theorem eLpNorm_dilLp (hp' : p ≠ ⊤) (h : Fin d → ℤ) (f : LpSpace d p) :
    eLpNorm (dilLp h f) p volume = dilC h ^ (1 / p).toReal * eLpNorm f p volume := by
  rw [eLpNorm_congr_ae (coeFn_dilLp h f), eLpNorm_comp_dil hp' h (Lp.aestronglyMeasurable f)]

private noncomputable def dilCLM (hp' : p ≠ ⊤) (h : Fin d → ℤ) :
    LpSpace d p →L[ℂ] LpSpace d p :=
  LinearMap.mkContinuous
    { toFun := dilLp h
      map_add' := dilLp_add h
      map_smul' := dilLp_smul h }
    ((dilC h ^ (1 / p).toReal).toReal) fun f => by
      change ‖dilLp h f‖ ≤ _
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_dilLp hp' h f, ENNReal.toReal_mul]

private theorem dilCLM_apply (hp' : p ≠ ⊤) (h : Fin d → ℤ) (f : LpSpace d p) :
    dilCLM hp' h f = dilLp h f := rfl

omit [Fact (1 ≤ p)] in
private theorem dilLp_neg (h : Fin d → ℤ) (f : LpSpace d p) :
    dilLp (-h) (dilLp h f) = f := by
  refine Lp.ext ?_
  have h1 := (qmp_dil (-h)).ae_eq_comp (coeFn_dilLp h f)
  filter_upwards [coeFn_dilLp (-h) (dilLp h f), h1] with x hx1 hx2
  rw [hx1]
  refine hx2.trans ?_
  simp only [Function.comp_apply, dil_dil_neg]

/-- the dilation as a continuous linear equivalence. -/
private noncomputable def dilEquiv (hp' : p ≠ ⊤) (h : Fin d → ℤ) :
    LpSpace d p ≃L[ℂ] LpSpace d p :=
  ContinuousLinearEquiv.equivOfInverse (dilCLM hp' h) (dilCLM hp' (-h))
    (fun f => dilLp_neg h f) (fun f => by
      change dilLp h (dilLp (-h) f) = f
      simpa using dilLp_neg (-h) f)

private theorem dilEquiv_apply (hp' : p ≠ ⊤) (h : Fin d → ℤ) (f : LpSpace d p) :
    dilEquiv hp' h f = dilLp h f := rfl

end LpOp

section Maximal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem aesm_maximalSum (Λ : ℕ → (Fin d → ℤ) → ℂ) (u : (Fin d → ℤ) → LpSpace d p) :
    AEStronglyMeasurable (maximalSum Λ u) volume := by
  refine AEMeasurable.aestronglyMeasurable (AEMeasurable.iSup fun k => ?_)
  exact (Lp.aestronglyMeasurable _).eNorm

private theorem maximalSum_dil (hp' : p ≠ ⊤) {T : LpFamily d p} (hT : IsDilationCovariant T)
    (Λ : ℕ → (Fin d → ℤ) → ℂ) (h : Fin d → ℤ) (f : LpSpace d p) :
    maximalSum Λ (fun n => T n (dilLp h f)) =ᵐ[volume]
      fun x => maximalSum (fun k n => Λ k (n + h)) (fun n => T n f)
        fun j => (2 : ℝ) ^ h j * x j := by
  have hcov : ∀ n, T (n + h) (dilLp h f) = dilLp h (T n f) := fun n =>
    Lp.ext ((hT n h f (dilLp h f) (coeFn_dilLp h f)).trans (coeFn_dilLp h (T n f)).symm)
  have hsum : ∀ k, (∑' m, Λ k m • T m (dilLp h f) : LpSpace d p) =
      dilLp h (∑' n, Λ k (n + h) • T n f : LpSpace d p) := by
    intro k
    have e := (dilEquiv hp' h).map_tsum (L := SummationFilter.unconditional _)
      (f := fun n => Λ k (n + h) • T n f)
    rw [dilEquiv_apply] at e
    rw [e, ← (Equiv.addRight h).tsum_eq (fun m => Λ k m • T m (dilLp h f))]
    refine tsum_congr fun n => ?_
    simp only [Equiv.coe_addRight, map_smul, hcov, dilEquiv_apply]
  have hk : ∀ k, ∀ᵐ x : Fin d → ℝ, (dilLp h (∑' n, Λ k (n + h) • T n f : LpSpace d p)) x =
      (∑' n, Λ k (n + h) • T n f : LpSpace d p) fun j => (2 : ℝ) ^ h j * x j :=
    fun k => coeFn_dilLp h _
  filter_upwards [ae_all_iff.2 hk] with x hx
  simp only [maximalSum, hsum, hx]

end Maximal


private theorem ae_ae_update (i : Fin d) {P : (Fin d → ℝ) → Prop} (hP : ∀ᵐ y, P y) :
    ∀ᵐ x : Fin d → ℝ, ∀ᵐ s : ℝ, P (Function.update x i s) := by
  cases d with
  | zero => exact i.elim0
  | succ m =>
    have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have h1 : ∀ᵐ q ∂(volume : Measure ((Fin m → ℝ) × ℝ)),
        P ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm q.swap) := by
      have h0 := (mp.symm _).quasiMeasurePreserving.ae hP
      rw [Measure.volume_eq_prod] at h0 ⊢
      exact (Measure.measurePreserving_swap).quasiMeasurePreserving.ae h0
    rw [Measure.volume_eq_prod] at h1
    have h2 := Measure.ae_ae_of_ae_prod h1
    have h3 : ∀ᵐ x : Fin (m + 1) → ℝ, ∀ᵐ s : ℝ,
        P ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
          (s, i.removeNth x)) := by
      refine ((Measure.quasiMeasurePreserving_snd.comp mp.quasiMeasurePreserving).ae h2).mono ?_
      intro x hx
      exact hx
    refine h3.mono fun x hx => hx.mono fun s hs => ?_
    convert hs using 2
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private theorem diff_congr (n : ℤ) {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (x : ℝ) :
    haarDifference n f x = haarDifference n g x := by
  unfold haarDifference haarAverage
  have e : ∀ m, ∫ t in dyadicInterval m x, f t = ∫ t in dyadicInterval m x, g t := fun m =>
    setIntegral_congr_ae (s := dyadicInterval m x) measurableSet_Ico (h.mono fun t ht _ => ht)
  rw [e, e]

/-- dilation covariance in one variable: sign and direction. -/
private theorem avg_dil (n h : ℤ) (f : ℝ → ℂ) (x : ℝ) :
    haarAverage (n + h) (fun t => f ((2:ℝ) ^ h * t)) x = haarAverage n f ((2:ℝ) ^ h * x) := by
  have h2 : (0:ℝ) < 2 ^ h := by positivity
  have hl : (2:ℝ) ^ h * dyadicLeft (n + h) x = dyadicLeft n ((2:ℝ) ^ h * x) := by
    unfold dyadicLeft
    rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 2; ring
  have hmem : ∀ t, t ∈ dyadicInterval (n + h) x ↔
      (2:ℝ) ^ h * t ∈ dyadicInterval n ((2:ℝ) ^ h * x) := by
    intro t
    unfold dyadicInterval
    have : (2:ℝ) ^ (-n) = 2 ^ h * 2 ^ (-(n + h)) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    rw [Set.mem_Ico, Set.mem_Ico, ← hl, this, ← mul_add, mul_le_mul_iff_right₀ h2,
      mul_lt_mul_iff_right₀ h2]
  unfold haarAverage
  have hm : ∀ n x, MeasurableSet (dyadicInterval n x) := fun _ _ => measurableSet_Ico
  rw [← integral_indicator (hm _ _), ← integral_indicator (hm _ _)]
  have : (dyadicInterval (n + h) x).indicator (fun t => f ((2:ℝ) ^ h * t)) =
      fun t => (dyadicInterval n ((2:ℝ) ^ h * x)).indicator f ((2:ℝ) ^ h * t) := by
    ext t
    by_cases ht : t ∈ dyadicInterval (n + h) x
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((hmem t).1 ht)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem fun h' => ht ((hmem t).2 h')]
  rw [this, Measure.integral_comp_mul_left, smul_smul, abs_of_pos (by positivity)]
  congr 1
  rw [← zpow_neg, ← zpow_add₀ two_ne_zero]; congr 1; ring

private theorem diff_dil (n h : ℤ) (f : ℝ → ℂ) (x : ℝ) :
    haarDifference (n + h) (fun t => f ((2:ℝ) ^ h * t)) x = haarDifference n f ((2:ℝ) ^ h * x) := by
  unfold haarDifference
  rw [avg_dil, show n + h - 1 = (n - 1) + h by ring, avg_dil]

private theorem tensor_dil {d : ℕ} (n h : Fin d → ℤ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    tensorHaarDifference (n + h) (fun x => f fun j => (2:ℝ) ^ h j * x j) x =
      tensorHaarDifference n f fun j => (2:ℝ) ^ h j * x j := by
  unfold tensorHaarDifference
  generalize List.finRange d = l
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, Pi.add_apply]
    rw [← diff_dil (n i) (h i)]
    congr 1; ext s
    have hu : (fun j => (2:ℝ) ^ h j * Function.update x i s j) =
        Function.update (fun j => (2:ℝ) ^ h j * x j) i ((2:ℝ) ^ h i * s) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [← hu]; exact ih _

private theorem tensorHaarDifference_congr_ae (n : Fin d → ℤ) {F G : (Fin d → ℝ) → ℂ}
    (h : F =ᵐ[volume] G) : tensorHaarDifference n F =ᵐ[volume] tensorHaarDifference n G := by
  unfold tensorHaarDifference
  generalize List.finRange d = l
  induction l with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldr_cons]
    filter_upwards [ae_ae_update i ih] with x hx
    exact (diff_congr (n i) hx (x i))

private theorem isDilationCovariant_of_coeFn {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : LpFamily d p}
    (hS : ∀ (n : Fin d → ℤ) (f : LpSpace d p), S n f =ᵐ[volume] tensorHaarDifference n f) :
    IsDilationCovariant S := by
  intro n h f g hg
  have q := qmp_dil h
  have e1 := q.ae_eq_comp (hS n f)
  refine (hS (n + h) g).trans (Filter.EventuallyEq.trans ?_ e1.symm)
  refine (tensorHaarDifference_congr_ae (n + h) hg).trans ?_
  exact Filter.Eventually.of_forall fun x => tensor_dil n h f x

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Shifting the array `Λ` by `h` does not change the strong `L^p` bound of the maximal sum
of a dilation covariant family (tex:509-514, 591-628). -/
theorem IsDilationCovariant.eLpNorm_maximalSum_shift (hp' : p < ⊤) {T : LpFamily d p}
    (hT : IsDilationCovariant T) (Λ : ℕ → (Fin d → ℤ) → ℂ) {A : ℝ≥0∞}
    (hA : ∀ f : LpSpace d p,
      eLpNorm (maximalSum Λ fun n => T n f) p volume ≤ A * eLpNorm f p volume)
    (h : Fin d → ℤ) (f : LpSpace d p) :
    eLpNorm (maximalSum (fun k n => Λ k (n + h)) fun n => T n f) p volume ≤
      A * eLpNorm f p volume := by
  have hp0 : p ≠ ⊤ := hp'.ne
  have key := hA (dilLp h f)
  rw [eLpNorm_congr_ae (maximalSum_dil hp0 hT Λ h f),
    eLpNorm_comp_dil hp0 h (aesm_maximalSum _ _), eLpNorm_dilLp hp0 h f,
    mul_left_comm] at key
  have h0 : dilC h ^ (1 / p).toReal ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (dilC_ne_zero h)) (dilC_ne_top h)).ne'
  have h1 : dilC h ^ (1 / p).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (dilC_ne_top h)
  exact (ENNReal.mul_le_mul_iff_right h0 h1).1 key

/-- Shifting the array `Λ` by `h` does not change the weak `L^p` bound of the maximal sum
of a dilation covariant family (tex:509-514, 591-628). -/
theorem IsDilationCovariant.weakLpNorm_maximalSum_shift (hp' : p < ⊤) {T : LpFamily d p}
    (hT : IsDilationCovariant T) (Λ : ℕ → (Fin d → ℤ) → ℂ) {A : ℝ≥0∞}
    (hA : ∀ f : LpSpace d p,
      weakLpNorm (maximalSum Λ fun n => T n f) p ≤ A * eLpNorm f p volume)
    (h : Fin d → ℤ) (f : LpSpace d p) :
    weakLpNorm (maximalSum (fun k n => Λ k (n + h)) fun n => T n f) p ≤
      A * eLpNorm f p volume := by
  have hp0 : p ≠ ⊤ := hp'.ne
  have key := hA (dilLp h f)
  rw [weakLpNorm_congr_ae p (maximalSum_dil hp0 hT Λ h f), weakLpNorm_comp_dil,
    eLpNorm_dilLp hp0 h f, mul_left_comm] at key
  have e : (1 / p).toReal = 1 / p.toReal := by simp [ENNReal.toReal_inv]
  rw [e] at key
  have h0 : dilC h ^ (1 / p.toReal) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (dilC_ne_zero h)) (dilC_ne_top h)).ne'
  have h1 : dilC h ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (dilC_ne_top h)
  exact (ENNReal.mul_le_mul_iff_right h0 h1).1 key

/-- The Haar family `{ΔH_n}` on `L^p(ℝ^d)`, `1 < p < ∞`, is dilation covariant
(tex:512-513). -/
theorem isDilationCovariant_haarL (hp : 1 < p) (hp' : p < ⊤) :
    IsDilationCovariant (d := d) fun n => haarL p n :=
  isDilationCovariant_of_coeFn fun n f => coeFn_haarL hp hp' n f

end FourierHaarMultipliers
