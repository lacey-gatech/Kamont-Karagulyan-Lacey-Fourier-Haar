-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Operators with a symbol

Source: Blueprint section 0 (`docs/BLUEPRINT-PHASE4-2026-12-12.md`), the definition of
"`T` has symbol `m`" used in the proof of Theorem T1 (tex:670-711), with the closure properties
under composition, finite sums, scalar multiples, a.e. changes of the symbol, and uniqueness
(Schwartz functions are dense in `L^p` and `f = (f^)^∨`).
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff SchwartzMap

variable {d : ℕ}

/-- The character `e^{2πi x·ξ}` of `ℝ^d`. -/
@[expose] noncomputable def planeWave (x ξ : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ j, (x j : ℂ) * ξ j)

/-- The inverse Fourier integral `∫ e^{2πi x·ξ} g(ξ) dξ`. At `-ξ` it is the Fourier transform. -/
@[expose] noncomputable def invFourier (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ ξ, planeWave x ξ * g ξ

/-- The character as a product over the coordinates. -/
theorem planeWave_eq_prod (x ξ : Fin d → ℝ) :
    planeWave x ξ = ∏ j, Complex.exp (2 * Real.pi * Complex.I * (x j * ξ j)) := by
  unfold planeWave
  rw [Finset.mul_sum, Complex.exp_sum]

/-- `planeWave` is jointly continuous. -/
theorem continuous_planeWave :
    Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) => planeWave q.1 q.2) := by
  unfold planeWave
  fun_prop

/-- `planeWave` is continuous in the first variable. -/
theorem continuous_planeWave_left (ξ : Fin d → ℝ) : Continuous (fun x => planeWave x ξ) :=
  continuous_planeWave.comp (Continuous.prodMk_left ξ)

/-- `planeWave` is continuous in the second variable. -/
theorem continuous_planeWave_right (x : Fin d → ℝ) : Continuous (fun ξ => planeWave x ξ) :=
  continuous_planeWave.comp (Continuous.prodMk_right x)

/-- `planeWave` is jointly measurable. -/
theorem measurable_planeWave :
    Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => planeWave q.1 q.2) :=
  continuous_planeWave.measurable

/-- `planeWave` is measurable in the first variable. -/
theorem measurable_planeWave_left (ξ : Fin d → ℝ) : Measurable (fun x => planeWave x ξ) :=
  (continuous_planeWave_left ξ).measurable

/-- `planeWave` is measurable in the second variable. -/
theorem measurable_planeWave_right (x : Fin d → ℝ) : Measurable (fun ξ => planeWave x ξ) :=
  (continuous_planeWave_right x).measurable

/-- The character has modulus one. -/
theorem norm_planeWave (x ξ : Fin d → ℝ) : ‖planeWave x ξ‖ = 1 := by
  unfold planeWave
  rw [Complex.norm_exp]
  have : (2 * (Real.pi : ℂ) * Complex.I * ∑ j, (x j : ℂ) * ξ j) =
      ((2 * Real.pi * ∑ j, x j * ξ j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul]
  simp

/-- The character is additive in the second variable. -/
theorem planeWave_add_right (x ξ η : Fin d → ℝ) :
    planeWave x (ξ + η) = planeWave x ξ * planeWave x η := by
  unfold planeWave
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Complex.ofReal_add]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 2
  ext j
  ring

/-- The character is symmetric. -/
theorem planeWave_comm (x ξ : Fin d → ℝ) : planeWave x ξ = planeWave ξ x := by
  unfold planeWave
  congr 3
  ext j
  ring

/-- The character is additive in the first variable. -/
theorem planeWave_add_left (x y ξ : Fin d → ℝ) :
    planeWave (x + y) ξ = planeWave x ξ * planeWave y ξ := by
  rw [planeWave_comm, planeWave_add_right, planeWave_comm ξ x, planeWave_comm ξ y]

/-- Moving a sign from the first variable to the second. -/
theorem planeWave_neg_left (x ξ : Fin d → ℝ) : planeWave (-x) ξ = planeWave x (-ξ) := by
  unfold planeWave
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply, Complex.ofReal_neg]
  ring

/-- Moving a sign from the second variable to the first. -/
theorem planeWave_neg_right (x ξ : Fin d → ℝ) : planeWave x (-ξ) = planeWave (-x) ξ :=
  (planeWave_neg_left x ξ).symm

/-- A bounded measurable multiple of an integrable function is integrable. -/
theorem integrable_mul_of_bounded {m g : (Fin d → ℝ) → ℂ} (hm : Measurable m)
    (hb : ∃ C : ℝ, ∀ ξ, ‖m ξ‖ ≤ C) (hg : Integrable g volume) :
    Integrable (fun ξ => m ξ * g ξ) volume := by
  obtain ⟨C, hC⟩ := hb
  have := Integrable.bdd_mul (c := C) hg hm.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  exact this

/-- The sup bound `‖invFourier g x‖ ≤ ∫ ‖g‖`. -/
theorem norm_invFourier_le {g : (Fin d → ℝ) → ℂ} (x : Fin d → ℝ) :
    ‖invFourier g x‖ ≤ ∫ ξ, ‖g ξ‖ := by
  unfold invFourier
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_planeWave, one_mul]

/-- `invFourier g` is continuous for integrable `g`. -/
theorem continuous_invFourier {g : (Fin d → ℝ) → ℂ} (hg : Integrable g volume) :
    Continuous (invFourier g) := by
  unfold invFourier
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖) ?_ ?_ hg.norm ?_
  · intro x
    exact (measurable_planeWave_right x).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro x
    exact Filter.Eventually.of_forall fun ξ => by
      simp only [norm_mul, norm_planeWave, one_mul, le_refl]
  · exact Filter.Eventually.of_forall fun ξ =>
      (continuous_planeWave_left ξ).mul continuous_const

/-- `invFourier` only depends on the a.e. class of `g`. -/
theorem invFourier_congr_ae {g h : (Fin d → ℝ) → ℂ} (hgh : g =ᵐ[volume] h) (x : Fin d → ℝ) :
    invFourier g x = invFourier h x := by
  unfold invFourier
  refine integral_congr_ae ?_
  filter_upwards [hgh] with ξ hξ
  rw [hξ]

/-- `invFourier` is additive on integrable functions. -/
theorem invFourier_add {g h : (Fin d → ℝ) → ℂ} (hg : Integrable g volume)
    (hh : Integrable h volume) (x : Fin d → ℝ) :
    invFourier (fun ξ => g ξ + h ξ) x = invFourier g x + invFourier h x := by
  unfold invFourier
  simp only [mul_add]
  exact integral_add ((integrable_mul_of_bounded (measurable_planeWave_right x)
    ⟨1, fun ξ => (norm_planeWave x ξ).le⟩ hg)) (integrable_mul_of_bounded
    (measurable_planeWave_right x) ⟨1, fun ξ => (norm_planeWave x ξ).le⟩ hh)

/-- `invFourier` commutes with scalar multiples. -/
theorem invFourier_smul (c : ℂ) (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    invFourier (fun ξ => c * g ξ) x = c * invFourier g x := by
  unfold invFourier
  rw [← integral_const_mul]
  congr 1
  ext ξ
  ring

/-- `invFourier` commutes with finite sums of integrable functions. -/
theorem invFourier_sum {ι : Type*} (s : Finset ι) {g : ι → (Fin d → ℝ) → ℂ}
    (hg : ∀ i ∈ s, Integrable (g i) volume) (x : Fin d → ℝ) :
    invFourier (fun ξ => ∑ i ∈ s, g i ξ) x = ∑ i ∈ s, invFourier (g i) x := by
  unfold invFourier
  simp only [Finset.mul_sum]
  exact integral_finsetSum s fun i hi => integrable_mul_of_bounded
    (measurable_planeWave_right x) ⟨1, fun ξ => (norm_planeWave x ξ).le⟩ (hg i hi)


section Schwartz

open FourierTransform

private abbrev EuS (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem planeWave_toLp (x ξ : Fin d → ℝ) :
    planeWave x ξ = Complex.exp (↑(2 * Real.pi * inner ℝ (WithLp.toLp 2 ξ) (WithLp.toLp 2 x)) *
      Complex.I) := by
  unfold planeWave
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private theorem integral_toLp (F : EuS d → ℂ) :
    ∫ v, F v = ∫ ξ : Fin d → ℝ, F (WithLp.toLp 2 ξ) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  exact (h.integral_comp' F).symm

private theorem integrable_toLp {F : EuS d → ℂ} (hF : Integrable F volume) :
    Integrable (fun ξ : Fin d → ℝ => F (WithLp.toLp 2 ξ)) volume :=
  (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_of_integrable hF

/-- `invFourier f (-ξ)` is the Fourier transform on `EuclideanSpace`. -/
private theorem invFourier_neg_eq (f : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    invFourier f (-ξ) =
      𝓕 (fun v : EuS d => f (WithLp.ofLp v)) (WithLp.toLp 2 ξ) := by
  rw [Real.fourier_eq, integral_toLp]
  unfold invFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply]
  rw [planeWave_neg_left, planeWave_toLp]
  rw [smul_eq_mul, WithLp.toLp_neg, inner_neg_left]

private theorem invFourier_comp_toLp (G : EuS d → ℂ) (x : Fin d → ℝ) :
    invFourier (fun ξ : Fin d → ℝ => G (WithLp.toLp 2 ξ)) x = 𝓕⁻ G (WithLp.toLp 2 x) := by
  rw [Real.fourierInv_eq', integral_toLp]
  unfold invFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [planeWave_toLp, smul_eq_mul]

/-- Fourier inversion for Schwartz functions on `ℝ^d`: `f` is the inverse Fourier integral of
its own (integrable) Fourier transform `ξ ↦ invFourier f (-ξ)` (tex:670-711, §0). -/
theorem schwartz_eq_invFourier (f : 𝓢(Fin d → ℝ, ℂ)) :
    Integrable (fun ξ => invFourier f (-ξ)) volume ∧
      ∀ x, f x = invFourier (fun ξ => invFourier f (-ξ)) x := by
  let e : EuS d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let f' : 𝓢(EuS d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hf' : ∀ v, f' v = f (WithLp.ofLp v) := fun v => rfl
  have key : (fun ξ : Fin d → ℝ => invFourier f (-ξ)) =
      fun ξ => (𝓕 f') (WithLp.toLp 2 ξ) := by
    ext ξ
    rw [invFourier_neg_eq]
    rfl
  rw [key]
  refine ⟨integrable_toLp (𝓕 f').integrable, fun x => ?_⟩
  rw [invFourier_comp_toLp]
  have := congrArg (fun g : 𝓢(EuS d, ℂ) => g (WithLp.toLp 2 x))
    (fourierInv_fourier_eq f' : 𝓕⁻ (𝓕 f') = f')
  rw [hf'] at this
  rw [← this, SchwartzMap.fourierInv_coe]

end Schwartz

section Symbol

variable {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]

/-- The bounded operator `T` on `L^p(ℝ^d)` has the symbol `m`: it maps `∫ e^{2πi x·ξ} g(ξ) dξ` to
`∫ e^{2πi x·ξ} m(ξ) g(ξ) dξ`, for integrable `g`. -/
structure HasSymbol {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : LpSpace d p →L[ℂ] LpSpace d p)
    (m : (Fin d → ℝ) → ℂ) : Prop where
  measurable : Measurable m
  exists_bound : ∃ C : ℝ, ∀ ξ, ‖m ξ‖ ≤ C
  ae_eq : ∀ (f : LpSpace d p) (g : (Fin d → ℝ) → ℂ), Integrable g volume →
    f =ᵐ[volume] invFourier g → T f =ᵐ[volume] invFourier fun ξ => m ξ * g ξ

/-- The identity has symbol `1`. -/
theorem hasSymbol_id : HasSymbol (ContinuousLinearMap.id ℂ (LpSpace d p)) fun _ => 1 where
  measurable := measurable_const
  exists_bound := ⟨1, fun _ => by simp⟩
  ae_eq f g _ hfg := by
    simp only [ContinuousLinearMap.id_apply, one_mul]
    exact hfg

/-- Composition multiplies symbols. -/
theorem HasSymbol.comp {T S : LpSpace d p →L[ℂ] LpSpace d p} {m m' : (Fin d → ℝ) → ℂ}
    (hT : HasSymbol T m) (hS : HasSymbol S m') :
    HasSymbol (T.comp S) fun ξ => m ξ * m' ξ where
  measurable := hT.measurable.mul hS.measurable
  exists_bound := by
    obtain ⟨C, hC⟩ := hT.exists_bound
    obtain ⟨C', hC'⟩ := hS.exists_bound
    refine ⟨C * C', fun ξ => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hC ξ) (hC' ξ) (norm_nonneg _) ((norm_nonneg _).trans (hC ξ))
  ae_eq f g hg hfg := by
    have h1 := hS.ae_eq f g hg hfg
    have h2 := hT.ae_eq (S f) _ (integrable_mul_of_bounded hS.measurable hS.exists_bound hg) h1
    simp only [ContinuousLinearMap.comp_apply]
    refine h2.trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [mul_assoc]

/-- Finite sums add symbols. -/
theorem HasSymbol.sum {ι : Type*} (s : Finset ι) {T : ι → LpSpace d p →L[ℂ] LpSpace d p}
    {m : ι → (Fin d → ℝ) → ℂ} (hT : ∀ i ∈ s, HasSymbol (T i) (m i)) :
    HasSymbol (∑ i ∈ s, T i) fun ξ => ∑ i ∈ s, m i ξ where
  measurable := Finset.measurable_fun_sum s fun i hi => (hT i hi).measurable
  exists_bound := by
    choose! C hC using fun i hi => (hT i hi).exists_bound
    refine ⟨∑ i ∈ s, C i, fun ξ => ?_⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hC i hi ξ)
  ae_eq f g hg hfg := by
    have h1 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ i ∈ s,
        T i f x = invFourier (fun ξ => m i ξ * g ξ) x :=
      (Filter.eventually_all_finset s).2 fun i hi => (hT i hi).ae_eq f g hg hfg
    have h2 : ⇑((∑ i ∈ s, T i) f) =ᵐ[volume] fun x => ∑ i ∈ s, T i f x := by
      have := Lp.coeFn_finsetSum s (fun i => T i f)
      rw [sum_apply]
      exact this.trans (Filter.Eventually.of_forall fun x => by simp only [Finset.sum_apply])
    filter_upwards [h2, h1] with x hx1 hx2
    rw [hx1, Finset.sum_congr rfl hx2, ← invFourier_sum s
      (fun i hi => integrable_mul_of_bounded (hT i hi).measurable (hT i hi).exists_bound hg) x]
    simp only [Finset.sum_mul]

/-- Scalar multiples scale the symbol. -/
theorem HasSymbol.const_smul {T : LpSpace d p →L[ℂ] LpSpace d p} {m : (Fin d → ℝ) → ℂ}
    (hT : HasSymbol T m) (c : ℂ) : HasSymbol (c • T) fun ξ => c * m ξ where
  measurable := hT.measurable.const_mul c
  exists_bound := by
    obtain ⟨C, hC⟩ := hT.exists_bound
    refine ⟨‖c‖ * C, fun ξ => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC ξ) (norm_nonneg _)
  ae_eq f g hg hfg := by
    have h1 := hT.ae_eq f g hg hfg
    filter_upwards [Lp.coeFn_smul c (T f), h1] with x hx1 hx2
    simp only [smul_apply]
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, ← invFourier_smul]
    simp only [mul_assoc]

/-- A symbol may be changed on a null set. -/
theorem HasSymbol.congr {T : LpSpace d p →L[ℂ] LpSpace d p} {m m' : (Fin d → ℝ) → ℂ}
    (hT : HasSymbol T m) (hm' : Measurable m') (hb : ∃ C : ℝ, ∀ ξ, ‖m' ξ‖ ≤ C)
    (h : m =ᵐ[volume] m') : HasSymbol T m' where
  measurable := hm'
  exists_bound := hb
  ae_eq f g hg hfg := by
    filter_upwards [hT.ae_eq f g hg hfg] with x hx
    rw [hx]
    exact invFourier_congr_ae (by filter_upwards [h] with ξ hξ; rw [hξ]) x

/-- Uniqueness: two operators on `L^p`, `p < ∞`, with the same symbol are equal. -/
theorem HasSymbol.ext (hp' : p < ⊤) {T S : LpSpace d p →L[ℂ] LpSpace d p}
    {m : (Fin d → ℝ) → ℂ} (hT : HasSymbol T m) (hS : HasSymbol S m) : T = S := by
  have hclosed : IsClosed {f : LpSpace d p | T f = S f} :=
    isClosed_eq T.continuous S.continuous
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure (Fin d → ℝ))) :=
    SchwartzMap.denseRange_toLpCLM hp'.ne
  have hall : ∀ f : LpSpace d p, T f = S f := by
    intro f
    have hsub : Set.range (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure (Fin d → ℝ))) ⊆
        {f : LpSpace d p | T f = S f} := by
      rintro _ ⟨φ, rfl⟩
      obtain ⟨hint, hinv⟩ := schwartz_eq_invFourier φ
      have hφ : (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure (Fin d → ℝ)) φ :
          LpSpace d p) =ᵐ[volume] invFourier fun ξ => invFourier φ (-ξ) := by
        filter_upwards [SchwartzMap.coeFn_toLp φ p (volume : Measure (Fin d → ℝ))] with x hx
        rw [SchwartzMap.toLpCLM_apply, hx, ← hinv x]
      exact Lp.ext ((hT.ae_eq _ _ hint hφ).trans (hS.ae_eq _ _ hint hφ).symm)
    exact hclosed.closure_subset_iff.2 hsub (hdense.closure_range ▸ Set.mem_univ f)
  exact ContinuousLinearMap.ext hall

end Symbol

end FourierHaarMultipliers
