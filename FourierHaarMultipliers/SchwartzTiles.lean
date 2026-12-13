-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TorusCube

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Auxiliary Schwartz functions

Support for the proof of Theorem T3 (tex:717-1006), blueprint section on the tiles. Three
statements about Schwartz functions on `ℝ^d`: the sums over the lattice translates `x + ℤ^d` of
a Schwartz function are bounded, a Schwartz function whose Fourier transform is `1` on the closed
unit cube, and a Schwartz function that has no zero on the unit cube and whose Fourier transform
is supported in `(-1/2,1/2)^d`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff SchwartzMap FourierTransform

variable {d : ℕ}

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

private noncomputable def toEu (d : ℕ) : EuS d ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

/-- Every Schwartz function is the inverse Fourier transform of a Schwartz function. -/
private theorem exists_schwartz_invFourier_eq (g : 𝓢(Fin d → ℝ, ℂ)) :
    ∃ ψ : 𝓢(Fin d → ℝ, ℂ), ∀ x, ψ x = invFourier g x := by
  let g' : 𝓢(EuS d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEu d) g
  let h : 𝓢(EuS d, ℂ) := 𝓕⁻ g'
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEu d).symm h, fun x => ?_⟩
  have e1 : invFourier (fun ξ : Fin d → ℝ => g' (WithLp.toLp 2 ξ)) x =
      𝓕⁻ (g' : EuS d → ℂ) (WithLp.toLp 2 x) :=
    invFourier_comp_toLp (g' : EuS d → ℂ) x
  have e2 : (fun ξ : Fin d → ℝ => g' (WithLp.toLp 2 ξ)) = g := rfl
  rw [e2] at e1
  rw [e1, ← SchwartzMap.fourierInv_coe]
  rfl

/-- Every Schwartz function is the Fourier transform of a Schwartz function. -/
private theorem exists_schwartz_fourier_eq (g : 𝓢(Fin d → ℝ, ℂ)) :
    ∃ ψ : 𝓢(Fin d → ℝ, ℂ), ∀ ξ, invFourier ψ (-ξ) = g ξ := by
  let g' : 𝓢(EuS d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEu d) g
  let h : 𝓢(EuS d, ℂ) := 𝓕⁻ g'
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEu d).symm h, fun ξ => ?_⟩
  rw [invFourier_neg_eq]
  have : (fun v : EuS d => (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEu d).symm h)
      (WithLp.ofLp v)) = ⇑h := rfl
  rw [this]
  have := congrArg (fun g : 𝓢(EuS d, ℂ) => g (WithLp.toLp 2 ξ))
    (FourierTransform.fourier_fourierInv_eq g' : 𝓕 (𝓕⁻ g') = g')
  simp only at this
  rw [← SchwartzMap.fourier_coe]
  exact this


/-- The tensor product of a one-dimensional smooth compactly supported function is Schwartz. -/
private theorem exists_schwartz_prod (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ∃ g : 𝓢(Fin d → ℝ, ℂ), ∀ ξ, g ξ = ∏ j, ((b (ξ j) : ℝ) : ℂ) := by
  have h1 : ContDiff ℝ ∞ (fun ξ : Fin d → ℝ => ∏ j, ((b (ξ j) : ℝ) : ℂ)) := by
    refine contDiff_prod fun j _ => ?_
    exact Complex.ofRealCLM.contDiff.comp
      (hb.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff)
  have h2 : HasCompactSupport (fun ξ : Fin d → ℝ => ∏ j, ((b (ξ j) : ℝ) : ℂ)) := by
    refine HasCompactSupport.intro (K := Set.pi Set.univ fun _ => tsupport b)
      (isCompact_univ_pi fun _ => hc) fun ξ hξ => ?_
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hξ
    obtain ⟨j, hj⟩ := hξ
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp only [image_eq_zero_of_notMem_tsupport hj, Complex.ofReal_zero])
  exact ⟨h2.toSchwartzMap h1, fun ξ => rfl⟩

/-- A Schwartz function whose Fourier transform is `1` on the closed unit cube. -/
theorem exists_schwartz_reproducing (d : ℕ) :
    ∃ ψ : 𝓢(Fin d → ℝ, ℂ), ∀ θ : Fin d → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
      ∫ z, ψ z * planeWave z (-θ) = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨g, hg⟩ := exists_schwartz_prod (d := d) b b.contDiff b.hasCompactSupport
  obtain ⟨ψ, hψ⟩ := exists_schwartz_fourier_eq g
  refine ⟨ψ, fun θ hθ => ?_⟩
  have h1 : ∫ z, ψ z * planeWave z (-θ) = invFourier ψ (-θ) := by
    unfold invFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [planeWave_comm, mul_comm]
  rw [h1, hψ, hg]
  refine Finset.prod_eq_one fun j _ => ?_
  have : b (θ j) = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hr : b.rIn = 1 / 2 := rfl
    rw [hr]
    obtain ⟨h3, h4⟩ := hθ j
    constructor <;> linarith
  simp only [this, Complex.ofReal_one]

/-- The one-dimensional Fourier integral of a bump. -/
private noncomputable def bumpFT (b : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ s : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * (s : ℂ))) * ((b s : ℝ) : ℂ)

private theorem bumpFT_re (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    (bumpFT b x).re = ∫ s, b s * Real.cos (2 * Real.pi * x * s) := by
  unfold bumpFT
  have hbi : Integrable (fun s : ℝ => ((b s : ℝ) : ℂ)) :=
    (Continuous.integrable_of_hasCompactSupport b.continuous b.hasCompactSupport).ofReal
  have hi : Integrable (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I *
      ((x : ℂ) * (s : ℂ))) * ((b s : ℝ) : ℂ)) := by
    refine hbi.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun s => ?_)
    have : 2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) * (s : ℂ)) =
        ((2 * Real.pi * x * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have := integral_re hi
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) * (s : ℂ)) =
      ((2 * Real.pi * x * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp only [e, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private theorem bumpFT_lower (b : ContDiffBump (0 : ℝ)) (hb : b.rOut ≤ 1 / 4) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, c0 ≤ ‖bumpFT b x‖ := by
  let F : ℝ → ℝ := fun x => ∫ s, b s * Real.cos (2 * Real.pi * x * s)
  have hFc : Continuous F := by
    refine continuous_of_dominated (bound := fun s => |b s|) (fun x => ?_) (fun x => ?_)
      ?_ ?_
    · exact (b.continuous.mul (by fun_prop)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · exact (Continuous.integrable_of_hasCompactSupport b.continuous.abs
        b.hasCompactSupport.abs)
    · exact Filter.Eventually.of_forall fun s => by fun_prop
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < F x := by
    intro x hx
    have hcont : Continuous fun s : ℝ => b s * Real.cos (2 * Real.pi * x * s) :=
      b.continuous.mul (by fun_prop)
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) ?_ ?_ ?_
    · exact b.hasCompactSupport.mul_right
    · intro s
      change 0 ≤ b s * Real.cos (2 * Real.pi * x * s)
      by_cases hs : b s = 0
      · simp only [hs, zero_mul, le_refl]
      · refine mul_nonneg b.nonneg (Real.cos_nonneg_of_mem_Icc ?_)
        have hs' : s ∈ Metric.ball (0 : ℝ) b.rOut := by
          rw [← b.support_eq]; exact hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs'
        obtain ⟨h1, h2⟩ := hx
        have hp := Real.pi_pos
        have h3 : x * s ≤ 1 / 4 := by nlinarith
        have h4 : -(1 / 4) ≤ x * s := by nlinarith
        constructor <;> nlinarith
    · simp only [mul_zero, Real.cos_zero, mul_one]
      rw [b.one_of_mem_closedBall (by simp [b.rIn_pos.le])]
      exact one_ne_zero
  obtain ⟨x0, hx0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hFc.continuousOn
  refine ⟨F x0, hpos x0 hx0, fun x hx => ?_⟩
  calc F x0 ≤ F x := hmin hx
    _ = (bumpFT b x).re := (bumpFT_re b x).symm
    _ ≤ ‖bumpFT b x‖ := Complex.re_le_norm _

private theorem invFourier_prod (b : ℝ → ℝ) (x : Fin d → ℝ) :
    invFourier (fun ξ : Fin d → ℝ => ∏ j, ((b (ξ j) : ℝ) : ℂ)) x = ∏ j, bumpFT b (x j) := by
  unfold invFourier bumpFT
  have h := integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin d) (E := fun _ => ℝ)
    (μ := fun _ => (volume : Measure ℝ))
    (fun j s => Complex.exp (2 * Real.pi * Complex.I * ((x j : ℂ) * (s : ℂ))) *
      ((b s : ℝ) : ℂ))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [planeWave_eq_prod, ← Finset.prod_mul_distrib]

/-- A Schwartz function with no zero on the unit cube whose Fourier transform `B` is supported in
the open cube `(-1/2,1/2)^d`. -/
theorem exists_schwartz_bandlimited (d : ℕ) :
    ∃ (η : 𝓢(Fin d → ℝ, ℂ)) (B : (Fin d → ℝ) → ℂ), Integrable B volume ∧
      (∀ ξ, B ξ ≠ 0 → ∀ i, |ξ i| < 1 / 2) ∧ (∀ x, η x = invFourier B x) ∧
      ∃ c : ℝ≥0, 0 < c ∧ ∀ x ∈ unitCube d, (c : ℝ≥0∞) ≤ ‖η x‖ₑ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  obtain ⟨g, hg⟩ := exists_schwartz_prod (d := d) b b.contDiff b.hasCompactSupport
  obtain ⟨η, hη⟩ := exists_schwartz_invFourier_eq g
  obtain ⟨c0, hc0, hlow⟩ := bumpFT_lower b (le_of_eq rfl)
  refine ⟨η, g, g.integrable, fun ξ hξ i => ?_, hη, ⟨⟨c0 ^ d, pow_nonneg hc0.le d⟩, ?_, ?_⟩⟩
  · rw [hg] at hξ
    have : b (ξ i) ≠ 0 := by
      intro h0
      exact hξ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [h0, Complex.ofReal_zero]))
    have hs' : ξ i ∈ Metric.ball (0 : ℝ) b.rOut := by
      rw [← b.support_eq]; exact this
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs'
    have : b.rOut = 1 / 4 := rfl
    rw [this] at hs'
    linarith
  · exact_mod_cast pow_pos hc0 d
  · intro x hx
    have e : (g : (Fin d → ℝ) → ℂ) = fun ξ => ∏ j, ((b (ξ j) : ℝ) : ℂ) := funext hg
    rw [hη, e, invFourier_prod b, ← ofReal_norm, norm_prod]
    have h1 : c0 ^ d ≤ ∏ j, ‖bumpFT b (x j)‖ := by
      have : c0 ^ d = ∏ _j : Fin d, c0 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [this]
      exact Finset.prod_le_prod₀ (fun _ _ => hc0.le) fun j _ => hlow _ ⟨(hx j).1, (hx j).2.le⟩
    exact (ENNReal.ofReal_coe_nnreal (p := ⟨c0 ^ d, pow_nonneg hc0.le d⟩)).symm.le.trans
      (ENNReal.ofReal_le_ofReal h1)

private lemma tsum_pi_prod_ennreal (f : ℤ → ℝ≥0∞) (d : ℕ) :
    ∑' h : Fin d → ℤ, ∏ j, f (h j) = (∑' z, f z) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod' (f := fun c : ℤ × (Fin d → ℤ) => f c.1 * ∏ j : Fin d, f (c.2 j)), pow_succ']
    simp only [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

/-- The decay profile. -/
private noncomputable def decayProfile (l : ℤ) : ℝ := 4 * ((1 + |(l : ℝ)|) ^ 2)⁻¹

private theorem summable_decayProfile : Summable decayProfile := by
  have h : Summable fun n : ℕ => 4 * ((1 + (n : ℝ)) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using this.mul_left 4
  refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩
  · simpa only [decayProfile, Int.cast_natCast, Nat.abs_cast] using h
  · simpa only [decayProfile, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using h

private theorem inv_sq_le_decayProfile {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (l : ℤ) :
    ((1 + |t + (l : ℝ)|) ^ 2)⁻¹ ≤ decayProfile l := by
  have h1 : (1 + |(l : ℝ)|) / 2 ≤ 1 + |t + (l : ℝ)| := by
    rcases le_or_gt 0 (l : ℝ) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
      linarith
    · have hl : (l : ℝ) ≤ -1 := by
        have h' : l < 0 := by exact_mod_cast h
        have : l ≤ -1 := by omega
        exact_mod_cast this
      rw [abs_of_neg h, abs_of_nonpos (by linarith)]
      linarith
  have h2 : ((1 + |t + (l : ℝ)|) ^ 2)⁻¹ ≤ (((1 + |(l : ℝ)|) / 2) ^ 2)⁻¹ := by
    have hpos : 0 < (1 + |(l : ℝ)|) / 2 := by positivity
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le h1 2)
  refine h2.trans (le_of_eq ?_)
  unfold decayProfile
  rw [div_pow, inv_div]
  ring

private theorem schwartz_decay_prod (ψ : 𝓢(Fin d → ℝ, ℂ)) :
    ∃ C : ℝ, ∀ y : Fin d → ℝ, ‖ψ y‖ ≤ C * ∏ j, ((1 + |y j|) ^ 2)⁻¹ := by
  refine ⟨2 ^ (2 * d) * (Finset.Iic (2 * d, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) ψ,
    fun y => ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2 * d, 0))
    (k := 2 * d) (n := 0) le_rfl le_rfl ψ y
  rw [norm_iteratedFDeriv_zero] at h1
  have hpos : 0 < (1 + ‖y‖) ^ (2 * d) := by positivity
  have h2 : ∏ j, (1 + |y j|) ^ 2 ≤ (1 + ‖y‖) ^ (2 * d) := by
    calc ∏ j, (1 + |y j|) ^ 2 ≤ ∏ _j : Fin d, (1 + ‖y‖) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
          have : |y j| ≤ ‖y‖ := by
            have := norm_le_pi_norm y j
            simpa only [Real.norm_eq_abs] using this
          gcongr
      _ = (1 + ‖y‖) ^ (2 * d) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have h3 : ∏ j, ((1 + |y j|) ^ 2)⁻¹ = (∏ j, (1 + |y j|) ^ 2)⁻¹ := by
    rw [Finset.prod_inv_distrib]
  rw [h3]
  have hp2 : 0 < ∏ j, (1 + |y j|) ^ 2 := Finset.prod_pos fun j _ => by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp2]
  calc ‖ψ y‖ * ∏ j, (1 + |y j|) ^ 2 ≤ ‖ψ y‖ * (1 + ‖y‖) ^ (2 * d) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = (1 + ‖y‖) ^ (2 * d) * ‖ψ y‖ := mul_comm _ _
    _ ≤ _ := h1

/-- The sums of a Schwartz function over `x + ℤ^d` are bounded. -/
theorem exists_tsum_enorm_schwartz_le (ψ : 𝓢(Fin d → ℝ, ℂ)) :
    ∃ K : ℝ≥0, ∀ x : Fin d → ℝ, ∑' l : Fin d → ℤ, ‖ψ fun i => x i + l i‖ₑ ≤ K := by
  obtain ⟨C, hC⟩ := schwartz_decay_prod ψ
  set F : ℤ → ℝ≥0∞ := fun l => ENNReal.ofReal (decayProfile l) with hF
  have hFfin : ∑' l, F l ≠ ⊤ := by
    rw [hF, ← ENNReal.ofReal_tsum_of_nonneg
      (fun l => by unfold decayProfile; positivity) summable_decayProfile]
    exact ENNReal.ofReal_ne_top
  have hpt : ∀ (t : Fin d → ℝ), (∀ i, 0 ≤ t i ∧ t i < 1) → ∀ m : Fin d → ℤ,
      ‖ψ fun i => t i + m i‖ₑ ≤ ENNReal.ofReal C * ∏ j, F (m j) := by
    intro t ht m
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hC _)).trans ?_
    rw [ENNReal.ofReal_mul' (Finset.prod_nonneg fun j _ => by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)]
    refine mul_le_mul_right ?_ _
    exact Finset.prod_le_prod₀ (fun _ _ => zero_le) fun j _ =>
      ENNReal.ofReal_le_ofReal (inv_sq_le_decayProfile (ht j).1 (ht j).2 (m j))
  refine ⟨(ENNReal.ofReal C * (∑' l, F l) ^ d).toNNReal, fun x => ?_⟩
  have hne : ENNReal.ofReal C * (∑' l, F l) ^ d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hFfin)
  rw [ENNReal.coe_toNNReal hne]
  let n : Fin d → ℤ := fun i => ⌊x i⌋
  let t : Fin d → ℝ := fun i => Int.fract (x i)
  have ht : ∀ i, 0 ≤ t i ∧ t i < 1 := fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hre : ∑' l : Fin d → ℤ, ‖ψ fun i => x i + l i‖ₑ =
      ∑' m : Fin d → ℤ, ‖ψ fun i => t i + m i‖ₑ := by
    rw [← (Equiv.addRight n).tsum_eq (fun m => ‖ψ fun i => t i + m i‖ₑ)]
    refine tsum_congr fun l => ?_
    congr 3
    ext i
    simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add, t, n, Int.fract]
    ring
  rw [hre]
  calc ∑' m : Fin d → ℤ, ‖ψ fun i => t i + m i‖ₑ
      ≤ ∑' m : Fin d → ℤ, ENNReal.ofReal C * ∏ j, F (m j) := tsum_le_tsum (hpt t ht)
    _ = ENNReal.ofReal C * (∑' l, F l) ^ d := by
        rw [ENNReal.tsum_mul_left, tsum_pi_prod_ennreal F d]

end FourierHaarMultipliers
