-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.FourierSymbol
public import FourierHaarMultipliers.SymbolPairing
public import FourierHaarMultipliers.SymbolOperations
public import FourierHaarMultipliers.SmoothMultiplierKernel
public import FourierHaarMultipliers.TensorHaarKernel
public import FourierHaarMultipliers.Frozen.IsSubordinate
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.SquareFunction
public import Mathlib.Basic.ENNReal.Holder

import FourierHaarMultipliers.KernelSquareFunction
import FourierHaarMultipliers.LpSquareFunction
import FourierHaarMultipliers.TensorOperator
import FourierHaarMultipliers.Frozen.HaarResolution
import FourierHaarMultipliers.Frozen.MaximalSum
import FourierHaarMultipliers.Frozen.TransferenceForward
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The orthant projection

Support for Theorem T1 (tex:221-232, proof tex:670-711; blueprint
`docs/BLUEPRINT-PHASE4-2026-12-12.md`, sections 1 and 2). The source does not construct
this projection (it cites the classical Littlewood-Paley theorem, tex:699-704); here it is built
from the smooth Littlewood-Paley family.

* `hasSymbol_kernelL_multiplierKernel`: the operator `𝒰_𝐧` of the kernel `multiplierKernel χ` has
  the symbol `∏ j, χ(2^{-n_j} ξ_j)` (Fubini and the product structure of the kernel);
* `isSubordinate_of_hasSymbol`: a family with symbols satisfying the band relation is subordinate
  to `multiplierKernel χ`, by uniqueness of symbols;
* `exists_hasSymbol_of_isSubordinate`: the sum of a subordinate family is a bounded operator with
  the sum of the symbols (Theorem T2 with `Λ ≡ 1`);
* `exists_orthantProjection`: the projection to the orthant `{ξ_j > 0}` is bounded on `L^p(ℝ^d)`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

variable {d : ℕ}

section Orthant

variable {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]

private lemma integrable_slice {k : ℝ → ℝ → ℂ} (hk : IsSchurKernel k) (x : ℝ) :
    Integrable (k x) := by
  obtain ⟨a, ha, hr, -⟩ := hk.exists_bound
  exact ⟨(hk.measurable.comp measurable_prodMk_left).aestronglyMeasurable,
    lt_of_le_of_lt (hr x) ha.lt_top⟩

private lemma tensorKernelOperator_multiplierKernel_invFourier {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h0 : χ 0 = 0) (n : Fin d → ℤ)
    (g : (Fin d → ℝ) → ℂ) (hg : Integrable g volume) (x : Fin d → ℝ) :
    tensorKernelOperator (multiplierKernel χ) n (invFourier g) x =
      invFourier (fun ξ => (∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j)) * g ξ) x := by
  obtain ⟨μ, hμ, hK⟩ := isAdaptedKernelFamily_multiplierKernel hχ hc h0
  have hS : ∀ j, IsSchurKernel (multiplierKernel χ (n j)) := fun j =>
    hK.isSchurKernel one_pos (n j)
  set a : (Fin d → ℝ) → ℂ := fun y => ∏ j, multiplierKernel χ (n j) (x j) (y j) with ha_def
  have ha : Integrable a volume := by
    have := Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (fun j => integrable_slice (hS j) (x j))
    simpa only [← volume_pi] using this
  have hint : Integrable (Function.uncurry fun y ξ => a y * (planeWave y ξ * g ξ))
      (volume.prod volume) := by
    have h1 := ha.mul_prod hg
    have h2 := h1.mul_bdd (c := 1)
      continuous_planeWave.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
        rw [norm_planeWave])
    refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    ring
  have hinner : ∀ ξ, ∫ y, a y * planeWave y ξ =
      planeWave x ξ * ∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j) := by
    intro ξ
    have e1 : ∀ y : Fin d → ℝ, a y * planeWave y ξ = ∏ j, (multiplierKernel χ (n j) (x j) (y j) *
        Complex.exp (2 * Real.pi * Complex.I * ((y j : ℂ) * ξ j))) := fun y => by
      rw [planeWave_eq_prod, ha_def, Finset.prod_mul_distrib]
    simp_rw [e1]
    rw [integral_fintype_prod_volume_eq_prod (fun j (t : ℝ) => multiplierKernel χ (n j) (x j) t *
        Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * ξ j)))]
    have e2 : ∀ j, ∫ t : ℝ, multiplierKernel χ (n j) (x j) t *
        Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * ξ j)) =
        χ ((2 : ℝ) ^ (-(n j)) * ξ j) *
          Complex.exp (2 * Real.pi * Complex.I * ((x j : ℂ) * ξ j)) := fun j => by
      have := integral_multiplierKernel_mul_exp hχ hc (n j) (x j) (ξ j)
      exact this
    simp_rw [e2]
    rw [Finset.prod_mul_distrib, planeWave_eq_prod, mul_comm]
  unfold tensorKernelOperator invFourier
  have e3 : ∀ y : Fin d → ℝ, (∏ j, multiplierKernel χ (n j) (x j) (y j)) *
      ∫ ξ, planeWave y ξ * g ξ = ∫ ξ, a y * (planeWave y ξ * g ξ) := fun y => by
    rw [integral_const_mul]
  simp_rw [e3]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  have e4 : ∀ y : Fin d → ℝ, a y * (planeWave y ξ * g ξ) = (a y * planeWave y ξ) * g ξ :=
    fun y => by ring
  simp_rw [e4]
  rw [integral_mul_const, hinner]
  ring

/-- The operator `𝒰_𝐧` of the kernel `multiplierKernel χ` on `L^p(ℝ^d)` has the symbol
`∏ j, χ(2^{-n_j} ξ_j)` (tex:682-686, blueprint section 1). -/
theorem hasSymbol_kernelL_multiplierKernel (hp : 1 < p) (hp' : p < ⊤) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h0 : χ 0 = 0) (n : Fin d → ℤ) :
    HasSymbol (kernelL p (multiplierKernel χ) n)
      fun ξ => ∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j) where
  measurable :=
    (continuous_finsetProd _ fun j _ => hχ.continuous.comp (by fun_prop)).measurable
  exists_bound := by
    obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hc
    refine ⟨∏ _j : Fin d, M, fun ξ => ?_⟩
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hM _
  ae_eq f g hg hfg := by
    obtain ⟨μ, hμ, hK⟩ := isAdaptedKernelFamily_multiplierKernel hχ hc h0
    have h1 := coeFn_kernelL hp hp' one_pos hK n f
    have h2 : tensorKernelOperator (multiplierKernel χ) n f =
        tensorKernelOperator (multiplierKernel χ) n (invFourier g) :=
      tensorIntegral_congr_ae (fun j => multiplierKernel χ (n j)) hfg
    filter_upwards [h1] with x hx
    rw [hx, h2]
    exact tensorKernelOperator_multiplierKernel_invFourier hχ hc h0 n g hg x

/-- A family with symbols `m` and transposed family with symbols `m(-ξ)` is subordinate to
`multiplierKernel χ` once the symbols satisfy the band relation and the four square function
bounds hold (tex:498-508, blueprint section 2). -/
theorem isSubordinate_of_hasSymbol [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h0 : χ 0 = 0) {ν : ℕ}
    {B : ℝ≥0} {S : LpFamily d p} {S' : LpFamily d p'} {m m' : (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    (hS : ∀ n, HasSymbol (S n) (m n)) (hS' : ∀ n, HasSymbol (S' n) (m' n))
    (hm : ∀ n ξ, m' n ξ = m n (-ξ))
    (hband : ∀ (n : Fin d → ℤ) (ξ : Fin d → ℝ), m n ξ *
        ∑ i ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(ν : ℤ)) ν,
          ∏ j, χ ((2 : ℝ) ^ (-((n + i) j)) * ξ j) = m n ξ)
    (h1 : ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => S n f) p volume ≤ B * eLpNorm f p volume)
    (h2 : ∀ f : LpSpace d p, MemLp f p' volume →
      eLpNorm (squareFunction fun n => S n f) p' volume ≤ B * eLpNorm f p' volume)
    (h3 : ∀ g : LpSpace d p', MemLp g p volume →
      eLpNorm (squareFunction fun n => S' n g) p volume ≤ B * eLpNorm g p volume)
    (h4 : ∀ g : LpSpace d p',
      eLpNorm (squareFunction fun n => S' n g) p' volume ≤ B * eLpNorm g p' volume) :
    IsSubordinate (multiplierKernel χ) ν B S S' := by
  obtain ⟨μ, hμ, hK⟩ := isAdaptedKernelFamily_multiplierKernel hχ hc h0
  have hb : ∀ n : Fin d → ℤ, HasSymbol (bandL p (multiplierKernel χ) ν n) fun ξ =>
      ∑ i ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(ν : ℤ)) ν,
        ∏ j, χ ((2 : ℝ) ^ (-((n + i) j)) * ξ j) := fun n =>
    HasSymbol.sum _ fun i _ => hasSymbol_kernelL_multiplierKernel hp hp' hχ hc h0 (n + i)
  have hL : ∀ n, (bandL p (multiplierKernel χ) ν n).comp (S n) = S n := fun n => by
    refine HasSymbol.ext hp' (m := m n) ?_ (hS n)
    convert (hb n).comp (hS n) using 1
    funext ξ
    exact ((mul_comm _ _).trans (hband n ξ)).symm
  have hR : ∀ n, (S n).comp (bandL p (multiplierKernel χ) ν n) = S n := fun n => by
    refine HasSymbol.ext hp' (m := m n) ?_ (hS n)
    convert (hS n).comp (hb n) using 1
    funext ξ
    exact (hband n ξ).symm
  exact
  { integral_mul_eq := fun n f g =>
      HasSymbol.integral_mul_eq hp hp' (hS n) (hS' n) (hm n) f g
    band_left := fun n f => by
      have e : bandL p (multiplierKernel χ) ν n (S n f) = S n f := by
        exact congrArg (fun T => T f) (hL n)
      have h := coeFn_bandL hp hp' one_pos hK ν n (S n f)
      rwa [e] at h
    band_right := fun n f g hg => by
      have hg' : g = bandL p (multiplierKernel χ) ν n f :=
        Lp.ext (hg.trans (coeFn_bandL hp hp' one_pos hK ν n f).symm)
      rw [hg']
      exact congrArg (fun T => T f) (hR n)
    square_le := h1
    square_le_conj := h2
    adjoint_square_le := h3
    adjoint_square_le_conj := h4 }

private lemma maximalSum_one {u : (Fin d → ℤ) → LpSpace d p} {f : LpSpace d p}
    (h : HasSum u f) : maximalSum (fun _ _ => (1 : ℂ)) u = fun x => ‖f x‖ₑ := by
  funext x
  unfold maximalSum
  simp only [one_smul, h.tsum_eq]
  exact iSup_const

/-- The sum of a subordinate family is a bounded operator whose symbol is the sum of the symbols. -/
theorem exists_hasSymbol_of_isSubordinate [ENNReal.HolderConjugate p p'] (hp : 1 < p)
    (hp' : p < ⊤) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K) {ν : ℕ} {B : ℝ≥0} {S : LpFamily d p} {S' : LpFamily d p'}
    (hSS' : IsSubordinate K ν B S S') {m : (Fin d → ℤ) → (Fin d → ℝ) → ℂ}
    {mQ : (Fin d → ℝ) → ℂ} (hS : ∀ n, HasSymbol (S n) (m n)) (hmQ : Measurable mQ)
    (hb : ∃ C : ℝ, ∀ ξ, ‖mQ ξ‖ ≤ C) {C : ℝ}
    (hC : ∀ (s : Finset (Fin d → ℤ)) ξ, ‖∑ n ∈ s, m n ξ‖ ≤ C)
    (hsum : ∀ᵐ ξ, HasSum (fun n => m n ξ) (mQ ξ)) :
    ∃ Q : LpSpace d p →L[ℂ] LpSpace d p,
      HasSymbol Q mQ ∧ ∀ f, HasSum (fun n => S n f) (Q f) := by
  obtain ⟨C₀, hC₀⟩ := FourierHaarMultipliers.maximalSum_le_haar d (p' := p') ν hμ hδ hp hp'
  obtain ⟨hsumm, hmain⟩ := hC₀ K hK B S S' hSS' (fun _ _ => 1) (fun _ _ => by simp)
  have hHS : ∀ f, HasSum (fun n => S n f) (∑' n, S n f) := fun f => by
    simpa only [one_smul] using (hsumm 0 f).hasSum
  have hH : ∀ f : LpSpace d p,
      eLpNorm (maximalSum (fun _ _ => (1 : ℂ)) fun n => haarBlock n f) p volume ≤
        1 * eLpNorm f p volume := fun f => by
    rw [maximalSum_one (FourierHaarMultipliers.hasSum_haarBlock d hp hp' f).2.1,
      eLpNorm_eNorm _ (Lp.aestronglyMeasurable f)]
    exact le_of_eq (one_mul _).symm
  have hbd : ∀ f : LpSpace d p, ‖∑' n, S n f‖ ≤ ((C₀ * B : ℝ≥0) : ℝ) * ‖f‖ := fun f => by
    have h1 := (hmain 1).1 hH f
    rw [maximalSum_one (hHS f), eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)] at h1
    rw [Lp.norm_def, Lp.norm_def]
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        ENNReal.one_ne_top) (Lp.eLpNorm_ne_top f)) h1
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, ENNReal.toReal_one,
      mul_one] using h2
  let Q : LpSpace d p →ₗ[ℂ] LpSpace d p :=
    { toFun := fun f => ∑' n, S n f
      map_add' := fun f g => by
        have h1 : HasSum (fun n => S n (f + g)) (∑' n, S n f + ∑' n, S n g) := by
          simpa only [map_add] using (hHS f).add (hHS g)
        exact (hHS (f + g)).unique h1
      map_smul' := fun c f => by
        have h1 : HasSum (fun n => S n (c • f)) (c • ∑' n, S n f) := by
          simpa only [map_smul] using (hHS f).const_smul c
        exact (hHS (c • f)).unique h1 }
  refine ⟨Q.mkContinuous ((C₀ * B : ℝ≥0) : ℝ) hbd, ?_, fun f => hHS f⟩
  exact HasSymbol.of_hasSum hp' hS (fun f => hHS f) hmQ hb hC hsum

private lemma eLpNorm_squareFunction_kernelL_le {q r : ℝ≥0∞} [Fact (1 ≤ q)] {μ δ : ℝ}
    {K : ℤ → ℝ → ℝ → ℂ} (hq : 1 < q) (hq' : q < ⊤) (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) {C : ℝ≥0}
    (hC : ∀ g : (Fin d → ℝ) → ℂ, MemLp g r volume →
      eLpNorm (squareFunction fun n => tensorKernelOperator K n g) r volume ≤
        C * eLpNorm g r volume)
    (F : LpSpace d q) (hF : MemLp F r volume) :
    eLpNorm (squareFunction fun n => kernelL q K n F) r volume ≤ C * eLpNorm F r volume :=
  le_trans (eLpNorm_squareFunction_mono r
    (fun n => (Lp.stronglyMeasurable _).aestronglyMeasurable)
    (fun n => by
      filter_upwards [coeFn_kernelL hq hq' hδ hK n F] with x hx
      rw [hx])) (hC F hF)

private lemma hasSum_theta_prod {θ : ℝ → ℝ} (hθnn : ∀ ξ, 0 ≤ θ ξ)
    (hθsum : ∀ ξ, HasSum (fun n : ℤ => θ ((2 : ℝ) ^ (-n) * ξ)) (if 0 < ξ then 1 else 0))
    (ξ : Fin d → ℝ) :
    HasSum (fun n : Fin d → ℤ => ∏ j, θ ((2 : ℝ) ^ (-(n j)) * ξ j))
      (if ∀ j, 0 < ξ j then 1 else 0) := by
  have := hasSum_prod_pi (a := fun j (n : ℤ) => θ ((2 : ℝ) ^ (-n) * ξ j))
    (A := fun j => if 0 < ξ j then 1 else 0) (fun j n => hθnn _) (fun j => hθsum (ξ j))
  convert this using 1
  by_cases h : ∀ j, 0 < ξ j
  · simp only [h, implies_true, ↓reduceIte, Finset.prod_const_one]
  · have e : (if ∀ j, 0 < ξ j then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.2 fun h' => absurd h' h
    rw [e]
    push Not at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j)
      (ite_eq_right_iff.2 fun h => absurd h (not_lt.2 hj))).symm

/-- The projection to the orthant `{ξ : ξ_j > 0 for all j}` is bounded on `L^p(ℝ^d)`,
`1 < p < ∞`: there is a bounded operator with symbol the indicator of the orthant
(tex:670-711, blueprint section 2). -/
theorem exists_orthantProjection (d : ℕ) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ P : LpSpace d p →L[ℂ] LpSpace d p,
      HasSymbol P ({ξ | ∀ j, 0 < ξ j}.indicator fun _ => 1) := by
  obtain ⟨θ, hθ, hθc, hθ0, hθnn, hθsum, hθband⟩ := exists_halfLineBump
  -- the conjugate exponent
  obtain ⟨p', hconj⟩ : ∃ p' : ℝ≥0∞, ENNReal.HolderConjugate p p' := by
    refine ⟨(1 - p⁻¹)⁻¹, ENNReal.holderConjugate_iff.2 ?_⟩
    rw [inv_inv]
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 (Fact.out : 1 ≤ p))
  have : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
  have hp1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp'
  have hp2 : p' < ⊤ :=
    lt_top_iff_ne_top.2 ((ENNReal.HolderConjugate.ne_top_iff_ne_one p' p).2 hp.ne')
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℂ, χ = fun ξ => (θ ξ : ℂ) := ⟨_, rfl⟩
  obtain ⟨χ', hχ'def⟩ : ∃ χ' : ℝ → ℂ, χ' = fun ξ => χ (-ξ) := ⟨_, rfl⟩
  have hχθ : ∀ x, χ x = (θ x : ℂ) := fun x => by rw [hχdef]
  have hχ : ContDiff ℝ ∞ χ := by
    rw [hχdef]; exact Complex.ofRealCLM.contDiff.comp hθ
  have hc : HasCompactSupport χ := by
    rw [hχdef]; exact hθc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have h0 : χ 0 = 0 := by rw [hχθ, hθ0]; simp
  have hχ' : ContDiff ℝ ∞ χ' := by rw [hχ'def]; exact hχ.comp contDiff_neg
  have hc' : HasCompactSupport χ' := by
    rw [hχ'def]; exact hc.comp_isClosedEmbedding (Homeomorph.neg ℝ).isClosedEmbedding
  have h0' : χ' 0 = 0 := by rw [hχ'def]; simpa using h0
  obtain ⟨μ, hμ, hK⟩ := isAdaptedKernelFamily_multiplierKernel hχ hc h0
  obtain ⟨μ', hμ', hK'⟩ := isAdaptedKernelFamily_multiplierKernel hχ' hc' h0'
  obtain ⟨Cp, hCp⟩ := eLpNorm_squareFunction_tensorKernelOperator_le d (p := p) hμ one_pos hp hp'
  obtain ⟨Cq, hCq⟩ := eLpNorm_squareFunction_tensorKernelOperator_le d (p := p') hμ one_pos hp1 hp2
  obtain ⟨Cp', hCp'⟩ :=
    eLpNorm_squareFunction_tensorKernelOperator_le d (p := p) hμ' one_pos hp hp'
  obtain ⟨Cq', hCq'⟩ :=
    eLpNorm_squareFunction_tensorKernelOperator_le d (p := p') hμ' one_pos hp1 hp2
  set B : ℝ≥0 := max (max Cp Cq) (max Cp' Cq') with hB
  have hle : ∀ C : ℝ≥0, C ≤ B → ∀ x : ℝ≥0∞, (C : ℝ≥0∞) * x ≤ B * x := fun C hC x =>
    mul_le_mul_left (ENNReal.coe_le_coe.2 hC) _
  have hBp : Cp ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBq : Cq ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hBp' : Cp' ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBq' : Cq' ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  -- the symbols
  have hS : ∀ n : Fin d → ℤ, HasSymbol (kernelL p (multiplierKernel χ) n)
      fun ξ => ∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j) := fun n =>
    hasSymbol_kernelL_multiplierKernel hp hp' hχ hc h0 n
  have hS' : ∀ n : Fin d → ℤ, HasSymbol (kernelL p' (multiplierKernel χ') n)
      fun ξ => ∏ j, χ' ((2 : ℝ) ^ (-(n j)) * ξ j) := fun n =>
    hasSymbol_kernelL_multiplierKernel hp1 hp2 hχ' hc' h0' n
  have hm : ∀ (n : Fin d → ℤ) (ξ : Fin d → ℝ), ∏ j, χ' ((2 : ℝ) ^ (-(n j)) * ξ j) =
      ∏ j, χ ((2 : ℝ) ^ (-(n j)) * (-ξ) j) := fun n ξ => by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hχ'def]
    simp only [Pi.neg_apply, mul_neg]
  have hband : ∀ (n : Fin d → ℤ) (ξ : Fin d → ℝ), (∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j)) *
      ∑ i ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
        ∏ j, χ ((2 : ℝ) ^ (-((n + i) j)) * ξ j) = ∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j) := by
    intro n ξ
    have hb1 : ∀ (k : ℤ) (x : ℝ), χ ((2 : ℝ) ^ (-k) * x) *
        ∑ a ∈ Finset.Icc (-1 : ℤ) 1, χ ((2 : ℝ) ^ (-(k + a)) * x) = χ ((2 : ℝ) ^ (-k) * x) :=
      fun k x => by
        simp only [hχθ]
        exact_mod_cast hθband k x
    simp only [Pi.add_apply, Nat.cast_one]
    rw [← Finset.prod_univ_sum (fun _ : Fin d => Finset.Icc (-1 : ℤ) 1)
      (fun j a => χ ((2 : ℝ) ^ (-(n j + a)) * ξ j)), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hb1 (n j) (ξ j)
  have h1 : ∀ f : LpSpace d p, eLpNorm (squareFunction fun n => kernelL p (multiplierKernel χ) n f)
      p volume ≤ B * eLpNorm f p volume := fun f =>
    (eLpNorm_squareFunction_kernelL_le hp hp' one_pos hK (fun g hg => hCp _ hK g hg) f
      (Lp.memLp f)).trans (hle _ hBp _)
  have h2 : ∀ f : LpSpace d p, MemLp f p' volume →
      eLpNorm (squareFunction fun n => kernelL p (multiplierKernel χ) n f) p' volume ≤
        B * eLpNorm f p' volume := fun f hf =>
    (eLpNorm_squareFunction_kernelL_le hp hp' one_pos hK (fun g hg => hCq _ hK g hg) f
      hf).trans (hle _ hBq _)
  have h3 : ∀ g : LpSpace d p', MemLp g p volume →
      eLpNorm (squareFunction fun n => kernelL p' (multiplierKernel χ') n g) p volume ≤
        B * eLpNorm g p volume := fun g hg =>
    (eLpNorm_squareFunction_kernelL_le hp1 hp2 one_pos hK' (fun g hg => hCp' _ hK' g hg) g
      hg).trans (hle _ hBp' _)
  have h4 : ∀ g : LpSpace d p', eLpNorm (squareFunction fun n =>
      kernelL p' (multiplierKernel χ') n g) p' volume ≤ B * eLpNorm g p' volume := fun g =>
    (eLpNorm_squareFunction_kernelL_le hp1 hp2 one_pos hK' (fun g hg => hCq' _ hK' g hg) g
      (Lp.memLp g)).trans (hle _ hBq' _)
  have hSS' := isSubordinate_of_hasSymbol (ν := 1) hp hp' hχ hc h0 hS hS' hm hband h1 h2 h3 h4
  -- the sum of the symbols
  have hreal : ∀ ξ : Fin d → ℝ, HasSum (fun n : Fin d → ℤ => ∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j))
      (({ξ | ∀ j, 0 < ξ j}.indicator fun _ => (1 : ℂ)) ξ) := fun ξ => by
    have := Complex.ofRealCLM.hasSum (hasSum_theta_prod hθnn hθsum ξ)
    convert this using 1
    · funext n
      simp only [hχθ, Complex.ofRealCLM_apply, Complex.ofReal_prod]
    · by_cases h : ∀ j, 0 < ξ j
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
  have hmeas : Measurable ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator fun _ => (1 : ℂ)) := by
    refine measurable_const.indicator ?_
    have : {ξ : Fin d → ℝ | ∀ j, 0 < ξ j} = ⋂ j, {ξ : Fin d → ℝ | 0 < ξ j} := by
      ext ξ; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  have hbd : ∃ C : ℝ, ∀ ξ : Fin d → ℝ, ‖({ξ | ∀ j, 0 < ξ j}.indicator fun _ => (1 : ℂ)) ξ‖ ≤ C :=
    ⟨1, fun ξ => by
      by_cases h : ξ ∈ {ξ : Fin d → ℝ | ∀ j, 0 < ξ j} <;> simp [Set.indicator, h]⟩
  have hC : ∀ (s : Finset (Fin d → ℤ)) (ξ : Fin d → ℝ),
      ‖∑ n ∈ s, ∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j)‖ ≤ 1 := fun s ξ => by
    have hsr := hasSum_theta_prod hθnn hθsum ξ
    have hle1 : ∑ n ∈ s, ∏ j, θ ((2 : ℝ) ^ (-(n j)) * ξ j) ≤ 1 := by
      refine (sum_le_hasSum s (fun n _ => Finset.prod_nonneg fun j _ => hθnn _) hsr).trans ?_
      split_ifs <;> norm_num
    have e : ∑ n ∈ s, ∏ j, χ ((2 : ℝ) ^ (-(n j)) * ξ j) =
        ((∑ n ∈ s, ∏ j, θ ((2 : ℝ) ^ (-(n j)) * ξ j) : ℝ) : ℂ) := by
      simp only [hχθ, Complex.ofReal_sum, Complex.ofReal_prod]
    rw [e, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun n _ => Finset.prod_nonneg fun j _ => hθnn _)]
    exact hle1
  obtain ⟨Q, hQ, -⟩ := exists_hasSymbol_of_isSubordinate hp hp' hμ one_pos hK hSS' hS hmeas hbd
    hC (Filter.Eventually.of_forall hreal)
  exact ⟨Q, hQ⟩

end Orthant

end FourierHaarMultipliers
