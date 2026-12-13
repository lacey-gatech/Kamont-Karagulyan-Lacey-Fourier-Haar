-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.FourierSymbol
public import FourierHaarMultipliers.Frozen.LpSpace

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pairing, consistency and integrable functions for Fourier symbols

Support for Theorem T1 (tex:221-232, proof tex:670-711; blueprint
`docs/BLUEPRINT-PHASE4-2026-12-12.md`, section 0, items "Pairing", "Consistency", "Integrable
functions"). The source states none of this: it is the Fourier calculus used silently there.

* `integral_invFourier_mul`: Fubini, `∫ (u^∨) v = ∫ u v^∨` for integrable `u`, `v`;
* `HasSymbol.integral_mul_eq`: if `T` has symbol `m` on `L^p` and `T'` has symbol `m(-ξ)` on
  `L^{p'}`, then `∫ (T f) g = ∫ f (T' g)` (Schwartz functions, then density);
* `HasSymbol.ae_eq_conj`: for even `m`, the operators on `L^p` and `L^{p'}` agree a.e. on the
  common functions;
* `HasSymbol.ae_eq_invFourier`: for integrable `m`, `T f = (m f^)^∨` a.e. on `L^1 ∩ L^p`;
* `HasSymbol.eq_of_integrable`: the converse, by density.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff SchwartzMap

variable {d : ℕ}

/-- Fubini for the inverse Fourier integral: `∫ u^∨ · v = ∫ u · v^∨` (tex:670-711). -/
theorem integral_invFourier_mul {u v : (Fin d → ℝ) → ℂ} (hu : Integrable u volume)
    (hv : Integrable v volume) :
    ∫ x, invFourier u x * v x = ∫ ξ, u ξ * invFourier v ξ := by
  have hint : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
      planeWave z.1 z.2 * (u z.2 * v z.1)) (volume.prod volume) := by
    have h1 : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) => v z.1 * u z.2)
        (volume.prod volume) := hv.mul_prod hu
    refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (continuous_planeWave.aestronglyMeasurable).mul
        ((hu.aestronglyMeasurable.comp_snd).mul hv.aestronglyMeasurable.comp_fst)
    · rw [norm_mul, norm_planeWave, one_mul, norm_mul, norm_mul, mul_comm]
  have e1 : ∀ x, invFourier u x * v x = ∫ ξ, planeWave x ξ * (u ξ * v x) := by
    intro x
    unfold invFourier
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [mul_assoc]
  have e2 : ∀ ξ, u ξ * invFourier v ξ = ∫ x, planeWave x ξ * (u ξ * v x) := by
    intro ξ
    unfold invFourier
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change u ξ * (planeWave ξ x * v x) = planeWave x ξ * (u ξ * v x)
    rw [planeWave_comm x ξ]
    ring
  simp only [e1, e2]
  exact integral_integral_swap (f := fun x ξ => planeWave x ξ * (u ξ * v x)) hint

private lemma ae_eq_of_schwartz {u v : (Fin d → ℝ) → ℂ} (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(Fin d → ℝ, ℂ), ∫ x, u x * φ x = ∫ x, v x * φ x) :
    u =ᵐ[volume] v := by
  refine ae_eq_of_integral_contDiff_smul_eq hu hv fun g hg hc => ?_
  have hc' : HasCompactSupport fun x => ((g x : ℝ) : ℂ) := hc.comp_left Complex.ofReal_zero
  have hg' : ContDiff ℝ ∞ fun x => ((g x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have := h (hc'.toSchwartzMap hg')
  have e : ∀ x, (hc'.toSchwartzMap hg') x = ((g x : ℝ) : ℂ) := fun x => rfl
  simpa only [Complex.real_smul, e, mul_comm] using this

section Pairing

variable {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]

variable (p p') in
/-- The Hölder pairing `∫ f g` on `L^p × L^{p'}` as a continuous bilinear map. -/
private noncomputable def pairing [ENNReal.HolderConjugate p p'] :
    LpSpace d p →L[ℂ] LpSpace d p' →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume p p'

private lemma pairing_apply [ENNReal.HolderConjugate p p'] (f : LpSpace d p) (g : LpSpace d p') :
    pairing p p' f g = ∫ x, f x * g x := by
  unfold pairing
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  rfl

private lemma pairing_congr [ENNReal.HolderConjugate p p'] (f : LpSpace d p) (g : LpSpace d p')
    {u v : (Fin d → ℝ) → ℂ} (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    ∫ x, u x * v x = pairing p p' f g := by
  rw [pairing_apply]
  exact integral_congr_ae (by filter_upwards [hu, hv] with x hx hy; rw [hx, hy])

private lemma schwartz_pairing [ENNReal.HolderConjugate p p']
    {T : LpSpace d p →L[ℂ] LpSpace d p} {T' : LpSpace d p' →L[ℂ] LpSpace d p'}
    {m m' : (Fin d → ℝ) → ℂ} (hT : HasSymbol T m) (hT' : HasSymbol T' m')
    (h : ∀ ξ, m' ξ = m (-ξ)) (f g : 𝓢(Fin d → ℝ, ℂ)) :
    pairing p p' (T (f.toLp p volume)) (g.toLp p' volume) =
      pairing p p' (f.toLp p volume) (T' (g.toLp p' volume)) := by
  obtain ⟨hFi, hF⟩ := schwartz_eq_invFourier f
  obtain ⟨hGi, hG⟩ := schwartz_eq_invFourier g
  have hf : (f.toLp p volume : LpSpace d p) =ᵐ[volume]
      invFourier fun ξ => invFourier f (-ξ) := by
    filter_upwards [f.coeFn_toLp p volume] with x hx
    rw [hx, ← hF x]
  have hg : (g.toLp p' volume : LpSpace d p') =ᵐ[volume]
      invFourier fun ξ => invFourier g (-ξ) := by
    filter_upwards [g.coeFn_toLp p' volume] with x hx
    rw [hx, ← hG x]
  have h1 := hT.ae_eq _ _ hFi hf
  have h2 := hT'.ae_eq _ _ hGi hg
  have hmF := integrable_mul_of_bounded hT.measurable hT.exists_bound hFi
  have hmG := integrable_mul_of_bounded hT'.measurable hT'.exists_bound hGi
  have l1 := pairing_congr (p := p) (p' := p') (T (f.toLp p volume)) (g.toLp p' volume)
    (u := invFourier fun ξ => m ξ * invFourier f (-ξ)) (v := g) h1.symm
    (g.coeFn_toLp p' volume).symm
  have l2 := pairing_congr (p := p) (p' := p') (f.toLp p volume) (T' (g.toLp p' volume))
    (u := f) (v := invFourier fun ξ => m' ξ * invFourier g (-ξ)) (f.coeFn_toLp p volume).symm
    h2.symm
  rw [← l1, ← l2, integral_invFourier_mul hmF g.integrable]
  have e1 : ∫ x, f x * invFourier (fun ξ => m' ξ * invFourier g (-ξ)) x =
      ∫ x, invFourier (fun ξ => m' ξ * invFourier g (-ξ)) x * f x := by
    simp only [mul_comm]
  rw [e1, integral_invFourier_mul hmG f.integrable]
  rw [← integral_neg_eq_self (fun ξ => m' ξ * invFourier g (-ξ) * invFourier f ξ) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [h, neg_neg]
  ring

/-- Pairing: if `T` has symbol `m` on `L^p` and `T'` has symbol `m(-ξ)` on `L^{p'}`, then
`∫ (T f) g = ∫ f (T' g)` (tex:670-711, via Schwartz functions and density). -/
theorem HasSymbol.integral_mul_eq [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    {T : LpSpace d p →L[ℂ] LpSpace d p} {T' : LpSpace d p' →L[ℂ] LpSpace d p'}
    {m m' : (Fin d → ℝ) → ℂ} (hT : HasSymbol T m) (hT' : HasSymbol T' m')
    (h : ∀ ξ, m' ξ = m (-ξ)) (f : LpSpace d p) (g : LpSpace d p') :
    ∫ x, T f x * g x = ∫ x, f x * T' g x := by
  have hq' : p' ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp).ne
  have hdp : DenseRange (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure (Fin d → ℝ))) :=
    SchwartzMap.denseRange_toLpCLM hp'.ne
  have hdq : DenseRange (SchwartzMap.toLpCLM ℝ ℂ p' (volume : Measure (Fin d → ℝ))) :=
    SchwartzMap.denseRange_toLpCLM hq'
  rw [← pairing_apply, ← pairing_apply]
  -- first density: in `f`, for Schwartz `g`
  have step : ∀ g : 𝓢(Fin d → ℝ, ℂ), ∀ f : LpSpace d p,
      pairing p p' (T f) (g.toLp p' volume) = pairing p p' f (T' (g.toLp p' volume)) := by
    intro g
    have hA : Continuous fun f : LpSpace d p => pairing p p' (T f) (g.toLp p' volume) :=
      ((pairing p p').flip (g.toLp p' volume)).continuous.comp T.continuous
    have hB : Continuous fun f : LpSpace d p => pairing p p' f (T' (g.toLp p' volume)) :=
      ((pairing p p').flip (T' (g.toLp p' volume))).continuous
    have := hdp.equalizer hA hB (funext fun f => by
      simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      exact schwartz_pairing hT hT' h f g)
    exact fun f => congr_fun this f
  have hA : Continuous fun g : LpSpace d p' => pairing p p' (T f) g :=
    ((pairing p p') (T f)).continuous
  have hB : Continuous fun g : LpSpace d p' => pairing p p' f (T' g) :=
    ((pairing p p') f).continuous.comp T'.continuous
  have := hdq.equalizer hA hB (funext fun g => by
    simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
    exact step g f)
  exact congr_fun this g

/-- An operator on `L^p`, `p < ∞`, acting as `f ↦ (m f^)^∨` on `L^1 ∩ L^p` equals any operator
with symbol `m` (density of Schwartz functions; tex:670-711). -/
theorem HasSymbol.eq_of_integrable (hp' : p < ⊤) {T S : LpSpace d p →L[ℂ] LpSpace d p}
    {m : (Fin d → ℝ) → ℂ} (hS : HasSymbol S m)
    (hT : ∀ f : LpSpace d p, Integrable f volume →
      T f =ᵐ[volume] invFourier fun ξ => m ξ * invFourier f (-ξ)) : T = S := by
  have hdp : DenseRange (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure (Fin d → ℝ))) :=
    SchwartzMap.denseRange_toLpCLM hp'.ne
  have := hdp.equalizer T.continuous S.continuous (funext fun f => by
    simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
    obtain ⟨hFi, hF⟩ := schwartz_eq_invFourier f
    have hf : (f.toLp p volume : LpSpace d p) =ᵐ[volume]
        invFourier fun ξ => invFourier f (-ξ) := by
      filter_upwards [f.coeFn_toLp p volume] with x hx
      rw [hx, ← hF x]
    have hint : Integrable (f.toLp p volume : LpSpace d p) volume :=
      f.integrable.congr (f.coeFn_toLp p volume).symm
    have e : ∀ ξ, invFourier (f.toLp p volume : LpSpace d p) ξ = invFourier f ξ := fun ξ =>
      integral_congr_ae (by
        filter_upwards [f.coeFn_toLp p volume] with x hx
        rw [hx])
    have h1 := hT _ hint
    simp only [e] at h1
    exact Lp.ext (h1.trans (hS.ae_eq _ _ hFi hf).symm))
  exact ContinuousLinearMap.ext (congr_fun this)

private lemma schwartz_toLp_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (φ : 𝓢(Fin d → ℝ, ℂ)) :
    (φ.toLp q volume : LpSpace d q) =ᵐ[volume] invFourier fun ξ => invFourier φ (-ξ) := by
  filter_upwards [φ.coeFn_toLp q volume] with x hx
  rw [hx, ← (schwartz_eq_invFourier φ).2 x]

/-- Consistency: for even `m`, operators with symbol `m` on `L^p` and `L^{p'}` agree almost
everywhere on functions common to both spaces (tex:670-711). -/
theorem HasSymbol.ae_eq_conj [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    {T : LpSpace d p →L[ℂ] LpSpace d p} {T' : LpSpace d p' →L[ℂ] LpSpace d p'}
    {m : (Fin d → ℝ) → ℂ} (hT : HasSymbol T m) (hT' : HasSymbol T' m)
    (h : ∀ ξ, m (-ξ) = m ξ) (f : LpSpace d p) (g : LpSpace d p') (hfg : f =ᵐ[volume] g) :
    T f =ᵐ[volume] T' g := by
  have hq : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp'
  have hq' : p' < ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp
  refine ae_eq_of_schwartz ((Lp.memLp (T f)).locallyIntegrable (Fact.out : 1 ≤ p))
    ((Lp.memLp (T' g)).locallyIntegrable (Fact.out : 1 ≤ p')) fun φ => ?_
  have hφp : (φ.toLp p volume : LpSpace d p) =ᵐ[volume] φ := φ.coeFn_toLp p volume
  have hφq : (φ.toLp p' volume : LpSpace d p') =ᵐ[volume] φ := φ.coeFn_toLp p' volume
  have E1 := hT.integral_mul_eq hp hp' hT' (fun ξ => (h ξ).symm) f (φ.toLp p' volume)
  have E2 := hT'.integral_mul_eq (p := p') (p' := p) hq hq' hT (fun ξ => (h ξ).symm) g
    (φ.toLp p volume)
  have hFi := (schwartz_eq_invFourier φ).1
  have E3 : (T' (φ.toLp p' volume) : (Fin d → ℝ) → ℂ) =ᵐ[volume] T (φ.toLp p volume) :=
    (hT'.ae_eq _ _ hFi (schwartz_toLp_ae φ)).trans (hT.ae_eq _ _ hFi (schwartz_toLp_ae φ)).symm
  have c1 : ∫ x, T f x * φ x = ∫ x, T f x * (φ.toLp p' volume : LpSpace d p') x :=
    integral_congr_ae (by filter_upwards [hφq] with x hx; rw [hx])
  have c2 : ∫ x, T' g x * φ x = ∫ x, T' g x * (φ.toLp p volume : LpSpace d p) x :=
    integral_congr_ae (by filter_upwards [hφp] with x hx; rw [hx])
  rw [c1, c2, E1, E2]
  exact integral_congr_ae (by filter_upwards [hfg, E3] with x hx hy; rw [hx, hy])

/-- For an integrable symbol `m`, `T f = (m f^)^∨` almost everywhere for `f ∈ L^1 ∩ L^p`
(tex:670-711). -/
theorem HasSymbol.ae_eq_invFourier [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    {T : LpSpace d p →L[ℂ] LpSpace d p} {T' : LpSpace d p' →L[ℂ] LpSpace d p'}
    {m m' : (Fin d → ℝ) → ℂ} (hT : HasSymbol T m) (hT' : HasSymbol T' m')
    (h : ∀ ξ, m' ξ = m (-ξ)) (hm : Integrable m volume) (f : LpSpace d p)
    (hf : Integrable f volume) :
    T f =ᵐ[volume] invFourier fun ξ => m ξ * invFourier f (-ξ) := by
  have hfc : Continuous (invFourier (f : (Fin d → ℝ) → ℂ)) := continuous_invFourier hf
  have hH : Integrable (fun ξ => m ξ * invFourier f (-ξ)) volume := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, ‖invFourier (f : (Fin d → ℝ) → ℂ) x‖ ≤ C :=
      ⟨_, fun x => norm_invFourier_le x⟩
    refine (hm.norm.mul_const C).mono' (hm.aestronglyMeasurable.mul
      (hfc.comp continuous_neg).aestronglyMeasurable) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  refine ae_eq_of_schwartz ((Lp.memLp (T f)).locallyIntegrable (Fact.out : 1 ≤ p))
    ((continuous_invFourier hH).locallyIntegrable) fun φ => ?_
  obtain ⟨hFi, hF⟩ := schwartz_eq_invFourier φ
  have hφq : (φ.toLp p' volume : LpSpace d p') =ᵐ[volume] φ := φ.coeFn_toLp p' volume
  have E1 := hT.integral_mul_eq hp hp' hT' h f (φ.toLp p' volume)
  have h2 := hT'.ae_eq _ _ hFi (schwartz_toLp_ae φ)
  have hmF := integrable_mul_of_bounded hT'.measurable hT'.exists_bound hFi
  have c1 : ∫ x, T f x * φ x = ∫ x, T f x * (φ.toLp p' volume : LpSpace d p') x :=
    integral_congr_ae (by filter_upwards [hφq] with x hx; rw [hx])
  have c2 : ∫ x, f x * T' (φ.toLp p' volume) x =
      ∫ x, invFourier (fun ξ => m' ξ * invFourier φ (-ξ)) x * f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx, mul_comm]
  rw [c1, E1, c2, integral_invFourier_mul hmF hf, integral_invFourier_mul hH φ.integrable]
  rw [← integral_neg_eq_self (fun ξ => m' ξ * invFourier φ (-ξ) * invFourier f ξ) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [h, neg_neg]
  ring

end Pairing

end FourierHaarMultipliers
