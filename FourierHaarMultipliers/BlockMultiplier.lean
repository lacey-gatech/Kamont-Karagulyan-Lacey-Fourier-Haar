-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.FourierSymbol
public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.SharpBlocks

import FourierHaarMultipliers.SymbolPairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Block multipliers and operators with symbol `𝟙_{D_𝐧}`

Source: tex:204-214 (the sharp dyadic blocks `𝒯_𝐧`, with `\widehat{𝒯_𝐧 f} = 𝟙_{D_𝐧} f^`).
`IsBlockMultiplier n T` says that `T f` is the inverse Fourier integral of `𝟙_{D_𝐧} f^` for
`f ∈ L^1 ∩ L^p`. For `1 < p < ∞` this is equivalent to `HasSymbol T (blockSymbol n)`
(`isBlockMultiplier_iff_hasSymbol`); the converse direction pairs `T` with the sharp block family
on the conjugate exponent.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open Filter
open scoped ENNReal NNReal ComplexConjugate ContDiff SchwartzMap

variable {d : ℕ}

/-- The Fourier transform is the inverse Fourier integral at the reflected frequency. -/
theorem fourierTransform_eq_invFourier (f : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    fourierTransform f ξ = invFourier f (-ξ) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hs : ∑ j, (x j : ℂ) * ξ j = ∑ j, (ξ j : ℂ) * x j :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [planeWave, Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, mul_neg,
    hs]

/-- The dyadic rectangle `D_𝐧` is measurable (tex:207-210). -/
theorem measurableSet_dyadicRectangle (n : Fin d → ℤ) : MeasurableSet (dyadicRectangle n) := by
  have : dyadicRectangle n = ⋂ j, ({ξ : Fin d → ℝ | (2 : ℝ) ^ n j < |ξ j|} ∩
      {ξ : Fin d → ℝ | |ξ j| ≤ (2 : ℝ) ^ (n j + 1)}) := by
    ext ξ
    simp only [dyadicRectangle, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [this]
  have hm : ∀ j, Measurable fun ξ : Fin d → ℝ => |ξ j| := fun j =>
    continuous_abs.measurable.comp (measurable_pi_apply j)
  exact MeasurableSet.iInter fun j => (measurableSet_lt measurable_const (hm j)).inter
    (measurableSet_le (hm j) measurable_const)

/-- `blockSymbol n` is the indicator function of `dyadicRectangle n`. -/
theorem blockSymbol_eq_indicator (n : Fin d → ℤ) :
    blockSymbol n = (dyadicRectangle n).indicator fun _ => (1 : ℂ) := rfl

/-- The symbol `𝟙_{D_𝐧}` is even. -/
theorem blockSymbol_neg (n : Fin d → ℤ) (ξ : Fin d → ℝ) : blockSymbol n (-ξ) = blockSymbol n ξ := by
  have h : (-ξ ∈ dyadicRectangle n) ↔ ξ ∈ dyadicRectangle n := by
    simp only [dyadicRectangle, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg]
  rw [blockSymbol_eq_indicator]
  by_cases hξ : ξ ∈ dyadicRectangle n
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (h.2 hξ)]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (fun h' => hξ (h.1 h'))]

/-- The dyadic rectangle `D_𝐧` is bounded. -/
theorem isBounded_dyadicRectangle (n : Fin d → ℤ) : Bornology.IsBounded (dyadicRectangle n) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ j, (2 : ℝ) ^ (n j + 1), fun ξ hξ => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  exact (hξ j).2.trans (Finset.single_le_sum (f := fun j => (2 : ℝ) ^ (n j + 1))
    (fun j _ => by positivity) (Finset.mem_univ j))

/-- The symbol `𝟙_{D_𝐧}` is integrable. -/
theorem integrable_blockSymbol (n : Fin d → ℤ) : Integrable (blockSymbol n) volume := by
  rw [blockSymbol_eq_indicator, integrable_indicator_iff (measurableSet_dyadicRectangle n)]
  exact integrableOn_const (isBounded_dyadicRectangle n).measure_lt_top.ne

/-- The integral defining `IsBlockMultiplier` is the inverse Fourier integral of
`𝟙_{D_𝐧} f^` (tex:204-206). -/
theorem setIntegral_dyadicRectangle (n : Fin d → ℤ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    ∫ ξ in dyadicRectangle n,
        Complex.exp (2 * Real.pi * Complex.I * ∑ j, (x j : ℂ) * ξ j) * fourierTransform f ξ =
      invFourier (fun ξ => blockSymbol n ξ * invFourier f (-ξ)) x := by
  rw [← integral_indicator (measurableSet_dyadicRectangle n)]
  unfold invFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  by_cases h : ξ ∈ dyadicRectangle n
  · rw [Set.indicator_of_mem h, fourierTransform_eq_invFourier, blockSymbol_eq_indicator,
      Set.indicator_of_mem h, one_mul]
    rfl
  · rw [Set.indicator_of_notMem h, blockSymbol_eq_indicator, Set.indicator_of_notMem h, zero_mul,
      mul_zero]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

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

private lemma schwartz_toLp_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (φ : 𝓢(Fin d → ℝ, ℂ)) :
    (φ.toLp q volume : LpSpace d q) =ᵐ[volume] invFourier fun ξ => invFourier φ (-ξ) := by
  filter_upwards [φ.coeFn_toLp q volume] with x hx
  rw [hx, ← (schwartz_eq_invFourier φ).2 x]

omit [Fact (1 ≤ p)] in
/-- Every `p > 1` has a conjugate exponent. -/
theorem exists_holderConjugate (hp : 1 < p) : ∃ q : ℝ≥0∞, ENNReal.HolderConjugate p q :=
  ⟨(1 - p⁻¹)⁻¹, ENNReal.holderConjugate_iff.2 (by
    rw [inv_inv]
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hp.le))⟩

/-- For `1 < p < ∞`, being the block multiplier `𝒯_𝐧` is the same as having the symbol `𝟙_{D_𝐧}`
(tex:204-210). -/
theorem isBlockMultiplier_iff_hasSymbol (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℤ)
    {T : LpSpace d p →L[ℂ] LpSpace d p} :
    IsBlockMultiplier n T ↔ HasSymbol T (blockSymbol n) := by
  constructor
  · intro hT
    obtain ⟨S, hS, -⟩ := exists_sharpBlock d hp hp'
    have : T = S n := HasSymbol.eq_of_integrable hp' (hS n) fun f hf => by
      refine (hT f hf).trans (Filter.Eventually.of_forall fun x => ?_)
      exact setIntegral_dyadicRectangle n f x
    exact this ▸ hS n
  · intro hT f hf
    obtain ⟨q, hpq⟩ := exists_holderConjugate hp
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp'
    have hq2 : q < ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp
    obtain ⟨S, hS, -⟩ := exists_sharpBlock d hq1 hq2
    have h := HasSymbol.ae_eq_invFourier (p := p) (p' := q) hp hp' hT (hS n)
      (fun ξ => (blockSymbol_neg n ξ).symm) (integrable_blockSymbol n) f hf
    refine h.trans (Filter.Eventually.of_forall fun x => ?_)
    exact (setIntegral_dyadicRectangle n f x).symm

/-- Two operators with the same even symbol on different `L^p` spaces agree almost everywhere on
the functions common to both, once each has a partner with the same symbol on its conjugate
exponent (tex:670-711). -/
theorem HasSymbol.ae_eq_of_ae_eq {p' r r' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'] (hp : 1 < p) (hp' : p < ⊤)
    (hr : 1 < r) (hr' : r < ⊤) {S : LpSpace d p →L[ℂ] LpSpace d p}
    {S' : LpSpace d p' →L[ℂ] LpSpace d p'} {R : LpSpace d r →L[ℂ] LpSpace d r}
    {R' : LpSpace d r' →L[ℂ] LpSpace d r'} {m : (Fin d → ℝ) → ℂ} (hS : HasSymbol S m)
    (hS' : HasSymbol S' m) (hR : HasSymbol R m) (hR' : HasSymbol R' m)
    (h : ∀ ξ, m (-ξ) = m ξ) (f : LpSpace d p) (g : LpSpace d r) (hfg : f =ᵐ[volume] g) :
    S f =ᵐ[volume] R g := by
  refine ae_eq_of_schwartz ((Lp.memLp (S f)).locallyIntegrable (Fact.out : 1 ≤ p))
    ((Lp.memLp (R g)).locallyIntegrable (Fact.out : 1 ≤ r)) fun φ => ?_
  have hφp : (φ.toLp p' volume : LpSpace d p') =ᵐ[volume] φ := φ.coeFn_toLp p' volume
  have hφr : (φ.toLp r' volume : LpSpace d r') =ᵐ[volume] φ := φ.coeFn_toLp r' volume
  have E1 := hS.integral_mul_eq hp hp' hS' (fun ξ => (h ξ).symm) f (φ.toLp p' volume)
  have E2 := hR.integral_mul_eq (p := r) (p' := r') hr hr' hR' (fun ξ => (h ξ).symm) g
    (φ.toLp r' volume)
  have hFi := (schwartz_eq_invFourier φ).1
  have E3 : (S' (φ.toLp p' volume) : (Fin d → ℝ) → ℂ) =ᵐ[volume] R' (φ.toLp r' volume) :=
    (hS'.ae_eq _ _ hFi (schwartz_toLp_ae φ)).trans
      (hR'.ae_eq _ _ hFi (schwartz_toLp_ae φ)).symm
  have c1 : ∫ x, S f x * φ x = ∫ x, S f x * (φ.toLp p' volume : LpSpace d p') x :=
    integral_congr_ae (by filter_upwards [hφp] with x hx; rw [hx])
  have c2 : ∫ x, R g x * φ x = ∫ x, R g x * (φ.toLp r' volume : LpSpace d r') x :=
    integral_congr_ae (by filter_upwards [hφr] with x hx; rw [hx])
  rw [c1, c2, E1, E2]
  exact integral_congr_ae (by filter_upwards [hfg, E3] with x hx hy; rw [hx, hy])

/-- The conjugate of a plane wave is the plane wave of the opposite frequency. -/
theorem star_planeWave (x ξ : Fin d → ℝ) : star (planeWave x ξ) = planeWave x (-ξ) := by
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  unfold planeWave
  congr 1
  simp only [map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Pi.neg_apply,
    Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  ring

/-- The conjugate of an inverse Fourier integral. -/
theorem star_invFourier (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    star (invFourier g x) = ∫ ξ, planeWave x (-ξ) * star (g ξ) := by
  unfold invFourier
  change (starRingEnd ℂ) _ = _
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [map_mul]
  change star (planeWave x ξ) * star (g ξ) = _
  rw [star_planeWave]

/-- The symbol `𝟙_{D_𝐧}` is real. -/
theorem star_blockSymbol (n : Fin d → ℤ) (ξ : Fin d → ℝ) :
    star (blockSymbol n ξ) = blockSymbol n ξ := by
  rw [blockSymbol_eq_indicator]
  by_cases h : ξ ∈ dyadicRectangle n
  · rw [Set.indicator_of_mem h]
    exact star_one ℂ
  · rw [Set.indicator_of_notMem h]
    exact star_zero ℂ

/-- For a real even integrable symbol `m` with partners on both exponents, `T` commutes with
complex conjugation on integrable functions (tex:670-711). -/
theorem HasSymbol.ae_eq_star_of_integrable {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    {T : LpSpace d p →L[ℂ] LpSpace d p} {T' : LpSpace d p' →L[ℂ] LpSpace d p'}
    {m : (Fin d → ℝ) → ℂ} (hT : HasSymbol T m) (hT' : HasSymbol T' m)
    (hreal : ∀ ξ, star (m ξ) = m ξ) (heven : ∀ ξ, m (-ξ) = m ξ) (hm : Integrable m volume)
    (f : LpSpace d p) (hf : Integrable f volume) :
    (T (star f) : (Fin d → ℝ) → ℂ) =ᵐ[volume] fun x => star (T f x) := by
  have hsf : Integrable (star f : LpSpace d p) volume := by
    have h1 : MemLp (f : (Fin d → ℝ) → ℂ) 1 volume := memLp_one_iff_integrable.2 hf
    exact (memLp_one_iff_integrable.1 h1.star).congr (Lp.coeFn_star f).symm
  have h1 := HasSymbol.ae_eq_invFourier hp hp' hT hT' (fun ξ => (heven ξ).symm) hm f hf
  have h2 := HasSymbol.ae_eq_invFourier hp hp' hT hT' (fun ξ => (heven ξ).symm) hm (star f) hsf
  have hfs : ∀ ξ, invFourier ((star f : LpSpace d p) : (Fin d → ℝ) → ℂ) (-ξ) =
      star (invFourier (f : (Fin d → ℝ) → ℂ) ξ) := by
    intro ξ
    rw [star_invFourier, invFourier_congr_ae (Lp.coeFn_star f)]
    unfold invFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [planeWave_neg_left]
    rfl
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, star_invFourier]
  simp only [hfs]
  rw [← integral_neg_eq_self (fun ξ => planeWave x (-ξ) *
    star (m ξ * invFourier (f : (Fin d → ℝ) → ℂ) (-ξ))) volume]
  have key : ∀ g : (Fin d → ℝ) → ℂ, invFourier g x = ∫ ξ, planeWave x ξ * g ξ := fun g => rfl
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [neg_neg, star_mul', heven ξ, hreal]

/-- For a real even integrable symbol `m` with partners on both exponents, `T` commutes with
complex conjugation (tex:670-711). -/
theorem HasSymbol.ae_eq_star {p' : ℝ≥0∞} [Fact (1 ≤ p')] [ENNReal.HolderConjugate p p']
    (hp : 1 < p) (hp' : p < ⊤) {T : LpSpace d p →L[ℂ] LpSpace d p}
    {T' : LpSpace d p' →L[ℂ] LpSpace d p'} {m : (Fin d → ℝ) → ℂ} (hT : HasSymbol T m)
    (hT' : HasSymbol T' m) (hreal : ∀ ξ, star (m ξ) = m ξ) (heven : ∀ ξ, m (-ξ) = m ξ)
    (hm : Integrable m volume) (g : LpSpace d p) :
    (T (star g) : (Fin d → ℝ) → ℂ) =ᵐ[volume] fun x => star (T g x) := by
  have hq : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp'
  have hq' : p' < ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp
  refine ae_eq_of_schwartz ((Lp.memLp (T (star g))).locallyIntegrable (Fact.out : 1 ≤ p))
    ((Lp.memLp (T g)).star.locallyIntegrable (Fact.out : 1 ≤ p)) fun φ => ?_
  have hφ : (φ.toLp p' volume : LpSpace d p') =ᵐ[volume] φ := φ.coeFn_toLp p' volume
  have hφi : Integrable (φ.toLp p' volume : LpSpace d p') volume :=
    φ.integrable.congr hφ.symm
  have E1 := hT.integral_mul_eq hp hp' hT' (fun ξ => (heven ξ).symm) (star g)
    (φ.toLp p' volume)
  have E2 := hT.integral_mul_eq hp hp' hT' (fun ξ => (heven ξ).symm) g
    (star (φ.toLp p' volume))
  have E3 := hT'.ae_eq_star_of_integrable hq hq' hT hreal heven hm _ hφi
  have L : ∫ x, T (star g) x * φ x = ∫ x, star (g x) * T' (φ.toLp p' volume) x := by
    calc ∫ x, T (star g) x * φ x = ∫ x, T (star g) x * (φ.toLp p' volume : LpSpace d p') x :=
          integral_congr_ae (by filter_upwards [hφ] with x hx; rw [hx])
      _ = ∫ x, (star g : LpSpace d p) x * T' (φ.toLp p' volume) x := E1
      _ = _ := integral_congr_ae (by
          filter_upwards [Lp.coeFn_star g] with x hx; rw [hx]; rfl)
  have Rr : ∫ x, star (T g x) * φ x = ∫ x, star (g x) * T' (φ.toLp p' volume) x := by
    calc ∫ x, star (T g x) * φ x
        = ∫ x, star (T g x * (star (φ.toLp p' volume) : LpSpace d p') x) := by
          refine integral_congr_ae ?_
          filter_upwards [hφ, Lp.coeFn_star (φ.toLp p' volume)] with x hx hx2
          rw [hx2, star_mul', Pi.star_apply, hx, star_star]
      _ = star (∫ x, T g x * (star (φ.toLp p' volume) : LpSpace d p') x) := by
          change ∫ x, (starRingEnd ℂ) _ = (starRingEnd ℂ) _
          exact integral_conj
      _ = star (∫ x, g x * T' (star (φ.toLp p' volume)) x) := by rw [E2]
      _ = star (∫ x, g x * star (T' (φ.toLp p' volume) x)) := by
          congr 1
          exact integral_congr_ae (by filter_upwards [E3] with x hx; rw [hx])
      _ = _ := by
          change (starRingEnd ℂ) _ = _
          rw [← integral_conj]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [map_mul]
          change star (g x) * star (star (T' (φ.toLp p' volume) x)) = _
          rw [star_star]
  rw [L, Rr]

/-- Self-adjointness of the block multipliers on `L^p ∩ L^2` (tex:204-214): `⟨𝒯_𝐧 f, g⟩ =
⟨f, 𝒯_𝐧 g⟩`, where `⟨f, g⟩` is the integral of `f` times the conjugate of `g`. The operators
`T'` on the conjugate exponent and `R` on `L^2` have the same symbol `𝟙_{D_𝐧}`. -/
theorem integral_mul_conj_blockSymbol {p' : ℝ≥0∞} [Fact (1 ≤ p')] [ENNReal.HolderConjugate p p']
    (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℤ) {T : LpSpace d p →L[ℂ] LpSpace d p}
    {T' : LpSpace d p' →L[ℂ] LpSpace d p'} {R : LpSpace d 2 →L[ℂ] LpSpace d 2}
    (hT : HasSymbol T (blockSymbol n)) (hT' : HasSymbol T' (blockSymbol n))
    (hR : HasSymbol R (blockSymbol n)) (f g : LpSpace d p) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ∫ x, T f x * conj (g x) = ∫ x, f x * conj (T g x) := by
  have h2 : (1 : ℝ≥0∞) < 2 := ENNReal.one_lt_two
  have h2' : (2 : ℝ≥0∞) < ⊤ := ENNReal.ofNat_lt_top
  have heven := blockSymbol_neg (d := d) n
  have hreal := star_blockSymbol (d := d) n
  have A : ∀ u : LpSpace d p, ∀ hu : MemLp u 2 volume,
      (T u : (Fin d → ℝ) → ℂ) =ᵐ[volume] (R (hu.toLp u) : LpSpace d 2) := fun u hu =>
    hT.ae_eq_of_ae_eq hp hp' h2 h2' hT' hR hR heven u (hu.toLp u) hu.coeFn_toLp.symm
  have hst := hR.ae_eq_star h2 h2' hR hreal heven (integrable_blockSymbol n) (hg.toLp g)
  have hpair := hR.integral_mul_eq (p := 2) (p' := 2) h2 h2' hR (fun ξ => (heven ξ).symm)
    (hf.toLp f) (star (hg.toLp g))
  calc ∫ x, T f x * conj (g x) = ∫ x, (R (hf.toLp f) : LpSpace d 2) x * star (hg.toLp g) x := by
        refine integral_congr_ae ?_
        filter_upwards [A f hf, hg.coeFn_toLp, Lp.coeFn_star (hg.toLp g)] with x h1 h2 h3
        rw [h1, h3, Pi.star_apply, h2]
        rfl
    _ = ∫ x, (hf.toLp f : LpSpace d 2) x * R (star (hg.toLp g)) x := by
        exact hpair
    _ = ∫ x, f x * conj (T g x) := by
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp, hst, A g hg] with x h1 h2 h3
        rw [h1, h2, h3]
        rfl

end FourierHaarMultipliers
