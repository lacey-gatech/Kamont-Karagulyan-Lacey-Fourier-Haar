-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusBlock

import FourierHaarMultipliers.DyadicIndex

/-!
# The operators `𝒯_𝐧` on `𝕋^d` as finite Fourier multipliers

Source: tex:721-728. The character `e^{2πi 𝐣·𝐱}` as an element of `L^p(𝕋^d)`, the multiplier
operators with finitely supported multiplier, their Fourier coefficients, the identification of
`torusBlock n` with the multiplier `𝟙_{Δ_𝐧}`, its idempotence and orthogonality, its
self-adjointness against the sesquilinear pairing, and density of trigonometric polynomials.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ} {p : ℝ≥0∞}

/-- `e^{2πi 𝐣·𝐱}` as an element of `L^p(𝕋^d)`. -/
noncomputable def torusChar (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin d → ℤ) : TorusLp d p :=
  ContinuousMap.toLp p (torusMeasure d) ℂ (UnitAddTorus.mFourier j)

section TorusFourier

variable [Fact (1 ≤ p)]

/-- `torusChar p j` is a.e. the monomial `e^{2πi 𝐣·𝐱}` (tex:726-728). -/
theorem coeFn_torusChar (j : Fin d → ℤ) :
    (torusChar p j : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusMeasure d] UnitAddTorus.mFourier j :=
  ContinuousMap.coeFn_toLp _ _

private theorem mFourierCoeff_eq (f : UnitAddTorus (Fin d) → ℂ) (j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f j = ∫ t, UnitAddTorus.mFourier (-j) t * f t ∂torusMeasure d :=
  rfl

private theorem integrable_lp (f : TorusLp d p) : Integrable f (torusMeasure d) :=
  (Lp.memLp f).integrable (Fact.out : 1 ≤ p)

private theorem norm_mFourier (j : Fin d → ℤ) (t : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier j t‖ = 1 := by
  have h : UnitAddTorus.mFourier j t * conj (UnitAddTorus.mFourier j t) = 1 := by
    rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, add_neg_cancel,
      UnitAddTorus.mFourier_zero]
    rfl
  have h2 := congrArg norm h
  simp only [norm_mul, RCLike.norm_conj, norm_one] at h2
  nlinarith [norm_nonneg (UnitAddTorus.mFourier j t)]

private theorem integrable_char_mul (f : UnitAddTorus (Fin d) → ℂ)
    (hf : Integrable f (torusMeasure d)) (j : Fin d → ℤ) :
    Integrable (fun t => UnitAddTorus.mFourier j t * f t) (torusMeasure d) :=
  hf.bdd_mul (c := 1) (UnitAddTorus.mFourier j).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (norm_mFourier j t).le)

private theorem norm_coeff_le (j : Fin d → ℤ) (f : TorusLp d p) :
    ‖UnitAddTorus.mFourierCoeff f j‖ ≤ 1 * ‖f‖ := by
  rw [mFourierCoeff_eq, one_mul, Lp.norm_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 : ∫ t, ‖UnitAddTorus.mFourier (-j) t * f t‖ ∂torusMeasure d =
      (eLpNorm f 1 (torusMeasure d)).toReal := by
    simp only [norm_mul, norm_mFourier, one_mul]
    rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      eLpNorm_one_eq_lintegral_eNorm]
    exact Lp.aestronglyMeasurable f
  rw [h1]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p))

private noncomputable def coeffCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin d → ℤ) :
    TorusLp d p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => UnitAddTorus.mFourierCoeff f j
      map_add' := fun f g => by
        simp only [mFourierCoeff_eq]
        rw [← integral_add (integrable_char_mul _ (integrable_lp f) _)
          (integrable_char_mul _ (integrable_lp g) _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with t ht
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        simp only [mFourierCoeff_eq, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul]
        ring } 1 (norm_coeff_le j)

private theorem coeffCLM_apply (f : TorusLp d p) (j : Fin d → ℤ) :
    coeffCLM p j f = UnitAddTorus.mFourierCoeff f j := by
  simp only [coeffCLM, LinearMap.mkContinuous_apply]
  rfl

/-- The multiplier operators with finitely supported multiplier. -/
@[no_expose]
noncomputable def torusMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) : TorusLp d p →L[ℂ] TorusLp d p :=
  ∑ j ∈ s, (a j • coeffCLM p j).smulRight (torusChar p j)

/-- The multiplier operator `f ↦ ∑_{𝐣∈s} a(𝐣) f^(𝐣) e^{2πi 𝐣·𝐱}` (tex:726-728). -/
theorem torusMultiplier_apply (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (f : TorusLp d p) :
    torusMultiplier p s a f =
      ∑ j ∈ s, (a j * UnitAddTorus.mFourierCoeff f j) • torusChar p j := by
  simp only [torusMultiplier, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, coeffCLM_apply, smul_eq_mul]

private theorem coeFn_sum_smul (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (↑(∑ j ∈ s, c j • torusChar p j : TorusLp d p) : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusMeasure d]
      fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ p (torusMeasure d)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • torusChar p i) (∑ j ∈ s, c j • torusChar p j),
      Lp.coeFn_smul (c i) (torusChar p i), coeFn_torusChar (p := p) i, ih] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

/-- Pointwise a.e. formula for `torusMultiplier` (tex:726-728). -/
theorem coeFn_torusMultiplier (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (f : TorusLp d p) :
    torusMultiplier p s a f =ᵐ[torusMeasure d] fun t =>
      ∑ j ∈ s, a j * UnitAddTorus.mFourierCoeff f j * UnitAddTorus.mFourier j t := by
  rw [torusMultiplier_apply]
  exact coeFn_sum_smul s _

private theorem coeff_torusChar (i j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusChar p i) j = if j = i then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) j i
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg] at h
  rw [mFourierCoeff_eq]
  have h2 : ∫ t, UnitAddTorus.mFourier (-j) t * torusChar p i t ∂torusMeasure d =
      ∫ t, UnitAddTorus.mFourier i t * UnitAddTorus.mFourier (-j) t ∂torusMeasure d :=
    integral_congr_ae (by
      filter_upwards [coeFn_torusChar (p := p) i] with t ht
      rw [ht, mul_comm])
  rw [h2]
  exact h

/-- Fourier coefficients of a trigonometric polynomial (tex:726-728). -/
theorem mFourierCoeff_sum_torusChar (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (∑ i ∈ s, c i • torusChar p i : TorusLp d p) j =
      if j ∈ s then c j else 0 := by
  rw [← coeffCLM_apply, map_sum]
  simp only [map_smul, coeffCLM_apply, coeff_torusChar, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]

/-- Fourier coefficients of `torusMultiplier p s a f` (tex:726-728). -/
theorem mFourierCoeff_torusMultiplier (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (f : TorusLp d p) (j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusMultiplier p s a f) j =
      if j ∈ s then a j * UnitAddTorus.mFourierCoeff f j else 0 := by
  rw [torusMultiplier_apply, mFourierCoeff_sum_torusChar]

/-- `𝒯_𝐧` is the multiplier with symbol `𝟙_{Δ_𝐧}` (tex:726-728). -/
theorem torusBlock_eq_torusMultiplier (n : Fin d → ℕ) (f : TorusLp d p) :
    torusBlock n f =
      torusMultiplier p (Fintype.piFinset fun i => frequencyBlock (n i)) (fun _ => 1) f := by
  rw [torusMultiplier_apply, torusBlock]
  simp only [one_mul]
  rfl

/-- The operators `𝒯_𝐧` on `𝕋^d` are orthogonal projections:
`𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧` (tex:726-732). -/
theorem torusBlock_torusBlock (m n : Fin d → ℕ) (f : TorusLp d p) :
    torusBlock m (torusBlock n f) = if m = n then torusBlock n f else 0 := by
  rw [torusBlock_eq_torusMultiplier m, torusBlock_eq_torusMultiplier n f,
    torusMultiplier_apply]
  simp only [mFourierCoeff_torusMultiplier]
  by_cases h : m = n
  · subst h
    rw [torusMultiplier_apply]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [hj, ↓reduceIte, one_mul]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn : j ∉ Fintype.piFinset fun i => frequencyBlock (n i) := by
      intro hjn
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [Fintype.mem_piFinset] at hj hjn
      exact hi ((mem_frequencyBlock_iff.mp (hj i)).symm.trans (mem_frequencyBlock_iff.mp (hjn i)))
    simp only [hjn, ↓reduceIte, mul_zero, zero_smul]

private theorem integrable_conj (g : TorusLp d p) :
    Integrable (fun t => conj (g t)) (torusMeasure d) :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_lp g))

private theorem integral_sum_mul_conj (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (g : TorusLp d p) :
    ∫ t, (∑ j ∈ s, c j * UnitAddTorus.mFourier j t) * conj (g t) ∂torusMeasure d =
      ∑ j ∈ s, c j * conj (UnitAddTorus.mFourierCoeff g j) := by
  simp only [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h : UnitAddTorus.mFourierCoeff g j = ∫ t, conj (UnitAddTorus.mFourier j t) * g t
        ∂torusMeasure d := by
      rw [mFourierCoeff_eq]
      simp only [UnitAddTorus.mFourier_neg]
    rw [h, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [map_mul, Complex.conj_conj]
    ring
  · intro j _
    have := (integrable_conj g).bdd_mul (c := 1)
      (UnitAddTorus.mFourier j).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (norm_mFourier j t).le)
    simpa only [mul_assoc] using this.const_mul (c j)

private theorem integral_mul_conj_sum (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (f : TorusLp d p) :
    ∫ t, f t * conj (∑ j ∈ s, c j * UnitAddTorus.mFourier j t) ∂torusMeasure d =
      ∑ j ∈ s, conj (c j) * UnitAddTorus.mFourierCoeff f j := by
  simp only [map_sum, map_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mFourierCoeff_eq, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [UnitAddTorus.mFourier_neg]
    ring
  · intro j _
    have := (integrable_lp f).bdd_mul (c := 1)
      (UnitAddTorus.mFourier (-j)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (norm_mFourier (-j) t).le)
    simp only [UnitAddTorus.mFourier_neg] at this
    exact (this.const_mul (conj (c j))).congr (Filter.Eventually.of_forall
      fun t => by ring)

/-- `𝒯_𝐧` is self-adjoint for the pairing `∫ f ḡ` (tex:726-728). -/
theorem integral_torusBlock_mul_conj (n : Fin d → ℕ) (f g : TorusLp d p) :
    ∫ t, torusBlock n f t * conj (g t) ∂torusMeasure d =
      ∫ t, f t * conj (torusBlock n g t) ∂torusMeasure d := by
  rw [torusBlock_eq_torusMultiplier n f, torusBlock_eq_torusMultiplier n g]
  have h1 : ∫ t, torusMultiplier p (Fintype.piFinset fun i => frequencyBlock (n i))
      (fun _ => 1) f t * conj (g t) ∂torusMeasure d =
      ∫ t, (∑ j ∈ Fintype.piFinset fun i => frequencyBlock (n i),
        (1 * UnitAddTorus.mFourierCoeff f j) * UnitAddTorus.mFourier j t) * conj (g t)
        ∂torusMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_torusMultiplier (p := p) (Fintype.piFinset fun i => frequencyBlock (n i))
      (fun _ => 1) f] with t ht
    rw [ht]
  have h2 : ∫ t, f t * conj (torusMultiplier p (Fintype.piFinset fun i => frequencyBlock (n i))
      (fun _ => 1) g t) ∂torusMeasure d =
      ∫ t, f t * conj (∑ j ∈ Fintype.piFinset fun i => frequencyBlock (n i),
        (1 * UnitAddTorus.mFourierCoeff g j) * UnitAddTorus.mFourier j t) ∂torusMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_torusMultiplier (p := p) (Fintype.piFinset fun i => frequencyBlock (n i))
      (fun _ => 1) g] with t ht
    rw [ht]
  rw [h1, h2, integral_sum_mul_conj, integral_mul_conj_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [one_mul, mul_comm]

/-- Trigonometric polynomials are dense in `L^p(𝕋^d)`, `p < ∞`. -/
theorem dense_trigPolynomial (hp' : p < ⊤) :
    Dense {f : TorusLp d p | ∃ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      f = ∑ j ∈ s, c j • torusChar p j} := by
  have h := UnitAddTorus.span_mFourierLp_closure_eq_top (d := Fin d) (p := p) hp'.ne
  have h' : (Submodule.span ℂ (Set.range fun j : Fin d → ℤ => torusChar p j)).topologicalClosure
      = ⊤ := h
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr h'
  refine hd.mono ?_
  intro f hf
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  exact ⟨c.support, c, by rw [← hc]; rfl⟩

end TorusFourier

end FourierHaarMultipliers
