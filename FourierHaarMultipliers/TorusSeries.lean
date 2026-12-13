-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.TransferenceToTorus
public import FourierHaarMultipliers.StepSymbols
public import FourierHaarMultipliers.TorusFourier
public import FourierHaarMultipliers.WeakNorm
public import FourierHaarMultipliers.DyadicIndex
public import FourierHaarMultipliers.Frozen.BlockMultiplierExistence
import FourierHaarMultipliers.SharpBlocks
import FourierHaarMultipliers.BlockMultiplier
import FourierHaarMultipliers.SymbolOperations

/-!
# The operators `𝒯_𝐧` on `𝕋^d`: unconditional series

Source: tex:726-741. Proofs: blueprint Sections 3, 4, 6.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ} {p : ℝ≥0∞}

/-- Almost every `ξ ∈ ℝ^d` has no integer coordinate. -/
theorem ae_forall_ne_intCast (d : ℕ) :
    ∀ᵐ ξ : Fin d → ℝ, ∀ i, ∀ j : ℤ, (j : ℝ) ≠ ξ i := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  have h : ∀ᵐ t : ℝ, (j : ℝ) ≠ t := by
    have : ({(j : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.2 Real.volume_singleton
    filter_upwards [this] with t ht h' using ht (by simp [h'])
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => (volume : Measure ℝ)) i).ae h

/-- The line operator `∑_𝐧 b((𝐧+𝟏)^+) 𝒯_𝐧` of a bounded array on `ℕ^d` has the step symbol
`b(c(𝐣))`, with a uniform bound (blueprint Section 6, line). -/
theorem exists_lineOp (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, HasSymbol (T n) (blockSymbol n)) →
      ∀ b : (Fin d → ℕ) → ℂ, (∀ n, ‖b n‖ ≤ 1) →
        ∃ R : LpSpace d p →L[ℂ] LpSpace d p,
          HasSymbol R (stepSymbol fun j => b fun i => cellIndex (j i)) ∧
          (∀ f, HasSum (fun n : Fin d → ℤ => (b fun i => (n i + 1).toNat) • T n f)
            (R f)) ∧
          ∀ f, ‖R f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_hasSymbol_of_blocks d hp hp'
  refine ⟨C, fun T hT b hb => hC T hT (fun n => b fun i => (n i + 1).toNat) (fun n => hb _) _
    (measurable_stepSymbol _) ⟨1, fun ξ => hb _⟩ fun n => ?_⟩
  filter_upwards [ae_forall_ne_intCast d] with ξ hξ hn
  change b _ = b _
  congr 1
  funext i
  exact cellIndex_floor (hn i).1 (hn i).2 (hξ i)

/-- The integer vector `τ_σ` with `τ_i = 0` if `σ i` and `-1` otherwise (blueprint Section 3). -/
def signShift (σ : Fin d → Bool) : Fin d → ℤ := fun i => if σ i then 0 else -1

/-- From `c(𝐣)` to `ν(𝐣)`, one sign pattern: modulation and the orthant projection
(blueprint Section 3). -/
theorem hasSymbol_cell_to_freq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R P : LpSpace d p →L[ℂ] LpSpace d p}
    (b : (Fin d → ℕ) → ℂ) (σ : Fin d → Bool)
    (hR : HasSymbol R (stepSymbol fun j => b fun i => cellIndex (j i)))
    (hP : HasSymbol P (stepSymbol (signIndicator σ))) :
    HasSymbol (((modulate p fun i => ((-signShift σ) i : ℝ)).comp
        (R.comp (modulate p (-fun i => ((-signShift σ) i : ℝ))))).comp P)
      (stepSymbol fun j => (b fun i => freqIndex (j i)) * signIndicator σ j) := by
  have h := (hR.modulate_stepSymbol (-signShift σ)).comp hP
  convert h using 1
  funext ξ
  simp only [stepSymbol]
  generalize floorVec ξ = j
  unfold signIndicator
  split_ifs with hj
  · congr 2
    funext i
    by_cases hi : σ i = true
    · have h0 := (hj i).2 hi
      simp [signShift, hi, cellIndex_of_nonneg h0]
    · have h0 : j i < 0 := by by_contra hh; exact hi ((hj i).1 (not_lt.1 hh))
      have := cellIndex_sub_one_of_neg h0
      simp only [signShift, hi, Pi.sub_apply, Pi.neg_apply]
      simpa [sub_eq_add_neg] using this.symm
  · simp

/-- Uniformly bounded finite sums and summability on a dense set give summability. -/
theorem summable_of_dense_of_finset_bound {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    (U : ι → E →L[ℂ] E) {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) f, ‖∑ i ∈ s, U i f‖ ≤ C * ‖f‖)
    {D : Set E} (hD : Dense D) (hs : ∀ f ∈ D, Summable fun i => U i f) (f : E) :
    Summable fun i => U i f := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.dense_iff.1 hD f (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨s, hs'⟩ := (summable_iff_vanishing_norm.1 (hs g hfg)) (ε / 2) (half_pos hε)
  refine ⟨s, fun t ht => ?_⟩
  have h1 : ∑ i ∈ t, U i f = ∑ i ∈ t, U i (f - g) + ∑ i ∈ t, U i g := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
  have h2 : ‖f - g‖ < ε / (2 * (C + 1)) := by
    rw [← dist_eq_norm, dist_comm]; exact hg
  have h3 : (C : ℝ) * ‖f - g‖ ≤ ε / 2 := by
    have : (0 : ℝ) ≤ C := C.2
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg (f - g)]
  rw [h1]
  linarith [norm_add_le (∑ i ∈ t, U i (f - g)) (∑ i ∈ t, U i g), hC t (f - g), hs' t ht]

/-- A maximal bound survives an integer modulation on both sides and a bounded operator
applied first. -/
theorem iSup_modulate_comp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {N : ((Fin d → ℝ) → ℝ≥0∞) → ℝ≥0∞}
    (hN : ∀ F G, AEMeasurable F volume → (∀ᵐ x, F x ≤ G x) → N F ≤ N G)
    (R : ℕ → LpSpace d p →L[ℂ] LpSpace d p) (P : LpSpace d p →L[ℂ] LpSpace d p)
    (l : Fin d → ℝ) {A : ℝ≥0∞}
    (h : ∀ f : LpSpace d p, N (fun x => ⨆ k, ‖R k f x‖ₑ) ≤ A * eLpNorm f p volume)
    (f : LpSpace d p) :
    N (fun x =>
        ⨆ k, ‖(((modulate p l).comp ((R k).comp (modulate p (-l)))).comp P) f x‖ₑ) ≤
      A * ‖P‖ₑ * eLpNorm f p volume := by
  set g : LpSpace d p := modulate p (-l) (P f) with hg
  have h1 : eLpNorm g p volume ≤ ‖P‖ₑ * eLpNorm f p volume := by
    have h2 : eLpNorm g p volume = eLpNorm (P f) p volume := by
      refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [coeFn_modulate (-l) (P f)] with x hx
      rw [hg, hx, eNorm_mul, ← ofReal_norm, norm_planeWave]
      simp
    rw [h2, ← Lp.eNorm_def, ← Lp.eNorm_def]
    exact P.le_opENorm f
  refine (hN _ (fun x => ⨆ k, ‖R k g x‖ₑ) ?_ ?_).trans ((h g).trans ?_)
  · exact AEMeasurable.iSup fun k => (Lp.aestronglyMeasurable _).eNorm
  · have h3 : ∀ᵐ x, ∀ k, modulate p l (R k g) x = planeWave x l * R k g x :=
      ae_all_iff.2 fun k => coeFn_modulate l (R k g)
    filter_upwards [h3] with x hx
    refine iSup_mono fun k => ?_
    change ‖modulate p l (R k g) x‖ₑ ≤ _
    rw [hx k, eNorm_mul, ← ofReal_norm, norm_planeWave]
    simp
  · rw [mul_assoc]; gcongr


/-- What the strong and the weak norm have in common: monotonicity, finite sums, density,
limits (Fatou), and the transference from `ℝ^d` to `𝕋^d`. -/
structure NormPair (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (NL : ((Fin d → ℝ) → ℝ≥0∞) → ℝ≥0∞)
    (NT : (UnitAddTorus (Fin d) → ℝ≥0∞) → ℝ≥0∞) : Prop where
  monoL : ∀ F G, AEMeasurable F volume → (∀ᵐ x, F x ≤ G x) → NL F ≤ NL G
  monoT : ∀ F G, AEMeasurable F (torusMeasure d) → (∀ᵐ x ∂torusMeasure d, F x ≤ G x) →
    NT F ≤ NT G
  sumL : ∃ K : ℝ≥0, ∀ F : (Fin d → Bool) → (Fin d → ℝ) → ℝ≥0∞,
    NL (fun x => ∑ σ, F σ x) ≤ K * ∑ σ, NL (F σ)
  sumT : ∃ K : ℝ≥0, ∀ F : (Fin d → Bool) → UnitAddTorus (Fin d) → ℝ≥0∞,
    NT (fun x => ∑ σ, F σ x) ≤ K * ∑ σ, NT (F σ)
  toT : ∃ C : ℝ≥0, ∀ (a : ℕ → (Fin d → ℤ) → ℂ)
      (R : ℕ → LpSpace d p →L[ℂ] LpSpace d p),
      (∀ k, HasSymbol (R k) (stepSymbol (a k))) → ∀ A : ℝ≥0∞,
        (∀ f : LpSpace d p, NL (fun x => ⨆ k, ‖R k f x‖ₑ) ≤ A * eLpNorm f p volume) →
          ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
            NT (fun t => ⨆ k, ‖∑ j ∈ s, a k j * c j * UnitAddTorus.mFourier j t‖ₑ) ≤
              C * A * eLpNorm (fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t) p
                (torusMeasure d)
  denseT : ∀ {D : Set (TorusLp d p)}, Dense D →
    ∀ (L : ℕ → TorusLp d p →L[ℂ] TorusLp d p) {A : ℝ≥0∞},
    (∀ f ∈ D, NT (fun y => ⨆ k, ‖L k f y‖ₑ) ≤ A * eLpNorm f p (torusMeasure d)) →
      ∀ f, NT (fun y => ⨆ k, ‖L k f y‖ₑ) ≤ A * eLpNorm f p (torusMeasure d)
  tendL : ∀ {u : ℕ → ℕ → LpSpace d p} {v : ℕ → LpSpace d p},
    (∀ k, Tendsto (fun N => u N k) atTop (𝓝 (v k))) → ∀ {B : ℝ≥0∞},
      (∀ N, NL (fun x => ⨆ k, ‖u N k x‖ₑ) ≤ B) →
        NL (fun x => ⨆ k, ‖v k x‖ₑ) ≤ B

/-- The strong norms satisfy the properties collected in `NormPair`. -/
theorem normPair_strong (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    NormPair d p (fun F => eLpNorm F p volume) (fun F => eLpNorm F p (torusMeasure d)) where
  monoL F G hF h := eLpNorm_mono_eNorm_ae hF.aestronglyMeasurable (by simpa using h)
  monoT F G hF h := eLpNorm_mono_eNorm_ae hF.aestronglyMeasurable (by simpa using h)
  sumL := ⟨1, fun F => by
    have := eLpNorm_sum_le (μ := (volume : Measure (Fin d → ℝ))) (f := F) (s := Finset.univ)
      hp.le
    rw [ENNReal.coe_one, one_mul]
    convert this using 2
    funext x; simp only [Finset.sum_apply]⟩
  sumT := ⟨1, fun F => by
    have := eLpNorm_sum_le (μ := torusMeasure d) (f := F) (s := Finset.univ) hp.le
    rw [ENNReal.coe_one, one_mul]
    convert this using 2
    funext x; simp only [Finset.sum_apply]⟩
  toT := by
    obtain ⟨C, hC⟩ := exists_torus_le_line (p := p) d hp'
    exact ⟨C, fun a R h A => (hC a R h A).1⟩
  denseT hD L _ h f := eLpNorm_iSup_le_of_dense hp' hD L h f
  tendL h _ hu := eLpNorm_iSup_le_of_tendsto hp' h tendsto_const_nhds hu

/-- The weak norms satisfy the properties collected in `NormPair`. -/
theorem normPair_weak (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    NormPair d p (fun F => weakNorm F p volume) (fun F => weakNorm F p (torusMeasure d)) where
  monoL F G _ h := weakNorm_mono_ae p h
  monoT F G _ h := weakNorm_mono_ae p h
  sumL := ⟨(Finset.univ : Finset (Fin d → Bool)).card, fun F => by
    simpa using weakNorm_sum_le hp.le hp' Finset.univ F⟩
  sumT := ⟨(Finset.univ : Finset (Fin d → Bool)).card, fun F => by
    simpa using weakNorm_sum_le hp.le hp' Finset.univ F⟩
  toT := by
    obtain ⟨C, hC⟩ := exists_torus_le_line (p := p) d hp'
    exact ⟨C, fun a R h A => (hC a R h A).2⟩
  denseT hD L _ h f := weakNorm_iSup_le_of_dense hp' hD L h f
  tendL h _ hu := weakNorm_iSup_le_of_tendsto hp' h tendsto_const_nhds hu

/-- The index `ν(𝐣)` of the block `Δ_{ν(𝐣)} ∋ 𝐣`. -/
abbrev freqVec (j : Fin d → ℤ) : Fin d → ℕ := fun i => freqIndex (j i)
/-- The index `c(𝐣)` of the open cube `𝐣 + (0,1)^d`. -/
abbrev cellVec (j : Fin d → ℤ) : Fin d → ℕ := fun i => cellIndex (j i)

section
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {NL : ((Fin d → ℝ) → ℝ≥0∞) → ℝ≥0∞}
    {NT : (UnitAddTorus (Fin d) → ℝ≥0∞) → ℝ≥0∞}

/-- From a maximal bound for step symbols `b(c(𝐣))` on `ℝ^d` to one for `b(ν(𝐣))` on trigonometric
polynomials (blueprint Sections 3 and 4). -/
theorem exists_torus_le_line_cell (hP : NormPair d p NL NT) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ (b : ℕ → (Fin d → ℕ) → ℂ)
      (R : ℕ → LpSpace d p →L[ℂ] LpSpace d p),
      (∀ k, HasSymbol (R k) (stepSymbol fun j => b k (cellVec j))) → ∀ A : ℝ≥0∞,
        (∀ f : LpSpace d p, NL (fun x => ⨆ k, ‖R k f x‖ₑ) ≤ A * eLpNorm f p volume) →
          ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
            NT (fun t => ⨆ k,
                ‖∑ j ∈ s, b k (freqVec j) * c j * UnitAddTorus.mFourier j t‖ₑ) ≤
              C * A * eLpNorm (fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t) p
                (torusMeasure d) := by
  obtain ⟨C, hC⟩ := hP.toT
  obtain ⟨K, hK⟩ := hP.sumT
  choose P hPs using fun σ : Fin d → Bool => exists_signProjection (d := d) (p := p) hp hp' σ
  refine ⟨K * (C * ∑ σ, ‖P σ‖₊), fun b R hR A hA s c => ?_⟩
  set X := eLpNorm (fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t) p (torusMeasure d)
  have h1 : ∀ σ, NT (fun t => ⨆ k, ‖∑ j ∈ s, (b k (freqVec j) * signIndicator σ j) * c j *
      UnitAddTorus.mFourier j t‖ₑ) ≤ C * (A * ‖P σ‖ₑ) * X := fun σ =>
    hC _ _ (fun k => hasSymbol_cell_to_freq (b k) σ (hR k) (hPs σ)) _
      (iSup_modulate_comp_le hP.monoL R (P σ) _ hA) s c
  refine (hP.monoT _ (fun t => ∑ σ, ⨆ k, ‖∑ j ∈ s, (b k (freqVec j) * signIndicator σ j) * c j *
      UnitAddTorus.mFourier j t‖ₑ) ?_ (Eventually.of_forall fun t => iSup_le fun k => ?_)).trans
    ((hK _).trans ?_)
  · exact (Measurable.iSup fun k => Continuous.measurable (by fun_prop)).aemeasurable
  · have : ∑ j ∈ s, b k (freqVec j) * c j * UnitAddTorus.mFourier j t =
        ∑ σ, ∑ j ∈ s, (b k (freqVec j) * signIndicator σ j) * c j * UnitAddTorus.mFourier j t := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_signIndicator, mul_one]
    rw [this]
    exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => le_iSup (fun k => ‖∑ j ∈ s,
      (b k (freqVec j) * signIndicator σ j) * c j * UnitAddTorus.mFourier j t‖ₑ) k)
  · refine (mul_le_mul_right (Finset.sum_le_sum fun σ _ => h1 σ) _).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    push_cast
    simp only [eNorm_eq_nnNorm]
    ring


end


section
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `𝐣 ∈ Δ_𝐧` iff `ν(𝐣) = 𝐧`. -/
theorem mem_piFinset_frequencyBlock_iff (n : Fin d → ℕ) (j : Fin d → ℤ) :
    (j ∈ Fintype.piFinset fun i => frequencyBlock (n i)) ↔ freqVec j = n := by
  simp only [Fintype.mem_piFinset, mem_frequencyBlock_iff, funext_iff]

/-- `𝒯_𝐧` as a bounded operator. -/
noncomputable def torusBlockCLM (n : Fin d → ℕ) : TorusLp d p →L[ℂ] TorusLp d p :=
  torusMultiplier p (Fintype.piFinset fun i => frequencyBlock (n i)) fun _ => 1

/-- `torusBlockCLM` is `torusBlock`. -/
theorem torusBlockCLM_apply (n : Fin d → ℕ) (f : TorusLp d p) :
    torusBlockCLM n f = torusBlock n f :=
  (torusBlock_eq_torusMultiplier n f).symm

/-- `𝒯_𝐧` on a trigonometric polynomial. -/
theorem torusBlock_trig (n : Fin d → ℕ) (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    torusBlock n (∑ j ∈ s, c j • torusChar p j : TorusLp d p) =
      ∑ j ∈ s, if freqVec j = n then c j • torusChar p j else 0 := by
  unfold torusBlock
  simp only [mFourierCoeff_sum_torusChar]
  rw [← Finset.sum_filter]
  change ∑ j ∈ _, (if j ∈ s then c j else 0) • torusChar p j = _
  simp only [ite_smul, zero_smul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, mem_piFinset_frequencyBlock_iff, and_comm]

/-- `∑_𝐧 b(𝐧) 𝒯_𝐧` on a trigonometric polynomial is a finite sum. -/
theorem hasSum_torusBlock_trig (b : (Fin d → ℕ) → ℂ) (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    HasSum (fun n => b n • torusBlock n (∑ j ∈ s, c j • torusChar p j : TorusLp d p))
      (∑ j ∈ s, (b (freqVec j) * c j) • torusChar p j) := by
  simp only [torusBlock_trig, Finset.smul_sum]
  refine hasSum_sum fun j _ => ?_
  have := hasSum_single
    (f := fun n => b n • if freqVec j = n then c j • torusChar p j else 0) (freqVec j)
    fun n hn => by rw [ite_eq_right hn.symm, smul_zero]
  simpa only [ite_true, smul_smul] using this

/-- The a.e. values of a trigonometric polynomial. -/
theorem coeFn_sum_smul_torusChar (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (∑ j ∈ s, c j • torusChar p j : TorusLp d p) =ᵐ[torusMeasure d]
      fun t => ∑ j ∈ s, c j * UnitAddTorus.mFourier j t := by
  have h : ∀ᵐ t ∂torusMeasure d, ∀ j, (c j • torusChar p j : TorusLp d p) t =
      c j * UnitAddTorus.mFourier j t := ae_all_iff.2 fun j => by
    filter_upwards [Lp.coeFn_smul (c j) (torusChar p j), coeFn_torusChar (p := p) j] with t h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum s fun j => c j • torusChar p j, h] with t h1 h2
  rw [h1]
  simp [h2]

/-- A family of sharp blocks, in both formulations. -/
theorem exists_sharpBlockFamily (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) ∧
      ∀ n, HasSymbol (T n) (blockSymbol n) := by
  obtain ⟨T, hT, -⟩ := FourierHaarMultipliers.exists_unique_blockMultiplier d hp hp'
  exact ⟨T, hT, fun n => (isBlockMultiplier_iff_hasSymbol hp hp' n).1 (hT n)⟩

/-- Uniform bound for `∑ b(ν(𝐣)) c_𝐣 e_𝐣` on trigonometric polynomials. -/
theorem exists_norm_trig_le (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ b : (Fin d → ℕ) → ℂ, (∀ n, ‖b n‖ ≤ 1) →
      ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ‖(∑ j ∈ s, (b (freqVec j) * c j) • torusChar p j : TorusLp d p)‖ ≤
        C * ‖(∑ j ∈ s, c j • torusChar p j : TorusLp d p)‖ := by
  obtain ⟨T, -, hT⟩ := exists_sharpBlockFamily d hp hp'
  obtain ⟨C, hC⟩ := exists_lineOp d hp hp'
  obtain ⟨C', hC'⟩ := exists_torus_le_line_cell (normPair_strong d hp hp') hp hp'
  refine ⟨C' * C, fun b hb s c => ?_⟩
  obtain ⟨R, hR, -, hRb⟩ := hC T hT b hb
  have h := hC' (fun _ => b) (fun _ => R) (fun _ => hR) C (fun f => by
    simp only [ciSup_const]
    rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable _), ← Lp.eNorm_def, ← Lp.eNorm_def]
    simpa [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← NNReal.coe_le_coe] using hRb f) s c
  simp only [ciSup_const] at h
  rw [eLpNorm_eNorm _ (Continuous.aestronglyMeasurable (by fun_prop)),
    ← eLpNorm_congr_ae (coeFn_sum_smul_torusChar (p := p) s fun j => b (freqVec j) * c j),
    ← eLpNorm_congr_ae (coeFn_sum_smul_torusChar (p := p) s c), ← Lp.eNorm_def,
    ← Lp.eNorm_def] at h
  simpa [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← NNReal.coe_le_coe] using h

/-- Uniform bound for finite sums `∑_{𝐧∈E} b(𝐧) 𝒯_𝐧` on `L^p(𝕋^d)` (blueprint Section 6). -/
theorem exists_norm_finset_sum_torusBlock_le (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ b : (Fin d → ℕ) → ℂ, (∀ n, ‖b n‖ ≤ 1) → ∀ (E : Finset (Fin d → ℕ))
      (f : TorusLp d p), ‖∑ n ∈ E, b n • torusBlock n f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_norm_trig_le d hp hp'
  refine ⟨C, fun b hb E f => ?_⟩
  set L : TorusLp d p →L[ℂ] TorusLp d p := ∑ n ∈ E, b n • torusBlockCLM n with hL
  have hLa : ∀ f, L f = ∑ n ∈ E, b n • torusBlock n f := fun f => by
    simp [hL, _root_.sum_apply, torusBlockCLM_apply]
  rw [← hLa]
  have hcl : IsClosed {f | ‖L f‖ ≤ C * ‖f‖} :=
    isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
  refine hcl.closure_subset_iff.2 ?_ ((dense_trigPolynomial (d := d) hp') f)
  rintro _ ⟨s, c, rfl⟩
  change ‖L _‖ ≤ _
  rw [hLa]
  have h1 := hasSum_torusBlock_trig (p := p) (fun n => if n ∈ E then b n else 0) s c
  have h2 : HasSum (fun n => (if n ∈ E then b n else 0) •
      torusBlock n (∑ j ∈ s, c j • torusChar p j : TorusLp d p))
      (∑ n ∈ E, (if n ∈ E then b n else 0) •
      torusBlock n (∑ j ∈ s, c j • torusChar p j : TorusLp d p)) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by simp [hn]
  have h3 := h2.unique h1
  have h4 : ∀ n ∈ E, (if n ∈ E then b n else 0) •
      torusBlock n (∑ j ∈ s, c j • torusChar p j : TorusLp d p) =
      b n • torusBlock n (∑ j ∈ s, c j • torusChar p j : TorusLp d p) := fun n hn => by
    simp [hn]
  rw [Finset.sum_congr rfl h4] at h3
  rw [h3]
  exact hC (fun n => if n ∈ E then b n else 0) (fun n => by split_ifs; exacts [hb n, by simp]) s c

end

/-- The blocks `𝒯_𝐧 f` sum to `f` in `L^p(𝕋^d)`, and every sum `∑ λ(𝐧) 𝒯_𝐧 f`, `|λ| ≤ 1`,
converges unconditionally with a bound uniform in `λ` (tex:726-732, 734-741; blueprint
Section 6, series on the torus). -/
theorem exists_summable_torusBlock (d : ℕ) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ f : TorusLp d p, HasSum (fun n => torusBlock n f) f ∧
      ∀ lam : (Fin d → ℕ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) →
        Summable (fun n => lam n • torusBlock n f) ∧
          ‖∑' n, lam n • torusBlock n f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_norm_finset_sum_torusBlock_le d hp hp'
  have hS : ∀ lam : (Fin d → ℕ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) → ∀ f : TorusLp d p,
      Summable (fun n => lam n • torusBlock n f) ∧
          ‖∑' n, lam n • torusBlock n f‖ ≤ C * ‖f‖ := by
    intro lam hlam f
    have h1 : Summable fun n => lam n • torusBlock n f := by
      have := summable_of_dense_of_finset_bound (fun n => lam n • torusBlockCLM n) (C := C)
        (fun s f => by
        simpa [torusBlockCLM_apply] using hC lam hlam s f) (dense_trigPolynomial (d := d) hp') (by
          rintro _ ⟨s, c, rfl⟩
          exact (hasSum_torusBlock_trig (p := p) lam s c).summable.congr fun n => by
            rw [_root_.smul_apply, torusBlockCLM_apply]) f
      simpa [torusBlockCLM_apply] using this
    exact ⟨h1, le_of_tendsto h1.hasSum.norm (Eventually.of_forall fun E => hC lam hlam E f)⟩
  refine ⟨C, fun f => ⟨?_, fun lam hlam => hS lam hlam f⟩⟩
  have hS1 : ∀ f : TorusLp d p, Summable (fun n => torusBlock n f) ∧
      ‖∑' n, torusBlock n f‖ ≤ C * ‖f‖ := fun f => by
    simpa using hS (fun _ => 1) (by simp) f
  let L : TorusLp d p →L[ℂ] TorusLp d p := LinearMap.mkContinuous
    { toFun := fun f => ∑' n, torusBlockCLM n f
      map_add' := fun f g => by
        simp only [map_add]
        exact Summable.tsum_add (by simpa [torusBlockCLM_apply] using (hS1 f).1)
          (by simpa [torusBlockCLM_apply] using (hS1 g).1)
      map_smul' := fun c f => by
        simp only [map_smul, RingHom.id_apply]
        exact Summable.tsum_const_smul c (by simpa [torusBlockCLM_apply] using (hS1 f).1) } C
    (fun f => by simpa [torusBlockCLM_apply] using (hS1 f).2)
  have hL : ∀ f, L f = f := by
    have hcl : IsClosed {f | L f = f} := isClosed_eq L.continuous continuous_id
    intro f
    refine hcl.closure_subset_iff.2 ?_ ((dense_trigPolynomial (d := d) hp') f)
    rintro _ ⟨s, c, rfl⟩
    change ∑' n, torusBlockCLM n _ = _
    have := (hasSum_torusBlock_trig (p := p) (fun _ => 1) s c).tsum_eq
    simpa only [torusBlockCLM_apply, one_smul, one_mul] using this
  have := (hS1 f).1.hasSum
  rwa [show ∑' n, torusBlock n f = f from by
    have := hL f
    change ∑' n, torusBlockCLM n f = f at this
    simpa [torusBlockCLM_apply] using this] at this


section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The series `f ↦ ∑ λ(𝐧) 𝒯_𝐧 f` as a bounded operator on `L^p(𝕋^d)`. -/
theorem exists_torusSeriesCLM (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    (b : (Fin d → ℕ) → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ∃ L : TorusLp d p →L[ℂ] TorusLp d p, ∀ f, L f = ∑' n, b n • torusBlock n f := by
  obtain ⟨C, hC⟩ := exists_summable_torusBlock d hp hp'
  have h1 : ∀ f : TorusLp d p, Summable fun n => b n • torusBlockCLM n f := fun f => by
    simpa only [torusBlockCLM_apply] using ((hC f).2 b hb).1
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => ∑' n, b n • torusBlockCLM n f
      map_add' := fun f g => by
        simp only [map_add, smul_add]
        exact (h1 f).tsum_add (h1 g)
      map_smul' := fun c f => by
        simp only [map_smul, RingHom.id_apply, smul_comm _ c]
        exact (h1 f).tsum_const_smul c } C
    (fun f => by
      change ‖∑' n, b n • torusBlockCLM n f‖ ≤ _
      simpa only [torusBlockCLM_apply] using ((hC f).2 b hb).2), fun f => ?_⟩
  change ∑' n, b n • torusBlockCLM n f = _
  simp only [torusBlockCLM_apply]

end

end FourierHaarMultipliers
