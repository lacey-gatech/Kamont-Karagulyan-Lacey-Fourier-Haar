-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TorusCube
import FourierHaarMultipliers.SchwartzTiles
import FourierHaarMultipliers.StepSymbols
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The band decomposition of a Schwartz function

Support for Theorem T3 (tex:717-1006), blueprint Section 5 (a) and (b)
(`docs/BLUEPRINT-PHASE5-2026-12-12.md`). For a Schwartz function `f` on `ℝ^d` put
`T(x,θ) = ∑_𝐥 f(x+𝐥) e^{-2πi (x+𝐥)·θ}` and `u(x,y) = ∫_{[0,1)^d} T(x,θ) e^{2πi y·θ} dθ`
(`bandSplit`). The function `u(·,y)` is periodic, jointly continuous in `(y,x)`, its Fourier
coefficients on `𝕋^d` are `∫_{[0,1)^d} f^(𝐣+θ) e^{2πi y·θ} dθ`, and
`∫_{[0,1)^d} ∫_{ℝ^d} |u(x,y)|^p dy dx ≤ C^p ‖f‖_p^p` for `1 < p < ∞`, with `C = C(d,p)`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate SchwartzMap Topology

variable {d : ℕ} {p : ℝ≥0∞}

/-- `∑_𝐥 f(𝐱+𝐥) e^{-2πi (𝐱+𝐥)·θ}`. -/
noncomputable def zakSum (f : (Fin d → ℝ) → ℂ) (θ x : Fin d → ℝ) : ℂ :=
  ∑' l : Fin d → ℤ, f (fun i => x i + l i) * planeWave (fun i => x i + l i) (-θ)

/-- `∫_{[0,1)^d} (∑_𝐥 f(𝐱+𝐥) e^{-2πi (𝐱+𝐥)·θ}) e^{2πi 𝐲·θ} dθ`. For fixed `𝐲` it is periodic in
`𝐱`; its Fourier coefficients are `∫_{[0,1)^d} f^(𝐣+θ) e^{2πi 𝐲·θ} dθ`. -/
noncomputable def bandSplit (f : (Fin d → ℝ) → ℂ) (y x : Fin d → ℝ) : ℂ :=
  ∫ θ in unitCube d, zakSum f θ x * planeWave y θ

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
private noncomputable def decayProfile (l : ℤ) : ℝ := ((1 + |(l : ℝ)|) ^ 2)⁻¹

private theorem summable_decayProfile : Summable decayProfile := by
  have h : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using this
  refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩
  · simpa only [decayProfile, Int.cast_natCast, Nat.abs_cast] using h
  · simpa only [decayProfile, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using h

private theorem inv_sq_le_decayProfile {t : ℝ} (ht : |t| < 2) (l : ℤ) :
    ((1 + |t + (l : ℝ)|) ^ 2)⁻¹ ≤ 9 * decayProfile l := by
  have h1 : (1 + |(l : ℝ)|) / 3 ≤ 1 + |t + (l : ℝ)| := by
    have : |(l : ℝ)| ≤ |t + (l : ℝ)| + |t| := by
      have := abs_sub_le (t + (l : ℝ)) t 0
      calc |(l : ℝ)| = |(t + (l : ℝ)) - t| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith [abs_nonneg (t + (l : ℝ))]
  have hpos : 0 < (1 + |(l : ℝ)|) / 3 := by positivity
  have h2 : ((1 + |t + (l : ℝ)|) ^ 2)⁻¹ ≤ (((1 + |(l : ℝ)|) / 3) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le h1 2)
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

/-- Local uniform summable bound for the translates of a Schwartz function. -/
private theorem exists_summable_bound (f : 𝓢(Fin d → ℝ, ℂ)) :
    ∃ u : (Fin d → ℤ) → ℝ, Summable u ∧ ∀ x : Fin d → ℝ, (∀ i, |x i| < 2) →
      ∀ l : Fin d → ℤ, ‖f fun i => x i + l i‖ ≤ u l := by
  obtain ⟨C, hC⟩ := schwartz_decay_prod f
  set F : ℤ → ℝ≥0∞ := fun l => ENNReal.ofReal (decayProfile l) with hF
  have hFfin : ∑' l, F l ≠ ⊤ := by
    rw [hF, ← ENNReal.ofReal_tsum_of_nonneg
      (fun l => by unfold decayProfile; positivity) summable_decayProfile]
    exact ENNReal.ofReal_ne_top
  set G : (Fin d → ℤ) → ℝ≥0∞ := fun l => ENNReal.ofReal (C * 9 ^ d) * ∏ j, F (l j) with hG
  have hGfin : ∑' l, G l ≠ ⊤ := by
    rw [hG, ENNReal.tsum_mul_left, tsum_pi_prod_ennreal F d]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hFfin)
  refine ⟨fun l => (G l).toReal, ENNReal.summable_toReal hGfin, fun x hx l => ?_⟩
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg (f 0)).trans (hC 0)
    have hp : 0 < ∏ j : Fin d, ((1 + |(0 : Fin d → ℝ) j|) ^ 2)⁻¹ :=
      Finset.prod_pos fun j _ => by positivity
    exact nonneg_of_mul_nonneg_left this hp
  have hGr : (G l).toReal = C * 9 ^ d * ∏ j, decayProfile (l j) := by
    rw [hG]
    simp only [ENNReal.toReal_mul, hF]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_ofReal (by unfold decayProfile; positivity)]
  beta_reduce
  rw [hGr]
  refine (hC _).trans ?_
  have : (9 : ℝ) ^ d * ∏ j, decayProfile (l j) = ∏ j, (9 * decayProfile (l j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc C * ∏ j, ((1 + |x j + (l j : ℝ)|) ^ 2)⁻¹ ≤ C * ∏ j, (9 * decayProfile (l j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => by positivity)
          fun j _ => inv_sq_le_decayProfile (hx j) (l j)) hC0
    _ = C * 9 ^ d * ∏ j, decayProfile (l j) := by rw [← this]; ring


/-- The sum is periodic in `x`; no summability is needed. -/
theorem zakSum_add_intCast (f : (Fin d → ℝ) → ℂ) (θ x : Fin d → ℝ) (m : Fin d → ℤ) :
    zakSum f θ (fun i => x i + m i) = zakSum f θ x := by
  unfold zakSum
  rw [← (Equiv.addRight m).tsum_eq (fun l => f (fun i => x i + l i) *
    planeWave (fun i => x i + l i) (-θ))]
  refine tsum_congr fun l => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  congr 3 <;> ext i <;> ring

/-- `bandSplit f y` is periodic in `x` (blueprint Section 5 (a); holds for every `f`). -/
theorem bandSplit_add_intCast (f : (Fin d → ℝ) → ℂ) (y x : Fin d → ℝ) (l : Fin d → ℤ) :
    bandSplit f y (fun i => x i + l i) = bandSplit f y x := by
  unfold bandSplit
  simp only [zakSum_add_intCast]

private theorem summable_norm_translates (f : 𝓢(Fin d → ℝ, ℂ)) (x : Fin d → ℝ) :
    Summable fun l : Fin d → ℤ => ‖f fun i => x i + l i‖ := by
  obtain ⟨K, hK⟩ := exists_tsum_enorm_schwartz_le f
  have := ENNReal.summable_toReal (f := fun l : Fin d → ℤ => ‖f fun i => x i + l i‖ₑ)
    ((hK x).trans_lt ENNReal.coe_lt_top).ne
  simpa only [toReal_eNorm] using this

private theorem summable_zak_term (f : 𝓢(Fin d → ℝ, ℂ)) (θ x : Fin d → ℝ) :
    Summable fun l : Fin d → ℤ => f (fun i => x i + l i) * planeWave (fun i => x i + l i) (-θ) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_planeWave, mul_one] using summable_norm_translates f x

/-- The Zak sum of a Schwartz function is bounded. -/
theorem exists_norm_zakSum_le (f : 𝓢(Fin d → ℝ, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ x : Fin d → ℝ, ‖zakSum f θ x‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_tsum_enorm_schwartz_le f
  refine ⟨K, K.2, fun θ x => ?_⟩
  unfold zakSum
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_mul, norm_planeWave, mul_one] using summable_norm_translates f x
  · simp only [norm_mul, norm_planeWave, mul_one]
    have h1 := ENNReal.tsum_toReal_eq (f := fun l : Fin d → ℤ => ‖f fun i => x i + l i‖ₑ)
      fun _ => eNorm_ne_top
    simp only [toReal_eNorm] at h1
    rw [← h1]
    exact ENNReal.toReal_le_coe_of_le_coe (hK x)

private theorem continuousOn_zakSum (f : 𝓢(Fin d → ℝ, ℂ)) :
    ContinuousOn (fun q : (Fin d → ℝ) × (Fin d → ℝ) => zakSum f q.1 q.2)
      (Set.univ ×ˢ {x : Fin d → ℝ | ∀ i, |x i| < 2}) := by
  obtain ⟨u, hu, hub⟩ := exists_summable_bound f
  unfold zakSum
  refine continuousOn_tsum (u := u) (fun l => ?_) hu fun l q hq => ?_
  · refine Continuous.continuousOn ?_
    have h1 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => f (fun i => q.2 i + l i) := by
      fun_prop
    have h2 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
        planeWave (fun i => q.2 i + l i) (-q.1) :=
      (continuous_planeWave (d := d)).comp
        (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) => (fun i => q.2 i + l i, -q.1)) (by fun_prop)
    exact h1.mul h2
  · simp only [norm_mul, norm_planeWave, mul_one]
    exact hub q.2 hq.2 l

/-- The Zak sum of a Schwartz function is jointly continuous in `(θ, x)`. -/
theorem continuous_zakSum (f : 𝓢(Fin d → ℝ, ℂ)) :
    Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => zakSum f q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨θ0, x0⟩
  set n : Fin d → ℤ := fun i => ⌊x0 i⌋ with hn
  have hopen : IsOpen ((Set.univ : Set (Fin d → ℝ)) ×ˢ {x : Fin d → ℝ | ∀ i, |x i| < 2}) := by
    refine isOpen_univ.prod ?_
    have : {x : Fin d → ℝ | ∀ i, |x i| < 2} = Set.univ.pi fun _ => Set.Ioo (-2 : ℝ) 2 := by
      ext x; simp [abs_lt]
    rw [this]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hmem : (θ0, fun i => x0 i - n i) ∈
      (Set.univ : Set (Fin d → ℝ)) ×ˢ {x : Fin d → ℝ | ∀ i, |x i| < 2} := by
    refine ⟨Set.mem_univ _, fun i => ?_⟩
    have h1 := Int.floor_le (x0 i)
    have h2 := Int.lt_floor_add_one (x0 i)
    simp only [hn]
    rw [abs_lt]; constructor <;> linarith
  have hca := (continuousOn_zakSum f).continuousAt (hopen.mem_nhds hmem)
  have hshift : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => (q.1, fun i => q.2 i - n i) := by
    fun_prop
  have := ContinuousAt.comp (g := fun q : (Fin d → ℝ) × (Fin d → ℝ) => zakSum f q.1 q.2)
    (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) => (q.1, fun i => q.2 i - n i))
    (x := (θ0, x0)) hca hshift.continuousAt
  refine this.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp]
  have := zakSum_add_intCast f q.1 (fun i => q.2 i - n i) n
  simp only [sub_add_cancel] at this
  exact this.symm


private theorem planeWave_shift_int (x : Fin d → ℝ) (l k : Fin d → ℤ) :
    planeWave (fun i => x i + l i) (fun i => (k i : ℝ)) = planeWave x (fun i => (k i : ℝ)) := by
  have h : (fun i => x i + (l i : ℝ)) = x + fun i => (l i : ℝ) := rfl
  rw [h, planeWave_add_left]
  have : planeWave (fun i => (l i : ℝ)) (fun i => (k i : ℝ)) = 1 := by
    unfold planeWave
    have : 2 * (Real.pi : ℂ) * Complex.I * ∑ j, (((l j : ℝ) : ℂ)) * (((k j : ℝ)) : ℂ) =
        ((∑ j, l j * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [this, mul_one]

private def tileAt (l : Fin d → ℤ) : Set (Fin d → ℝ) := {y | ∀ i, ⌊y i⌋ = l i}

private theorem measurableSet_tileAt (l : Fin d → ℤ) : MeasurableSet (tileAt l) := by
  have : tileAt l = (fun y : Fin d → ℝ => fun i => ⌊y i⌋) ⁻¹' {l} := by
    ext y; simp [tileAt, funext_iff]
  rw [this]
  refine (measurable_pi_iff.2 fun i => ?_) (measurableSet_singleton l)
  exact Int.measurable_floor.comp (measurable_pi_apply i)

private theorem hasSum_integral_unitCube {F : (Fin d → ℝ) → ℂ} (hF : Integrable F volume) :
    HasSum (fun l : Fin d → ℤ => ∫ x in unitCube d, F fun i => x i + l i) (∫ z, F z) := by
  have hd : Pairwise (Function.onFun Disjoint (tileAt (d := d))) := by
    intro l l' hne
    rw [Function.onFun, Set.disjoint_left]
    intro y h h'
    exact hne (funext fun i => (h i).symm.trans (h' i))
  have hu : ⋃ l : Fin d → ℤ, tileAt l = Set.univ :=
    Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨fun i => ⌊y i⌋, fun i => rfl⟩
  have h := hasSum_integral_iUnion (μ := volume) (f := F) measurableSet_tileAt hd
    (by rw [hu]; exact hF.integrableOn)
  rw [hu, Measure.restrict_univ] at h
  convert h using 1
  funext l
  have hmp : MeasurePreserving (fun x : Fin d → ℝ => x + fun i => (l i : ℝ)) volume volume :=
    measurePreserving_add_right volume _
  have hemb : MeasurableEmbedding (fun x : Fin d → ℝ => x + fun i => (l i : ℝ)) :=
    (MeasurableEquiv.addRight (fun i => (l i : ℝ))).measurableEmbedding
  have hpre : (fun x : Fin d → ℝ => x + fun i => (l i : ℝ)) ⁻¹' tileAt l = unitCube d := by
    ext x
    simp only [Set.mem_preimage, tileAt, unitCube]
    change (∀ i, ⌊x i + l i⌋ = l i) ↔ ∀ i, 0 ≤ x i ∧ x i < 1
    refine forall_congr' fun i => ?_
    rw [Int.floor_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have := hmp.setIntegral_preimage_emb hemb F (tileAt l)
  rw [hpre] at this
  exact this


private theorem volume_unitCube_lt_top (d : ℕ) : volume (unitCube d) < ⊤ := by
  have hsub : unitCube d ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun x hx =>
    ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩
  exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top

private instance isFiniteMeasure_restrict_unitCube (d : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_unitCube_lt_top d⟩

/-- `bandSplit f` is jointly continuous in `(y, x)` (blueprint Section 5, Setup). -/
theorem continuous_bandSplit (f : 𝓢(Fin d → ℝ, ℂ)) :
    Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => bandSplit f q.1 q.2 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_zakSum_le f
  unfold bandSplit
  refine continuous_of_dominated (bound := fun _ => K) (fun q => ?_) (fun q => ?_)
    (integrable_const K) ?_
  · refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous fun θ : Fin d → ℝ => zakSum f θ q.2 :=
      (continuous_zakSum f).comp (Continuous.prodMk_left q.2)
    exact h1.mul (continuous_planeWave_right q.1 |>.comp continuous_id)
  · refine Filter.Eventually.of_forall fun θ => ?_
    simp only [norm_mul, norm_planeWave, mul_one]
    exact hK θ q.2
  · refine Filter.Eventually.of_forall fun θ => ?_
    have h1 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => zakSum f θ q.2 :=
      (continuous_zakSum f).comp (Continuous.prodMk_right θ |>.comp continuous_snd)
    have h2 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => planeWave q.1 θ :=
      (continuous_planeWave_left θ).comp continuous_fst
    exact h1.mul h2

/-- The tiling identity for a fixed frequency. -/
private theorem integral_planeWave_mul_zakSum (f : 𝓢(Fin d → ℝ, ℂ)) (θ : Fin d → ℝ)
    (j : Fin d → ℤ) :
    ∫ x in unitCube d, planeWave x (fun i => -(j i : ℝ)) * zakSum f θ x =
      invFourier f (-fun i => (j i : ℝ) + θ i) := by
  set ξ : Fin d → ℝ := -fun i => (j i : ℝ) + θ i with hξ
  set Fz : (Fin d → ℝ) → ℂ := fun z => f z * planeWave z ξ with hFz
  have hFzc : Continuous Fz := f.continuous.mul (continuous_planeWave_left ξ)
  have hfi : Integrable f volume := f.integrable
  have hFzi : Integrable Fz volume := by
    refine hfi.norm.mono' hFzc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    simp only [hFz, norm_mul, norm_planeWave, mul_one, le_refl]
  have hterm : ∀ (x : Fin d → ℝ) (l : Fin d → ℤ),
      planeWave x (fun i => -(j i : ℝ)) * (f (fun i => x i + l i) *
        planeWave (fun i => x i + l i) (-θ)) = Fz fun i => x i + l i := by
    intro x l
    have h1 : ξ = (fun i => -(j i : ℝ)) + (-θ) := by
      ext i; simp [hξ]; ring
    have h2 := planeWave_shift_int x l (-j)
    simp only [Pi.neg_apply, Int.cast_neg] at h2
    simp only [hFz]
    rw [h1, planeWave_add_right, h2]
    ring
  have hsum : ∀ x, planeWave x (fun i => -(j i : ℝ)) * zakSum f θ x =
      ∑' l : Fin d → ℤ, Fz fun i => x i + l i := by
    intro x
    unfold zakSum
    rw [← tsum_mul_left]
    exact tsum_congr fun l => hterm x l
  simp only [hsum]
  rw [integral_tsum]
  · rw [(hasSum_integral_unitCube hFzi).tsum_eq]
    unfold invFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hFz]
    rw [planeWave_comm ξ z, mul_comm]
  · intro l
    exact (hFzc.comp (by fun_prop : Continuous fun x : Fin d → ℝ =>
      fun i => x i + (l i : ℝ))).aestronglyMeasurable
  · have h := lintegral_eq_tsum_unitCube (fun z => ‖Fz z‖ₑ)
    rw [← h]
    have : ∫⁻ z, ‖Fz z‖ₑ = ∫⁻ z, ‖f z‖ₑ := by
      refine lintegral_congr fun z => ?_
      have h1 : ‖planeWave z ξ‖ₑ = 1 := by rw [← ofReal_norm, norm_planeWave, ENNReal.ofReal_one]
      simp only [hFz, eNorm_mul, h1, mul_one]
    rw [this]
    exact (hasFiniteIntegral_iff_eNorm.1 hfi.hasFiniteIntegral).ne


/-- The Fourier coefficients of `bandSplit f y` on the torus (blueprint Section 5 (a)). -/
theorem mFourierCoeff_bandSplit (f : 𝓢(Fin d → ℝ, ℂ)) (y : Fin d → ℝ) (j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun t => bandSplit f y (torusRep t)) j =
      ∫ θ in unitCube d, invFourier f (-fun i => (j i : ℝ) + θ i) * planeWave y θ := by
  rw [mFourierCoeff_eq_setIntegral]
  have h1 : ∀ x ∈ unitCube d, planeWave x (fun i => -(j i : ℝ)) *
      bandSplit f y (torusRep (torusMk x)) =
      ∫ θ in unitCube d, planeWave x (fun i => -(j i : ℝ)) * (zakSum f θ x * planeWave y θ) := by
    intro x hx
    rw [torusRep_torusMk_of_mem hx, bandSplit, integral_const_mul]
  rw [setIntegral_congr_fun (measurableSet_unitCube d) h1]
  obtain ⟨K, hK0, hK⟩ := exists_norm_zakSum_le f
  have hcont : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
      planeWave q.1 (fun i => -(j i : ℝ)) * (zakSum f q.2 q.1 * planeWave y q.2) := by
    have h1 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => planeWave q.1 (fun i => -(j i : ℝ)) :=
      (continuous_planeWave_left _).comp continuous_fst
    have h2 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => zakSum f q.2 q.1 :=
      (continuous_zakSum f).comp continuous_swap
    have h3 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) => planeWave y q.2 :=
      (continuous_planeWave_right y).comp continuous_snd
    exact h1.mul (h2.mul h3)
  have hint : Integrable (Function.uncurry fun x θ : Fin d → ℝ =>
      planeWave x (fun i => -(j i : ℝ)) * (zakSum f θ x * planeWave y θ))
      ((volume.restrict (unitCube d)).prod (volume.restrict (unitCube d))) := by
    refine Integrable.of_bound (C := K) hcont.aestronglyMeasurable (Filter.Eventually.of_forall
      fun q => ?_)
    simp only [Function.uncurry, norm_mul, norm_planeWave, one_mul, mul_one]
    exact hK q.2 q.1
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun θ _ => ?_
  rw [← integral_planeWave_mul_zakSum f θ j, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

private theorem rpow_tsum_mul_le {ι : Type*} (a b : ι → ℝ≥0∞) {q : ℝ} (hq : 1 < q) :
    (∑' l, b l * a l) ^ q ≤ (∑' l, b l) ^ (q - 1) * ∑' l, b l * a l ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ 1 - q⁻¹ := by
    have : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
    linarith
  have h : ∑' l, b l * a l ≤ (∑' l, b l) ^ (1 - q⁻¹) * (∑' l, b l * a l ^ q) ^ q⁻¹ := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine (ENNReal.inner_le_weight_mul_Lp_of_nonneg s hq.le b a).trans ?_
    gcongr
    · exact sum_le_tsum s
    · exact sum_le_tsum s
  calc (∑' l, b l * a l) ^ q ≤ ((∑' l, b l) ^ (1 - q⁻¹) * (∑' l, b l * a l ^ q) ^ q⁻¹) ^ q :=
        ENNReal.rpow_le_rpow h hq0.le
    _ = (∑' l, b l) ^ (q - 1) * ∑' l, b l * a l ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
        congr 2
        field_simp


private theorem enorm_planeWave (x ξ : Fin d → ℝ) : ‖planeWave x ξ‖ₑ = 1 := by
  rw [← ofReal_norm, norm_planeWave, ENNReal.ofReal_one]

private theorem hfun_eq (f ψ : 𝓢(Fin d → ℝ, ℂ)) {w : (Fin d → ℝ) → ℂ} (hwi : Integrable w volume)
    (hψw : ∀ x, ψ x = invFourier w x) (x y : Fin d → ℝ) :
    ∑' l : Fin d → ℤ, f (fun i => x i + l i) * ψ (fun i => y i - (x i + l i)) =
      invFourier (fun θ => zakSum f θ x * w θ) y := by
  obtain ⟨Kf, hKf⟩ := exists_tsum_enorm_schwartz_le f
  unfold invFourier zakSum
  have h1 : ∀ θ, planeWave y θ * ((∑' l : Fin d → ℤ, f (fun i => x i + l i) *
      planeWave (fun i => x i + l i) (-θ)) * w θ) =
      ∑' l : Fin d → ℤ, planeWave y θ * (f (fun i => x i + l i) *
        planeWave (fun i => x i + l i) (-θ)) * w θ := by
    intro θ
    rw [← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr fun l => by ring
  simp only [h1]
  rw [integral_tsum]
  · refine tsum_congr fun l => ?_
    rw [hψw]
    unfold invFourier
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have : (fun i => y i - (x i + l i)) = y + -(fun i => x i + (l i : ℝ)) := by
      ext i; simp only [Pi.add_apply, Pi.neg_apply]; ring
    simp only
    rw [this, planeWave_add_left, planeWave_neg_left]
    ring
  · intro l
    refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) hwi.aestronglyMeasurable
    exact (continuous_planeWave_right y).mul (continuous_const.mul
      (continuous_planeWave_right _ |>.comp continuous_neg))
  · have : ∀ l : Fin d → ℤ, ∫⁻ θ, ‖planeWave y θ * (f (fun i => x i + l i) *
        planeWave (fun i => x i + l i) (-θ)) * w θ‖ₑ =
        ‖f fun i => x i + l i‖ₑ * ∫⁻ θ, ‖w θ‖ₑ := by
      intro l
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr fun θ => ?_
      simp only [eNorm_mul, enorm_planeWave, one_mul, mul_one]
    simp only [this]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top ((hKf x).trans_lt ENNReal.coe_lt_top).ne
      (hasFiniteIntegral_iff_eNorm.1 hwi.hasFiniteIntegral).ne


private theorem lintegral_hfun_le (f ψ : 𝓢(Fin d → ℝ, ℂ)) {K : ℝ≥0}
    (hK : ∀ x : Fin d → ℝ, ∑' l : Fin d → ℤ, ‖ψ fun i => x i + l i‖ₑ ≤ K) {q : ℝ} (hq : 1 < q)
    (x : Fin d → ℝ) :
    ∫⁻ y : Fin d → ℝ, ‖∑' l : Fin d → ℤ, f (fun i => x i + l i) *
        ψ (fun i => y i - (x i + l i))‖ₑ ^ q ≤
      (K : ℝ≥0∞) ^ (q - 1) * (∫⁻ z, ‖ψ z‖ₑ) *
        ∑' l : Fin d → ℤ, ‖f fun i => x i + l i‖ₑ ^ q := by
  have hq0 : 0 < q := by linarith
  have hpt : ∀ y : Fin d → ℝ, ‖∑' l : Fin d → ℤ, f (fun i => x i + l i) *
      ψ (fun i => y i - (x i + l i))‖ₑ ^ q ≤ (K : ℝ≥0∞) ^ (q - 1) *
        ∑' l : Fin d → ℤ, ‖ψ fun i => y i - (x i + l i)‖ₑ * ‖f fun i => x i + l i‖ₑ ^ q := by
    intro y
    have h1 : ‖∑' l : Fin d → ℤ, f (fun i => x i + l i) * ψ (fun i => y i - (x i + l i))‖ₑ ≤
        ∑' l : Fin d → ℤ, ‖ψ fun i => y i - (x i + l i)‖ₑ * ‖f fun i => x i + l i‖ₑ := by
      refine eNorm_tsum_le_tsum_eNorm.trans (le_of_eq (tsum_congr fun l => ?_))
      rw [eNorm_mul, mul_comm]
    have h2 : ∑' l : Fin d → ℤ, ‖ψ fun i => y i - (x i + l i)‖ₑ ≤ K := by
      have := hK fun i => y i - x i
      rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq] at this
      refine le_trans (le_of_eq (tsum_congr fun l => ?_)) this
      simp only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg]
      congr 2
      ext i; ring
    calc ‖∑' l : Fin d → ℤ, f (fun i => x i + l i) * ψ (fun i => y i - (x i + l i))‖ₑ ^ q
        ≤ (∑' l : Fin d → ℤ, ‖ψ fun i => y i - (x i + l i)‖ₑ *
            ‖f fun i => x i + l i‖ₑ) ^ q := ENNReal.rpow_le_rpow h1 hq0.le
      _ ≤ (∑' l : Fin d → ℤ, ‖ψ fun i => y i - (x i + l i)‖ₑ) ^ (q - 1) *
            ∑' l : Fin d → ℤ, ‖ψ fun i => y i - (x i + l i)‖ₑ * ‖f fun i => x i + l i‖ₑ ^ q :=
          rpow_tsum_mul_le (ι := Fin d → ℤ) (fun l : Fin d → ℤ => ‖f fun i => x i + l i‖ₑ)
            (fun l : Fin d → ℤ => ‖ψ fun i => y i - (x i + l i)‖ₑ) hq
      _ ≤ (K : ℝ≥0∞) ^ (q - 1) * ∑' l : Fin d → ℤ, ‖ψ fun i => y i - (x i + l i)‖ₑ *
            ‖f fun i => x i + l i‖ₑ ^ q :=
          mul_le_mul_left (ENNReal.rpow_le_rpow (by exact_mod_cast h2) (by linarith)) _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top),
    lintegral_tsum]
  · have : ∀ l : Fin d → ℤ,
        ∫⁻ y : Fin d → ℝ, ‖ψ fun i => y i - (x i + l i)‖ₑ * ‖f fun i => x i + l i‖ₑ ^ q =
        (∫⁻ z, ‖ψ z‖ₑ) * ‖f fun i => x i + l i‖ₑ ^ q := by
      intro l
      rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le eNorm_ne_top)]
      congr 1
      exact lintegral_sub_right_eq_self (fun z => ‖ψ z‖ₑ) (fun i => x i + (l i : ℝ))
    simp only [this]
    rw [ENNReal.tsum_mul_left, mul_assoc]
  · intro l
    exact (ψ.continuous.comp (by fun_prop : Continuous fun y : Fin d → ℝ =>
      fun i => y i - (x i + (l i : ℝ)))).eNorm.aemeasurable.mul_const _


private theorem eLpNorm_rpow_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp' : p ≠ ⊤) (hg : AEStronglyMeasurable g μ) :
    eLpNorm g p μ ^ p.toReal = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

private theorem tsum_rpow_enorm_ne_top (f : 𝓢(Fin d → ℝ, ℂ)) {q : ℝ} (hq : 1 < q)
    (x : Fin d → ℝ) : ∑' l : Fin d → ℤ, ‖f fun i => x i + l i‖ₑ ^ q ≠ ⊤ := by
  obtain ⟨Kf, hKf⟩ := exists_tsum_enorm_schwartz_le f
  have hle : ∀ l : Fin d → ℤ, ‖f fun i => x i + l i‖ₑ ≤ Kf := fun l =>
    (le_tsum _ l).trans (hKf x)
  have hpt : ∀ l : Fin d → ℤ, ‖f fun i => x i + l i‖ₑ ^ q ≤
      (Kf : ℝ≥0∞) ^ (q - 1) * ‖f fun i => x i + l i‖ₑ := by
    intro l
    set a := ‖f fun i => x i + l i‖ₑ with ha
    have hne : a ≠ ⊤ := eNorm_ne_top
    by_cases h0 : a = 0
    · rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]; exact zero_le
    · calc a ^ q = a ^ (q - 1) * a := by
            conv_lhs => rw [show q = (q - 1) + 1 by ring]
            rw [ENNReal.rpow_add _ _ h0 hne, ENNReal.rpow_one]
        _ ≤ _ := by gcongr; exact hle l
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hpt)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top)
    ((hKf x).trans_lt ENNReal.coe_lt_top).ne


private theorem lintegral_bandSplit_le_fixed (f ψ : 𝓢(Fin d → ℝ, ℂ)) {w : (Fin d → ℝ) → ℂ}
    (hwi : Integrable w volume) (hψw : ∀ x, ψ x = invFourier w x)
    (hw1 : ∀ θ ∈ unitCube d, w θ = 1) {K : ℝ≥0}
    (hK : ∀ x : Fin d → ℝ, ∑' l : Fin d → ℤ, ‖ψ fun i => x i + l i‖ₑ ≤ K)
    [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) {Q₀ : LpSpace d p →L[ℂ] LpSpace d p}
    (hQ₀ : HasSymbol Q₀ ((unitCube d).indicator fun _ => 1)) (x : Fin d → ℝ) :
    ∫⁻ y, ‖bandSplit f y x‖ₑ ^ p.toReal ≤ ‖Q₀‖ₑ ^ p.toReal *
      ((K : ℝ≥0∞) ^ (p.toReal - 1) * (∫⁻ z, ‖ψ z‖ₑ) *
        ∑' l : Fin d → ℤ, ‖f fun i => x i + l i‖ₑ ^ p.toReal) := by
  have hq : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hp'.ne hp
    simpa using this
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨Kz, hKz0, hKz⟩ := exists_norm_zakSum_le f
  set g : (Fin d → ℝ) → ℂ := fun θ => zakSum f θ x * w θ with hg
  have hzc : Continuous fun θ : Fin d → ℝ => zakSum f θ x :=
    (continuous_zakSum f).comp (Continuous.prodMk_left x)
  have hgi : Integrable g volume :=
    integrable_mul_of_bounded hzc.measurable ⟨Kz, fun θ => hKz θ x⟩ hwi
  set H : (Fin d → ℝ) → ℂ := fun y => ∑' l : Fin d → ℤ, f (fun i => x i + l i) *
    ψ (fun i => y i - (x i + l i)) with hH
  have hHg : H = invFourier g := funext fun y => hfun_eq f ψ hwi hψw x y
  have hHc : Continuous H := by rw [hHg]; exact continuous_invFourier hgi
  set R : ℝ≥0∞ := (K : ℝ≥0∞) ^ (p.toReal - 1) * (∫⁻ z, ‖ψ z‖ₑ) *
    ∑' l : Fin d → ℤ, ‖f fun i => x i + l i‖ₑ ^ p.toReal with hR
  have hE : ∫⁻ y, ‖H y‖ₑ ^ p.toReal ≤ R := lintegral_hfun_le f ψ hK hq x
  have hRtop : R ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top) ?_)
      (tsum_rpow_enorm_ne_top f hq x)
    exact (hasFiniteIntegral_iff_eNorm.1 ψ.integrable.hasFiniteIntegral).ne
  have hmem : MemLp H p volume := by
    rw [memLp_iff]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hHc.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ((hE.trans_lt hRtop.lt_top).ne)
  set G : LpSpace d p := hmem.toLp H with hGdef
  have hG : (G : (Fin d → ℝ) → ℂ) =ᵐ[volume] H := MemLp.coeFn_toLp hmem
  have hGeq : (G : (Fin d → ℝ) → ℂ) =ᵐ[volume] invFourier g := by rw [← hHg]; exact hG
  have hQG := hQ₀.ae_eq G g hgi hGeq
  have hpt : ∀ y, invFourier (fun ξ => (unitCube d).indicator (fun _ => (1 : ℂ)) ξ * g ξ) y =
      bandSplit f y x := by
    intro y
    unfold invFourier bandSplit
    rw [← integral_indicator (measurableSet_unitCube d)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ unitCube d
    · simp only [Set.indicator_of_mem hθ, hg, hw1 θ hθ]
      ring
    · simp only [Set.indicator_of_notMem hθ]
      ring
  have hQG' : (Q₀ G : (Fin d → ℝ) → ℂ) =ᵐ[volume] fun y => bandSplit f y x := by
    filter_upwards [hQG] with y hy
    rw [hy, hpt y]
  calc ∫⁻ y, ‖bandSplit f y x‖ₑ ^ p.toReal = ∫⁻ y, ‖(Q₀ G : (Fin d → ℝ) → ℂ) y‖ₑ ^ p.toReal :=
        lintegral_congr_ae (by filter_upwards [hQG'] with y hy; rw [hy])
    _ = eLpNorm (Q₀ G : (Fin d → ℝ) → ℂ) p volume ^ p.toReal :=
        (eLpNorm_rpow_toReal hp0 hp'.ne (Lp.aestronglyMeasurable _)).symm
    _ ≤ (‖Q₀‖ₑ * eLpNorm H p volume) ^ p.toReal := by
        refine ENNReal.rpow_le_rpow ?_ (by linarith)
        rw [← Lp.eNorm_def, ← eLpNorm_congr_ae hG, ← Lp.eNorm_def]
        exact Q₀.le_opENorm G
    _ = ‖Q₀‖ₑ ^ p.toReal * ∫⁻ y, ‖H y‖ₑ ^ p.toReal := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
          eLpNorm_rpow_toReal hp0 hp'.ne hHc.aestronglyMeasurable]
    _ ≤ _ := mul_le_mul_right hE _


/-- The `L^p` bound for the band decomposition, with a constant depending on `d` and `p` only
(blueprint Section 5 (b)). -/
theorem exists_lintegral_bandSplit_le (d : ℕ) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ f : 𝓢(Fin d → ℝ, ℂ),
      ∫⁻ y, ∫⁻ x in unitCube d, ‖bandSplit f y x‖ₑ ^ p.toReal ≤
        (C * eLpNorm f p volume) ^ p.toReal := by
  have hq : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hp'.ne hp
    simpa using this
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨ψ, hψ⟩ := exists_schwartz_reproducing d
  obtain ⟨hwi, hψw⟩ := schwartz_eq_invFourier ψ
  have hw1 : ∀ θ ∈ unitCube d, invFourier ψ (-θ) = 1 := by
    intro θ hθ
    rw [← hψ θ fun i => ⟨(hθ i).1, (hθ i).2.le⟩]
    unfold invFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [planeWave_comm, mul_comm]
  obtain ⟨K, hK⟩ := exists_tsum_enorm_schwartz_le ψ
  obtain ⟨Q₀, hQ₀⟩ := exists_unitCubeProjection d hp hp'
  set q := p.toReal with hqdef
  set M : ℝ≥0∞ := ∫⁻ z, ‖ψ z‖ₑ with hM
  set c : ℝ≥0∞ := ‖Q₀‖ₑ ^ q * ((K : ℝ≥0∞) ^ (q - 1) * M) with hc
  have hMtop : M ≠ ⊤ := (hasFiniteIntegral_iff_eNorm.1 ψ.integrable.hasFiniteIntegral).ne
  have hcne : c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) eNorm_ne_top)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top)
        hMtop)
  have hc1 : c ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hcne
  refine ⟨(c ^ (1 / q)).toNNReal, fun f => ?_⟩
  have hmeas : AEMeasurable (Function.uncurry fun y x : Fin d → ℝ => ‖bandSplit f y x‖ₑ ^ q)
      (volume.prod (volume.restrict (unitCube d))) := by
    refine Measurable.aemeasurable ?_
    exact (ENNReal.continuous_rpow_const.comp
      (continuous_bandSplit f).eNorm).measurable
  rw [lintegral_lintegral_swap hmeas]
  have hstep : ∀ x : Fin d → ℝ, ∫⁻ y, ‖bandSplit f y x‖ₑ ^ q ≤
      c * ∑' l : Fin d → ℤ, ‖f fun i => x i + l i‖ₑ ^ q := by
    intro x
    refine (lintegral_bandSplit_le_fixed f ψ hwi hψw hw1 hK hp hp' hQ₀ x).trans (le_of_eq ?_)
    rw [hc]
    ring
  calc ∫⁻ x in unitCube d, ∫⁻ y, ‖bandSplit f y x‖ₑ ^ q
      ≤ ∫⁻ x in unitCube d, c * ∑' l : Fin d → ℤ, ‖f fun i => x i + l i‖ₑ ^ q :=
        lintegral_mono hstep
    _ = c * ∑' l : Fin d → ℤ, ∫⁻ x in unitCube d, ‖f fun i => x i + l i‖ₑ ^ q := by
        rw [lintegral_const_mul' _ _ hcne, lintegral_tsum]
        intro l
        exact (f.continuous.comp (by fun_prop : Continuous fun x : Fin d → ℝ =>
          fun i => x i + (l i : ℝ))).eNorm.aemeasurable.pow_const _
    _ = c * eLpNorm f p volume ^ q := by
        rw [← lintegral_eq_tsum_unitCube (fun z => ‖f z‖ₑ ^ q),
          eLpNorm_rpow_toReal hp0 hp'.ne f.continuous.aestronglyMeasurable]
    _ = ((c ^ (1 / q)).toNNReal * eLpNorm f p volume) ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.coe_toNNReal hc1,
          ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]

end FourierHaarMultipliers
