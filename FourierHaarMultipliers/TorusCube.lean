-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusMeasure
public import FourierHaarMultipliers.FourierSymbol

/-!
# The torus as a cube

Support for Theorem T3 (tex:717-1006): the identification of `𝕋^d = (ℝ/ℤ)^d` with the unit cube
`[0,1)^d`, the tiling of `ℝ^d` by the cubes `𝐥 + [0,1)^d`, and the resulting transfer of measures,
integrals, almost-everywhere statements and Fourier coefficients (conventions of tex:721-741).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The unit cube `[0,1)^d`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The projection `ℝ^d → 𝕋^d`. -/
noncomputable def torusMk (x : Fin d → ℝ) : UnitAddTorus (Fin d) := fun i => (x i : UnitAddCircle)

/-- The representative in `[0,1)^d` of a point of `𝕋^d`. -/
noncomputable def torusRep (t : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i => AddCircle.equivIco 1 0 (t i)

/-- The unit cube is the box `∏ [0,1)`. -/
theorem unitCube_eq_pi (d : ℕ) : unitCube d = Set.univ.pi fun _ => Set.Ico (0:ℝ) 1 := by
  ext x; simp [unitCube]

/-- The unit cube is measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  rw [unitCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem coe_intCast_circle (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

private theorem coe_add_int_circle (x : ℝ) (n : ℤ) :
    ((x + n : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_add, coe_intCast_circle, add_zero]

/-- `torusRep` is a section of `torusMk`. -/
theorem torusMk_torusRep (t : UnitAddTorus (Fin d)) : torusMk (torusRep t) = t := by
  funext i
  simp only [torusMk, torusRep]
  exact (AddCircle.equivIco 1 0).symm_apply_apply (t i)

/-- The representative lies in the unit cube. -/
theorem torusRep_mem (t : UnitAddTorus (Fin d)) : torusRep t ∈ unitCube d := by
  intro i
  have := (AddCircle.equivIco 1 0 (t i)).2
  simpa [torusRep] using this

/-- `torusRep ∘ torusMk` is the coordinatewise fractional part. -/
theorem torusRep_torusMk (x : Fin d → ℝ) : torusRep (torusMk x) = fun i => Int.fract (x i) := by
  funext i
  simp only [torusRep, torusMk]
  have h : AddCircle.equivIco 1 0 (x i : UnitAddCircle) = Int.fract (x i) := by
    have h1 : (x i : UnitAddCircle) = ((Int.fract (x i) : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [← Int.fract_add_floor (x i)]
      exact coe_add_int_circle _ _
    rw [h1]
    refine AddCircle.equivIco_coe_of_mem ?_
    rw [zero_add]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact h

/-- On the unit cube `torusRep ∘ torusMk` is the identity. -/
theorem torusRep_torusMk_of_mem {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    torusRep (torusMk x) = x := by
  rw [torusRep_torusMk]
  funext i
  exact Int.fract_eq_self.2 (hx i)

/-- `torusMk` is `ℤ^d`-periodic. -/
theorem torusMk_add_intCast (x : Fin d → ℝ) (l : Fin d → ℤ) :
    torusMk (fun i => x i + l i) = torusMk x := by
  funext i
  simp only [torusMk]
  exact coe_add_int_circle _ _

/-- `torusMk` is continuous. -/
theorem continuous_torusMk : Continuous (torusMk (d := d)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

/-- `torusRep` is measurable. -/
theorem measurable_torusRep : Measurable (torusRep (d := d)) := by
  refine Measurable.of_eval fun i => ?_
  have := (AddCircle.measurableEquivIco 1 0).measurable
  exact measurable_subtype_coe.comp (this.comp (measurable_pi_apply i))

private theorem measurePreserving_coe_Ico :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Set.Ico (0:ℝ) 1))
      AddCircle.haarAddCircle := by
  have h := AddCircle.measurePreserving_mk 1 0
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  simp only [ENNReal.ofReal_one, one_smul, zero_add] at h
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact h

/-- `torusMk` carries Lebesgue measure on the unit cube to the Haar measure of `𝕋^d`. -/
theorem measurePreserving_torusMk (d : ℕ) :
    MeasurePreserving torusMk (volume.restrict (unitCube d)) (torusMeasure d) := by
  rw [unitCube_eq_pi, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ fun _ => measurePreserving_coe_Ico

/-- `torusRep` carries the Haar measure of `𝕋^d` to Lebesgue measure on the unit cube. -/
theorem measurePreserving_torusRep (d : ℕ) :
    MeasurePreserving torusRep (torusMeasure d) (volume.restrict (unitCube d)) := by
  refine ⟨measurable_torusRep, ?_⟩
  have h := (measurePreserving_torusMk d).map_eq
  rw [← h, Measure.map_map measurable_torusRep continuous_torusMk.measurable]
  have : (torusRep ∘ torusMk : (Fin d → ℝ) → _) =ᵐ[volume.restrict (unitCube d)] id := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
    exact torusRep_torusMk_of_mem hx
  rw [Measure.map_congr this, Measure.map_id]

private def shiftVec (l : Fin d → ℤ) : Fin d → ℝ := fun i => (l i : ℝ)

/-- The translate `𝐥 + [0,1)^d`. -/
private def cubeAt (l : Fin d → ℤ) : Set (Fin d → ℝ) := {y | (fun i => y i - l i) ∈ unitCube d}

private theorem mem_cubeAt {l : Fin d → ℤ} {y : Fin d → ℝ} :
    y ∈ cubeAt l ↔ ∀ i, ⌊y i⌋ = l i := by
  simp only [cubeAt, unitCube]
  change (∀ i, 0 ≤ y i - l i ∧ y i - l i < 1) ↔ _
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

private theorem measurableSet_cubeAt (l : Fin d → ℤ) : MeasurableSet (cubeAt l) := by
  have hm : Measurable (fun (y : Fin d → ℝ) (i : Fin d) => y i - l i) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).sub_const _
  exact hm (measurableSet_unitCube d)

private theorem pairwise_disjoint_cubeAt :
    Pairwise (Function.onFun Disjoint (cubeAt (d := d))) := by
  intro l l' hne
  rw [Function.onFun, Set.disjoint_left]
  intro y h h'
  rw [mem_cubeAt] at h h'
  exact hne (funext fun i => (h i).symm.trans (h' i))

private theorem iUnion_cubeAt : ⋃ l : Fin d → ℤ, cubeAt l = Set.univ := by
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨fun i => ⌊y i⌋, ?_⟩
  rw [mem_cubeAt]; exact fun i => rfl

private theorem setLIntegral_cubeAt (F : (Fin d → ℝ) → ℝ≥0∞) (l : Fin d → ℤ) :
    ∫⁻ y in cubeAt l, F y = ∫⁻ x in unitCube d, F fun i => x i + l i := by
  have hmp : MeasurePreserving (fun x : Fin d → ℝ => x + shiftVec l) volume volume :=
    measurePreserving_add_right volume (shiftVec l)
  have hemb : MeasurableEmbedding (fun x : Fin d → ℝ => x + shiftVec l) :=
    (MeasurableEquiv.addRight (shiftVec l)).measurableEmbedding
  have hpre : (fun x : Fin d → ℝ => x + shiftVec l) ⁻¹' cubeAt l = unitCube d := by
    ext x; simp [cubeAt, shiftVec]
  have := hmp.setLIntegral_comp_preimage_emb hemb F (cubeAt l)
  rw [hpre] at this
  rw [← this]
  rfl

/-- `ℝ^d` is the disjoint union of the cubes `𝐥 + [0,1)^d`; `F` need not be measurable. -/
theorem lintegral_eq_tsum_unitCube (F : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x, F x = ∑' l : Fin d → ℤ, ∫⁻ x in unitCube d, F fun i => x i + l i := by
  have h := lintegral_iUnion (μ := volume) measurableSet_cubeAt pairwise_disjoint_cubeAt F
  rw [iUnion_cubeAt, Measure.restrict_univ] at h
  rw [h]
  exact tsum_congr fun l => setLIntegral_cubeAt F l

/-- The measure of a null measurable set as a sum over the cubes `𝐥 + [0,1)^d`. -/
theorem volume_eq_tsum_unitCube (E : Set (Fin d → ℝ)) (hE : NullMeasurableSet E volume) :
    volume E = ∑' l : Fin d → ℤ, volume.restrict (unitCube d) {x | (fun i => x i + l i) ∈ E} := by
  have h := lintegral_eq_tsum_unitCube (E.indicator (1 : (Fin d → ℝ) → ℝ≥0∞))
  rw [lintegral_indicator_one₀ hE] at h
  rw [h]
  refine tsum_congr fun l => ?_
  have hqmp : QuasiMeasurePreserving (fun x : Fin d → ℝ => x + shiftVec l) volume volume :=
    (measurePreserving_add_right volume (shiftVec l)).quasiMeasurePreserving
  have hn : NullMeasurableSet {x | (fun i => x i + (l i : ℝ)) ∈ E}
      (volume.restrict (unitCube d)) :=
    (hE.preimage hqmp).mono_ac Measure.restrict_le_self.absolutelyContinuous
  rw [← lintegral_indicator_one₀ hn]
  refine lintegral_congr fun x => ?_
  by_cases hx : (fun i => x i + l i) ∈ E <;> simp [Set.indicator, hx]

/-- A property holds a.e. on `𝕋^d` iff its periodic lift holds a.e. on `ℝ^d`. -/
theorem ae_torusMk_iff {P : UnitAddTorus (Fin d) → Prop} :
    (∀ᵐ x : Fin d → ℝ, P (torusMk x)) ↔ ∀ᵐ t ∂torusMeasure d, P t := by
  constructor
  · intro h
    have h1 : ∀ᵐ x ∂(volume.restrict (unitCube d)), P (torusMk x) := ae_restrict_of_ae h
    have h2 := (measurePreserving_torusRep d).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with t ht
    rwa [torusMk_torusRep] at ht
  · intro h
    have h1 : ∀ᵐ x ∂(volume.restrict (unitCube d)), P (torusMk x) :=
      (measurePreserving_torusMk d).quasiMeasurePreserving.ae h
    rw [ae_restrict_iff' (measurableSet_unitCube d)] at h1
    have h3 : ∀ l : Fin d → ℤ, ∀ᵐ x : Fin d → ℝ, x ∈ cubeAt l → P (torusMk x) := by
      intro l
      have hmp : MeasurePreserving (fun x : Fin d → ℝ => x + (-shiftVec l)) volume volume :=
        measurePreserving_add_right volume (-shiftVec l)
      filter_upwards [hmp.quasiMeasurePreserving.ae h1] with x hx hxl
      have hx' := hx (by
        intro i
        have := hxl i
        simpa [shiftVec, sub_eq_add_neg] using this)
      have e : torusMk (x + -shiftVec l) = torusMk x := by
        have := torusMk_add_intCast (x + -shiftVec l) l
        rw [← this]
        congr 1
        funext i
        simp [shiftVec]
      rwa [e] at hx'
    filter_upwards [ae_all_iff.2 h3] with x hx
    exact hx (fun i => ⌊x i⌋) (mem_cubeAt.2 fun i => rfl)

/-- The monomial `mFourier j` pulls back to the plane wave `e^{2πi j·x}`. -/
theorem mFourier_torusMk (j : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier j (torusMk x) = planeWave x fun i => (j i : ℝ) := by
  rw [planeWave_eq_prod]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusMk, fourier_coe_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

/-- Fourier coefficients as integrals over the cube. -/
theorem mFourierCoeff_eq_setIntegral (f : UnitAddTorus (Fin d) → ℂ) (j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f j =
      ∫ x in unitCube d, planeWave x (fun i => -(j i : ℝ)) * f (torusMk x) := by
  set g : UnitAddTorus (Fin d) → ℂ := fun t => UnitAddTorus.mFourier (-j) t • f t with hg
  have hL : UnitAddTorus.mFourierCoeff f j = ∫ t, g t ∂(torusMeasure d) := rfl
  have hR : ∫ x in unitCube d, planeWave x (fun i => -(j i : ℝ)) * f (torusMk x) =
      ∫ x in unitCube d, g (torusMk x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hg, mFourier_torusMk, smul_eq_mul]
    congr 2
    funext i
    simp
  rw [hL, hR]
  by_cases hm : AEStronglyMeasurable g (torusMeasure d)
  · rw [← (measurePreserving_torusMk d).map_eq] at hm ⊢
    rw [integral_map continuous_torusMk.measurable.aemeasurable hm]
  · have hn : ¬ AEStronglyMeasurable (fun x => g (torusMk x)) (volume.restrict (unitCube d)) := by
      intro h
      apply hm
      have h2 := h.comp_quasiMeasurePreserving
        (measurePreserving_torusRep d).quasiMeasurePreserving
      refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, torusMk_torusRep]
    rw [integral_undef (fun h => hm h.1), integral_undef (fun h => hn h.1)]

end FourierHaarMultipliers
