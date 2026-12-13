-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
public import FourierHaarMultipliers.Frozen.TorusWeakLpNorm
public import FourierHaarMultipliers.TorusHaarKernel
public import FourierHaarMultipliers.TorusCube
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.MaximalSum
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Haar side of Theorem T3: `ΔH_𝐧` on `𝕋^d` and on `ℝ^d`

Source: tex:728-741 (the operators `ΔH_𝐧` and the maximal operator `ℋ*_Λ` on `𝕋^d`), blueprint
section 2 (`docs/BLUEPRINT-PHASE5-2026-12-12.md`).

For `1 < p < ∞`, `ΔH_𝐧 f = J_0 U_𝐧 E f`, where `E` extends a function on `𝕋^d` by zero to
`[0,1)^d ⊂ ℝ^d`, `U_𝐧` is the product operator of `TorusHaarKernel.lean`, and
`J_𝐥 F (t) = F(t̃ + 𝐥)` restricts `F ∈ L^p(ℝ^d)` to the cube `𝐥 + [0,1)^d`
(`torusHaarBlock_eq`, `torusHaarBlock_torusLift`). With `U_𝐧 f = ∑_{𝐦⁺ = 𝐧} ΔH_𝐦 f` this gives
the orthogonality, the pairing, the unconditional convergence and `torusHaar_le_iff`: the Haar
maximal operators with arrays `Λ` on `𝕋^d` and `Λ~(𝐧) = Λ(𝐧⁺)` on `ℝ^d` have the same norm,
strong and weak.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ} {p : ℝ≥0∞}

section Lift

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Almost everywhere statements pull back along `g` when `g_* μ ≤ ν`. -/
theorem ae_comp_of_map_le {g : α → β} (hg : Measurable g) (hle : μ.map g ≤ ν)
    {P : β → Prop} (h : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (g x) :=
  ae_of_ae_map hg.aemeasurable (ae_mono hle h)

/-- Composition with `g` preserves `L^p` when `g_* μ ≤ ν`. -/
theorem memLp_comp_of_map_le [Fact (1 ≤ p)] {g : α → β} (hg : Measurable g)
    (hle : μ.map g ≤ ν) (F : Lp ℂ p ν) : MemLp (fun a => F (g a)) p μ :=
  MemLp.comp_of_map ((Lp.memLp F).mono_measure hle) hg.aemeasurable

/-- Composition with `g`, as a map `L^p(ν) → L^p(μ)` of norm at most one, when `g_* μ ≤ ν`. -/
noncomputable def liftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {g : α → β} (hg : Measurable g)
    (hle : μ.map g ≤ ν) : Lp ℂ p ν →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_comp_of_map_le hg hle F).toLp _
      map_add' := fun F G => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle (F + G)),
          MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle F),
          MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle G), Lp.coeFn_add
            ((memLp_comp_of_map_le hg hle F).toLp _) ((memLp_comp_of_map_le hg hle G).toLp _),
          ae_comp_of_map_le hg hle (Lp.coeFn_add F G)] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        simpa using h5
      map_smul' := fun c F => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle (c • F)),
          MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle F),
          Lp.coeFn_smul c ((memLp_comp_of_map_le hg hle F).toLp _),
          ae_comp_of_map_le hg hle (Lp.coeFn_smul c F)] with x h1 h2 h3 h4
        rw [h1]
        simp only [RingHom.id_apply, h3, Pi.smul_apply, h2]
        simpa using h4 }
    1 (fun F => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) ?_
      change eLpNorm ((memLp_comp_of_map_le hg hle F).toLp _ : α → ℂ) p μ ≤ _
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle F))]
      calc eLpNorm (fun a => F (g a)) p μ = eLpNorm F p (μ.map g) :=
            (eLpNorm_map_measure ((Lp.aestronglyMeasurable F).mono_ac
              (Measure.absolutelyContinuous_of_le hle)) hg.aemeasurable).symm
        _ ≤ eLpNorm F p ν := eLpNorm_mono_measure _ hle)

/-- `liftLp` is composition with `g`, almost everywhere. -/
theorem coeFn_liftLp [Fact (1 ≤ p)] {g : α → β} (hg : Measurable g) (hle : μ.map g ≤ ν)
    (F : Lp ℂ p ν) : liftLp p hg hle F =ᵐ[μ] fun a => F (g a) :=
  MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle F)

end Lift


section TorusLift

variable [Fact (1 ≤ p)]

/-- The translate of the representative is measurable. -/
theorem measurable_torusShift (l : Fin d → ℤ) :
    Measurable fun t : UnitAddTorus (Fin d) => fun i => torusRep t i + (l i : ℝ) :=
  measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_torusRep).add_const _

/-- The push-forward of `μ_{𝕋^d}` under `t ↦ t̃ + 𝐥` is dominated by Lebesgue measure. -/
theorem map_torusShift_le (l : Fin d → ℤ) :
    (torusMeasure d).map (fun t : UnitAddTorus (Fin d) => fun i => torusRep t i + (l i : ℝ)) ≤
      volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply (measurable_torusShift l) hs]
  have h1 : (fun t : UnitAddTorus (Fin d) => fun i => torusRep t i + (l i : ℝ)) ⁻¹' s =
      torusRep ⁻¹' ((fun x : Fin d → ℝ => x + fun i => (l i : ℝ)) ⁻¹' s) := rfl
  have hm : MeasurableSet ((fun x : Fin d → ℝ => x + fun i => (l i : ℝ)) ⁻¹' s) :=
    measurable_add_const _ hs
  rw [h1, (measurePreserving_torusRep d).measure_preimage hm.nullMeasurableSet]
  calc (volume.restrict (unitCube d)) ((fun x : Fin d → ℝ => x + fun i => (l i : ℝ)) ⁻¹' s)
      ≤ volume ((fun x : Fin d → ℝ => x + fun i => (l i : ℝ)) ⁻¹' s) := Measure.restrict_le_self _
    _ = volume s := measure_preimage_add_right volume _ s

/-- `J_𝐥 F (t) = F(t̃ + 𝐥)`: the restriction of `F ∈ L^p(ℝ^d)` to the cube `𝐥 + [0,1)^d`,
as an element of `L^p(𝕋^d)`. -/
noncomputable def torusLift (p : ℝ≥0∞) [Fact (1 ≤ p)] (l : Fin d → ℤ) :
    LpSpace d p →L[ℂ] TorusLp d p :=
  liftLp p (measurable_torusShift l) (map_torusShift_le l)

/-- `J_𝐥 F (t) = F(t̃ + 𝐥)` almost everywhere. -/
theorem coeFn_torusLift (l : Fin d → ℤ) (F : LpSpace d p) :
    torusLift p l F =ᵐ[torusMeasure d] fun t => F fun i => torusRep t i + (l i : ℝ) :=
  coeFn_liftLp _ _ F

/-- `J_0 F (t) = F(t̃)` almost everywhere. -/
theorem coeFn_torusLift_zero (F : LpSpace d p) :
    torusLift p 0 F =ᵐ[torusMeasure d] fun t => F (torusRep t) :=
  (coeFn_torusLift 0 F).mono fun t ht => by rw [ht]; simp

omit [Fact (1 ≤ p)] in
/-- The extension of a function on `𝕋^d` by zero is in `L^p(ℝ^d)`. -/
theorem memLp_torusExt (f : TorusLp d p) :
    MemLp ((unitCube d).indicator fun x => f (torusMk x)) p volume := by
  rw [memLp_indicator_iff_restrict (measurableSet_unitCube d).nullMeasurableSet]
  exact (Lp.memLp f).comp_measurePreserving (measurePreserving_torusMk d)

/-- The extension `E f` of `f ∈ L^p(𝕋^d)` to `ℝ^d`: `f ∘ π` on `[0,1)^d` and `0` elsewhere. -/
noncomputable def torusExt (f : TorusLp d p) : LpSpace d p := (memLp_torusExt f).toLp _

omit [Fact (1 ≤ p)] in
/-- `E f = f ∘ π` on `[0,1)^d` and `0` elsewhere, almost everywhere. -/
theorem coeFn_torusExt (f : TorusLp d p) :
    torusExt f =ᵐ[volume] (unitCube d).indicator fun x => f (torusMk x) :=
  MemLp.coeFn_toLp _

omit [Fact (1 ≤ p)] in
/-- `E` is an isometry. -/
theorem eLpNorm_torusExt (f : TorusLp d p) :
    eLpNorm (torusExt f) p volume = eLpNorm f p (torusMeasure d) := by
  rw [eLpNorm_congr_ae (coeFn_torusExt f),
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_unitCube d).nullMeasurableSet,
    ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (measurePreserving_torusMk d)]
  rfl

/-- `J_0 E = id`. -/
theorem torusLift_zero_torusExt (f : TorusLp d p) : torusLift p 0 (torusExt f) = f := by
  refine Lp.ext ?_
  have h1 := coeFn_torusLift (p := p) 0 (torusExt f)
  have h2 : ∀ᵐ t ∂torusMeasure d, (torusExt f) (torusRep t) =
      (unitCube d).indicator (fun x => f (torusMk x)) (torusRep t) :=
    (measurePreserving_torusRep d).quasiMeasurePreserving.ae
      ((ae_restrict_of_ae (coeFn_torusExt f)))
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1]
  simp only [Pi.zero_apply, Int.cast_zero, add_zero] at ht2 ⊢
  rw [ht2, Set.indicator_of_mem (torusRep_mem t), torusMk_torusRep]


omit [Fact (1 ≤ p)] in
/-- The `p`-th power of the `L^p` norm as a lintegral. -/
theorem eLpNorm_rpow_eq_lintegral {α ε : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε} (hf : AEStronglyMeasurable f μ)
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hp0 hpt).ne', ENNReal.rpow_one]

/-- `‖J_𝐥 F‖_p^p = ∫_{[0,1)^d} |F(x+𝐥)|^p dx`. -/
theorem eLpNorm_torusLift_rpow (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (l : Fin d → ℤ) (F : LpSpace d p) :
    eLpNorm (torusLift p l F) p (torusMeasure d) ^ p.toReal =
      ∫⁻ x in unitCube d, ‖F fun i => x i + (l i : ℝ)‖ₑ ^ p.toReal := by
  rw [eLpNorm_rpow_eq_lintegral (Lp.aestronglyMeasurable _) hp0 hpt]
  rw [lintegral_congr_ae ((coeFn_torusLift l F).mono fun t ht => by rw [ht])]
  have hm : Measurable fun x : Fin d → ℝ => ‖F fun i => x i + (l i : ℝ)‖ₑ ^ p.toReal :=
    ((Lp.stronglyMeasurable F).measurable.comp
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add_const _)).eNorm.pow_const _
  exact (measurePreserving_torusRep d).lintegral_comp hm

/-- `∑_𝐥 ‖J_𝐥 F‖_p^p = ‖F‖_p^p`. -/
theorem tsum_eLpNorm_torusLift_rpow (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (F : LpSpace d p) :
    ∑' l : Fin d → ℤ, eLpNorm (torusLift p l F) p (torusMeasure d) ^ p.toReal =
      eLpNorm F p volume ^ p.toReal := by
  simp only [eLpNorm_torusLift_rpow hp0 hpt]
  rw [eLpNorm_rpow_eq_lintegral (Lp.aestronglyMeasurable F) hp0 hpt,
    lintegral_eq_tsum_unitCube (fun x => ‖F x‖ₑ ^ p.toReal)]

end TorusLift

section LineDiff

/-- The one-dimensional operator `H_0` (`m = 0`) or `ΔH_m` (`m ≥ 1`) on the line. -/
noncomputable def lineDiff (m : ℕ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  if m = 0 then haarAverage 0 φ x else haarDifference m φ x

/-- `H_0` and `ΔH_m` at `x ∈ [0,1)` only see the values on `[0,1)`. -/
theorem lineDiff_congr {m : ℕ} {φ φ' : ℝ → ℂ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ s ∈ Set.Ico (0 : ℝ) 1, φ s = φ' s) : lineDiff m φ x = lineDiff m φ' x := by
  have hav : ∀ k : ℤ, 0 ≤ k → haarAverage k φ x = haarAverage k φ' x := by
    intro k hk
    unfold haarAverage
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval k x)
      (fun s hs => h s (dyadicInterval_subset_Ico hk hx hs))]
  unfold lineDiff
  split_ifs with h0
  · exact hav 0 le_rfl
  · unfold haarDifference
    rw [hav m (by omega), hav (m - 1) (by omega)]

/-- `lineDiff m` is the integral operator with the kernel of `U_m`. -/
theorem lineDiff_eq_integral (m : ℕ) (φ : ℝ → ℂ) (x : ℝ)
    (h : Integrable fun s => torusLineKernel m x s * φ s) :
    lineDiff m φ x = ∫ s, torusLineKernel m x s * φ s := by
  by_cases hm : m = 0
  · subst hm
    rw [torusLineKernel_zero] at h ⊢
    unfold lineDiff unitKernel haarAverage
    simp only [↓reduceIte]
    have e : ∀ s, (dyadicInterval 0 x).indicator (fun _ => (1 : ℂ)) s * φ s =
        (dyadicInterval 0 x).indicator φ s := by
      intro s
      by_cases hs : s ∈ dyadicInterval 0 x
      · simp only [Set.indicator_of_mem hs, one_mul]
      · simp only [Set.indicator_of_notMem hs, zero_mul]
    simp only [e]
    rw [integral_indicator (measurableSet_dyadicInterval _ _)]
    simp
  · rw [torusLineKernel_of_ne_zero hm] at h ⊢
    unfold lineDiff
    simp only [hm, ↓reduceIte]
    rw [integral_haarKernel_mul (integrableOn_of_integrable_haarKernel_mul h)]
    rfl

/-- The integral over `𝕋` is the integral over `[0,1)`. -/
theorem integral_haarAddCircle_eq (ψ : UnitAddCircle → ℂ) :
    ∫ t, ψ t ∂AddCircle.haarAddCircle = ∫ s in Set.Ico (0 : ℝ) 1, ψ (s : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  have := UnitAddCircle.integral_preimage 0 ψ
  rw [zero_add] at this
  rw [← this]
  exact setIntegral_congr_set Ico_ae_eq_Ioc.symm

/-- On `𝕋 = ℝ/ℤ`, `ΔH_m` at `x ∈ [0,1)` is the line operator `lineDiff m` (tex:728-730). -/
theorem torusHaarDifference_coe (m : ℕ) (ψ : UnitAddCircle → ℂ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    torusHaarDifference m ψ (x : UnitAddCircle) =
      lineDiff m (fun s => ψ (s : UnitAddCircle)) x := by
  have e : ((AddCircle.equivIco 1 0 (x : UnitAddCircle) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) = x := by
    rw [AddCircle.equivIco_coe_eq (by simpa using hx)]
  cases m with
  | zero =>
    unfold torusHaarDifference lineDiff haarAverage
    simp only [↓reduceIte, zpow_zero, one_smul]
    rw [dyadicInterval_zero_of_mem hx]
    exact integral_haarAddCircle_eq ψ
  | succ m =>
    unfold torusHaarDifference lineDiff haarDifference torusHaarAverage
    simp only [Nat.succ_ne_zero, ↓reduceIte, e, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

end LineDiff

section Fold

private theorem update_torusMk (x : Fin d → ℝ) (a : Fin d) (s : ℝ) :
    Function.update (torusMk x) a (s : UnitAddCircle) = torusMk (Function.update x a s) := by
  funext i
  by_cases h : i = a
  · subst h
    simp only [Function.update_self, torusMk]
  · simp only [torusMk, Function.update_of_ne h]

private theorem update_mem_unitCube {x : Fin d → ℝ} (hx : x ∈ unitCube d) (a : Fin d) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : Function.update x a s ∈ unitCube d := by
  intro i
  by_cases h : i = a
  · subst h
    rw [Function.update_self]
    exact hs
  · rw [Function.update_of_ne h]
    exact hx i

private theorem torus_foldr_eq (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) (L : List (Fin d)) :
    ∀ x ∈ unitCube d,
    L.foldr (fun j g y => torusHaarDifference (n j) (fun s => g (Function.update y j s)) (y j))
        f (torusMk x) =
      L.foldr (fun j g y => lineDiff (n j) (fun s => g (Function.update y j s)) (y j))
        ((unitCube d).indicator fun x => f (torusMk x)) x := by
  induction L with
  | nil =>
    intro x hx
    simp only [List.foldr_nil, Set.indicator_of_mem hx]
  | cons a L ih =>
    intro x hx
    simp only [List.foldr_cons]
    have hxa : x a ∈ Set.Ico (0 : ℝ) 1 := hx a
    change torusHaarDifference (n a) _ ((x a : ℝ) : UnitAddCircle) = _
    refine (torusHaarDifference_coe (n a) _ hxa).trans (lineDiff_congr hxa fun s hs => ?_)
    simp only [update_torusMk]
    exact ih _ (update_mem_unitCube hx a hs)

/-- `ΔH_𝐧` on `𝕋^d` at `t` is the iterated line operator at `t̃` (tex:730-731). -/
theorem torusTensorHaarDifference_eq (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (t : UnitAddTorus (Fin d)) :
    torusTensorHaarDifference n f t =
      (List.finRange d).foldr
        (fun j g y => lineDiff (n j) (fun s => g (Function.update y j s)) (y j))
        ((unitCube d).indicator fun x => f (torusMk x)) (torusRep t) := by
  have := torus_foldr_eq n f (List.finRange d) (torusRep t) (torusRep_mem t)
  rw [torusMk_torusRep] at this
  exact this

variable [Fact (1 ≤ p)]

/-- `ΔH_𝐧 f = U_𝐧 (E f) ∘ rep` almost everywhere (tex:730-731). -/
theorem ae_torusTensorHaarDifference (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ)
    (f : TorusLp d p) :
    torusTensorHaarDifference n f =ᵐ[torusMeasure d]
      fun t => haarPlusL p n (torusExt f) (torusRep t) := by
  set G : (Fin d → ℝ) → ℂ := (unitCube d).indicator fun x => f (torusMk x) with hG
  have hGm : StronglyMeasurable G :=
    ((Lp.stronglyMeasurable f).comp_measurable continuous_torusMk.measurable).indicator
      (measurableSet_unitCube d)
  have hGmem : MemLp G p volume := memLp_torusExt f
  have hk : ∀ j, IsSchurKernel (torusLineKernel (n j)) := fun j => isSchurKernel_torusLineKernel _
  have h1 := foldr_update_ae_eq_tensorIntegral hp hp' hk
    (fun j φ x => lineDiff (n j) φ x)
    (fun j φ x hint => lineDiff_eq_integral (n j) φ x hint) hGm hGmem
  have h2 : haarPlusL p n (torusExt f) =ᵐ[volume]
      tensorIntegral (fun j => torusLineKernel (n j)) G :=
    (coeFn_tensorL hp hp' hk _).trans
      (Filter.EventuallyEq.of_eq (tensorIntegral_congr_ae _ (coeFn_torusExt f)))
  have h3 := h1.trans h2.symm
  have h4 := (measurePreserving_torusRep d).quasiMeasurePreserving.ae (ae_restrict_of_ae h3)
  filter_upwards [h4] with t ht
  rw [torusTensorHaarDifference_eq]
  exact ht

/-- `ΔH_𝐧 f = J_0 U_𝐧 E f` in `L^p(𝕋^d)` (tex:728-731). -/
theorem torusHaarBlock_eq (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ) (f : TorusLp d p) :
    torusHaarBlock n f = torusLift p 0 (haarPlusL p n (torusExt f)) := by
  have hae : torusTensorHaarDifference n f =ᵐ[torusMeasure d]
      torusLift p 0 (haarPlusL p n (torusExt f)) :=
    (ae_torusTensorHaarDifference hp hp' n f).trans (coeFn_torusLift_zero _).symm
  have hmem : MemLp (torusTensorHaarDifference n f) p (torusMeasure d) :=
    (Lp.memLp _).ae_eq hae.symm
  unfold torusHaarBlock
  simp only [hmem, ↓reduceDIte]
  exact Lp.ext ((MemLp.coeFn_toLp hmem).trans hae)

/-- `ΔH_𝐧 f` agrees almost everywhere with the iterated Haar differences (tex:730-731). -/
theorem coeFn_torusHaarBlock (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ) (f : TorusLp d p) :
    torusHaarBlock n f =ᵐ[torusMeasure d] torusTensorHaarDifference n f := by
  rw [torusHaarBlock_eq hp hp']
  exact ((ae_torusTensorHaarDifference hp hp' n f).trans (coeFn_torusLift_zero _).symm).symm

end Fold

section Shift

private theorem prod_torusLineKernel_eq_zero {n : Fin d → ℕ} {x y : Fin d → ℝ} (hx : x ∈ unitCube d)
    (hy : y ∉ unitCube d) : ∏ j, torusLineKernel (n j) (x j) (y j) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, y j ∉ Set.Ico (0 : ℝ) 1 := by
    by_contra h
    exact hy fun i => by
      by_contra hi
      exact h ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j) (torusLineKernel_eq_zero_of_notMem _ (hx j) hj)

private theorem tensorIntegral_indicator_shift (n : Fin d → ℕ) (F : (Fin d → ℝ) → ℂ) (l : Fin d → ℤ)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    tensorIntegral (fun j => torusLineKernel (n j))
        ((unitCube d).indicator fun y => F fun i => y i + (l i : ℝ)) x =
      tensorIntegral (fun j => torusLineKernel (n j)) F fun i => x i + (l i : ℝ) := by
  unfold tensorIntegral
  have e1 : ∀ y, (∏ j, torusLineKernel (n j) (x j) (y j)) *
      (unitCube d).indicator (fun y => F fun i => y i + (l i : ℝ)) y =
        (∏ j, torusLineKernel (n j) (x j) (y j)) * F fun i => y i + (l i : ℝ) := by
    intro y
    by_cases hy : y ∈ unitCube d
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, prod_torusLineKernel_eq_zero hx hy]
      simp only [zero_mul]
  simp only [e1]
  have := integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
    (fun y => (∏ j, torusLineKernel (n j) (x j + (l j : ℝ)) (y j)) * F y) fun i => (l i : ℝ)
  simp only [Pi.add_apply, torusLineKernel_add_intCast] at this
  exact this

variable [Fact (1 ≤ p)]

/-- `U_𝐧` commutes with integer translations, and only sees the cube. -/
theorem torusLift_haarPlusL (hp : 1 < p) (hp' : p < ⊤) (l : Fin d → ℤ) (n : Fin d → ℕ)
    (F : LpSpace d p) :
    torusLift p l (haarPlusL p n F) =
      torusLift p 0 (haarPlusL p n (torusExt (torusLift p l F))) := by
  have hk : ∀ j, IsSchurKernel (torusLineKernel (n j)) := fun j => isSchurKernel_torusLineKernel _
  refine Lp.ext ?_
  have h1 : ∀ᵐ x : Fin d → ℝ, haarPlusL p n F (fun i => x i + (l i : ℝ)) =
      tensorIntegral (fun j => torusLineKernel (n j)) F fun i => x i + (l i : ℝ) :=
    (measurePreserving_add_right volume (fun i => (l i : ℝ))).quasiMeasurePreserving.ae
      (coeFn_tensorL hp hp' hk F)
  have h2 : torusExt (torusLift p l F) =ᵐ[volume]
      (unitCube d).indicator fun y => F fun i => y i + (l i : ℝ) := by
    refine (coeFn_torusExt _).trans ?_
    have h3 : ∀ᵐ y ∂volume.restrict (unitCube d),
        torusLift p l F (torusMk y) = F fun i => y i + (l i : ℝ) := by
      have := (measurePreserving_torusMk d).quasiMeasurePreserving.ae (coeFn_torusLift l F)
      filter_upwards [this, ae_restrict_mem (measurableSet_unitCube d)] with y hy hyQ
      rw [hy]
      simp only [torusRep_torusMk_of_mem hyQ]
    have h3' := (ae_restrict_iff' (measurableSet_unitCube d)).mp h3
    filter_upwards [h3'] with y hy
    by_cases hyQ : y ∈ unitCube d
    · rw [Set.indicator_of_mem hyQ, Set.indicator_of_mem hyQ, hy hyQ]
    · rw [Set.indicator_of_notMem hyQ, Set.indicator_of_notMem hyQ]
  have h4 : ∀ᵐ x ∂volume.restrict (unitCube d),
      haarPlusL p n F (fun i => x i + (l i : ℝ)) =
        haarPlusL p n (torusExt (torusLift p l F)) x := by
    have e2 : ∀ᵐ x : Fin d → ℝ, haarPlusL p n (torusExt (torusLift p l F)) x =
        tensorIntegral (fun j => torusLineKernel (n j)) (torusExt (torusLift p l F)) x :=
      coeFn_tensorL hp hp' hk _
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae e2,
      ae_restrict_mem (measurableSet_unitCube d)] with x e1 e2 hxQ
    rw [e1, e2, tensorIntegral_congr_ae _ h2, tensorIntegral_indicator_shift n F l hxQ]
  have h5 := (measurePreserving_torusRep d).quasiMeasurePreserving.ae h4
  filter_upwards [coeFn_torusLift l (haarPlusL p n F),
    coeFn_torusLift_zero (haarPlusL p n (torusExt (torusLift p l F))), h5] with t e1 e2 e3
  rw [e1, e2, e3]

/-- `ΔH_𝐧 J_𝐥 F = J_𝐥 U_𝐧 F`. -/
theorem torusHaarBlock_torusLift (hp : 1 < p) (hp' : p < ⊤) (l : Fin d → ℤ) (n : Fin d → ℕ)
    (F : LpSpace d p) :
    torusHaarBlock n (torusLift p l F) = torusLift p l (haarPlusL p n F) := by
  rw [torusHaarBlock_eq hp hp']
  exact (torusLift_haarPlusL hp hp' l n F).symm

end Shift

section Targets

variable [Fact (1 ≤ p)]

/-- The array on `ℤ^d` that belongs to an array on `ℕ^d`: `λ(𝐧^+)`. -/
def extendArray (Λ : ℕ → (Fin d → ℕ) → ℂ) (k : ℕ) (n : Fin d → ℤ) : ℂ :=
  Λ k fun i => (n i).toNat

/-- `ΔH_𝐦 ΔH_𝐧 = δ_{𝐦𝐧} ΔH_𝐧` on `L^p(𝕋^d)` (tex:731-732). -/
theorem torusHaarBlock_torusHaarBlock (hp : 1 < p) (hp' : p < ⊤) (m n : Fin d → ℕ)
    (f : TorusLp d p) :
    torusHaarBlock m (torusHaarBlock n f) = if m = n then torusHaarBlock n f else 0 := by
  rw [torusHaarBlock_eq hp hp' n f, torusHaarBlock_torusLift hp hp', haarPlusL_haarPlusL hp hp']
  by_cases h : m = n
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, map_zero]

/-- The extension by zero preserves membership in `L^q`. -/
theorem memLp_torusExt_of_memLp {q : ℝ≥0∞} {f : UnitAddTorus (Fin d) → ℂ}
    (hf : MemLp f q (torusMeasure d)) :
    MemLp ((unitCube d).indicator fun x => f (torusMk x)) q volume := by
  rw [memLp_indicator_iff_restrict (measurableSet_unitCube d).nullMeasurableSet]
  exact hf.comp_measurePreserving (measurePreserving_torusMk d)

/-- The integral over `𝕋^d` of a function of the representative is an integral over `ℝ^d`. -/
theorem integral_torusRep_comp (h : (Fin d → ℝ) → ℂ) (hh : AEStronglyMeasurable h volume)
    (h0 : ∀ᵐ x, x ∉ unitCube d → h x = 0) :
    ∫ t, h (torusRep t) ∂torusMeasure d = ∫ x, h x := by
  have hm := (measurePreserving_torusRep d).map_eq
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero h0, ← hm]
  rw [integral_map measurable_torusRep.aemeasurable]
  rw [hm]
  exact hh.restrict


/-- `ΔH_𝐧 f = U_𝐧 (E f) ∘ rep` almost everywhere. -/
theorem torusHaarBlock_ae_eq (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ) (f : TorusLp d p) :
    torusHaarBlock n f =ᵐ[torusMeasure d] fun t => haarPlusL p n (torusExt f) (torusRep t) := by
  rw [torusHaarBlock_eq hp hp']
  exact coeFn_torusLift_zero _

/-- `f = E f ∘ rep` almost everywhere. -/
theorem ae_eq_torusExt_torusRep (f : TorusLp d p) :
    f =ᵐ[torusMeasure d] fun t => torusExt f (torusRep t) := by
  have := coeFn_torusLift_zero (torusExt f)
  rwa [torusLift_zero_torusExt] at this

/-- `ΔH_𝐧` is self-adjoint for the pairing `∫ f ḡ` on `L^p ∩ L^2`. -/
theorem integral_torusHaarBlock_mul_conj (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℕ)
    (f g : TorusLp d p) (hf : MemLp f 2 (torusMeasure d)) (hg : MemLp g 2 (torusMeasure d)) :
    ∫ t, torusHaarBlock n f t * conj (g t) ∂torusMeasure d =
      ∫ t, f t * conj (torusHaarBlock n g t) ∂torusMeasure d := by
  have hF : MemLp (torusExt f) 2 volume :=
    (memLp_torusExt_of_memLp hf).ae_eq (coeFn_torusExt f).symm
  have hG : MemLp (torusExt g) 2 volume :=
    (memLp_torusExt_of_memLp hg).ae_eq (coeFn_torusExt g).symm
  have hF0 : ∀ᵐ x, x ∉ unitCube d → torusExt f x = 0 := by
    filter_upwards [coeFn_torusExt f] with x hx hxQ
    rw [hx, Set.indicator_of_notMem hxQ]
  have hG0 : ∀ᵐ x, x ∉ unitCube d → torusExt g x = 0 := by
    filter_upwards [coeFn_torusExt g] with x hx hxQ
    rw [hx, Set.indicator_of_notMem hxQ]
  have e1 : ∫ t, torusHaarBlock n f t * conj (g t) ∂torusMeasure d =
      ∫ t, (haarPlusL p n (torusExt f) (torusRep t) * conj (torusExt g (torusRep t)))
        ∂torusMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [torusHaarBlock_ae_eq hp hp' n f, ae_eq_torusExt_torusRep g] with t h1 h2
    rw [h1, h2]
  have e2 : ∫ t, f t * conj (torusHaarBlock n g t) ∂torusMeasure d =
      ∫ t, (torusExt f (torusRep t) * conj (haarPlusL p n (torusExt g) (torusRep t)))
        ∂torusMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [torusHaarBlock_ae_eq hp hp' n g, ae_eq_torusExt_torusRep f] with t h1 h2
    rw [h1, h2]
  rw [e1, e2, integral_torusRep_comp (fun x => haarPlusL p n (torusExt f) x * conj (torusExt g x))
    ((Lp.aestronglyMeasurable _).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
    (by filter_upwards [hG0] with x hx hxQ; rw [hx hxQ, map_zero, mul_zero]),
    integral_torusRep_comp (fun x => torusExt f x * conj (haarPlusL p n (torusExt g) x))
    ((Lp.aestronglyMeasurable _).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
    (by filter_upwards [hF0] with x hx hxQ; rw [hx hxQ, zero_mul])]
  exact integral_haarPlusL_mul_conj hp hp' n _ _ hF hG

/-- `∑_𝐧 ΔH_𝐧 f = f` in `L^p(𝕋^d)`, and the multiplier series with `|λ| ≤ 1` are summable. -/
theorem hasSum_torusHaarBlock (hp : 1 < p) (hp' : p < ⊤) (f : TorusLp d p) :
    HasSum (fun n => torusHaarBlock n f) f ∧
    ∀ lam : (Fin d → ℕ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) →
      Summable fun n => lam n • torusHaarBlock n f := by
  refine ⟨?_, fun lam hlam => ?_⟩
  · have := (torusLift p 0).hasSum (hasSum_haarPlusL hp hp' (torusExt f))
    rw [torusLift_zero_torusExt] at this
    simpa only [← torusHaarBlock_eq hp hp'] using this
  · have := (torusLift p 0).hasSum (hasSum_smul_haarPlusL_of_norm_le hp hp' hlam (torusExt f))
    refine this.summable.congr fun n => ?_
    rw [map_smul, torusHaarBlock_eq hp hp']


/-- The maximal function of a sequence in `L^p(ℝ^d)` is measurable. -/
theorem measurable_maximalSum (Λ : ℕ → (Fin d → ℤ) → ℂ) (u : (Fin d → ℤ) → LpSpace d p) :
    Measurable (maximalSum Λ u) :=
  Measurable.iSup fun _ => (Lp.stronglyMeasurable _).measurable.eNorm

/-- The maximal function of a sequence in `L^p(𝕋^d)` is measurable. -/
theorem measurable_torusMaximalSum (Λ : ℕ → (Fin d → ℕ) → ℂ) (u : (Fin d → ℕ) → TorusLp d p) :
    Measurable (torusMaximalSum Λ u) :=
  Measurable.iSup fun _ => (Lp.stronglyMeasurable _).measurable.eNorm

/-- `ℋ*_Λ J_𝐥 F = (ℋ*_{Λ~} F)(· + 𝐥)` almost everywhere, with `Λ~(𝐧) = Λ(𝐧⁺)`. -/
theorem torusMaximalSum_torusLift (hp : 1 < p) (hp' : p < ⊤) (Λ : ℕ → (Fin d → ℕ) → ℂ)
    (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (l : Fin d → ℤ) (F : LpSpace d p) :
    torusMaximalSum Λ (fun n => torusHaarBlock n (torusLift p l F)) =ᵐ[torusMeasure d]
      fun t => maximalSum (extendArray Λ) (fun m => haarBlock m F)
        fun i => torusRep t i + (l i : ℝ) := by
  have hsum : ∀ k, (∑' n, Λ k n • torusHaarBlock n (torusLift p l F) : TorusLp d p) =
      torusLift p l (∑' m : Fin d → ℤ, extendArray Λ k m • haarL p m F) := by
    intro k
    have := (torusLift p l).hasSum
      (hasSum_smul_haarPlusL_of_norm_le hp hp' (lam := Λ k) (hΛ k) F)
    simp only [map_smul] at this
    simp only [torusHaarBlock_torusLift hp hp']
    exact this.tsum_eq
  have hk : ∀ k, ∀ᵐ t ∂torusMeasure d, (torusLift p l
      (∑' m : Fin d → ℤ, extendArray Λ k m • haarL p m F) : TorusLp d p) t =
      (∑' m : Fin d → ℤ, extendArray Λ k m • haarL p m F : LpSpace d p)
        fun i => torusRep t i + (l i : ℝ) := fun k => coeFn_torusLift l _
  filter_upwards [ae_all_iff.2 hk] with t ht
  simp only [torusMaximalSum, maximalSum, hsum, haarBlock_eq_haarL hp hp', ht]


omit [Fact (1 ≤ p)] in
/-- The `p`-th power of the `L^p` norm of an `ℝ≥0∞`-valued function. -/
theorem eLpNorm_ennreal_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ≥0∞}
    (hF : Measurable F) (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm F p μ ^ p.toReal = ∫⁻ x, F x ^ p.toReal ∂μ := by
  rw [eLpNorm_rpow_eq_lintegral hF.aestronglyMeasurable hp0 hpt]
  simp only [eNorm_eq_self]

/-- `∑_𝐥 (A ‖J_𝐥 F‖_p)^p = (A ‖F‖_p)^p`. -/
theorem tsum_mul_eLpNorm_torusLift (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (A : ℝ≥0∞) (F : LpSpace d p) :
    ∑' l : Fin d → ℤ, (A * eLpNorm (torusLift p l F) p (torusMeasure d)) ^ p.toReal =
      (A * eLpNorm F p volume) ^ p.toReal := by
  have hpr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hpr]
  rw [ENNReal.tsum_mul_left, tsum_eLpNorm_torusLift_rpow hp0 hpt]

/-- The torus bound for `ℋ*_Λ` gives the line bound for `ℋ*_{Λ~}`, strong norm. -/
theorem eLpNorm_maximalSum_le_of_torus (hp : 1 < p) (hp' : p < ⊤) (Λ : ℕ → (Fin d → ℕ) → ℂ)
    (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (A : ℝ≥0∞)
    (hT : ∀ f : TorusLp d p, eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p
      (torusMeasure d) ≤ A * eLpNorm f p (torusMeasure d)) (F : LpSpace d p) :
    eLpNorm (maximalSum (extendArray Λ) fun n => haarBlock n F) p volume ≤
      A * eLpNorm F p volume := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hpt : p ≠ ⊤ := hp'.ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set M := maximalSum (extendArray Λ) fun n => haarBlock n F with hM
  have hMm : Measurable M := measurable_maximalSum _ _
  have hsh : ∀ l : Fin d → ℤ, Measurable fun x : Fin d → ℝ => M (fun i => x i + (l i : ℝ)) :=
    fun l => hMm.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add_const _)
  rw [← ENNReal.rpow_le_rpow_iff hpr]
  calc eLpNorm M p volume ^ p.toReal = ∫⁻ x, M x ^ p.toReal := eLpNorm_ennreal_rpow hMm hp0 hpt
    _ = ∑' l : Fin d → ℤ, ∫⁻ x in unitCube d, M (fun i => x i + (l i : ℝ)) ^ p.toReal :=
        lintegral_eq_tsum_unitCube (fun x => M x ^ p.toReal)
    _ = ∑' l : Fin d → ℤ, ∫⁻ t, M (fun i => torusRep t i + (l i : ℝ)) ^ p.toReal
          ∂torusMeasure d := by
        refine tsum_congr fun l => ?_
        exact ((measurePreserving_torusRep d).lintegral_comp
          ((hsh l).pow_const p.toReal)).symm
    _ = ∑' l : Fin d → ℤ, eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n (torusLift p l F))
          p (torusMeasure d) ^ p.toReal := by
        refine tsum_congr fun l => ?_
        rw [eLpNorm_ennreal_rpow (measurable_torusMaximalSum _ _) hp0 hpt]
        refine lintegral_congr_ae ?_
        filter_upwards [torusMaximalSum_torusLift hp hp' Λ hΛ l F] with t ht
        rw [ht]
    _ ≤ ∑' l : Fin d → ℤ, (A * eLpNorm (torusLift p l F) p (torusMeasure d)) ^ p.toReal :=
        tsum_le_tsum fun l => ENNReal.rpow_le_rpow (hT _) hpr.le
    _ = (A * eLpNorm F p volume) ^ p.toReal := tsum_mul_eLpNorm_torusLift hp0 hpt A F

/-- `ℋ*_Λ f = (ℋ*_{Λ~} E f) ∘ rep` almost everywhere. -/
theorem torusMaximalSum_ae_torusExt (hp : 1 < p) (hp' : p < ⊤) (Λ : ℕ → (Fin d → ℕ) → ℂ)
    (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (f : TorusLp d p) :
    torusMaximalSum Λ (fun n => torusHaarBlock n f) =ᵐ[torusMeasure d] fun t =>
      maximalSum (extendArray Λ) (fun n => haarBlock n (torusExt f)) (torusRep t) := by
  have := torusMaximalSum_torusLift hp hp' Λ hΛ 0 (torusExt f)
  rw [torusLift_zero_torusExt] at this
  refine this.trans (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.zero_apply, Int.cast_zero, add_zero]

/-- The line bound for `ℋ*_{Λ~}` gives the torus bound for `ℋ*_Λ`, strong norm. -/
theorem eLpNorm_torusMaximalSum_le_of_line (hp : 1 < p) (hp' : p < ⊤)
    (Λ : ℕ → (Fin d → ℕ) → ℂ) (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (A : ℝ≥0∞)
    (hL : ∀ F : LpSpace d p,
      eLpNorm (maximalSum (extendArray Λ) fun n => haarBlock n F) p volume ≤
        A * eLpNorm F p volume) (f : TorusLp d p) :
    eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure d) ≤
      A * eLpNorm f p (torusMeasure d) := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hpt : p ≠ ⊤ := hp'.ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set M := maximalSum (extendArray Λ) fun n => haarBlock n (torusExt f) with hM
  have hMm : Measurable M := measurable_maximalSum _ _
  have hf := torusMaximalSum_ae_torusExt hp hp' Λ hΛ f
  rw [← ENNReal.rpow_le_rpow_iff hpr]
  calc eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure d) ^ p.toReal
      = ∫⁻ t, M (torusRep t) ^ p.toReal ∂torusMeasure d := by
        rw [eLpNorm_ennreal_rpow (measurable_torusMaximalSum _ _) hp0 hpt]
        exact lintegral_congr_ae (hf.mono fun t ht => by simp only [ht, hM])
    _ = ∫⁻ x in unitCube d, M x ^ p.toReal :=
        (measurePreserving_torusRep d).lintegral_comp (hMm.pow_const _)
    _ ≤ ∫⁻ x, M x ^ p.toReal := setLIntegral_le_lintegral _ _
    _ = eLpNorm M p volume ^ p.toReal := (eLpNorm_ennreal_rpow hMm hp0 hpt).symm
    _ ≤ (A * eLpNorm (torusExt f) p volume) ^ p.toReal :=
        ENNReal.rpow_le_rpow (hL _) hpr.le
    _ = (A * eLpNorm f p (torusMeasure d)) ^ p.toReal := by rw [eLpNorm_torusExt]


omit [Fact (1 ≤ p)] in
private theorem weak_rpow_aux (c μ : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (c * μ ^ (1 / r)) ^ r = c ^ r * μ := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
    ENNReal.rpow_one]

/-- The torus bound for `ℋ*_Λ` gives the line bound for `ℋ*_{Λ~}`, weak norm. -/
theorem weakLpNorm_maximalSum_le_of_torus (hp : 1 < p) (hp' : p < ⊤)
    (Λ : ℕ → (Fin d → ℕ) → ℂ) (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (A : ℝ≥0∞)
    (hT : ∀ f : TorusLp d p, torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
      A * eLpNorm f p (torusMeasure d)) (F : LpSpace d p) :
    weakLpNorm (maximalSum (extendArray Λ) fun n => haarBlock n F) p ≤
      A * eLpNorm F p volume := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hpt : p ≠ ⊤ := hp'.ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set M := maximalSum (extendArray Λ) fun n => haarBlock n F with hM
  have hMm : Measurable M := measurable_maximalSum _ _
  unfold weakLpNorm
  refine iSup_le fun t => ?_
  set c : ℝ≥0∞ := (t : ℝ≥0∞) with hc
  have hS : MeasurableSet {x | c < M x} := measurableSet_lt measurable_const hMm
  rw [← ENNReal.rpow_le_rpow_iff hpr, weak_rpow_aux _ _ hpr,
    volume_eq_tsum_unitCube _ hS.nullMeasurableSet]
  have hl : ∀ l : Fin d → ℤ,
      volume.restrict (unitCube d) {x | (fun i => x i + (l i : ℝ)) ∈ {x | c < M x}} =
      torusMeasure d {s | c < torusMaximalSum Λ
        (fun n => torusHaarBlock n (torusLift p l F)) s} := by
    intro l
    have hm : MeasurableSet {x : Fin d → ℝ | c < M fun i => x i + (l i : ℝ)} :=
      measurableSet_lt measurable_const
        (hMm.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add_const _))
    refine ((measurePreserving_torusRep d).measure_preimage hm.nullMeasurableSet).symm.trans ?_
    refine measure_congr ?_
    filter_upwards [torusMaximalSum_torusLift hp hp' Λ hΛ l F] with s hs
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hs]
    exact Iff.rfl
  calc c ^ p.toReal * ∑' l : Fin d → ℤ,
        volume.restrict (unitCube d) {x | (fun i => x i + (l i : ℝ)) ∈ {x | c < M x}}
      = ∑' l : Fin d → ℤ, c ^ p.toReal * torusMeasure d {s | c < torusMaximalSum Λ
          (fun n => torusHaarBlock n (torusLift p l F)) s} := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun l => by rw [hl l]
    _ ≤ ∑' l : Fin d → ℤ, (A * eLpNorm (torusLift p l F) p (torusMeasure d)) ^ p.toReal := by
        refine tsum_le_tsum fun l => ?_
        rw [← weak_rpow_aux _ _ hpr]
        refine ENNReal.rpow_le_rpow ?_ hpr.le
        refine le_trans ?_ (hT (torusLift p l F))
        unfold torusWeakLpNorm
        exact le_iSup (fun t : ℝ≥0 => (t : ℝ≥0∞) * torusMeasure d {x | (t : ℝ≥0∞) <
          torusMaximalSum Λ (fun n => torusHaarBlock n (torusLift p l F)) x} ^ (1 / p.toReal)) t
    _ = (A * eLpNorm F p volume) ^ p.toReal := tsum_mul_eLpNorm_torusLift hp0 hpt A F

/-- The line bound for `ℋ*_{Λ~}` gives the torus bound for `ℋ*_Λ`, weak norm. -/
theorem torusWeakLpNorm_le_of_line (hp : 1 < p) (hp' : p < ⊤) (Λ : ℕ → (Fin d → ℕ) → ℂ)
    (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (A : ℝ≥0∞)
    (hL : ∀ F : LpSpace d p, weakLpNorm (maximalSum (extendArray Λ) fun n => haarBlock n F) p ≤
      A * eLpNorm F p volume) (f : TorusLp d p) :
    torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
      A * eLpNorm f p (torusMeasure d) := by
  set M := maximalSum (extendArray Λ) fun n => haarBlock n (torusExt f) with hM
  have hMm : Measurable M := measurable_maximalSum _ _
  have hf := torusMaximalSum_ae_torusExt hp hp' Λ hΛ f
  unfold torusWeakLpNorm
  refine iSup_le fun t => ?_
  have hS : MeasurableSet {x | (t : ℝ≥0∞) < M x} := measurableSet_lt measurable_const hMm
  calc (t : ℝ≥0∞) * torusMeasure d {x | (t : ℝ≥0∞) <
        torusMaximalSum Λ (fun n => torusHaarBlock n f) x} ^ (1 / p.toReal)
      ≤ (t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) < M x} ^ (1 / p.toReal) := by
        gcongr
        calc torusMeasure d {x | (t : ℝ≥0∞) < torusMaximalSum Λ (fun n => torusHaarBlock n f) x}
            = torusMeasure d (torusRep ⁻¹' {x | (t : ℝ≥0∞) < M x}) := by
              refine measure_congr ?_
              filter_upwards [hf] with s hs
              simp only [Set.mem_ofPred_eq, Set.mem_preimage, hs]
              exact Iff.rfl
          _ = volume.restrict (unitCube d) {x | (t : ℝ≥0∞) < M x} :=
              (measurePreserving_torusRep d).measure_preimage hS.nullMeasurableSet
          _ ≤ volume {x | (t : ℝ≥0∞) < M x} := Measure.restrict_le_self _
    _ ≤ weakLpNorm M p :=
        le_iSup (fun t : ℝ≥0 => (t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) < M x} ^ (1 / p.toReal)) t
    _ ≤ A * eLpNorm (torusExt f) p volume := hL _
    _ = A * eLpNorm f p (torusMeasure d) := by rw [eLpNorm_torusExt]

/-- The two Haar maximal operators have the same norm, strong and weak. -/
theorem torusHaar_le_iff (hp : 1 < p) (hp' : p < ⊤) (Λ : ℕ → (Fin d → ℕ) → ℂ)
    (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (A : ℝ≥0∞) :
    ((∀ f : TorusLp d p, eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p
          (torusMeasure d) ≤ A * eLpNorm f p (torusMeasure d)) ↔
      ∀ f : LpSpace d p, eLpNorm (maximalSum (extendArray Λ) fun n => haarBlock n f) p volume ≤
          A * eLpNorm f p volume) ∧
    ((∀ f : TorusLp d p, torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
          A * eLpNorm f p (torusMeasure d)) ↔
      ∀ f : LpSpace d p, weakLpNorm (maximalSum (extendArray Λ) fun n => haarBlock n f) p ≤
          A * eLpNorm f p volume) :=
  ⟨⟨fun h F => eLpNorm_maximalSum_le_of_torus hp hp' Λ hΛ A h F,
    fun h f => eLpNorm_torusMaximalSum_le_of_line hp hp' Λ hΛ A h f⟩,
   ⟨fun h F => weakLpNorm_maximalSum_le_of_torus hp hp' Λ hΛ A h F,
    fun h f => torusWeakLpNorm_le_of_line hp hp' Λ hΛ A h f⟩⟩

end Targets

end FourierHaarMultipliers
