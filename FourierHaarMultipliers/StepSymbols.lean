-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TorusCube
public import FourierHaarMultipliers.SharpBlocks
public import FourierHaarMultipliers.SymbolOperations
public import FourierHaarMultipliers.Frozen.DyadicRectangle
public import FourierHaarMultipliers.Frozen.LpFamily
import FourierHaarMultipliers.OrthantProjection
import FourierHaarMultipliers.SharpTransference
import FourierHaarMultipliers.HaarBlockEstimates
import FourierHaarMultipliers.TensorHaarKernel
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multipliers on `ℝ^d` that are constant on unit cubes

Source: Section 5 (tex:717-1006), blueprint Section 3 (`docs/BLUEPRINT-PHASE5-2026-12-12.md`).
A step symbol `ξ ↦ a(⌊ξ⌋)` with finitely supported `a` is realised as a finite sum of translates of
the projection to the unit cube, which is a signed sum of `2^d` modulated orthant projections.
The projections to the orthants are conjugates of one orthant projection by coordinate reflections.
`exists_hasSymbol_of_blocks` realises a uniformly bounded multiplier constant on the dyadic
rectangles `D_𝐧` as the unconditional sum of `c(𝐧) 𝒯_𝐧`, with a bound from Theorem T1.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ} {p : ℝ≥0∞}

/-- `⌊ξ⌋`, coordinate by coordinate. -/
noncomputable def floorVec (ξ : Fin d → ℝ) : Fin d → ℤ := fun i => ⌊ξ i⌋

/-- The function on `ℝ^d` with the constant value `a 𝐣` on each cube `𝐣 + [0,1)^d`. -/
noncomputable def stepSymbol (a : (Fin d → ℤ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  a (floorVec ξ)

open scoped Classical in
/-- The indicator of the `𝐣 ∈ ℤ^d` with `j_i ≥ 0` where `σ i` is true and `j_i < 0` elsewhere. -/
noncomputable def signIndicator (σ : Fin d → Bool) (j : Fin d → ℤ) : ℂ :=
  if ∀ i, (0 ≤ j i ↔ σ i = true) then 1 else 0

/-- Step symbols are measurable (tex:717-1006, blueprint Section 3). -/
theorem measurable_stepSymbol (a : (Fin d → ℤ) → ℂ) : Measurable (stepSymbol a) := by
  have h : Measurable (floorVec (d := d)) :=
    measurable_pi_iff.2 fun i => Int.measurable_floor.comp (measurable_pi_apply i)
  exact (measurable_of_countable a).comp h

/-- Exactly one sign pattern `σ` matches a given `𝐣` (blueprint Section 3). -/
theorem sum_signIndicator (j : Fin d → ℤ) : ∑ σ : Fin d → Bool, signIndicator σ j = 1 := by
  classical
  rw [Finset.sum_eq_single (fun i => decide (0 ≤ j i))]
  · simp only [signIndicator, decide_eq_true_eq, implies_true, ite_true]
  · intro σ _ hσ
    simp only [signIndicator]
    refine ite_eq_right_iff.2 fun h => ?_
    exfalso
    apply hσ
    funext i
    have := h i
    cases hb : σ i <;> simp_all
  · simp

private lemma floorVec_sub (ξ : Fin d → ℝ) (l : Fin d → ℤ) :
    floorVec (ξ - fun i => (l i : ℝ)) = floorVec ξ - l := by
  funext i
  simp only [floorVec, Pi.sub_apply, Int.floor_sub_intCast]

/-- Translating `a` by an integer vector modulates the operator (blueprint Section 3). -/
theorem HasSymbol.modulate_stepSymbol [Fact (1 ≤ p)] {T : LpSpace d p →L[ℂ] LpSpace d p}
    {a : (Fin d → ℤ) → ℂ} (hT : HasSymbol T (stepSymbol a)) (l : Fin d → ℤ) :
    HasSymbol ((modulate p fun i => (l i : ℝ)).comp (T.comp (modulate p (-fun i => (l i : ℝ)))))
      (stepSymbol fun j => a (j - l)) := by
  have h := hT.modulate_comp fun i => (l i : ℝ)
  have e : (fun ξ : Fin d → ℝ => stepSymbol a (ξ - fun i => (l i : ℝ))) =
      stepSymbol fun j => a (j - l) := by
    funext ξ
    simp only [stepSymbol, floorVec_sub]
  rw [e] at h
  exact h


open Classical in
private lemma indicator_eq_prod (q : Fin d → ℝ → Prop) (ξ : Fin d → ℝ) :
    {ξ : Fin d → ℝ | ∀ j, q j (ξ j)}.indicator (fun _ => (1 : ℂ)) ξ =
      ∏ j, if q j (ξ j) then (1 : ℂ) else 0 := by
  by_cases h : ∀ j, q j (ξ j)
  · rw [Set.indicator_of_mem (by exact h)]
    exact (Finset.prod_eq_one fun j _ => by simp only [h j, ite_true]).symm
  · rw [Set.indicator_of_notMem (by exact h)]
    push Not at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ite_false])).symm

private def sgn2 : Fin 2 → ℂ := ![1, -1]

private def shift2 : Fin 2 → ℝ := ![0, 1]

private lemma sum_shift2 (t : ℝ) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ∑ k, sgn2 k * (if 0 < t - shift2 k then (1 : ℂ) else 0) =
      if 0 ≤ t ∧ t < 1 then 1 else 0 := by
  rw [Fin.sum_univ_two]
  simp only [sgn2, shift2, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_pos]
  rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;>
    split_ifs <;> first | (exfalso; grind) | norm_num

private noncomputable def cubeShift (s : Fin d → Fin 2) : Fin d → ℝ := fun j => shift2 (s j)

private lemma sum_cube (ξ : Fin d → ℝ) (hξ : ∀ j, ξ j ≠ 0 ∧ ξ j ≠ 1) :
    ∑ s : Fin d → Fin 2, (∏ j, sgn2 (s j)) *
        ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator (fun _ => (1 : ℂ)) (ξ - cubeShift s)) =
      (unitCube d).indicator (fun _ => (1 : ℂ)) ξ := by
  classical
  have e1 : ∀ s : Fin d → Fin 2, (∏ j, sgn2 (s j)) *
      ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator (fun _ => (1 : ℂ)) (ξ - cubeShift s)) =
      ∏ j, (sgn2 (s j) * if 0 < ξ j - shift2 (s j) then (1 : ℂ) else 0) := by
    intro s
    rw [indicator_eq_prod (fun _ x => 0 < x), Finset.prod_mul_distrib]
    rfl
  simp only [e1]
  have e2 := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin 2)))
    (fun j k => sgn2 k * if 0 < ξ j - shift2 k then (1 : ℂ) else 0)
  rw [Fintype.piFinset_univ] at e2
  rw [← e2]
  have e3 : ∀ j, ∑ k, sgn2 k * (if 0 < ξ j - shift2 k then (1 : ℂ) else 0) =
      if 0 ≤ ξ j ∧ ξ j < 1 then 1 else 0 := fun j => sum_shift2 (ξ j) (hξ j).1 (hξ j).2
  simp only [e3]
  have : unitCube d = {ξ : Fin d → ℝ | ∀ j, 0 ≤ ξ j ∧ ξ j < 1} := rfl
  rw [this, indicator_eq_prod (fun _ x => 0 ≤ x ∧ x < 1)]
  exact Finset.prod_congr rfl fun j _ => by congr

private lemma ae_forall_ne_zero : ∀ᵐ ξ : Fin d → ℝ, ∀ j, ξ j ≠ 0 :=
  ae_all_iff.2 fun j => Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) j 0

private lemma ae_ne_zero_one : ∀ᵐ ξ : Fin d → ℝ, ∀ j, ξ j ≠ 0 ∧ ξ j ≠ 1 := by
  rw [ae_all_iff]
  intro j
  have h : ∀ c : ℝ, ∀ᵐ ξ : Fin d → ℝ, ξ j ≠ c := fun c => by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) j c
  filter_upwards [h 0, h 1] with ξ a b
  exact ⟨a, b⟩

private noncomputable def cubeTerm [Fact (1 ≤ p)] (P : LpSpace d p →L[ℂ] LpSpace d p)
    (s : Fin d → Fin 2) : LpSpace d p →L[ℂ] LpSpace d p :=
  (∏ j, sgn2 (s j)) •
    ((modulate p (cubeShift s)).comp (P.comp (modulate p (-cubeShift s))))

/-- The projection to the functions with frequencies in the unit cube (blueprint Section 3). -/
theorem exists_unitCubeProjection (d : ℕ) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ Q : LpSpace d p →L[ℂ] LpSpace d p,
      HasSymbol Q ((unitCube d).indicator fun _ => 1) := by
  obtain ⟨P, hP⟩ := exists_orthantProjection d hp hp'
  refine ⟨∑ s : Fin d → Fin 2, cubeTerm P s, ?_⟩
  have h := HasSymbol.sum Finset.univ (T := fun s : Fin d → Fin 2 => cubeTerm P s)
    (m := fun s ξ => (∏ j, sgn2 (s j)) *
      ({ξ : Fin d → ℝ | ∀ j, 0 < ξ j}.indicator (fun _ => (1 : ℂ)) (ξ - cubeShift s)))
    fun s _ => (hP.modulate_comp (cubeShift s)).const_smul _
  refine h.congr ((measurable_const.indicator (measurableSet_unitCube d))) ⟨1, fun ξ => ?_⟩ ?_
  · by_cases hξ : ξ ∈ unitCube d
    · simp [Set.indicator_of_mem hξ]
    · simp [Set.indicator_of_notMem hξ]
  · filter_upwards [ae_ne_zero_one] with ξ hξ using sum_cube ξ hξ


private lemma indicator_unitCube_sub (ξ : Fin d → ℝ) (j : Fin d → ℤ) :
    (unitCube d).indicator (fun _ => (1 : ℂ)) (ξ - fun i => (j i : ℝ)) =
      if floorVec ξ = j then 1 else 0 := by
  have h : ξ - (fun i => (j i : ℝ)) ∈ unitCube d ↔ floorVec ξ = j := by
    simp only [unitCube, Set.mem_ofPred_eq, Pi.sub_apply, floorVec, funext_iff]
    refine forall_congr' fun i => ?_
    rw [Int.floor_eq_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hj : floorVec ξ = j
  · rw [Set.indicator_of_mem (h.2 hj)]
    simp only [hj, ite_true]
  · rw [Set.indicator_of_notMem (fun hm => hj (h.1 hm))]
    simp only [hj, ite_false]

/-- A finitely supported step symbol is the symbol of a bounded operator on `L^p(ℝ^d)`, a finite
sum of modulated unit cube projections (blueprint Section 3). -/
theorem exists_hasSymbol_stepSymbol [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    {a : (Fin d → ℤ) → ℂ} (ha : (Function.support a).Finite) :
    ∃ W : LpSpace d p →L[ℂ] LpSpace d p, HasSymbol W (stepSymbol a) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_unitCubeProjection d hp hp'
  refine ⟨∑ j ∈ ha.toFinset, a j • ((modulate p fun i => (j i : ℝ)).comp
    (Q.comp (modulate p (-fun i => (j i : ℝ))))), ?_⟩
  have h := HasSymbol.sum ha.toFinset
    (T := fun j => a j • ((modulate p fun i => (j i : ℝ)).comp
      (Q.comp (modulate p (-fun i => (j i : ℝ))))))
    (m := fun j ξ => a j * (unitCube d).indicator (fun _ => (1 : ℂ)) (ξ - fun i => (j i : ℝ)))
    fun j _ => (hQ.modulate_comp fun i => (j i : ℝ)).const_smul _
  refine h.congr (measurable_stepSymbol a) ⟨∑ j ∈ ha.toFinset, ‖a j‖, fun ξ => ?_⟩ ?_
  · by_cases hm : floorVec ξ ∈ ha.toFinset
    · exact Finset.single_le_sum (f := fun j => ‖a j‖) (fun j _ => norm_nonneg _) hm
    · have : a (floorVec ξ) = 0 := by
        by_contra hne
        exact hm (ha.mem_toFinset.2 hne)
      simp only [stepSymbol, this, norm_zero]
      exact Finset.sum_nonneg fun j _ => norm_nonneg _
  · refine Filter.Eventually.of_forall fun ξ => ?_
    simp only [indicator_unitCube_sub, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      ha.mem_toFinset, Function.mem_support, stepSymbol]
    by_cases hne : a (floorVec ξ) = 0
    · simp only [hne, ne_eq, not_true_eq_false, ite_false]
    · simp only [hne, ne_eq, not_false_eq_true, ite_true]


/-- The reflection `x ↦ (±x_i)` of `ℝ^d` (the sign of the `i`th coordinate is kept where `σ i`). -/
private noncomputable def reflect (σ : Fin d → Bool) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if σ i then x i else -x i

private lemma reflect_reflect (σ : Fin d → Bool) (x : Fin d → ℝ) :
    reflect σ (reflect σ x) = x := by
  funext i
  by_cases h : σ i <;> simp [reflect, h]

private lemma measurePreserving_reflect (σ : Fin d → Bool) :
    MeasurePreserving (reflect σ) volume volume := by
  have : ∀ i : Fin d, MeasurePreserving (fun t : ℝ => if σ i then t else -t) volume volume := by
    intro i
    by_cases h : σ i
    · simp only [h, ite_true]
      exact MeasurePreserving.id (volume : Measure ℝ)
    · simp only [h]
      exact Measure.measurePreserving_neg (volume : Measure ℝ)
  exact volume_preserving_pi this

private lemma measurable_reflect (σ : Fin d → Bool) : Measurable (reflect σ) :=
  (measurePreserving_reflect σ).measurable

private noncomputable def reflectEquiv (σ : Fin d → Bool) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toEquiv := ⟨reflect σ, reflect σ, reflect_reflect σ, reflect_reflect σ⟩
  measurable_toFun := measurable_reflect σ
  measurable_invFun := measurable_reflect σ

private lemma integral_comp_reflect (σ : Fin d → Bool) (F : (Fin d → ℝ) → ℂ) :
    ∫ ξ, F (reflect σ ξ) = ∫ ξ, F ξ :=
  MeasurePreserving.integral_comp' (f := reflectEquiv σ)
    (measurePreserving_reflect σ : MeasurePreserving (reflectEquiv σ) volume volume) F

private lemma planeWave_reflect (σ : Fin d → Bool) (x ξ : Fin d → ℝ) :
    planeWave (reflect σ x) ξ = planeWave x (reflect σ ξ) := by
  unfold planeWave
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : σ j <;> simp [reflect, h]

private lemma invFourier_reflect (σ : Fin d → Bool) (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    invFourier h (reflect σ x) = invFourier (fun ξ => h (reflect σ ξ)) x := by
  unfold invFourier
  simp only [planeWave_reflect]
  rw [← integral_comp_reflect σ (fun ξ => planeWave x ξ * h (reflect σ ξ))]
  simp only [reflect_reflect]

private noncomputable def reflectOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : Fin d → Bool) :
    LpSpace d p →L[ℂ] LpSpace d p :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ (reflect σ)
    (measurePreserving_reflect σ)).toContinuousLinearMap

private lemma coeFn_reflectOp [Fact (1 ≤ p)] (σ : Fin d → Bool) (f : LpSpace d p) :
    reflectOp p σ f =ᵐ[volume] fun x => f (reflect σ x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_reflect σ)

private lemma hasSymbol_reflect [Fact (1 ≤ p)] {T : LpSpace d p →L[ℂ] LpSpace d p}
    {m : (Fin d → ℝ) → ℂ} (hT : HasSymbol T m) (σ : Fin d → Bool) :
    HasSymbol ((reflectOp p σ).comp (T.comp (reflectOp p σ))) fun ξ => m (reflect σ ξ) := by
  obtain ⟨C, hC⟩ := hT.exists_bound
  refine ⟨hT.measurable.comp (measurable_reflect σ), ⟨C, fun ξ => hC _⟩, ?_⟩
  intro f g hg hfg
  have hqmp := (measurePreserving_reflect σ).quasiMeasurePreserving
  have hg' : Integrable (fun ξ => g (reflect σ ξ)) volume :=
    (measurePreserving_reflect σ).integrable_comp_of_integrable hg
  have h1 : reflectOp p σ f =ᵐ[volume] invFourier fun ξ => g (reflect σ ξ) := by
    filter_upwards [coeFn_reflectOp σ f, hqmp.ae_eq_comp hfg] with x hx hx'
    rw [hx]
    simp only [Function.comp] at hx'
    rw [hx', invFourier_reflect]
  have h2 := hT.ae_eq _ _ hg' h1
  filter_upwards [coeFn_reflectOp σ (T (reflectOp p σ f)), hqmp.ae_eq_comp h2] with x hx hx'
  simp only [ContinuousLinearMap.comp_apply]
  rw [hx]
  simp only [Function.comp] at hx'
  rw [hx', invFourier_reflect]
  simp only [reflect_reflect]

/-- The projections to the `2^d` orthants (blueprint Section 3). -/
theorem exists_signProjection [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) (σ : Fin d → Bool) :
    ∃ P : LpSpace d p →L[ℂ] LpSpace d p, HasSymbol P (stepSymbol (signIndicator σ)) := by
  classical
  obtain ⟨P, hP⟩ := exists_orthantProjection d hp hp'
  refine ⟨_, (hasSymbol_reflect hP σ).congr (measurable_stepSymbol _) ⟨1, fun ξ => ?_⟩ ?_⟩
  · simp only [stepSymbol, signIndicator]
    split_ifs <;> simp
  · filter_upwards [ae_forall_ne_zero] with ξ hξ
    simp only [stepSymbol, signIndicator, Set.indicator, Set.mem_ofPred_eq]
    refine if_congr (forall_congr' fun i => ?_) rfl rfl
    simp only [reflect, floorVec, Int.floor_nonneg]
    by_cases h : σ i
    · simp only [h, ite_true, iff_true]
      exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' (hξ i).symm⟩
    · simp only [h, ite_false, Bool.false_eq_true, iff_false, not_le, Left.neg_pos_iff]


private lemma blockSymbol_apply (n : Fin d → ℤ) (ξ : Fin d → ℝ) :
    blockSymbol n ξ =
      if ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1) then 1 else 0 := by
  simp only [blockSymbol, Set.indicator, Set.mem_ofPred_eq]

private lemma eq_of_mem_blocks {m n : Fin d → ℤ} {ξ : Fin d → ℝ}
    (hm : ∀ j, (2 : ℝ) ^ m j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (m j + 1))
    (hn : ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1)) : m = n := by
  funext j
  have h1 : (2 : ℝ) ^ m j < (2 : ℝ) ^ (n j + 1) := (hm j).1.trans_le (hn j).2
  have h2 : (2 : ℝ) ^ n j < (2 : ℝ) ^ (m j + 1) := (hn j).1.trans_le (hm j).2
  rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at h1 h2
  omega

private lemma blockSymbol_eq_ite {n₀ : Fin d → ℤ} {ξ : Fin d → ℝ}
    (h : ∀ j, (2 : ℝ) ^ n₀ j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n₀ j + 1)) (m : Fin d → ℤ) :
    blockSymbol m ξ = if m = n₀ then 1 else 0 := by
  by_cases hm : m = n₀
  · subst hm
    simp only [blockSymbol_apply, h, and_self, implies_true, eq_self, ite_true]
  · have h2 : ¬ ∀ j, (2 : ℝ) ^ m j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (m j + 1) :=
      fun h' => hm (eq_of_mem_blocks h' h)
    simp only [blockSymbol_apply, hm, h2, ite_false]

private lemma norm_sum_coeff_blockSymbol_le (c : (Fin d → ℤ) → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (s : Finset (Fin d → ℤ)) (ξ : Fin d → ℝ) : ‖∑ n ∈ s, c n * blockSymbol n ξ‖ ≤ 1 := by
  by_cases h : ∃ n₀ : Fin d → ℤ, ∀ j, (2 : ℝ) ^ n₀ j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n₀ j + 1)
  · obtain ⟨n₀, hn₀⟩ := h
    simp only [blockSymbol_eq_ite hn₀, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs
    · exact hc n₀
    · simp
  · have hn : ∀ n : Fin d → ℤ, ¬ ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1) :=
      fun n hn => h ⟨n, hn⟩
    simp only [blockSymbol_apply, hn, ite_false, mul_zero, Finset.sum_const_zero, norm_zero,
      zero_le_one]

private lemma norm_le_of_enorm_le {E : Type*} [NormedAddCommGroup E] {F : Type*}
    [NormedAddCommGroup F] {x : E} {y : F} {K : ℝ≥0} (h : ‖x‖ₑ ≤ K * ‖y‖ₑ) :
    ‖x‖ ≤ K * ‖y‖ := by
  have := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) h
  simpa [ENNReal.toReal_mul] using this

private lemma eLpNorm_maximalSum_const [Fact (1 ≤ p)] (c : (Fin d → ℤ) → ℂ)
    (u : (Fin d → ℤ) → LpSpace d p) :
    eLpNorm (maximalSum (fun _ : ℕ => c) u) p volume = ‖(∑' n, c n • u n : LpSpace d p)‖ₑ := by
  have : maximalSum (fun _ : ℕ => c) u = fun x => ‖(∑' n, c n • u n : LpSpace d p) x‖ₑ := by
    funext x
    simp only [maximalSum, ciSup_const]
  rw [this, eLpNorm_eNorm, Lp.eNorm_def]
  exact Lp.aestronglyMeasurable _

/-- Bounded multipliers that are constant on the dyadic rectangles. The bound is uniform
(tex:221-232 via Theorem T1; blueprint Section 3). -/
theorem exists_hasSymbol_of_blocks (d : ℕ) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, HasSymbol (T n) (blockSymbol n)) →
      ∀ c : (Fin d → ℤ) → ℂ, (∀ n, ‖c n‖ ≤ 1) → ∀ m : (Fin d → ℝ) → ℂ, Measurable m →
        (∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B) → (∀ n, ∀ᵐ ξ, ξ ∈ dyadicRectangle n → m ξ = c n) →
        ∃ R : LpSpace d p →L[ℂ] LpSpace d p, HasSymbol R m ∧
          (∀ f, HasSum (fun n => c n • T n f) (R f)) ∧ ∀ f, ‖R f‖ ≤ C * ‖f‖ := by
  obtain ⟨C1, hC1⟩ := maximalSum_sharpBlock_equiv d hp hp'
  obtain ⟨C0, hC0nn, hC0⟩ := FourierHaarMultipliers.norm_tsum_smul_haarL_le d hp hp'
  refine ⟨C1 * C0.toNNReal, fun T hT c hc m hm hb hmc => ?_⟩
  obtain ⟨hsum, hmax⟩ := hC1 T hT (fun _ => c) fun _ n => hc n
  have hS : ∀ f, HasSum (fun n => c n • T n f) (∑' n, c n • T n f) := fun f =>
    (hsum 0 f).hasSum
  have hbound : ∀ f : LpSpace d p, ‖(∑' n, c n • T n f : LpSpace d p)‖ ≤
      ((C1 * C0.toNNReal : ℝ≥0) : ℝ) * ‖f‖ := by
    intro f
    have hH : ∀ g : LpSpace d p, eLpNorm (maximalSum (fun _ : ℕ => c)
        fun n => haarBlock n g) p volume ≤ (C0.toNNReal : ℝ≥0∞) * eLpNorm g p volume := by
      intro g
      rw [eLpNorm_maximalSum_const]
      simp only [FourierHaarMultipliers.haarBlock_eq_haarL hp hp']
      rw [← Lp.eNorm_def g]
      have := (hC0 c hc g).2
      rw [← ofReal_norm, ← ofReal_norm]
      calc ENNReal.ofReal ‖(∑' n, c n • haarL p n g : LpSpace d p)‖
          ≤ ENNReal.ofReal (C0 * ‖g‖) := ENNReal.ofReal_le_ofReal this
        _ = _ := by
          rw [ENNReal.ofReal_mul hC0nn]
          rfl
    have h := ((hmax (C0.toNNReal : ℝ≥0∞)).1 hH f)
    rw [eLpNorm_maximalSum_const, ← Lp.eNorm_def f] at h
    refine norm_le_of_enorm_le ?_
    refine h.trans (le_of_eq ?_)
    push_cast
    ring
  -- the operator
  let Rl : LpSpace d p →ₗ[ℂ] LpSpace d p :=
    { toFun := fun f => ∑' n, c n • T n f
      map_add' := fun f g => by
        refine ((hS (f + g)).unique ?_)
        have := (hS f).add (hS g)
        simpa only [map_add, smul_add] using this
      map_smul' := fun a f => by
        refine ((hS (a • f)).unique ?_)
        have := (hS f).const_smul a
        simpa only [map_smul, smul_comm (c _) a, RingHom.id_apply] using this }
  let R : LpSpace d p →L[ℂ] LpSpace d p := Rl.mkContinuous _ hbound
  have hR : ∀ f, R f = ∑' n, c n • T n f := fun f => rfl
  refine ⟨R, ?_, fun f => by rw [hR f]; exact hS f, fun f => hbound f⟩
  refine HasSymbol.of_hasSum hp' (T := fun n => c n • T n) (Q := R)
    (m := fun n ξ => c n * blockSymbol n ξ) (mQ := m)
    (fun n => (hT n).const_smul (c n)) (fun f => by rw [hR f]; exact hS f) hm hb
    (C := 1) (norm_sum_coeff_blockSymbol_le c hc) ?_
  have hall : ∀ᵐ ξ : Fin d → ℝ, ∀ n, ξ ∈ dyadicRectangle n → m ξ = c n := ae_all_iff.2 hmc
  filter_upwards [hall, ae_forall_ne_zero] with ξ hξ hne
  have hN : ∀ j, ∃ k : ℤ, |ξ j| ∈ Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := fun j =>
    exists_mem_Ioc_zpow (abs_pos.2 (hne j)) (by norm_num)
  choose N hN using hN
  have hmem : ∀ j, (2 : ℝ) ^ N j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (N j + 1) := fun j => hN j
  have hmN : m ξ = c N := hξ N hmem
  have := hasSum_ite_eq (α := ℂ) N (c N)
  convert this using 1
  funext n
  rw [blockSymbol_eq_ite hmem n]
  by_cases hn : n = N
  · simp only [hn, ite_true, mul_one]
  · simp only [hn, ite_false, mul_zero]

end FourierHaarMultipliers
