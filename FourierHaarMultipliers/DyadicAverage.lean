-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.DyadicIntervalAPI
public import FourierHaarMultipliers.MaximalFunctionENNReal
public import FourierHaarMultipliers.Frozen.HaarDifference
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Tactic.Positivity

/-!
# Dyadic averages `E_n` and differences `D_n` (groundwork for Section 3)

Source: tex:285-289, display (r15). The frozen `haarAverage` and `haarDifference` are the
scalar case `H = ℂ` of the `H`-valued `dyadicAverage` and `dyadicDifference` defined here, and
`eDyadicAverage` is the `ℝ≥0∞`-valued version. Everything rests on the description
`y ∈ I_n(x) ↔ ⌊2^n y⌋ = ⌊2^n x⌋`: functions constant on generation-`n` intervals factor
through the floor, a measurable map to the discrete space `ℤ`; the symmetric kernel
`1_{I_n(x)}(t) = 1_{I_n(t)}(x)` gives self-adjointness by Tonelli/Fubini; and
`I_{n-1}(x) = I_n(x) ⊔ I_n(x')` gives the tower property and the two-halves identities.
No Phase 3 statement is frozen here.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

/-- Dyadic average of an `ℝ≥0∞`-valued function. -/
noncomputable def eDyadicAverage (n : ℤ) (φ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ t in dyadicInterval n x, φ t

private lemma dyadicLeft_mem (n : ℤ) (x : ℝ) : dyadicLeft n x ∈ dyadicInterval n x := by
  rw [dyadicInterval_eq]
  exact Set.left_mem_Ico.mpr (lt_add_of_pos_right _ (zpow_pos (by norm_num) _))

private lemma eq_comp_floor {α : Type*} {n : ℤ} {f : ℝ → α}
    (h : ∀ x, ∀ y ∈ dyadicInterval n x, f y = f x) :
    f = (fun k : ℤ => f ((2 : ℝ) ^ (-n) * k)) ∘ (fun x : ℝ => ⌊(2 : ℝ) ^ n * x⌋) := by
  funext x
  have := h x (dyadicLeft n x) (dyadicLeft_mem n x)
  rw [dyadicLeft_eq] at this
  exact this.symm

private lemma measurable_floor_mul (n : ℤ) : Measurable (fun x : ℝ => ⌊(2 : ℝ) ^ n * x⌋) :=
  Int.measurable_floor.comp (measurable_id.const_mul _)

private lemma measurable_of_const_on {α : Type*} [MeasurableSpace α] {n : ℤ} {f : ℝ → α}
    (h : ∀ x, ∀ y ∈ dyadicInterval n x, f y = f x) : Measurable f := by
  rw [eq_comp_floor h]
  exact Measurable.of_discrete.comp (measurable_floor_mul n)

private lemma eDyadicAverage_const_on (n : ℤ) (φ : ℝ → ℝ≥0∞) :
    ∀ x, ∀ y ∈ dyadicInterval n x, eDyadicAverage n φ y = eDyadicAverage n φ x := by
  intro x y hy
  unfold eDyadicAverage
  rw [dyadicInterval_eq_of_mem hy]

/-- `E_n φ` is measurable: it is constant on the generation-`n` dyadic intervals (tex:285-289). -/
theorem measurable_eDyadicAverage (n : ℤ) (φ : ℝ → ℝ≥0∞) : Measurable (eDyadicAverage n φ) :=
  measurable_of_const_on (eDyadicAverage_const_on n φ)

/-- `E_n φ` is constant on `I_n(x)` (tex:285-289). -/
theorem eDyadicAverage_eq_of_mem {n : ℤ} {x y : ℝ} (h : y ∈ dyadicInterval n x)
    (φ : ℝ → ℝ≥0∞) : eDyadicAverage n φ y = eDyadicAverage n φ x :=
  eDyadicAverage_const_on n φ x y h

private lemma ofReal_zpow_mul_volume (n : ℤ) (x : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ n) * volume (dyadicInterval n x) = 1 := by
  rw [volume_dyadicInterval, ← ENNReal.ofReal_mul (by positivity), zpow_neg,
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- The set `{(x, t) | t ∈ I_n(x)}`. -/
private def cellSet (n : ℤ) : Set (ℝ × ℝ) :=
  {z | ⌊(2 : ℝ) ^ n * z.2⌋ = ⌊(2 : ℝ) ^ n * z.1⌋}

private lemma measurableSet_cellSet (n : ℤ) : MeasurableSet (cellSet n) :=
  measurableSet_eq_fun ((measurable_floor_mul n).comp measurable_snd)
    ((measurable_floor_mul n).comp measurable_fst)

private lemma mem_cellSet_iff {n : ℤ} {x t : ℝ} : (x, t) ∈ cellSet n ↔ t ∈ dyadicInterval n x :=
  mem_dyadicInterval_iff_floor_eq.symm

private lemma mem_cellSet_iff' {n : ℤ} {x t : ℝ} : (x, t) ∈ cellSet n ↔ x ∈ dyadicInterval n t := by
  rw [mem_cellSet_iff, mem_dyadicInterval_iff_floor_eq, mem_dyadicInterval_iff_floor_eq]
  exact eq_comm

/-- The kernel of the dyadic average, tensored with `φ ⊗ ψ`. -/
private noncomputable def eKern (n : ℤ) (φ ψ : ℝ → ℝ≥0∞) : ℝ × ℝ → ℝ≥0∞ :=
  (cellSet n).indicator (fun z => ENNReal.ofReal ((2 : ℝ) ^ n) * (φ z.2 * ψ z.1))

private lemma lintegral_eKern_right {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ) (ψ : ℝ → ℝ≥0∞)
    (n : ℤ) (x : ℝ) : ∫⁻ t, eKern n φ ψ (x, t) = eDyadicAverage n φ x * ψ x := by
  have h1 : (fun t => eKern n φ ψ (x, t)) =
      (dyadicInterval n x).indicator (fun t => ENNReal.ofReal ((2 : ℝ) ^ n) * (φ t * ψ x)) := by
    funext t
    unfold eKern
    by_cases ht : t ∈ dyadicInterval n x
    · rw [Set.indicator_of_mem (mem_cellSet_iff.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (fun h => ht (mem_cellSet_iff.mp h)),
        Set.indicator_of_notMem ht]
  rw [h1, lintegral_indicator (measurableSet_dyadicInterval n x),
    lintegral_const_mul'' _ (hφ.mul_const _).restrict,
    lintegral_mul_const'' _ hφ.restrict, eDyadicAverage, mul_assoc]

private lemma lintegral_eKern_left (φ : ℝ → ℝ≥0∞) {ψ : ℝ → ℝ≥0∞} (hψ : AEMeasurable ψ)
    (n : ℤ) (t : ℝ) : ∫⁻ x, eKern n φ ψ (x, t) = φ t * eDyadicAverage n ψ t := by
  have h1 : (fun x => eKern n φ ψ (x, t)) =
      (dyadicInterval n t).indicator (fun x => ENNReal.ofReal ((2 : ℝ) ^ n) * (φ t * ψ x)) := by
    funext x
    unfold eKern
    by_cases ht : x ∈ dyadicInterval n t
    · rw [Set.indicator_of_mem (mem_cellSet_iff'.mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (fun h => ht (mem_cellSet_iff'.mp h)),
        Set.indicator_of_notMem ht]
  rw [h1, lintegral_indicator (measurableSet_dyadicInterval n t),
    lintegral_const_mul'' _ (hψ.const_mul _).restrict, lintegral_const_mul'' _ hψ.restrict,
    eDyadicAverage]
  ring

private lemma aemeasurable_eKern {φ ψ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ) (hψ : AEMeasurable ψ)
    (n : ℤ) : AEMeasurable (eKern n φ ψ) (volume.prod volume) := by
  unfold eKern
  exact (((hφ.comp_snd).mul hψ.comp_fst).const_mul _).indicator (measurableSet_cellSet n)

/-- `E_n` is self-adjoint for `ℝ≥0∞`-valued functions (Tonelli with the symmetric kernel
`1_{I_n(x)}(t) = 1_{I_n(t)}(x)`; tex:285-289). -/
theorem lintegral_eDyadicAverage_mul {φ ψ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ) (hψ : AEMeasurable ψ)
    (n : ℤ) : ∫⁻ x, eDyadicAverage n φ x * ψ x = ∫⁻ x, φ x * eDyadicAverage n ψ x := by
  calc ∫⁻ x, eDyadicAverage n φ x * ψ x = ∫⁻ x, ∫⁻ t, eKern n φ ψ (x, t) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_eKern_right hφ]
    _ = ∫⁻ t, ∫⁻ x, eKern n φ ψ (x, t) :=
        lintegral_lintegral_swap (aemeasurable_eKern hφ hψ n)
    _ = ∫⁻ x, φ x * eDyadicAverage n ψ x := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_eKern_left _ hψ]

private lemma eDyadicAverage_one (n : ℤ) (x : ℝ) : eDyadicAverage n (fun _ => 1) x = 1 := by
  rw [eDyadicAverage, setLIntegral_const, one_mul, ofReal_zpow_mul_volume]

/-- `E_n` preserves the integral of `ℝ≥0∞`-valued functions (tex:285-289). -/
theorem lintegral_eDyadicAverage {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ) (n : ℤ) :
    ∫⁻ x, eDyadicAverage n φ x = ∫⁻ x, φ x := by
  have := lintegral_eDyadicAverage_mul hφ (aemeasurable_const (b := (1 : ℝ≥0∞))) n
  simpa only [mul_one, eDyadicAverage_one] using this

/-- `E_n (φ ψ) = ψ E_n φ` when `ψ` is constant on generation-`n` intervals (tex:285-289). -/
theorem eDyadicAverage_mul_of_const {n : ℤ} {φ ψ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ)
    (hψ : ∀ x, ∀ y ∈ dyadicInterval n x, ψ y = ψ x) (x : ℝ) :
    eDyadicAverage n (fun y => φ y * ψ y) x = eDyadicAverage n φ x * ψ x := by
  unfold eDyadicAverage
  rw [setLIntegral_congr_fun (measurableSet_dyadicInterval n x)
      (g := fun t => φ t * ψ x) (fun t ht => by rw [hψ x t ht]),
    lintegral_mul_const'' _ hφ.restrict, mul_assoc]

/-- Jensen: `(E_n φ)^p ≤ E_n (φ^p)` for `p ≥ 1` (tex:285-289). -/
theorem eDyadicAverage_rpow_le {p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ) (n : ℤ)
    (x : ℝ) : eDyadicAverage n φ x ^ p ≤ eDyadicAverage n (fun y => φ y ^ p) x := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [ENNReal.rpow_one]
    exact le_rfl
  set μ : Measure ℝ := ENNReal.ofReal ((2 : ℝ) ^ n) • volume.restrict (dyadicInterval n x)
    with hμ
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [hμ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ofReal_zpow_mul_volume]⟩
  have hint : ∀ f : ℝ → ℝ≥0∞, ∫⁻ t, f t ∂μ =
      ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ t in dyadicInterval n x, f t := fun f => by
    rw [hμ, lintegral_smul_measure, smul_eq_mul]
  have hφμ : AEMeasurable φ μ := hφ.restrict.smul_measure _
  have hq := Real.HolderConjugate.conjExponent hp1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq hφμ (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have h2 : eDyadicAverage n φ x ≤ (eDyadicAverage n (fun y => φ y ^ p) x) ^ (1 / p) := by
    rw [eDyadicAverage, ← hint, eDyadicAverage, ← hint]
    simpa using h
  calc eDyadicAverage n φ x ^ p ≤ ((eDyadicAverage n (fun y => φ y ^ p) x) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h2 (by linarith)
    _ = _ := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]

/-- `E_n φ ≤ 2 M φ`: enlarge `[a, b)` to `(a - (b - a), b)` (tex:381-385). -/
theorem eDyadicAverage_le_eMaximalFunction (n : ℤ) (φ : ℝ → ℝ≥0∞) (x : ℝ) :
    eDyadicAverage n φ x ≤ 2 * eMaximalFunction 1 φ x := by
  have hh : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  have hLx := dyadicLeft_le n x
  have hx2 := lt_dyadicLeft_add n x
  set L := dyadicLeft n x
  set h := (2 : ℝ) ^ (-n) with hhdef
  have hM : ((ENNReal.ofReal ((L + h) - (L - h)))⁻¹ *
      ∫⁻ t in Set.Ioo (L - h) (L + h), φ t ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤
        eMaximalFunction 1 φ x :=
    le_iSup_of_le (L - h) <| le_iSup_of_le (L + h) <|
      le_iSup_of_le (by linarith) <| le_iSup_of_le (by linarith) le_rfl
  simp only [ENNReal.rpow_one, div_one] at hM
  have hsub : dyadicInterval n x ⊆ Set.Ioo (L - h) (L + h) := by
    intro t ht
    rw [dyadicInterval_eq, Set.mem_Ico] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : ENNReal.ofReal ((2 : ℝ) ^ n) = 2 * (ENNReal.ofReal ((L + h) - (L - h)))⁻¹ := by
    have h1 : (L + h) - (L - h) = 2 * h := by ring
    have h2 : (2 : ℝ) ^ n = 2 * (2 * h)⁻¹ := by
      rw [hhdef, zpow_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul, inv_inv]
    rw [h1, ← ENNReal.ofReal_inv_of_pos (by positivity), h2,
      ENNReal.ofReal_mul (by norm_num)]
    simp
  calc eDyadicAverage n φ x
      ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ t in Set.Ioo (L - h) (L + h), φ t := by
        unfold eDyadicAverage
        exact mul_le_mul_right (lintegral_mono_set hsub) _
    _ = 2 * ((ENNReal.ofReal ((L + h) - (L - h)))⁻¹ *
          ∫⁻ t in Set.Ioo (L - h) (L + h), φ t) := by rw [hc, mul_assoc]
    _ ≤ 2 * eMaximalFunction 1 φ x := by
        refine mul_le_mul_right (le_trans ?_ hM) _
        exact le_rfl

private lemma lintegral_eDyadicAverage_rpow_le {p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ≥0∞}
    (hφ : AEMeasurable φ) (n : ℤ) :
    ∫⁻ x, eDyadicAverage n φ x ^ p ≤ ∫⁻ x, φ x ^ p :=
  calc ∫⁻ x, eDyadicAverage n φ x ^ p
      ≤ ∫⁻ x, eDyadicAverage n (fun y => φ y ^ p) x :=
        lintegral_mono fun x => eDyadicAverage_rpow_le hp hφ n x
    _ = ∫⁻ x, φ x ^ p := lintegral_eDyadicAverage (hφ.pow_const p) n

private lemma setLIntegral_eDyadicAverage_of_le {m n : ℤ} (hmn : m ≤ n) {φ : ℝ → ℝ≥0∞}
    (hφ : AEMeasurable φ) (x : ℝ) :
    ∫⁻ t in dyadicInterval m x, eDyadicAverage n φ t = ∫⁻ t in dyadicInterval m x, φ t := by
  set s := dyadicInterval m x with hsdef
  have hs : MeasurableSet s := measurableSet_dyadicInterval m x
  have hψ : ∀ y, ∀ z ∈ dyadicInterval n y,
      s.indicator (fun _ => (1 : ℝ≥0∞)) z = s.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y z hz
    have hz' : z ∈ dyadicInterval m y := dyadicInterval_subset_of_le hmn y hz
    have hiff : z ∈ s ↔ y ∈ s := by
      rw [hsdef, mem_dyadicInterval_iff_floor_eq, mem_dyadicInterval_iff_floor_eq]
      rw [mem_dyadicInterval_iff_floor_eq] at hz'
      rw [hz']
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (fun h => hy (hiff.mp h)), Set.indicator_of_notMem hy]
  have key := lintegral_eDyadicAverage_mul hφ
    (aemeasurable_const.indicator hs : AEMeasurable (s.indicator fun _ => (1 : ℝ≥0∞))) n
  have e1 : ∀ f : ℝ → ℝ≥0∞,
      ∫⁻ t in s, f t = ∫⁻ t, f t * s.indicator (fun _ => (1 : ℝ≥0∞)) t := by
    intro f
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, mul_one]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
  have e2 : eDyadicAverage n (s.indicator fun _ => (1 : ℝ≥0∞)) =
      s.indicator fun _ => (1 : ℝ≥0∞) := by
    funext y
    have := eDyadicAverage_mul_of_const (n := n) (φ := fun _ => (1 : ℝ≥0∞))
      aemeasurable_const hψ y
    simpa only [one_mul, eDyadicAverage_one] using this
  rw [e1 (eDyadicAverage n φ), key, e2, ← e1]

section DyadicAverage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Dyadic average `E_n G` of a vector-valued function; `haarAverage` is the case `H = ℂ`. -/
noncomputable def dyadicAverage (n : ℤ) (G : ℝ → H) (x : ℝ) : H :=
  (2 : ℝ) ^ n • ∫ t in dyadicInterval n x, G t

/-- Dyadic difference `D_n G = E_n G - E_{n-1} G`; `haarDifference` is the case `H = ℂ`. -/
noncomputable def dyadicDifference (n : ℤ) (G : ℝ → H) (x : ℝ) : H :=
  dyadicAverage n G x - dyadicAverage (n - 1) G x

/-- The frozen `haarAverage` is `dyadicAverage` for `H = ℂ` (tex:285-289). -/
theorem haarAverage_eq_dyadicAverage (n : ℤ) (f : ℝ → ℂ) (x : ℝ) :
    haarAverage n f x = dyadicAverage n f x := rfl

/-- The frozen `haarDifference` is `dyadicDifference` for `H = ℂ` (tex:285-289). -/
theorem haarDifference_eq_dyadicDifference (n : ℤ) (f : ℝ → ℂ) (x : ℝ) :
    haarDifference n f x = dyadicDifference n f x := rfl

omit [CompleteSpace H] in
/-- `E_n G` is constant on `I_n(x)` (tex:285-289). -/
theorem dyadicAverage_eq_of_mem {n : ℤ} {x y : ℝ} (h : y ∈ dyadicInterval n x) (G : ℝ → H) :
    dyadicAverage n G y = dyadicAverage n G x := by
  unfold dyadicAverage
  rw [dyadicInterval_eq_of_mem h]

omit [CompleteSpace H] in
/-- `E_n G` is strongly measurable: it factors through `⌊2^n x⌋ ∈ ℤ` (tex:285-289). -/
theorem stronglyMeasurable_dyadicAverage (n : ℤ) (G : ℝ → H) :
    StronglyMeasurable (dyadicAverage n G) := by
  have h := eq_comp_floor (n := n) (f := dyadicAverage n G)
    (fun x y hy => dyadicAverage_eq_of_mem hy G)
  rw [h]
  exact StronglyMeasurable.of_discrete.comp_measurable (measurable_floor_mul n)

omit [CompleteSpace H] in
/-- `‖E_n G‖ ≤ E_n ‖G‖` pointwise (tex:285-289). -/
theorem enorm_dyadicAverage_le (n : ℤ) (G : ℝ → H) (x : ℝ) :
    ‖dyadicAverage n G x‖ₑ ≤ eDyadicAverage n (fun t => ‖G t‖ₑ) x := by
  unfold dyadicAverage eDyadicAverage
  rw [eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]
  exact mul_le_mul_right (MeasureTheory.eNorm_integral_le_lintegral_eNorm _) _

omit [CompleteSpace H] in
/-- `E_n` is a contraction on `L^p`, `p ≥ 1` (tex:285-289). -/
theorem lintegral_enorm_dyadicAverage_rpow_le {p : ℝ} (hp : 1 ≤ p) {G : ℝ → H}
    (hG : AEStronglyMeasurable G) (n : ℤ) :
    ∫⁻ x, ‖dyadicAverage n G x‖ₑ ^ p ≤ ∫⁻ x, ‖G x‖ₑ ^ p :=
  calc ∫⁻ x, ‖dyadicAverage n G x‖ₑ ^ p
      ≤ ∫⁻ x, eDyadicAverage n (fun t => ‖G t‖ₑ) x ^ p :=
        lintegral_mono fun x =>
          ENNReal.rpow_le_rpow (enorm_dyadicAverage_le n G x) (by linarith)
    _ ≤ ∫⁻ x, ‖G x‖ₑ ^ p := lintegral_eDyadicAverage_rpow_le hp hG.eNorm n

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- `L^p` functions with `p ≥ 1` are locally integrable. -/
theorem locallyIntegrable_of_lintegral_rpow {p : ℝ} (hp : 1 ≤ p) {G : ℝ → H}
    (hG : AEStronglyMeasurable G) (hGp : ∫⁻ x, ‖G x‖ₑ ^ p ≠ ⊤) : LocallyIntegrable G := by
  have hp0 : 0 < p := by linarith
  have hmem : MemLp G (ENNReal.ofReal p) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hG, ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hGp
  exact hmem.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma integrableOn_dyadicInterval {G : ℝ → H} (hG : LocallyIntegrable G) (m : ℤ)
    (x : ℝ) : IntegrableOn G (dyadicInterval m x) := by
  have h := hG.integrableOn_isCompact
    (isCompact_Icc (a := dyadicLeft m x) (b := dyadicLeft m x + (2 : ℝ) ^ (-m)))
  exact h.mono_set (by rw [dyadicInterval_eq]; exact Set.Ico_subset_Icc_self)

private lemma measureReal_dyadicInterval (m : ℤ) (x : ℝ) :
    volume.real (dyadicInterval m x) = (2 : ℝ) ^ (-m) := by
  rw [measureReal_def, volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity)]

private lemma smul_setIntegral_dyadic_const (m : ℤ) (x : ℝ) (c : H) :
    (2 : ℝ) ^ m • ∫ _ in dyadicInterval m x, c = c := by
  rw [setIntegral_const, measureReal_dyadicInterval, smul_smul, zpow_neg,
    mul_inv_cancel₀ (by positivity), one_smul]

private lemma setIntegral_dyadic_const_smul (m : ℤ) (x : ℝ) (v : H) :
    ∫ _ in dyadicInterval m x, ((2 : ℝ) ^ m • v) = v := by
  rw [setIntegral_const, measureReal_dyadicInterval, smul_smul, zpow_neg,
    inv_mul_cancel₀ (by positivity), one_smul]

omit [CompleteSpace H] in
private lemma integrableOn_dyadicAverage {G : ℝ → H} (hG : LocallyIntegrable G) (m n : ℤ)
    (x : ℝ) : IntegrableOn (dyadicAverage n G) (dyadicInterval m x) := by
  rcases le_or_gt m n with hmn | hnm
  · refine ⟨(stronglyMeasurable_dyadicAverage n G).aestronglyMeasurable, ?_⟩
    have h1 := integrableOn_dyadicInterval hG m x
    have h2 : ∫⁻ t in dyadicInterval m x, ‖dyadicAverage n G t‖ₑ ≤
        ∫⁻ t in dyadicInterval m x, ‖G t‖ₑ :=
      calc ∫⁻ t in dyadicInterval m x, ‖dyadicAverage n G t‖ₑ
          ≤ ∫⁻ t in dyadicInterval m x, eDyadicAverage n (fun t => ‖G t‖ₑ) t :=
            lintegral_mono fun t => enorm_dyadicAverage_le n G t
        _ = _ := setLIntegral_eDyadicAverage_of_le hmn hG.aestronglyMeasurable.eNorm x
    exact lt_of_le_of_lt h2 h1.2
  · have hconst : IntegrableOn (fun _ => dyadicAverage n G x) (dyadicInterval m x) :=
      integrableOn_const (by rw [volume_dyadicInterval]; exact ENNReal.ofReal_ne_top)
    exact hconst.congr_fun
      (fun t ht => (dyadicAverage_eq_of_mem (dyadicInterval_subset_of_le hnm.le x ht) G).symm)
      (measurableSet_dyadicInterval m x)

private lemma floor_half (m : ℤ) (t : ℝ) :
    ⌊(2 : ℝ) ^ m * t⌋ = ⌊(2 : ℝ) ^ (m + 1) * t⌋ / 2 := by
  have h : (2 : ℝ) ^ m * t = ((2 : ℝ) ^ (m + 1) * t) / ((2 : ℤ) : ℝ) := by
    rw [Int.cast_ofNat, zpow_add_one₀ (by norm_num)]
    field_simp
  rw [h, Int.floor_div_cast_of_nonneg (by norm_num)]

private lemma exists_sibling (m : ℤ) (x : ℝ) :
    ∃ x' : ℝ, Disjoint (dyadicInterval (m + 1) x) (dyadicInterval (m + 1) x') ∧
      dyadicInterval m x = dyadicInterval (m + 1) x ∪ dyadicInterval (m + 1) x' := by
  have hk' : ∀ k' : ℤ, ⌊(2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (-(m + 1)) * (k' : ℝ))⌋ = k' := by
    intro k'
    rw [← mul_assoc, zpow_neg, mul_inv_cancel₀ (by positivity), one_mul, Int.floor_intCast]
  refine ⟨(2 : ℝ) ^ (-(m + 1)) * ((4 * (⌊(2 : ℝ) ^ (m + 1) * x⌋ / 2) + 1 -
    ⌊(2 : ℝ) ^ (m + 1) * x⌋ : ℤ) : ℝ), ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro y h1 h2
    rw [mem_dyadicInterval_iff_floor_eq] at h1 h2
    rw [hk'] at h2
    omega
  · ext y
    rw [Set.mem_union, mem_dyadicInterval_iff_floor_eq, mem_dyadicInterval_iff_floor_eq,
      mem_dyadicInterval_iff_floor_eq, hk', floor_half m y, floor_half m x]
    omega

omit [CompleteSpace H] in
private lemma dyadicDifference_succ (m : ℤ) (G : ℝ → H) (x : ℝ) :
    dyadicDifference (m + 1) G x = dyadicAverage (m + 1) G x - dyadicAverage m G x := by
  unfold dyadicDifference
  rw [add_sub_cancel_right]

omit [CompleteSpace H] in
private lemma dyadicAverage_add_sibling {G : ℝ → H} (hG : LocallyIntegrable G) (m : ℤ)
    {x x' : ℝ} (hd : Disjoint (dyadicInterval (m + 1) x) (dyadicInterval (m + 1) x'))
    (hu : dyadicInterval m x = dyadicInterval (m + 1) x ∪ dyadicInterval (m + 1) x') :
    dyadicAverage (m + 1) G x + dyadicAverage (m + 1) G x' =
      dyadicAverage m G x + dyadicAverage m G x := by
  have hint := integrableOn_dyadicInterval hG m x
  rw [hu] at hint
  have h2' : (2 : ℝ) ^ m + (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) := by
    rw [zpow_add_one₀ (by norm_num)]
    ring
  unfold dyadicAverage
  rw [hu, setIntegral_union hd (measurableSet_dyadicInterval _ _)
    (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right),
    ← add_smul, h2', smul_add]

omit [CompleteSpace H] in
private lemma dyadicAverage_sibling {G : ℝ → H} (hG : LocallyIntegrable G) (m : ℤ)
    {x x' : ℝ} (hd : Disjoint (dyadicInterval (m + 1) x) (dyadicInterval (m + 1) x'))
    (hu : dyadicInterval m x = dyadicInterval (m + 1) x ∪ dyadicInterval (m + 1) x') :
    dyadicAverage (m + 1) G x' =
      dyadicAverage m G x - dyadicDifference (m + 1) G x := by
  have h := dyadicAverage_add_sibling hG m hd hu
  rw [dyadicDifference_succ]
  calc dyadicAverage (m + 1) G x'
      = (dyadicAverage (m + 1) G x + dyadicAverage (m + 1) G x') - dyadicAverage (m + 1) G x := by
        abel
    _ = _ := by rw [h]; abel

private lemma setIntegral_dyadicAverage_of_le {G : ℝ → H} (hG : LocallyIntegrable G) :
    ∀ (k : ℕ) (m n : ℤ), m + k = n → ∀ x : ℝ,
      ∫ t in dyadicInterval m x, dyadicAverage n G t = ∫ t in dyadicInterval m x, G t := by
  intro k
  induction k with
  | zero =>
    intro m n h x
    have hn : n = m := by simpa using h.symm
    subst hn
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval n x)
      (g := fun _ => dyadicAverage n G x) (fun t ht => dyadicAverage_eq_of_mem ht G)]
    exact setIntegral_dyadic_const_smul n x _
  | succ k ih =>
    intro m n h x
    obtain ⟨x', hd, hu⟩ := exists_sibling m x
    rw [hu, setIntegral_union hd (measurableSet_dyadicInterval _ _)
      (integrableOn_dyadicAverage hG _ n x) (integrableOn_dyadicAverage hG _ n x'),
      setIntegral_union hd (measurableSet_dyadicInterval _ _)
      (integrableOn_dyadicInterval hG _ x) (integrableOn_dyadicInterval hG _ x'),
      ih (m + 1) n (by push_cast at h ⊢; omega) x, ih (m + 1) n (by push_cast at h ⊢; omega) x']

/-- Tower property `E_m E_n G = E_{min m n} G` (tex:285-289). -/
theorem dyadicAverage_dyadicAverage {G : ℝ → H} (hG : LocallyIntegrable G) (m n : ℤ) (x : ℝ) :
    dyadicAverage m (dyadicAverage n G) x = dyadicAverage (min m n) G x := by
  rcases le_total m n with h | h
  · rw [min_eq_left h]
    change (2 : ℝ) ^ m • ∫ t in dyadicInterval m x, dyadicAverage n G t = _
    rw [setIntegral_dyadicAverage_of_le hG (n - m).toNat m n (by omega) x]
    rfl
  · rw [min_eq_right h]
    change (2 : ℝ) ^ m • ∫ t in dyadicInterval m x, dyadicAverage n G t = _
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval m x)
      (g := fun _ => dyadicAverage n G x)
      (fun t ht => dyadicAverage_eq_of_mem (dyadicInterval_subset_of_le h x ht) G)]
    exact smul_setIntegral_dyadic_const m x _

omit [CompleteSpace H] in
private lemma dyadicAverage_sub {F₁ F₂ : ℝ → H} (k : ℤ) (x : ℝ)
    (h₁ : IntegrableOn F₁ (dyadicInterval k x)) (h₂ : IntegrableOn F₂ (dyadicInterval k x)) :
    dyadicAverage k (fun t => F₁ t - F₂ t) x = dyadicAverage k F₁ x - dyadicAverage k F₂ x := by
  unfold dyadicAverage
  rw [integral_sub h₁ h₂, smul_sub]

/-- Orthogonality-type identity `D_m D_n G = δ_{mn} D_n G` (tex:285-289). -/
theorem dyadicDifference_dyadicDifference {G : ℝ → H} (hG : LocallyIntegrable G) (m n : ℤ)
    (x : ℝ) : dyadicDifference m (dyadicDifference n G) x =
      if m = n then dyadicDifference n G x else 0 := by
  have hsub : ∀ k : ℤ, dyadicAverage k (dyadicDifference n G) x =
      dyadicAverage k (dyadicAverage n G) x - dyadicAverage k (dyadicAverage (n - 1) G) x :=
    fun k => dyadicAverage_sub k x (integrableOn_dyadicAverage hG k n x)
      (integrableOn_dyadicAverage hG k (n - 1) x)
  change dyadicAverage m (dyadicDifference n G) x -
    dyadicAverage (m - 1) (dyadicDifference n G) x = _
  rw [hsub m, hsub (m - 1), dyadicAverage_dyadicAverage hG, dyadicAverage_dyadicAverage hG,
    dyadicAverage_dyadicAverage hG, dyadicAverage_dyadicAverage hG]
  rcases lt_trichotomy m n with h | h | h
  · have e1 : min m n = m := min_eq_left (by omega)
    have e2 : min m (n - 1) = m := min_eq_left (by omega)
    have e3 : min (m - 1) n = m - 1 := min_eq_left (by omega)
    have e4 : min (m - 1) (n - 1) = m - 1 := min_eq_left (by omega)
    rw [e1, e2, e3, e4]
    simp only [show ¬ (m = n) by omega, ↓reduceIte, sub_self]
  · subst h
    have e2 : min m (m - 1) = m - 1 := min_eq_right (by omega)
    have e3 : min (m - 1) m = m - 1 := min_eq_left (by omega)
    rw [min_self, e2, e3, min_self]
    simp only [↓reduceIte, sub_self, sub_zero]
    rfl
  · have e1 : min m n = n := min_eq_right (by omega)
    have e2 : min m (n - 1) = n - 1 := min_eq_right (by omega)
    have e3 : min (m - 1) n = n := min_eq_right (by omega)
    have e4 : min (m - 1) (n - 1) = n - 1 := min_eq_right (by omega)
    rw [e1, e2, e3, e4]
    simp only [show ¬ (m = n) by omega, ↓reduceIte, sub_self]

omit [CompleteSpace H] in
/-- `‖D_n G‖` is constant on generation-`(n - 1)` intervals (tex:285-289). -/
theorem enorm_dyadicDifference_eq_of_mem {G : ℝ → H} (hG : LocallyIntegrable G) {n : ℤ}
    {x y : ℝ} (h : y ∈ dyadicInterval (n - 1) x) :
    ‖dyadicDifference n G y‖ₑ = ‖dyadicDifference n G x‖ₑ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  rw [add_sub_cancel_right] at h
  obtain ⟨x', hd, hu⟩ := exists_sibling m x
  have hay : dyadicAverage m G y = dyadicAverage m G x := dyadicAverage_eq_of_mem h G
  have hy : y ∈ dyadicInterval (m + 1) x ∪ dyadicInterval (m + 1) x' := hu ▸ h
  rcases hy with hy | hy
  · rw [dyadicDifference_succ, dyadicDifference_succ, dyadicAverage_eq_of_mem hy, hay]
  · have hs := dyadicAverage_add_sibling hG m hd hu
    have hx' : dyadicAverage (m + 1) G x' =
        dyadicAverage m G x + dyadicAverage m G x - dyadicAverage (m + 1) G x := by
      rw [← hs]; abel
    have : dyadicDifference (m + 1) G y = -dyadicDifference (m + 1) G x := by
      rw [dyadicDifference_succ, dyadicDifference_succ, dyadicAverage_eq_of_mem hy, hay, hx']
      abel
    rw [this, eNorm_neg]

omit [CompleteSpace H] in
/-- The two halves of a dyadic interval: averaging a function of `E_n G` over generation
`n - 1` gives the mean of its values at `a + d` and `a - d`. -/
theorem eDyadicAverage_comp_dyadicAverage {G : ℝ → H} (hG : LocallyIntegrable G) (Θ : H → ℝ≥0∞)
    (n : ℤ) (x : ℝ) :
    eDyadicAverage (n - 1) (fun y => Θ (dyadicAverage n G y)) x =
      (Θ (dyadicAverage (n - 1) G x + dyadicDifference n G x) +
        Θ (dyadicAverage (n - 1) G x - dyadicDifference n G x)) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  obtain ⟨x', hd, hu⟩ := exists_sibling m x
  have e1 : dyadicAverage (m + 1 - 1) G x + dyadicDifference (m + 1) G x =
      dyadicAverage (m + 1) G x := by
    rw [add_sub_cancel_right, dyadicDifference_succ]; abel
  have e2 : dyadicAverage (m + 1 - 1) G x - dyadicDifference (m + 1) G x =
      dyadicAverage (m + 1) G x' := by
    rw [add_sub_cancel_right]; exact (dyadicAverage_sibling hG m hd hu).symm
  rw [e1, e2, add_sub_cancel_right]
  unfold eDyadicAverage
  rw [hu, lintegral_union (measurableSet_dyadicInterval _ _) hd,
    setLIntegral_congr_fun (measurableSet_dyadicInterval (m + 1) x)
      (g := fun _ => Θ (dyadicAverage (m + 1) G x))
      (fun t ht => by rw [dyadicAverage_eq_of_mem ht]),
    setLIntegral_congr_fun (measurableSet_dyadicInterval (m + 1) x')
      (g := fun _ => Θ (dyadicAverage (m + 1) G x'))
      (fun t ht => by rw [dyadicAverage_eq_of_mem ht]),
    setLIntegral_const, setLIntegral_const, volume_dyadicInterval, volume_dyadicInterval]
  have hc : ENNReal.ofReal ((2 : ℝ) ^ m) * ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1))) = 2⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show m + -(m + 1) = -1 by ring, zpow_neg_one, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal ((2 : ℝ) ^ m) * (Θ (dyadicAverage (m + 1) G x) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1))) +
        Θ (dyadicAverage (m + 1) G x') * ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1))))
      = (Θ (dyadicAverage (m + 1) G x) + Θ (dyadicAverage (m + 1) G x')) *
          (ENNReal.ofReal ((2 : ℝ) ^ m) * ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1)))) := by ring
    _ = _ := by rw [hc, div_eq_mul_inv]

/-- `E_n` is self-adjoint for the pairing `∫ ⟪·, ·⟫` of `L^p` against `L^{p'}` (tex:285-289). -/
theorem integral_inner_dyadicAverage {p p' : ℝ} (hp : p.HolderConjugate p') {G Ψ : ℝ → H}
    (hG : AEStronglyMeasurable G) (hΨ : AEStronglyMeasurable Ψ)
    (hGp : ∫⁻ x, ‖G x‖ₑ ^ p ≠ ⊤) (hΨp : ∫⁻ x, ‖Ψ x‖ₑ ^ p' ≠ ⊤) (n : ℤ) :
    ∫ x, inner ℂ (dyadicAverage n G x) (Ψ x) = ∫ x, inner ℂ (G x) (dyadicAverage n Ψ x) := by
  have hGl : LocallyIntegrable G := locallyIntegrable_of_lintegral_rpow hp.lt.le hG hGp
  have hΨl : LocallyIntegrable Ψ := locallyIntegrable_of_lintegral_rpow hp.symm.lt.le hΨ hΨp
  set F : ℝ × ℝ → ℂ :=
    (cellSet n).indicator (fun z => (2 : ℝ) ^ n • inner ℂ (Ψ z.1) (G z.2)) with hF
  have hin : AEStronglyMeasurable (fun z : ℝ × ℝ => inner ℂ (Ψ z.1) (G z.2))
      (volume.prod volume) :=
    (hΨ.comp_fst (ν := volume)).inner (hG.comp_snd (μ := volume))
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    (hin.const_smul ((2 : ℝ) ^ n)).indicator (measurableSet_cellSet n)
  have hFi : Integrable F (volume.prod volume) := by
    refine ⟨hFm, ?_⟩
    have hle : ∀ z, ‖F z‖ₑ ≤ eKern n (fun t => ‖G t‖ₑ) (fun x => ‖Ψ x‖ₑ) z := by
      intro z
      by_cases hz : z ∈ cellSet n
      · simp only [hF, eKern, Set.indicator_of_mem hz]
        rw [eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]
        exact mul_le_mul_right (by rw [mul_comm]; exact eNorm_inner_le_eNorm _ _) _
      · simp only [hF, eKern, Set.indicator_of_notMem hz, eNorm_zero, le_refl]
    have hm : AEMeasurable (eKern n (fun t => ‖G t‖ₑ) (fun x => ‖Ψ x‖ₑ)) (volume.prod volume) :=
      aemeasurable_eKern hG.eNorm hΨ.eNorm n
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp
      (measurable_eDyadicAverage n (fun t => ‖G t‖ₑ)).aemeasurable hΨ.eNorm
    have hA : ∫⁻ x, eDyadicAverage n (fun t => ‖G t‖ₑ) x ^ p ≠ ⊤ :=
      ne_top_of_le_ne_top hGp (lintegral_eDyadicAverage_rpow_le hp.lt.le hG.eNorm n)
    unfold HasFiniteIntegral
    calc ∫⁻ z, ‖F z‖ₑ ∂(volume.prod volume)
        ≤ ∫⁻ z, eKern n (fun t => ‖G t‖ₑ) (fun x => ‖Ψ x‖ₑ) z ∂(volume.prod volume) :=
          lintegral_mono hle
      _ = ∫⁻ x, eDyadicAverage n (fun t => ‖G t‖ₑ) x * ‖Ψ x‖ₑ := by
          rw [lintegral_prod _ hm]
          exact lintegral_congr fun x => lintegral_eKern_right hG.eNorm _ n x
      _ ≤ _ := hhol
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by have := hp.pos; positivity) hA)
          (ENNReal.rpow_lt_top_of_nonneg (by have := hp.symm.pos; positivity) hΨp)
  have hs : ∀ (r : ℝ) (v : H), r • v = (r : ℂ) • v := fun r v => (Complex.coe_smul r v).symm
  have hb : ∀ x, ∫ t, F (x, t) = inner ℂ (Ψ x) (dyadicAverage n G x) := by
    intro x
    have h1 : (fun t => F (x, t)) = (dyadicInterval n x).indicator
        (fun t => (2 : ℝ) ^ n • inner ℂ (Ψ x) (G t)) := by
      funext t
      by_cases ht : t ∈ dyadicInterval n x
      · simp only [hF, Set.indicator_of_mem (mem_cellSet_iff.mpr ht), Set.indicator_of_mem ht]
      · simp only [hF, Set.indicator_of_notMem (fun h => ht (mem_cellSet_iff.mp h)),
          Set.indicator_of_notMem ht]
    rw [h1, integral_indicator (measurableSet_dyadicInterval n x), integral_smul,
      integral_inner (𝕜 := ℂ) (integrableOn_dyadicInterval hGl n x) (Ψ x)]
    unfold dyadicAverage
    rw [hs ((2 : ℝ) ^ n) (∫ t in dyadicInterval n x, G t), inner_smul_right, Complex.real_smul]
  have hc : ∀ t, ∫ x, F (x, t) = starRingEnd ℂ (inner ℂ (G t) (dyadicAverage n Ψ t)) := by
    intro t
    have h1 : (fun x => F (x, t)) = (dyadicInterval n t).indicator
        (fun x => (2 : ℝ) ^ n • inner ℂ (Ψ x) (G t)) := by
      funext x
      by_cases ht : x ∈ dyadicInterval n t
      · simp only [hF, Set.indicator_of_mem (mem_cellSet_iff'.mpr ht), Set.indicator_of_mem ht]
      · simp only [hF, Set.indicator_of_notMem (fun h => ht (mem_cellSet_iff'.mp h)),
          Set.indicator_of_notMem ht]
    have h2 : ∀ x, inner ℂ (Ψ x) (G t) = starRingEnd ℂ (inner ℂ (G t) (Ψ x)) :=
      fun x => (inner_conj_symm _ _).symm
    rw [h1, integral_indicator (measurableSet_dyadicInterval n t), integral_smul]
    simp only [h2]
    rw [integral_conj, integral_inner (𝕜 := ℂ) (integrableOn_dyadicInterval hΨl n t) (G t)]
    unfold dyadicAverage
    rw [hs ((2 : ℝ) ^ n) (∫ t in dyadicInterval n t, Ψ t), inner_smul_right, map_mul,
      Complex.conj_ofReal, Complex.real_smul]
  have hswap : ∫ x, ∫ t, F (x, t) = ∫ t, ∫ x, F (x, t) :=
    integral_integral_swap (f := fun x t => F (x, t)) hFi
  have key : ∫ x, inner ℂ (Ψ x) (dyadicAverage n G x) =
      ∫ t, starRingEnd ℂ (inner ℂ (G t) (dyadicAverage n Ψ t)) := by
    simp only [← hb, ← hc]
    exact hswap
  calc ∫ x, inner ℂ (dyadicAverage n G x) (Ψ x)
      = ∫ x, starRingEnd ℂ (inner ℂ (Ψ x) (dyadicAverage n G x)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ (∫ x, inner ℂ (Ψ x) (dyadicAverage n G x)) := integral_conj
    _ = starRingEnd ℂ (starRingEnd ℂ (∫ t, inner ℂ (G t) (dyadicAverage n Ψ t))) := by
        rw [key, integral_conj]
    _ = _ := Complex.conj_conj _

end DyadicAverage

end FourierHaarMultipliers
