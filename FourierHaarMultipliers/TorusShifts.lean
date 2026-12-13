-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.ShiftArray
public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Frozen.TorusHaarDifference
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
public import FourierHaarMultipliers.TorusSeries
public import FourierHaarMultipliers.TorusFourier

import FourierHaarMultipliers.DyadicIndex
import FourierHaarMultipliers.DyadicIntervalAPI
import Mathlib.Data.Nat.Size
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shifts of the arrays on the torus: the dilation `σ_h` and `down`

Source: tex:804-906 (Section 5.2). The dilation `σ_h f(t) = f(2^h t)` of `𝕋` is a
measure preserving map; it acts on `L^p(𝕋)` as a linear isometry, and it intertwines the blocks
`𝒯_{n+h}` with `𝒯_n` (tex:886-892). The same bookkeeping for a general family of blocks is
done once in `eLpNorm_shift_dilation` and used for the trigonometric blocks here and for the
Haar blocks in `TorusShiftsHaar`. The circle-level identities for the Haar averages under the
dilation (tex:835-851) are proved here, since they do not need the line.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace FourierHaarMultipliers


/-- The dilation `t ↦ 2^h t` of `𝕋` (tex:835-837). -/
def torusDilMap (h : ℕ) (t : UnitAddTorus (Fin 1)) : UnitAddTorus (Fin 1) :=
  fun i => (2 ^ h : ℕ) • t i

/-- The dilation `t ↦ 2^h t` of `𝕋` preserves the Haar probability measure (tex:835-837). -/
theorem measurePreserving_torusDilMap (h : ℕ) :
    MeasurePreserving (torusDilMap h) (torusMeasure 1) (torusMeasure 1) := by
  have h1 : MeasurePreserving (fun x : UnitAddCircle => (2 ^ h : ℕ) • x)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    have := Measure.measurePreserving_zsmul (AddCircle.haarAddCircle (T := 1))
      (n := ((2 ^ h : ℕ) : ℤ)) (by positivity)
    convert this using 2 with x
    exact (natCast_zsmul x _).symm
  exact measurePreserving_pi (fun _ : Fin 1 => AddCircle.haarAddCircle)
    (fun _ : Fin 1 => AddCircle.haarAddCircle) (fun _ => h1)


section Dil

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The dilation `σ_h f(t) = f(2^h t)` as a bounded operator on `L^p(𝕋)` (tex:835-837). -/
noncomputable def torusDil (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : ℕ) : TorusLp 1 p →L[ℂ] TorusLp 1 p :=
  (Lp.compMeasurePreservingₗᵢ ℂ (torusDilMap h)
    (measurePreserving_torusDilMap h)).toContinuousLinearMap

/-- `σ_h f` is `f ∘ (t ↦ 2^h t)` almost everywhere (tex:835-837). -/
theorem coeFn_torusDil (h : ℕ) (f : TorusLp 1 p) :
    torusDil p h f =ᵐ[torusMeasure 1] f ∘ torusDilMap h :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_torusDilMap h)

/-- `σ_h` is an isometry of `L^p(𝕋)` (tex:835-837). -/
theorem eLpNorm_torusDil (h : ℕ) (f : TorusLp 1 p) :
    eLpNorm (torusDil p h f) p (torusMeasure 1) = eLpNorm f p (torusMeasure 1) := by
  have := Lp.norm_compMeasurePreserving f (measurePreserving_torusDilMap h)
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _)] at this
  exact this

/-- `σ_h e_j = e_{2^h j}` (tex:886). -/
theorem torusDil_torusChar (h : ℕ) (j : Fin 1 → ℤ) :
    torusDil p h (torusChar p j) = torusChar p fun i => (2 ^ h : ℤ) * j i := by
  refine Lp.ext ?_
  have h1 := coeFn_torusDil h (torusChar p j)
  have h2 := (measurePreserving_torusDilMap h).quasiMeasurePreserving.ae_eq_comp
    (coeFn_torusChar (p := p) j)
  filter_upwards [h1, h2, coeFn_torusChar (p := p) fun i => (2 ^ h : ℤ) * j i] with t t1 t2 t3
  rw [t1, Function.comp_apply, t3]
  rw [Function.comp_apply] at t2
  rw [t2]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply]
  congr 2
  simp only [torusDilMap]
  rw [← natCast_zsmul, ← mul_smul]
  congr 1
  push_cast
  ring


private theorem freqIndex_two_pow_mul (h : ℕ) (j : ℤ) :
    freqIndex ((2 ^ h : ℤ) * j) = if j = 0 then 0 else freqIndex j + h := by
  by_cases hj : j = 0
  · simp [hj, freqIndex]
  · simp only [hj, ite_false, freqIndex]
    have : ((2 ^ h : ℤ) * j).natAbs = j.natAbs <<< h := by
      rw [Nat.shiftLeft_eq, Int.natAbs_mul, Int.natAbs_pow, mul_comm]
      rfl
    rw [this, Nat.size_shiftLeft (by simpa using hj)]

private theorem freqIndex_zero : freqIndex 0 = 0 := by simp [freqIndex]

private theorem one_le_freqIndex {j : ℤ} (hj : j ≠ 0) : 1 ≤ freqIndex j :=
  Nat.size_pos.2 (Int.natAbs_pos.2 hj)

private theorem torusMultiplier_torusChar (s : Finset (Fin 1 → ℤ)) (j : Fin 1 → ℤ) :
    torusMultiplier p s (fun _ => 1) (torusChar p j) = if j ∈ s then torusChar p j else 0 := by
  have hc : (torusChar p j : TorusLp 1 p) =
      ∑ i ∈ ({j} : Finset (Fin 1 → ℤ)), (1 : ℂ) • torusChar p i := by
    simp
  rw [torusMultiplier_apply]
  have : ∀ i, UnitAddTorus.mFourierCoeff (torusChar p j : TorusLp 1 p) i =
      if i = j then 1 else 0 := by
    intro i
    rw [hc, mFourierCoeff_sum_torusChar]
    simp
  simp only [this, one_mul]
  by_cases hj : j ∈ s
  · simp [hj]
  · simp only [hj, ite_false]
    exact Finset.sum_eq_zero fun i hi => by
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [this]

/-- Two bounded operators on `L^p(𝕋)`, `p < ∞`, that agree on the characters are equal. -/
theorem clm_ext_torusChar (hp' : p < ⊤) {L1 L2 : TorusLp 1 p →L[ℂ] TorusLp 1 p}
    (h : ∀ j, L1 (torusChar p j) = L2 (torusChar p j)) : L1 = L2 := by
  have hcl : IsClosed {f : TorusLp 1 p | L1 f = L2 f} := isClosed_eq L1.continuous L2.continuous
  have hsub : {f : TorusLp 1 p | ∃ (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ),
      f = ∑ j ∈ s, c j • torusChar p j} ⊆ {f | L1 f = L2 f} := by
    rintro f ⟨s, c, rfl⟩
    simp only [Set.mem_ofPred_eq, map_sum, map_smul, h]
  refine ContinuousLinearMap.ext fun f => ?_
  have := closure_minimal hsub hcl
  rw [(dense_trigPolynomial (d := 1) hp').closure_eq] at this
  exact this (Set.mem_univ f)


/-- block frequency set in dimension one -/
private def blk (m : ℕ) : Finset (Fin 1 → ℤ) := Fintype.piFinset fun _ => frequencyBlock m

private theorem mem_blk {m : ℕ} {j : Fin 1 → ℤ} : j ∈ blk m ↔ freqIndex (j 0) = m := by
  simp only [blk, Fintype.mem_piFinset, mem_frequencyBlock_iff]
  exact ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i 0]⟩

private theorem torusBlock_const (m : ℕ) (f : TorusLp 1 p) :
    torusBlock (fun _ => m) f = torusMultiplier p (blk m) (fun _ => 1) f :=
  torusBlock_eq_torusMultiplier _ _

/-- `𝒯_n e_j = e_j` if `j ∈ Δ_n` and `0` otherwise, in dimension one (tex:726-728). -/
theorem torusBlock_torusChar (n : ℕ) (j : Fin 1 → ℤ) :
    torusBlock (fun _ => n) (torusChar p j) =
      if j 0 ∈ frequencyBlock n then torusChar p j else 0 := by
  rw [torusBlock_const, torusMultiplier_torusChar]
  have : j ∈ blk n ↔ j 0 ∈ frequencyBlock n := by
    simp only [blk, Fintype.mem_piFinset]
    exact ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i 0]⟩
  simp only [this]

/-- Every dyadic block of `ℤ` is nonempty (tex:721-726). -/
theorem exists_mem_frequencyBlock (n : ℕ) : ∃ j : ℤ, j ∈ frequencyBlock n := by
  cases n with
  | zero => exact ⟨0, by simp [frequencyBlock]⟩
  | succ n =>
    refine ⟨2 ^ n, ?_⟩
    simp only [frequencyBlock, Finset.mem_filter, Finset.mem_Ioo]
    have h1 : (0 : ℤ) < 2 ^ n := by positivity
    have h2 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [abs_of_pos h1]

/-- `𝒯_{m+h} σ_h = σ_h 𝒯_m` for `m ≥ 1` (tex:889-891, display `trigdil`). -/
theorem torusBlock_dil_shift (hp' : p < ⊤) (h m : ℕ) (hm : 1 ≤ m) (f : TorusLp 1 p) :
    torusBlock (fun _ => m + h) (torusDil p h f) = torusDil p h (torusBlock (fun _ => m) f) := by
  simp only [torusBlock_const]
  have := clm_ext_torusChar hp'
    (L1 := (torusMultiplier p (blk (m + h)) (fun _ => 1)).comp (torusDil p h))
    (L2 := (torusDil p h).comp (torusMultiplier p (blk m) (fun _ => 1))) (fun j => by
      simp only [ContinuousLinearMap.comp_apply, torusDil_torusChar, torusMultiplier_torusChar]
      have key : (fun i => (2 ^ h : ℤ) * j i) ∈ blk (m + h) ↔ j ∈ blk m := by
        rw [mem_blk, mem_blk, freqIndex_two_pow_mul]
        by_cases hj : j 0 = 0
        · simp only [hj, ite_true, freqIndex_zero]
          omega
        · simp only [hj, ite_false]
          omega
      by_cases hj : j ∈ blk m
      · simp [hj, key.2 hj, torusDil_torusChar]
      · simp [hj, mt key.1 hj])
  exact congrArg (fun L => L f) this

/-- `𝒯_m σ_h = 0` for `1 ≤ m ≤ h` (tex:889-891, display `trigdil`). -/
theorem torusBlock_dil_mid (hp' : p < ⊤) (h m : ℕ) (hm : 1 ≤ m) (hmh : m ≤ h) (f : TorusLp 1 p) :
    torusBlock (fun _ => m) (torusDil p h f) = 0 := by
  simp only [torusBlock_const]
  have := clm_ext_torusChar hp'
    (L1 := (torusMultiplier p (blk m) (fun _ => 1)).comp (torusDil p h))
    (L2 := 0) (fun j => by
      simp only [ContinuousLinearMap.comp_apply, torusDil_torusChar, torusMultiplier_torusChar,
        zero_apply]
      have key : ¬ (fun i => (2 ^ h : ℤ) * j i) ∈ blk m := by
        rw [mem_blk, freqIndex_two_pow_mul]
        by_cases hj : j 0 = 0
        · simp only [hj, ite_true]; omega
        · have := one_le_freqIndex hj
          simp only [hj, ite_false]; omega
      simp [key])
  exact congrArg (fun L => L f) this

/-- `𝒯_0 σ_h = 𝒯_0` (tex:892). -/
theorem torusBlock_dil_zero (hp' : p < ⊤) (h : ℕ) (f : TorusLp 1 p) :
    torusBlock (fun _ => 0) (torusDil p h f) = torusBlock (fun _ => 0) f := by
  simp only [torusBlock_const]
  have := clm_ext_torusChar hp'
    (L1 := (torusMultiplier p (blk 0) (fun _ => 1)).comp (torusDil p h))
    (L2 := torusMultiplier p (blk 0) (fun _ => 1)) (fun j => by
      simp only [ContinuousLinearMap.comp_apply, torusDil_torusChar, torusMultiplier_torusChar]
      have key : (fun i => (2 ^ h : ℤ) * j i) ∈ blk 0 ↔ j ∈ blk 0 := by
        rw [mem_blk, mem_blk, freqIndex_two_pow_mul]
        by_cases hj : j 0 = 0
        · simp [hj, freqIndex_zero]
        · have := one_le_freqIndex hj
          simp only [hj, ite_false]; omega
      by_cases hj : j ∈ blk 0
      · have h0 : ∀ i, j i = 0 := fun i => by
          have := mem_blk.1 hj
          rw [Subsingleton.elim i 0]
          by_contra hne
          have := one_le_freqIndex hne
          omega
        simp only [hj, key.2 hj, ite_true]
        congr 1
        funext i
        simp [h0 i]
      · simp [hj, mt key.1 hj])
  exact congrArg (fun L => L f) this

end Dil





section HaarCircle

/-- dilation covariance in one variable (copy of the line statement). -/
private theorem avg_dil (n h : ℤ) (f : ℝ → ℂ) (x : ℝ) :
    haarAverage (n + h) (fun t => f ((2:ℝ) ^ h * t)) x = haarAverage n f ((2:ℝ) ^ h * x) := by
  have h2 : (0:ℝ) < 2 ^ h := by positivity
  have hl : (2:ℝ) ^ h * dyadicLeft (n + h) x = dyadicLeft n ((2:ℝ) ^ h * x) := by
    unfold dyadicLeft
    rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 2; ring
  have hmem : ∀ t, t ∈ dyadicInterval (n + h) x ↔
      (2:ℝ) ^ h * t ∈ dyadicInterval n ((2:ℝ) ^ h * x) := by
    intro t
    unfold dyadicInterval
    have : (2:ℝ) ^ (-n) = 2 ^ h * 2 ^ (-(n + h)) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    rw [Set.mem_Ico, Set.mem_Ico, ← hl, this, ← mul_add, mul_le_mul_iff_right₀ h2,
      mul_lt_mul_iff_right₀ h2]
  unfold haarAverage
  have hm : ∀ n x, MeasurableSet (dyadicInterval n x) := fun _ _ => measurableSet_Ico
  rw [← integral_indicator (hm _ _), ← integral_indicator (hm _ _)]
  have : (dyadicInterval (n + h) x).indicator (fun t => f ((2:ℝ) ^ h * t)) =
      fun t => (dyadicInterval n ((2:ℝ) ^ h * x)).indicator f ((2:ℝ) ^ h * t) := by
    ext t
    by_cases ht : t ∈ dyadicInterval (n + h) x
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((hmem t).1 ht)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem fun h' => ht ((hmem t).2 h')]
  rw [this, Measure.integral_comp_mul_left, smul_smul, abs_of_pos (by positivity)]
  congr 1
  rw [← zpow_neg, ← zpow_add₀ two_ne_zero]; congr 1; ring

variable {G : ℝ → ℂ}

private theorem dyadicLeft_add_int (k : ℕ) (x : ℝ) (a : ℤ) :
    dyadicLeft (k : ℤ) (x + a) = dyadicLeft (k : ℤ) x + a := by
  unfold dyadicLeft
  have h1 : (2 : ℝ) ^ (k : ℤ) * (x + a) = (2 : ℝ) ^ (k : ℤ) * x + ((2 ^ k * a : ℤ) : ℝ) := by
    push_cast
    rw [zpow_natCast]
    ring
  rw [h1, Int.floor_add_intCast]
  push_cast
  rw [mul_add, zpow_neg, zpow_natCast]
  field_simp

/-- Periodic shift of Haar averages of non-negative generation. -/
private theorem haarAverage_add_int (hG : Function.Periodic G 1) (k : ℕ) (x : ℝ) (a : ℤ) :
    haarAverage (k : ℤ) G (x + a) = haarAverage (k : ℤ) G x := by
  have hper : ∀ t, G (t + a) = G t := fun t => by
    have : Function.Periodic G 1 := hG
    simpa using this.int_mul a t
  unfold haarAverage dyadicInterval
  rw [dyadicLeft_add_int]
  set l := dyadicLeft (k : ℤ) x
  set w := (2 : ℝ) ^ (-(k : ℤ))
  rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico]
  congr 1
  rw [← integral_add_right_eq_self _ (a : ℝ)]
  congr 1
  ext t
  by_cases ht : t ∈ Set.Ico l (l + w)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem, hper]
    simp only [Set.mem_Ico] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
    simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at ht ⊢
    rcases ht with ht | ht
    · left; linarith
    · right; linarith


/-- Haar averages of non-positive generation of a periodic function are the mean over a period. -/
private theorem haarAverage_neg_nat (hG : Function.Periodic G 1)
    (hint : ∀ a b, IntervalIntegrable G volume a b) (k : ℕ) (z : ℝ) :
    haarAverage (-(k : ℤ)) G z = ∫ t in (0 : ℝ)..1, G t := by
  have hper : Function.Periodic G 1 := hG
  unfold haarAverage dyadicInterval dyadicLeft
  set j := ⌊(2 : ℝ) ^ (-(k : ℤ)) * z⌋
  have hN : (2 : ℝ) ^ (-(-(k : ℤ))) = ((2 ^ k : ℕ) : ℝ) := by
    rw [neg_neg, zpow_natCast]; push_cast; rfl
  rw [hN, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right (Nat.cast_nonneg _))]
  have h1 := hper.intervalIntegral_add_zsmul_eq ((2 ^ k : ℕ) : ℤ)
    ((((2 ^ k : ℕ) : ℝ)) * (j : ℝ)) hint
  simp only [zsmul_eq_mul, mul_one, Int.cast_natCast] at h1
  rw [h1, hper.intervalIntegral_add_eq _ 0, zero_add]
  have h2 : ((2:ℝ) ^ (-(k : ℤ))) * ((2 ^ k : ℕ) : ℝ) = 1 := by
    rw [zpow_neg, zpow_natCast]; push_cast; exact inv_mul_cancel₀ (by positivity)
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, h2]
  simp


variable {ψ : UnitAddCircle → ℂ}

private theorem periodic_lift (ψ : UnitAddCircle → ℂ) :
    Function.Periodic (fun t : ℝ => ψ (t : UnitAddCircle)) 1 := fun t => by
  simp only [AddCircle.coe_add_period]

private theorem intervalIntegrable_lift (hψ : Integrable ψ AddCircle.haarAddCircle) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ψ (t : UnitAddCircle)) volume a b := by
  have hψ' : Integrable ψ (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact hψ.smul_measure (by simp)
  refine Function.Periodic.intervalIntegrable₀ (T := 1)
    (periodic_lift ψ) one_ne_zero ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have := (UnitAddCircle.measurePreserving_mk 0).integrable_comp_of_integrable hψ'
  rw [zero_add] at this
  exact this


private theorem exists_int_equivIco (z : ℝ) :
    ∃ m : ℤ, z = (AddCircle.equivIco 1 0 (z : UnitAddCircle) : ℝ) + m := by
  have h1 : (((z - (AddCircle.equivIco 1 0 (z : UnitAddCircle) : ℝ) : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
  exact ⟨m, by simp only [zsmul_eq_mul, mul_one] at hm; linarith⟩

private theorem lift_dil (ψ : UnitAddCircle → ℂ) (h : ℕ) (t : ℝ) :
    ψ ((2 ^ h : ℕ) • (t : UnitAddCircle)) = ψ (((2 : ℝ) ^ (h : ℤ) * t : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, zpow_natCast]
  push_cast
  rfl

/-- Dilation of Haar averages on the circle: the main identity for the shift lemmas. -/
theorem torusHaarAverage_dil (hψ : Integrable ψ AddCircle.haarAddCircle) (n h : ℕ)
    (x : UnitAddCircle) :
    torusHaarAverage n (fun s => ψ ((2 ^ h : ℕ) • s)) x =
      torusHaarAverage (n - h) ψ ((2 ^ h : ℕ) • x) := by
  have hint := intervalIntegrable_lift hψ
  have hper := periodic_lift ψ
  set y : ℝ := (AddCircle.equivIco 1 0 x : ℝ) with hy
  have hx : x = (y : UnitAddCircle) := by rw [hy, AddCircle.coe_equivIco]
  have hD : ((2 ^ h : ℕ) • x) = (((2 : ℝ) ^ (h : ℤ) * y : ℝ) : UnitAddCircle) := by
    rw [hx, ← AddCircle.coe_nsmul, nsmul_eq_mul, zpow_natCast]
    push_cast
    rfl
  have e1 : torusHaarAverage n (fun s => ψ ((2 ^ h : ℕ) • s)) x =
      haarAverage ((n : ℤ) - h) (fun t : ℝ => ψ (t : UnitAddCircle)) ((2 : ℝ) ^ (h : ℤ) * y) := by
    unfold torusHaarAverage
    have : ∀ t : ℝ, ψ ((2 ^ h : ℕ) • (t : UnitAddCircle)) =
        (fun u : ℝ => ψ (u : UnitAddCircle)) ((2 : ℝ) ^ (h : ℤ) * t) := fun t => lift_dil ψ h t
    simp only [this]
    rw [← hy]
    have := avg_dil ((n : ℤ) - h) (h : ℤ) (fun u : ℝ => ψ (u : UnitAddCircle)) y
    rw [sub_add_cancel] at this
    exact this
  rw [e1]
  unfold torusHaarAverage
  rw [hD]
  obtain ⟨m, hm⟩ := exists_int_equivIco ((2 : ℝ) ^ (h : ℤ) * y)
  set w : ℝ := (AddCircle.equivIco 1 0 (((2 : ℝ) ^ (h : ℤ) * y : ℝ) : UnitAddCircle) : ℝ)
  by_cases hnh : h ≤ n
  · have h1 : ((n : ℤ) - h) = ((n - h : ℕ) : ℤ) := by push_cast [Nat.cast_sub hnh]; ring
    rw [h1, hm, haarAverage_add_int hper (n - h) w m]
  · have h1 : ((n : ℤ) - h) = -((h - n : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : n ≤ h)]; ring
    have h2 : n - h = 0 := by omega
    rw [h1, haarAverage_neg_nat hper hint, h2]
    have := haarAverage_neg_nat hper hint 0 w
    simpa using this.symm


private theorem torusHaarDifference_succ (f : UnitAddCircle → ℂ) (k : ℕ) (x : UnitAddCircle) :
    torusHaarDifference (k + 1) f x = torusHaarAverage (k + 1) f x - torusHaarAverage k f x :=
  rfl

/-- The dilation `x ↦ 2^h x` of the circle preserves the Haar probability measure (tex:835-837). -/
theorem measurePreserving_circleDil (h : ℕ) :
    MeasurePreserving (fun x : UnitAddCircle => (2 ^ h : ℕ) • x)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  have := Measure.measurePreserving_zsmul (AddCircle.haarAddCircle (T := 1))
    (n := ((2 ^ h : ℕ) : ℤ)) (by positivity)
  convert this using 2 with x
  exact (natCast_zsmul x _).symm

/-- `ΔH_{n+1+h} (ψ ∘ σ_h) = (ΔH_{n+1} ψ) ∘ σ_h` on the circle (tex:835-851, display `haardil`). -/
theorem torusHaarDifference_dil_succ (hψ : Integrable ψ AddCircle.haarAddCircle) (n h : ℕ)
    (x : UnitAddCircle) :
    torusHaarDifference (n + 1 + h) (fun s => ψ ((2 ^ h : ℕ) • s)) x =
      torusHaarDifference (n + 1) ψ ((2 ^ h : ℕ) • x) := by
  rw [show n + 1 + h = (n + h) + 1 by omega, torusHaarDifference_succ, torusHaarDifference_succ,
    torusHaarAverage_dil hψ, torusHaarAverage_dil hψ,
    show n + h + 1 - h = n + 1 by omega, show n + h - h = n by omega]

/-- `ΔH_m (ψ ∘ σ_h) = 0` for `1 ≤ m ≤ h` on the circle (tex:835-851, display `haardil`). -/
theorem torusHaarDifference_dil_mid (hψ : Integrable ψ AddCircle.haarAddCircle) (m h : ℕ)
    (hm : 1 ≤ m) (hmh : m ≤ h) (x : UnitAddCircle) :
    torusHaarDifference m (fun s => ψ ((2 ^ h : ℕ) • s)) x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [torusHaarDifference_succ, torusHaarAverage_dil hψ, torusHaarAverage_dil hψ,
    show k + 1 - h = 0 by omega, show k - h = 0 by omega, sub_self]

/-- `ΔH_0 (ψ ∘ σ_h) = ΔH_0 ψ` on the circle (tex:835-851). -/
theorem torusHaarDifference_dil_zero (hψ : Integrable ψ AddCircle.haarAddCircle) (h : ℕ)
    (x : UnitAddCircle) :
    torusHaarDifference 0 (fun s => ψ ((2 ^ h : ℕ) • s)) x = torusHaarDifference 0 ψ x := by
  simp only [torusHaarDifference]
  have hmp := measurePreserving_circleDil h
  have := integral_map (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (φ := fun x : UnitAddCircle => (2 ^ h : ℕ) • x) (f := ψ) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hψ.aestronglyMeasurable)
  rw [hmp.map_eq] at this
  exact this.symm


private theorem dyadicInterval_nat_subset (k : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    dyadicInterval (k : ℤ) y ⊆ Set.Ico (0 : ℝ) 1 := by
  have h0 : dyadicInterval 0 y = Set.Ico 0 1 := by
    unfold dyadicInterval dyadicLeft
    have : ⌊(2 : ℝ) ^ (0 : ℤ) * y⌋ = 0 := by
      simp only [zpow_zero, one_mul]
      exact Int.floor_eq_zero_iff.2 hy
    rw [this]
    simp
  rw [← h0]
  exact dyadicInterval_subset_of_le (by positivity) y

private theorem torusHaarAverage_congr_ae {ψ' : UnitAddCircle → ℂ}
    (h : ψ =ᵐ[AddCircle.haarAddCircle] ψ') (n : ℕ) (x : UnitAddCircle) :
    torusHaarAverage n ψ x = torusHaarAverage n ψ' x := by
  have h' : ψ =ᵐ[(volume : Measure UnitAddCircle)] ψ' := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure h _
  have h1 : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioc (0 : ℝ) (0 + 1) →
      ψ (t : UnitAddCircle) = ψ' (t : UnitAddCircle) :=
    (ae_restrict_iff' measurableSet_Ioc).1
      ((UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae_eq_comp h')
  have h2 : ∀ᵐ t : ℝ ∂volume, t ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 Real.volume_singleton
  unfold torusHaarAverage haarAverage
  congr 1
  refine setIntegral_congr_ae measurableSet_Ico ?_
  filter_upwards [h1, h2] with t ht1 ht2 ht
  have hsub := dyadicInterval_nat_subset n (y := (AddCircle.equivIco 1 0 x : ℝ))
    (by simpa using (AddCircle.equivIco 1 0 x).2) ht
  have : t ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
    refine ⟨lt_of_le_of_ne hsub.1 (fun h0 => ht2 (by simp [← h0])), by linarith [hsub.2]⟩
  exact ht1 this

/-- `ΔH_m ψ` depends only on the almost everywhere class of `ψ` (tex:728-730). -/
theorem torusHaarDifference_congr_ae {ψ' : UnitAddCircle → ℂ}
    (h : ψ =ᵐ[AddCircle.haarAddCircle] ψ') (m : ℕ) :
    torusHaarDifference m ψ = torusHaarDifference m ψ' := by
  funext x
  cases m with
  | zero => exact integral_congr_ae h
  | succ k =>
    rw [torusHaarDifference_succ, torusHaarDifference_succ, torusHaarAverage_congr_ae h,
      torusHaarAverage_congr_ae h]

end HaarCircle


section Abstract

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The maximal function of a family of Lp elements. -/
private theorem aemeas_sup (u : ℕ → Lp ℂ p μ) :
    AEMeasurable (fun x => ⨆ k, ‖u k x‖ₑ) μ :=
  AEMeasurable.iSup fun k => (Lp.aestronglyMeasurable (u k)).eNorm

omit [Fact (1 ≤ p)] in
private theorem eLpNorm_sup_comp {φ : α → α} (hφ : MeasurePreserving φ μ μ) (u : ℕ → Lp ℂ p μ) :
    eLpNorm ((fun x => ⨆ k, ‖u k x‖ₑ) ∘ φ) p μ = eLpNorm (fun x => ⨆ k, ‖u k x‖ₑ) p μ :=
  eLpNorm_comp_measurePreserving (aemeas_sup u).aestronglyMeasurable hφ

omit [Fact (1 ≤ p)] in
private theorem ae_enorm_smul_le (c : ℂ) (hc : ‖c‖ ≤ 1) (g : Lp ℂ p μ) :
    ∀ᵐ x ∂μ, ‖(c • g : Lp ℂ p μ) x‖ₑ ≤ ‖g x‖ₑ := by
  filter_upwards [Lp.coeFn_smul c g] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, eNorm_mul]
  calc ‖c‖ₑ * ‖g x‖ₑ ≤ 1 * ‖g x‖ₑ := by
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hc
    _ = ‖g x‖ₑ := one_mul _

/-- Abstract dilation shift (tex:835-851, 885-894). -/
theorem eLpNorm_shift_dilation {φ : α → α} (hφ : MeasurePreserving φ μ μ)
    (σ : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) (hσ : ∀ f, σ f =ᵐ[μ] f ∘ φ)
    (hσn : ∀ f, eLpNorm (σ f) p μ = eLpNorm f p μ)
    (B : ℕ → Lp ℂ p μ → Lp ℂ p μ) (h : ℕ) (Λ : ℕ → ℕ → ℂ) (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1)
    (hrel : ∀ f n, B (n + 1 + h) (σ f) = σ (B (n + 1) f))
    (hzero : ∀ f m, 1 ≤ m → m ≤ h → B m (σ f) = 0) (hB0 : ∀ f, B 0 (σ f) = B 0 f)
    (hB0n : ∀ f, eLpNorm (B 0 f) p μ ≤ eLpNorm f p μ)
    (hsumm : ∀ k g, Summable fun m => Λ k m • B m g) (f : Lp ℂ p μ)
    (hsumm' : ∀ k, Summable fun n => Λ k (n + h) • B n f) {A : ℝ≥0∞}
    (hA : eLpNorm (fun x => ⨆ k, ‖(∑' n, Λ k n • B n (σ f) : Lp ℂ p μ) x‖ₑ) p μ ≤
      A * eLpNorm (σ f) p μ) :
    eLpNorm (fun x => ⨆ k, ‖(∑' n, Λ k (n + h) • B n f : Lp ℂ p μ) x‖ₑ) p μ ≤
      (A + 2) * eLpNorm f p μ := by
  classical
  set U : ℕ → Lp ℂ p μ := fun k => ∑' n, Λ k (n + h) • B n f with hUdef
  set V : ℕ → Lp ℂ p μ := fun k => ∑' n, Λ k (n + 1 + h) • B (n + 1) f with hVdef
  set W : ℕ → Lp ℂ p μ := fun k => ∑' n, Λ k n • B n (σ f) with hWdef
  have hVs : ∀ k, Summable fun n => Λ k (n + 1 + h) • B (n + 1) f := fun k =>
    (summable_nat_add_iff 1).2 (hsumm' k)
  have hU : ∀ k, U k = Λ k h • B 0 f + V k := fun k => by
    have := (hsumm' k).tsum_eq_zero_add
    simpa only [zero_add] using this
  have hW : ∀ k, W k = Λ k 0 • B 0 f + σ (V k) := fun k => by
    have h1 := (hsumm k (σ f)).tsum_eq_zero_add
    have hg : Summable fun n => Λ k (n + 1) • B (n + 1) (σ f) :=
      (summable_nat_add_iff 1).2 (hsumm k (σ f))
    have h2 := hg.sum_add_tsum_nat_add h
    have h3 : ∑ i ∈ Finset.range h, Λ k (i + 1) • B (i + 1) (σ f) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hzero f (i + 1) (by omega) (by simpa using hi), smul_zero]
    rw [h3, zero_add] at h2
    have h4 : (∑' i, Λ k (i + h + 1) • B (i + h + 1) (σ f)) = σ (V k) := by
      rw [hVdef]
      dsimp only
      rw [(hVs k).map_tsum σ σ.continuous]
      refine tsum_congr fun i => ?_
      rw [map_smul, ← hrel f i, Nat.add_right_comm i h 1]
    rw [hWdef]
    dsimp only
    rw [h1, hB0, ← h2, ← h4]
  have hUle : ∀ᵐ x ∂μ, ∀ k, ‖U k x‖ₑ ≤ ‖V k x‖ₑ + ‖B 0 f x‖ₑ := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [ae_enorm_smul_le (Λ k h) (hΛ k h) (B 0 f),
      Lp.coeFn_add (Λ k h • B 0 f) (V k)] with x h1 h2
    rw [hU k, h2, Pi.add_apply]
    exact (eNorm_add_le _ _).trans ((add_le_add h1 le_rfl).trans_eq (add_comm _ _))
  have hVle : ∀ᵐ x ∂μ, ∀ k, ‖V k (φ x)‖ₑ ≤ ‖W k x‖ₑ + ‖B 0 f x‖ₑ := by
    refine ae_all_iff.2 fun k => ?_
    have hsub : σ (V k) = W k - Λ k 0 • B 0 f := by
      rw [hW k, add_sub_cancel_left]
    filter_upwards [ae_enorm_smul_le (Λ k 0) (hΛ k 0) (B 0 f),
      Lp.coeFn_sub (W k) (Λ k 0 • B 0 f), hσ (V k)] with x h1 h2 h3
    have h4 : V k (φ x) = (W k - Λ k 0 • B 0 f : Lp ℂ p μ) x := by
      rw [← hsub]; exact h3.symm
    rw [h4, h2, Pi.sub_apply]
    exact eNorm_sub_le.trans (add_le_add le_rfl h1)
  set Us : α → ℝ≥0∞ := fun x => ⨆ k, ‖U k x‖ₑ with hUs
  set Vs : α → ℝ≥0∞ := fun x => ⨆ k, ‖V k x‖ₑ with hVs'
  set Ws : α → ℝ≥0∞ := fun x => ⨆ k, ‖W k x‖ₑ with hWs
  set b : α → ℝ≥0∞ := fun x => ‖B 0 f x‖ₑ with hb
  have hbn : eLpNorm b p μ ≤ eLpNorm f p μ := by
    rw [hb, eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]; exact hB0n f
  have hUV : eLpNorm Us p μ ≤ eLpNorm Vs p μ + eLpNorm f p μ := by
    refine (eLpNorm_mono_eNorm_ae (g := Vs + b) (aemeas_sup U).aestronglyMeasurable ?_).trans ?_
    · filter_upwards [hUle] with x hx
      rw [eNorm_eq_self, Pi.add_apply, eNorm_eq_self]
      exact iSup_le fun k => (hx k).trans (add_le_add (le_iSup (fun k => ‖V k x‖ₑ) k) le_rfl)
    · exact (eLpNorm_add_le Fact.out).trans (add_le_add le_rfl hbn)
  have hVW : eLpNorm Vs p μ ≤ A * eLpNorm f p μ + eLpNorm f p μ := by
    rw [← eLpNorm_sup_comp hφ V]
    refine (eLpNorm_mono_eNorm_ae (g := Ws + b)
      (AEStronglyMeasurable.comp_measurePreserving (aemeas_sup V).aestronglyMeasurable hφ)
      ?_).trans ?_
    · filter_upwards [hVle] with x hx
      rw [eNorm_eq_self, Pi.add_apply, eNorm_eq_self]
      exact iSup_le fun k => (hx k).trans (add_le_add (le_iSup (fun k => ‖W k x‖ₑ) k) le_rfl)
    · refine (eLpNorm_add_le Fact.out).trans (add_le_add ?_ hbn)
      rw [← hσn f]
      exact hA.trans (by rw [hσn f])
  calc eLpNorm Us p μ ≤ eLpNorm Vs p μ + eLpNorm f p μ := hUV
    _ ≤ A * eLpNorm f p μ + eLpNorm f p μ + eLpNorm f p μ := add_le_add hVW le_rfl
    _ = (A + 2) * eLpNorm f p μ := by rw [add_mul, two_mul, add_assoc]

end Abstract



section Down

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The shifted array is bounded by `1` when `Λ` is (tex:805-807). -/
theorem norm_shiftArray_le {d : ℕ} (h : Fin d → ℤ) {Λ : ℕ → (Fin d → ℕ) → ℂ}
    (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (k : ℕ) (n : Fin d → ℕ) : ‖shiftArray h Λ k n‖ ≤ 1 := by
  unfold shiftArray
  split_ifs
  · exact hΛ _ _
  · simp

/-- A downward shift in dimension one is `λ_k(n+h)` (tex:805-807). -/
theorem shiftArray_const_nat (h m : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (k : ℕ) :
    shiftArray (fun _ => (h : ℤ)) Λ k (fun _ => m) = Λ k (fun _ => m + h) := by
  unfold shiftArray
  have h1 : ∀ _ : Fin 1, (0 : ℤ) ≤ (m : ℤ) + (h : ℤ) := fun _ => by positivity
  split_ifs with hc
  · congr 1
  · exact absurd h1 hc

/-- In dimension one the sum over `Fin 1 → ℕ` is a sum over `ℕ` (tex:734-741). -/
theorem torusMaximalSum_eq_nat (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (u : (Fin 1 → ℕ) → TorusLp 1 p)
    (x : UnitAddTorus (Fin 1)) :
    torusMaximalSum Λ u x =
      ⨆ k, ‖(∑' m : ℕ, Λ k (fun _ => m) • u (fun _ => m) : TorusLp 1 p) x‖ₑ := by
  unfold torusMaximalSum
  refine iSup_congr fun k => ?_
  congr 3
  exact ((Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq (fun n => Λ k n • u n)).symm

/-- Bounded multiples of the blocks `𝒯_n f` are summable, indexed by `ℕ` (tex:734-741). -/
theorem summable_nat_torusBlock (hp : 1 < p) (hp' : p < ⊤) (lam : (Fin 1 → ℕ) → ℂ)
    (hlam : ∀ n, ‖lam n‖ ≤ 1) (g : TorusLp 1 p) :
    Summable fun m : ℕ => lam (fun _ => m) • torusBlock (fun _ => m) g := by
  obtain ⟨C, hC⟩ := exists_summable_torusBlock 1 hp hp'
  have := ((hC g).2 lam hlam).1
  exact (Equiv.summable_iff (Equiv.funUnique (Fin 1) ℕ).symm).2 this

/-- The mean `∫ f` has constant `L^p(𝕋)` norm at most `‖f‖_p` (tex:845-851). -/
theorem eLpNorm_const_integral_le (f : TorusLp 1 p) :
    eLpNorm (fun _ => ∫ t, f t ∂torusMeasure 1) p (torusMeasure 1) ≤
      eLpNorm f p (torusMeasure 1) := by
  have hp0 : p ≠ 0 := fun h0 => by
    have := (Fact.out : 1 ≤ p); rw [h0] at this; simp at this
  rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _)]
  simp only [measure_univ, ENNReal.one_rpow, mul_one]
  calc ‖∫ t, f t ∂torusMeasure 1‖ₑ ≤ ∫⁻ t, ‖f t‖ₑ ∂torusMeasure 1 :=
        eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm f 1 (torusMeasure 1) :=
        (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)).symm
    _ ≤ eLpNorm f p (torusMeasure 1) :=
        eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p)

/-- `‖𝒯_0 f‖_p ≤ ‖f‖_p` (tex:845-851). -/
theorem eLpNorm_torusBlock_zero_le (f : TorusLp 1 p) :
    eLpNorm (torusBlock (fun _ => 0) f) p (torusMeasure 1) ≤ eLpNorm f p (torusMeasure 1) := by
  have hb : blk 0 = {0} := by
    simp [blk, frequencyBlock]
    rfl
  have hc : UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin 1) → ℂ) 0 =
      ∫ t, f t ∂torusMeasure 1 := by
    have : UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin 1) → ℂ) 0 =
        ∫ t, UnitAddTorus.mFourier (-(0 : Fin 1 → ℤ)) t * f t ∂torusMeasure 1 := rfl
    rw [this]
    simp [UnitAddTorus.mFourier_zero]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_const_integral_le f)
  rw [torusBlock_const]
  filter_upwards [coeFn_torusMultiplier (p := p) (blk 0) (fun _ => 1) f] with t ht
  rw [ht, hb, Finset.sum_singleton, hc, UnitAddTorus.mFourier_zero]
  simp

/-- Lemma `down` (tex:881-884). -/
theorem torusBlock_shift_down (hp : 1 < p) (hp' : p < ⊤) (h : ℕ)
    (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (hΛ : ∀ k n, ‖Λ k n‖ ≤ 1) (A : ℝ≥0∞)
    (hA : ∀ f : TorusLp 1 p, eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p
      (torusMeasure 1) ≤ A * eLpNorm f p (torusMeasure 1)) (f : TorusLp 1 p) :
    eLpNorm (torusMaximalSum (shiftArray (fun _ => (h : ℤ)) Λ) fun n => torusBlock n f) p
      (torusMeasure 1) ≤ (A + 2) * eLpNorm f p (torusMeasure 1) := by
  have e1 : (torusMaximalSum (shiftArray (fun _ => (h : ℤ)) Λ) fun n => torusBlock n f) =
      fun x => ⨆ k, ‖(∑' n : ℕ, Λ k (fun _ => n + h) • torusBlock (fun _ => n) f :
        TorusLp 1 p) x‖ₑ := by
    funext x
    rw [torusMaximalSum_eq_nat]
    simp only [shiftArray_const_nat]
  have e2 : ∀ g : TorusLp 1 p, torusMaximalSum Λ (fun n => torusBlock n g) =
      fun x => ⨆ k, ‖(∑' n : ℕ, Λ k (fun _ => n) • torusBlock (fun _ => n) g :
        TorusLp 1 p) x‖ₑ := fun g => by
    funext x
    exact torusMaximalSum_eq_nat _ _ x
  rw [e1]
  refine eLpNorm_shift_dilation (measurePreserving_torusDilMap h) (torusDil p h)
    (coeFn_torusDil h) (eLpNorm_torusDil h) (fun m g => torusBlock (fun _ => m) g) h
    (fun k m => Λ k (fun _ => m)) (fun k m => hΛ _ _) ?_ ?_ ?_ eLpNorm_torusBlock_zero_le
    (fun k g => summable_nat_torusBlock hp hp' (Λ k) (hΛ k) g) f ?_ ?_
  · intro g n
    exact torusBlock_dil_shift hp' h (n + 1) (by omega) g
  · intro g m hm hmh
    exact torusBlock_dil_mid hp' h m hm hmh g
  · intro g
    exact torusBlock_dil_zero hp' h g
  · intro k
    have := summable_nat_torusBlock hp hp' (shiftArray (fun _ => (h : ℤ)) Λ k)
      (norm_shiftArray_le _ hΛ k) f
    simpa only [shiftArray_const_nat] using this
  · have := hA (torusDil p h f)
    rw [e2] at this
    exact this

end Down

end FourierHaarMultipliers
