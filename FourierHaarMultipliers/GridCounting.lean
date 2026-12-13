-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.NearField
public import FourierHaarMultipliers.DecayIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Grid counting for the near-field integral (tex:443-456)

The near field `J_0` is a union of `18` cells of the grid `2^{-n}ℤ`; on each cell `d_n` is a
tent of two linear pieces, so the integral of `(1 + 2^m d_n)^{-ρ}` over `J_0` is at most
`36` half-line tails (graph node `s-dn-count`).
-/

public section

open MeasureTheory

namespace FourierHaarMultipliers

/-- `d_n` is `2^{-n}`-periodic (tex:379, used at tex:443-447). -/
theorem gridDist_add_zpow (n : ℤ) (t : ℝ) :
    gridDist n (t + (2 : ℝ) ^ (-n)) = gridDist n t := by
  have hmul : (2 : ℝ) ^ n * (2 : ℝ) ^ (-n) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  rw [gridDist_def, gridDist_def, mul_add, hmul, Int.fract_add_one]

/-- The grid distance `d_n` is measurable. -/
theorem measurable_gridDist (n : ℤ) : Measurable (gridDist n) := by
  have hf : Measurable fun t : ℝ => Int.fract ((2 : ℝ) ^ n * t) :=
    measurable_fract.comp (measurable_const.mul measurable_id)
  exact measurable_const.mul (hf.min (measurable_const.sub hf))

private theorem measurable_decay (c ρ : ℝ) :
    Measurable fun s : ℝ => ENNReal.ofReal ((1 + c * s) ^ (-ρ)) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)

private theorem gridDist_cell {n : ℤ} {t : ℝ} {k : ℤ}
    (h1 : (k : ℝ) * (2 : ℝ) ^ (-n) ≤ t) (h2 : t < ((k : ℝ) + 1) * (2 : ℝ) ^ (-n)) :
    gridDist n t =
      min (t - (k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n) - t) := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hmul : (2 : ℝ) ^ (-n) * (2 : ℝ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  have hfl : ⌊(2 : ℝ) ^ n * t⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor
    · have := mul_le_mul_of_nonneg_left h1 (zpow_pos (by norm_num : (0:ℝ) < 2) n).le
      calc (k : ℝ) = (2 : ℝ) ^ n * ((k : ℝ) * (2 : ℝ) ^ (-n)) := by
            rw [mul_left_comm, mul_comm ((2:ℝ)^n), hmul, mul_one]
        _ ≤ _ := this
    · have := mul_lt_mul_of_pos_left h2 (zpow_pos (by norm_num : (0:ℝ) < 2) n)
      calc (2 : ℝ) ^ n * t < (2 : ℝ) ^ n * (((k : ℝ) + 1) * (2 : ℝ) ^ (-n)) := this
        _ = (k : ℝ) + 1 := by
            rw [mul_left_comm, mul_comm ((2:ℝ)^n), hmul, mul_one]
  have hf : Int.fract ((2 : ℝ) ^ n * t) = (2 : ℝ) ^ n * t - k := by
    rw [Int.fract, hfl]
  rw [gridDist_def, hf, mul_min_of_nonneg _ _ hc.le]
  congr 1
  · calc (2 : ℝ) ^ (-n) * ((2 : ℝ) ^ n * t - k) = ((2 : ℝ) ^ (-n) * (2 : ℝ) ^ n) * t
          - k * (2 : ℝ) ^ (-n) := by ring
      _ = _ := by rw [hmul, one_mul]
  · calc (2 : ℝ) ^ (-n) * (1 - ((2 : ℝ) ^ n * t - k)) = (2 : ℝ) ^ (-n) + k * (2 : ℝ) ^ (-n)
          - ((2 : ℝ) ^ (-n) * (2 : ℝ) ^ n) * t := by ring
      _ = _ := by rw [hmul, one_mul]; ring


/-- One half-line bound: the right-translated tail over `[a, a + w)`. -/
private theorem lintegral_Ico_translate_le (c ρ a w : ℝ) :
    ∫⁻ t in Set.Ico a (a + w), ENNReal.ofReal ((1 + c * (t - a)) ^ (-ρ)) ≤
      ∫⁻ s in Set.Ioi 0, ENNReal.ofReal ((1 + c * s) ^ (-ρ)) := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (-a)
  have h := hmp.setLIntegral_comp_preimage (measurableSet_Ioi (a := (0 : ℝ)))
    (measurable_decay c ρ)
  have hpre : (fun t : ℝ => t + -a) ⁻¹' Set.Ioi 0 = Set.Ioi a := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  rw [hpre] at h
  simp only [← sub_eq_add_neg] at h
  calc _ ≤ ∫⁻ t in Set.Ioi a, ENNReal.ofReal ((1 + c * (t - a)) ^ (-ρ)) := by
        rw [setLIntegral_congr Ioi_ae_eq_Ici]
        exact lintegral_mono_set Set.Ico_subset_Ici_self
    _ = _ := h

/-- The reflected half-line bound over `[a, b)`. -/
private theorem lintegral_Ico_reflect_le (c ρ a b : ℝ) :
    ∫⁻ t in Set.Ico a b, ENNReal.ofReal ((1 + c * (b - t)) ^ (-ρ)) ≤
      ∫⁻ s in Set.Ioi 0, ENNReal.ofReal ((1 + c * s) ^ (-ρ)) := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) b
  have h := hmp.setLIntegral_comp_preimage (measurableSet_Ioi (a := (0 : ℝ)))
    (measurable_decay c ρ)
  have hpre : (fun t : ℝ => b - t) ⁻¹' Set.Ioi 0 = Set.Iio b := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  rw [hpre] at h
  calc _ ≤ ∫⁻ t in Set.Iio b, ENNReal.ofReal ((1 + c * (b - t)) ^ (-ρ)) :=
        lintegral_mono_set Set.Ico_subset_Iio_self
    _ = _ := h

/-- One grid cell contributes at most twice the half-line tail. -/
private theorem lintegral_cell_le (n m : ℤ) (ρ : ℝ) (k : ℤ) :
    ∫⁻ t in Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n)),
        ENNReal.ofReal ((1 + (2 : ℝ) ^ m * gridDist n t) ^ (-ρ)) ≤
      2 * ∫⁻ s in Set.Ioi 0, ENNReal.ofReal ((1 + (2 : ℝ) ^ m * s) ^ (-ρ)) := by
  set a := (k : ℝ) * (2 : ℝ) ^ (-n) with ha
  set b := ((k : ℝ) + 1) * (2 : ℝ) ^ (-n) with hb
  have hab : b = a + (2 : ℝ) ^ (-n) := by rw [ha, hb]; ring
  set c := (2 : ℝ) ^ m with hcdef
  have hpt : ∀ t ∈ Set.Ico a b, ENNReal.ofReal ((1 + c * gridDist n t) ^ (-ρ)) ≤
      ENNReal.ofReal ((1 + c * (t - a)) ^ (-ρ)) + ENNReal.ofReal ((1 + c * (b - t)) ^ (-ρ)) := by
    intro t ht
    rw [gridDist_cell ht.1 ht.2]
    rcases min_choice (t - a) (b - t) with h | h
    · rw [h]; exact le_self_add
    · rw [h]; exact le_add_self
  calc _ ≤ ∫⁻ t in Set.Ico a b, (ENNReal.ofReal ((1 + c * (t - a)) ^ (-ρ)) +
        ENNReal.ofReal ((1 + c * (b - t)) ^ (-ρ))) := setLIntegral_mono' measurableSet_Ico hpt
    _ = (∫⁻ t in Set.Ico a b, ENNReal.ofReal ((1 + c * (t - a)) ^ (-ρ))) +
        ∫⁻ t in Set.Ico a b, ENNReal.ofReal ((1 + c * (b - t)) ^ (-ρ)) := by
        refine lintegral_add_left ?_ _
        exact ENNReal.measurable_ofReal.comp
          ((measurable_const.add (measurable_const.mul (measurable_id.sub_const a))).pow_const _)
    _ ≤ _ := by
        rw [two_mul]
        refine add_le_add ?_ (lintegral_Ico_reflect_le c ρ a b)
        rw [hab]
        exact lintegral_Ico_translate_le c ρ a _

/-- `N` consecutive grid cells contribute at most `N` times twice the tail. -/
private theorem lintegral_cells_le (n m : ℤ) (ρ : ℝ) (j : ℤ) (N : ℕ) :
    ∫⁻ t in Set.Ico ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + N) * (2 : ℝ) ^ (-n)),
        ENNReal.ofReal ((1 + (2 : ℝ) ^ m * gridDist n t) ^ (-ρ)) ≤
      N * (2 * ∫⁻ s in Set.Ioi 0, ENNReal.ofReal ((1 + (2 : ℝ) ^ m * s) ^ (-ρ))) := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Set.Ico ((j : ℝ) * (2 : ℝ) ^ (-n))
        (((j : ℝ) + ((N + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-n)) =
        Set.Ico ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + N) * (2 : ℝ) ^ (-n)) ∪
          Set.Ico (((j + N : ℤ) : ℝ) * (2 : ℝ) ^ (-n))
            ((((j + N : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-n)) := by
      have e : (j : ℝ) + ((N + 1 : ℕ) : ℝ) = ((j + N : ℤ) : ℝ) + 1 := by push_cast; ring
      have e2 : ((j + N : ℤ) : ℝ) = (j : ℝ) + N := by push_cast; ring
      rw [e, e2, Set.Ico_union_Ico_eq_Ico]
      · have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      · nlinarith
    rw [hsplit]
    refine (lintegral_union_le _ _ _).trans ?_
    have h2 := lintegral_cell_le n m ρ (j + N)
    calc _ ≤ _ := add_le_add ih h2
      _ = _ := by push_cast; ring

/-- Near-field decay integral (tex:443-456): since `J_0` is a union of `18` cells of the grid
`2^{-n}ℤ` and `d_n` takes each value at most twice per cell,
`∫_{J_0} (1 + 2^m d_n(t))^{-ρ} dt ≤ 36/(ρ-1) · 2^{-m}`. -/
theorem setLIntegral_nearField_one_add_gridDist_rpow_neg_le (n m : ℤ) (x : ℝ) {ρ : ℝ}
    (hρ : 1 < ρ) :
    ∫⁻ t in nearField n x, ENNReal.ofReal ((1 + (2 : ℝ) ^ m * gridDist n t) ^ (-ρ)) ≤
      ENNReal.ofReal (36 / (ρ - 1) * (2 : ℝ) ^ (-m)) := by
  obtain ⟨k, hk⟩ := exists_int_dyadicLeft (n - 1) x
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hL : dyadicLeft (n - 1) x = ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-n) := by
    rw [hk]; push_cast
    rw [show (2 : ℝ) ^ (-(n - 1)) = 2 * (2 : ℝ) ^ (-n) by
      rw [neg_sub]; exact two_zpow_one_sub n]
    ring
  have hset : nearField n x = Set.Ico (((2 * k - 8 : ℤ) : ℝ) * (2 : ℝ) ^ (-n))
      ((((2 * k - 8 : ℤ) : ℝ) + ((18 : ℕ) : ℝ)) * (2 : ℝ) ^ (-n)) := by
    rw [nearField_eq, hL]
    congr 1 <;> push_cast <;> ring
  have hT := lintegral_Ioi_one_add_mul_rpow_neg (c := (2 : ℝ) ^ m) (a := 0) (ρ := ρ)
    (zpow_pos (by norm_num) _) hρ le_rfl
  have hcm : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) _
  rw [hset]
  refine (lintegral_cells_le n m ρ _ 18).trans ?_
  rw [hT]
  have hρ' : 0 < ρ - 1 := by linarith
  have hval : (1 + (2 : ℝ) ^ m * 0) ^ (1 - ρ) / ((2 : ℝ) ^ m * (ρ - 1)) =
      (2 : ℝ) ^ (-m) / (ρ - 1) := by
    rw [mul_zero, add_zero, Real.one_rpow, zpow_neg]
    field_simp
  rw [hval]
  have e18 : ((18 : ℕ) : ENNReal) = ENNReal.ofReal 18 := by simp
  have e2 : (2 : ENNReal) = ENNReal.ofReal 2 := by simp
  rw [e18, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  refine le_of_eq (congrArg _ ?_)
  ring

end FourierHaarMultipliers
