-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.DyadicInterval
public import FourierHaarMultipliers.DyadicIntervalAPI
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The near field `J_0(n, x)` and the grid distance `d_n` (tex:325-337, tex:379)

Proof-internal objects for the kernel estimates of Lemma 2.3.

* `nearField n x` is the near field `J_0 = J_0(n, x) := 9 I_{n-1}(x)` of
  display (J0) (tex:325-329): the union of the dyadic interval `I_{n-1}(x)`
  with its four neighbours of the same length `2^{1-n}` on each side, so that
  `|J_0| = 18 · 2^{-n}`.
* `farcond` is the far-field geometry of display (farcond) (tex:330-336): for
  `t ∉ J_0` and `u, u' ∈ I_{n-1}(x)` one has `|u - t| ≥ 8 · 2^{-n} > 2|u - u'|`
  and `|u - t| ∼ |x - t|`. The source writes the comparability as `∼`; here it
  is landed with the explicit constant `2` in each direction
  (`|u - t| ≤ 2|x - t|` and `|x - t| ≤ 2|u - t|`), which the geometry supplies
  with room to spare since `|x - u| < 2^{1-n} ≤ |u - t|/4`.
* `gridDist n t` is the grid distance
  `d_n(t) = dist(t, 2^{-n}ℤ) = min_{j ∈ ℤ} |t - j·2^{-n}|` of tex:379,
  realised explicitly through the fractional part of `2^n t`.

These are ordinary definitions (not frozen); the frozen files under
`FourierHaarMultipliers/Frozen/` are not modified.
-/

public section

namespace FourierHaarMultipliers

/-- `2^{1-n} = 2 · 2^{-n}` in `ℝ`: the length of a dyadic interval of
generation `n - 1` in units of `2^{-n}`. -/
theorem two_zpow_one_sub (n : ℤ) : (2 : ℝ) ^ (1 - n) = 2 * (2 : ℝ) ^ (-n) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg]
  ring

/-- The near field `J_0 = J_0(n, x) := 9 I_{n-1}(x)` (tex:325-329, display
(J0)): the union of `I_{n-1}(x)` with its four neighbours of the same length
`2^{1-n}` on each side, a half-open interval of length `9 · 2^{1-n} =
18 · 2^{-n}`. -/
@[expose] noncomputable def nearField (n : ℤ) (x : ℝ) : Set ℝ :=
  Set.Ico (dyadicLeft (n - 1) x - 4 * (2 : ℝ) ^ (1 - n))
    (dyadicLeft (n - 1) x + 5 * (2 : ℝ) ^ (1 - n))

/-- Unfolding lemma for `nearField`. -/
theorem nearField_def (n : ℤ) (x : ℝ) :
    nearField n x =
      Set.Ico (dyadicLeft (n - 1) x - 4 * (2 : ℝ) ^ (1 - n))
        (dyadicLeft (n - 1) x + 5 * (2 : ℝ) ^ (1 - n)) := rfl

/-- The near field in units of `2^{-n}`: the half-open interval reaching
`8 · 2^{-n}` to the left and `10 · 2^{-n}` to the right of the left endpoint
of `I_{n-1}(x)`. -/
theorem nearField_eq (n : ℤ) (x : ℝ) :
    nearField n x =
      Set.Ico (dyadicLeft (n - 1) x - 8 * (2 : ℝ) ^ (-n))
        (dyadicLeft (n - 1) x + 10 * (2 : ℝ) ^ (-n)) := by
  rw [nearField_def, two_zpow_one_sub]
  congr 1 <;> ring

/-- The central dyadic interval `I_{n-1}(x)` is contained in the near field
`J_0(n, x)` (tex:325-329). -/
theorem dyadicInterval_pred_subset_nearField (n : ℤ) (x : ℝ) :
    dyadicInterval (n - 1) x ⊆ nearField n x := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have h2 : (2 : ℝ) ^ (-(n - 1)) = 2 * (2 : ℝ) ^ (-n) := by
    rw [neg_sub]; exact two_zpow_one_sub n
  intro y hy
  rw [dyadicInterval_eq, Set.mem_Ico, h2] at hy
  rw [nearField_eq, Set.mem_Ico]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- `x` belongs to its own near field `J_0(n, x)`. -/
theorem mem_nearField_self (n : ℤ) (x : ℝ) : x ∈ nearField n x :=
  dyadicInterval_pred_subset_nearField n x (mem_dyadicInterval_self (n - 1) x)

/-- The near field is measurable. -/
theorem measurableSet_nearField (n : ℤ) (x : ℝ) :
    MeasurableSet (nearField n x) := by
  rw [nearField_def]
  exact measurableSet_Ico

/-- The near field has Lebesgue measure `|J_0| = 18 · 2^{-n}` (tex:328-329). -/
theorem volume_nearField (n : ℤ) (x : ℝ) :
    MeasureTheory.volume (nearField n x) =
      ENNReal.ofReal (18 * (2 : ℝ) ^ (-n)) := by
  rw [nearField_eq, Real.volume_Ico]
  congr 1
  ring

/-- The near field is contained in the open interval reaching `9 · 2^{-n}` to
the left and `10 · 2^{-n}` to the right of the left endpoint of `I_{n-1}(x)`,
an open interval of length `19 · 2^{-n}` containing `x`. -/
theorem nearField_subset_Ioo (n : ℤ) (x : ℝ) :
    nearField n x ⊆
      Set.Ioo (dyadicLeft (n - 1) x - 9 * (2 : ℝ) ^ (-n))
        (dyadicLeft (n - 1) x + 10 * (2 : ℝ) ^ (-n)) := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  intro y hy
  rw [nearField_eq, Set.mem_Ico] at hy
  rw [Set.mem_Ioo]
  exact ⟨by linarith [hy.1], hy.2⟩

/-- Packaging for the maximal-function bound `avg_{J_0} |g| ≲ M g(x)`: the
near field `J_0(n, x)` lies inside an open interval containing `x` of length
at most `19 · 2^{-n}`. -/
theorem exists_Ioo_nearField_subset (n : ℤ) (x : ℝ) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ nearField n x ⊆ Set.Ioo a b ∧
      b - a ≤ 19 * (2 : ℝ) ^ (-n) := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have h2 : (2 : ℝ) ^ (-(n - 1)) = 2 * (2 : ℝ) ^ (-n) := by
    rw [neg_sub]; exact two_zpow_one_sub n
  refine ⟨dyadicLeft (n - 1) x - 9 * (2 : ℝ) ^ (-n),
    dyadicLeft (n - 1) x + 10 * (2 : ℝ) ^ (-n), ?_, ?_,
    nearField_subset_Ioo n x, by linarith⟩
  · have h := dyadicLeft_le (n - 1) x
    linarith
  · have h := lt_dyadicLeft_add (n - 1) x
    rw [h2] at h
    linarith

/-- The far-field condition (tex:330-336, display (farcond)): if
`t ∉ J_0(n, x)` and `u, u' ∈ I_{n-1}(x)`, then `|u - t| ≥ 8 · 2^{-n}`, the
`u2`-regime condition `2|u - u'| < |u - t|` holds, and `|u - t|` and `|x - t|`
are comparable. The source writes the comparability as `|u - t| ∼ |x - t|`;
here it is landed with the explicit constant `2` in each direction. -/
theorem farcond {n : ℤ} {x t u u' : ℝ} (ht : t ∉ nearField n x)
    (hu : u ∈ dyadicInterval (n - 1) x) (hu' : u' ∈ dyadicInterval (n - 1) x) :
    8 * (2 : ℝ) ^ (-n) ≤ |u - t| ∧ 2 * |u - u'| < |u - t| ∧
      |u - t| ≤ 2 * |x - t| ∧ |x - t| ≤ 2 * |u - t| := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have h2 : (2 : ℝ) ^ (-(n - 1)) = 2 * (2 : ℝ) ^ (-n) := by
    rw [neg_sub]; exact two_zpow_one_sub n
  have hx := mem_dyadicInterval_self (n - 1) x
  rw [dyadicInterval_eq, Set.mem_Ico, h2] at hu hu' hx
  rw [nearField_eq, Set.mem_Ico, not_and_or, not_le, not_lt] at ht
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hu'1, hu'2⟩ := hu'
  obtain ⟨hx1, hx2⟩ := hx
  have huu' : |u - u'| < 2 * (2 : ℝ) ^ (-n) := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  rcases ht with htl | htr
  · -- `t` lies to the left of the near field.
    have e1 : |u - t| = u - t := abs_of_pos (by linarith)
    have e2 : |x - t| = x - t := abs_of_pos (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; linarith
    · rw [e1]; linarith
    · rw [e1, e2]; linarith
    · rw [e1, e2]; linarith
  · -- `t` lies to the right of the near field.
    have e1 : |u - t| = t - u := by
      rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    have e2 : |x - t| = t - x := by
      rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; linarith
    · rw [e1]; linarith
    · rw [e1, e2]; linarith
    · rw [e1, e2]; linarith

/-- The grid distance `d_n(t) = dist(t, 2^{-n}ℤ) = min_{j ∈ ℤ} |t - j·2^{-n}|`
(tex:379), realised explicitly: `2^n t` sits at fractional part
`Int.fract (2^n t)` inside its grid cell, and the nearer endpoint is at
distance `min (Int.fract (2^n t)) (1 - Int.fract (2^n t))` in units of
`2^{-n}`. The lemmas `gridDist_nonneg`, `gridDist_le`, and `gridDist_le_half`
provide the distance-to-the-grid interface. -/
@[expose] noncomputable def gridDist (n : ℤ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-n) *
    min (Int.fract ((2 : ℝ) ^ n * t)) (1 - Int.fract ((2 : ℝ) ^ n * t))

/-- Unfolding lemma for `gridDist`. -/
theorem gridDist_def (n : ℤ) (t : ℝ) :
    gridDist n t =
      (2 : ℝ) ^ (-n) *
        min (Int.fract ((2 : ℝ) ^ n * t)) (1 - Int.fract ((2 : ℝ) ^ n * t)) :=
  rfl

/-- The grid distance is nonnegative. -/
theorem gridDist_nonneg (n : ℤ) (t : ℝ) : 0 ≤ gridDist n t := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have h1 : Int.fract ((2 : ℝ) ^ n * t) < 1 := Int.fract_lt_one _
  rw [gridDist_def]
  exact mul_nonneg hc.le (le_min (Int.fract_nonneg _) (by linarith))

/-- `gridDist n t` is a lower bound for the distance from `t` to every point
`j · 2^{-n}` of the grid `2^{-n}ℤ` (tex:379). -/
theorem gridDist_le (n : ℤ) (t : ℝ) (j : ℤ) :
    gridDist n t ≤ |t - (j : ℝ) * (2 : ℝ) ^ (-n)| := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hmul : (2 : ℝ) ^ (-n) * (2 : ℝ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  have hkey : t - (j : ℝ) * (2 : ℝ) ^ (-n) =
      (2 : ℝ) ^ (-n) * ((2 : ℝ) ^ n * t - (j : ℝ)) := by
    calc t - (j : ℝ) * (2 : ℝ) ^ (-n)
        = (2 : ℝ) ^ (-n) * (2 : ℝ) ^ n * t - (j : ℝ) * (2 : ℝ) ^ (-n) := by
          rw [hmul, one_mul]
      _ = (2 : ℝ) ^ (-n) * ((2 : ℝ) ^ n * t - (j : ℝ)) := by ring
  rw [gridDist_def, hkey, abs_mul, abs_of_pos hc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  set s := (2 : ℝ) ^ n * t with hs
  have hfl : (⌊s⌋ : ℝ) = s - Int.fract s := by
    have h := Int.self_sub_floor s
    linarith
  have h0 : (0 : ℝ) ≤ Int.fract s := Int.fract_nonneg s
  have h1 : Int.fract s < 1 := Int.fract_lt_one s
  rcases le_or_gt j ⌊s⌋ with hj | hj
  · have hj' : (j : ℝ) ≤ (⌊s⌋ : ℝ) := by exact_mod_cast hj
    calc min (Int.fract s) (1 - Int.fract s) ≤ Int.fract s := min_le_left _ _
      _ ≤ s - (j : ℝ) := by linarith
      _ ≤ |s - (j : ℝ)| := le_abs_self _
  · have hj0 : ⌊s⌋ + 1 ≤ j := Int.add_one_le_iff.mpr hj
    have hj' : (⌊s⌋ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj0
    calc min (Int.fract s) (1 - Int.fract s)
        ≤ 1 - Int.fract s := min_le_right _ _
      _ ≤ (j : ℝ) - s := by linarith
      _ ≤ |s - (j : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _

/-- The nearest grid point lies within half a cell: `d_n(t) ≤ 2^{-n}/2`. -/
theorem gridDist_le_half (n : ℤ) (t : ℝ) : gridDist n t ≤ (2 : ℝ) ^ (-n) / 2 := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hmin : min (Int.fract ((2 : ℝ) ^ n * t))
      (1 - Int.fract ((2 : ℝ) ^ n * t)) ≤ 1 / 2 := by
    rcases le_total (Int.fract ((2 : ℝ) ^ n * t)) (1 / 2) with h | h
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  rw [gridDist_def]
  calc (2 : ℝ) ^ (-n) *
      min (Int.fract ((2 : ℝ) ^ n * t)) (1 - Int.fract ((2 : ℝ) ^ n * t))
      ≤ (2 : ℝ) ^ (-n) * (1 / 2) := mul_le_mul_of_nonneg_left hmin hc.le
    _ = (2 : ℝ) ^ (-n) / 2 := by ring

end FourierHaarMultipliers
