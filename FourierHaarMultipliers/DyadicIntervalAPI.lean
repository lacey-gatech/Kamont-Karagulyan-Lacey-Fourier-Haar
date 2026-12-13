-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.DyadicInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# API for the dyadic interval `I_n(x)` (tex:285-290)

Basic interface for the frozen definitions
`FourierHaarMultipliers.dyadicLeft` and
`FourierHaarMultipliers.dyadicInterval`: the defining endpoint inequalities,
self-membership, measurability, volume, the grid structure of the left
endpoint, nesting across generations, the diameter bound, and the fact that
the interval depends only on the grid cell containing the point.

The frozen files under `FourierHaarMultipliers/Frozen/` are not modified;
everything here is derived. The guiding identity is
`x ∈ Set.Ico (k * 2 ^ (-n)) ((k + 1) * 2 ^ (-n)) ↔ ⌊2 ^ n * x⌋ = k`.
-/

public section

namespace FourierHaarMultipliers

/-- Unfolding lemma for `dyadicLeft`: the left endpoint is `2 ^ (-n)` times
the floor of `2 ^ n * x`. -/
theorem dyadicLeft_eq (n : ℤ) (x : ℝ) :
    dyadicLeft n x = (2 : ℝ) ^ (-n) * (⌊(2 : ℝ) ^ n * x⌋ : ℝ) := rfl

/-- Unfolding lemma for `dyadicInterval`: the half-open interval of length
`2 ^ (-n)` with left endpoint `dyadicLeft n x`. -/
theorem dyadicInterval_eq (n : ℤ) (x : ℝ) :
    dyadicInterval n x =
      Set.Ico (dyadicLeft n x) (dyadicLeft n x + (2 : ℝ) ^ (-n)) := rfl

/-- The left endpoint of the dyadic interval of generation `n` containing `x`
lies at or below `x`. -/
theorem dyadicLeft_le (n : ℤ) (x : ℝ) : dyadicLeft n x ≤ x := by
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  rw [dyadicLeft_eq, zpow_neg, inv_mul_le_iff₀ hn]
  exact Int.floor_le _

/-- `x` lies strictly below the right endpoint of the dyadic interval of
generation `n` containing it. -/
theorem lt_dyadicLeft_add (n : ℤ) (x : ℝ) :
    x < dyadicLeft n x + (2 : ℝ) ^ (-n) := by
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  rw [dyadicLeft_eq, zpow_neg, ← mul_add_one, lt_inv_mul_iff₀ hn]
  exact Int.lt_floor_add_one _

/-- `x` belongs to its own dyadic interval of every generation. -/
theorem mem_dyadicInterval_self (n : ℤ) (x : ℝ) : x ∈ dyadicInterval n x := by
  rw [dyadicInterval_eq, Set.mem_Ico]
  exact ⟨dyadicLeft_le n x, lt_dyadicLeft_add n x⟩

/-- Dyadic intervals are measurable. -/
theorem measurableSet_dyadicInterval (n : ℤ) (x : ℝ) :
    MeasurableSet (dyadicInterval n x) := by
  rw [dyadicInterval_eq]
  exact measurableSet_Ico

/-- A dyadic interval of generation `n` has Lebesgue measure `2 ^ (-n)`. -/
theorem volume_dyadicInterval (n : ℤ) (x : ℝ) :
    MeasureTheory.volume (dyadicInterval n x) =
      ENNReal.ofReal ((2 : ℝ) ^ (-n)) := by
  rw [dyadicInterval_eq, Real.volume_Ico]
  congr 1
  ring

/-- The left endpoint of a dyadic interval of generation `n` lies on the grid
`2 ^ (-n) ℤ`. -/
theorem exists_int_dyadicLeft (n : ℤ) (x : ℝ) :
    ∃ k : ℤ, dyadicLeft n x = (k : ℝ) * (2 : ℝ) ^ (-n) :=
  ⟨⌊(2 : ℝ) ^ n * x⌋, by rw [dyadicLeft_eq, mul_comm]⟩

/-- Membership in the dyadic interval of generation `n` around `x` is exactly
equality of the floors `⌊2 ^ n * y⌋ = ⌊2 ^ n * x⌋`: the two points lie in the
same cell of the grid `2 ^ (-n) ℤ`. -/
theorem mem_dyadicInterval_iff_floor_eq {n : ℤ} {x y : ℝ} :
    y ∈ dyadicInterval n x ↔ ⌊(2 : ℝ) ^ n * y⌋ = ⌊(2 : ℝ) ^ n * x⌋ := by
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  rw [dyadicInterval_eq, Set.mem_Ico, dyadicLeft_eq, Int.floor_eq_iff,
    zpow_neg, ← mul_add_one, inv_mul_le_iff₀ hn, lt_inv_mul_iff₀ hn]

/-- The dyadic interval depends only on the grid cell containing the point:
if `y ∈ I_n(x)` then `I_n(y) = I_n(x)`. -/
theorem dyadicInterval_eq_of_mem {n : ℤ} {x y : ℝ}
    (h : y ∈ dyadicInterval n x) : dyadicInterval n y = dyadicInterval n x := by
  rw [dyadicInterval_eq, dyadicInterval_eq, dyadicLeft_eq, dyadicLeft_eq,
    mem_dyadicInterval_iff_floor_eq.mp h]

/-- Two points of a common dyadic interval of generation `n` are within
`2 ^ (-n)` of each other; in particular any `u ∈ I_n(x)` satisfies
`|x - u| < 2 ^ (-n)`. -/
theorem abs_sub_lt_of_mem_dyadicInterval {n : ℤ} {x u : ℝ}
    (h : u ∈ dyadicInterval n x) : |x - u| < (2 : ℝ) ^ (-n) := by
  rw [dyadicInterval_eq, Set.mem_Ico] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := dyadicLeft_le n x
  have h4 := lt_dyadicLeft_add n x
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Dyadic intervals are nested: a dyadic interval of generation `n` is
contained in the coarser dyadic interval of any generation `m ≤ n` around the
same point. -/
theorem dyadicInterval_subset_of_le {m n : ℤ} (h : m ≤ n) (x : ℝ) :
    dyadicInterval n x ⊆ dyadicInterval m x := by
  intro y hy
  rw [mem_dyadicInterval_iff_floor_eq] at hy ⊢
  have hc : (0 : ℤ) ≤ 2 ^ (n - m).toNat := pow_nonneg (by norm_num) _
  have key : ∀ t : ℝ,
      ⌊(2 : ℝ) ^ m * t⌋ = ⌊(2 : ℝ) ^ n * t⌋ / ((2 : ℤ) ^ (n - m).toNat) := by
    intro t
    have hcast : (((2 : ℤ) ^ (n - m).toNat : ℤ) : ℝ) = (2 : ℝ) ^ (n - m) := by
      push_cast
      rw [← zpow_natCast (2 : ℝ) (n - m).toNat,
        Int.toNat_of_nonneg (sub_nonneg.mpr h)]
    have hpow : (2 : ℝ) ^ n / (2 : ℝ) ^ (n - m) = (2 : ℝ) ^ m := by
      rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      ring
    have hmul : (2 : ℝ) ^ m * t =
        ((2 : ℝ) ^ n * t) / (((2 : ℤ) ^ (n - m).toNat : ℤ) : ℝ) := by
      rw [hcast, ← hpow]
      ring
    rw [hmul, Int.floor_div_cast_of_nonneg hc]
  rw [key y, key x, hy]

/-- A dyadic interval of generation `n` is contained in its parent, the
dyadic interval of generation `n - 1` around the same point. -/
theorem dyadicInterval_subset (n : ℤ) (x : ℝ) :
    dyadicInterval n x ⊆ dyadicInterval (n - 1) x :=
  dyadicInterval_subset_of_le (sub_one_lt n).le x

end FourierHaarMultipliers
