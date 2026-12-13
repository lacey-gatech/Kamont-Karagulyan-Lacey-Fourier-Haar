-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.FrequencyBlock
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Dyadic block indices of integers and unit cells

The index `n` of the block `Δ_n` containing an integer `j`, and of the block containing the open
unit interval `(j, j+1)` (tex:721-726; used in the transfer of tex:717-1006).
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The index `n` with `j ∈ Δ_n`. -/
def freqIndex (j : ℤ) : ℕ := Nat.size j.natAbs

/-- The index of the dyadic block that contains the open interval `(j, j+1)`: `n` with
`2^{n-1} ≤ j < 2^n` for `j ≥ 1`, `0` for `j = 0` and `j = -1`, and
`2^{n-1} ≤ -j-1 < 2^n` for `j ≤ -2`. -/
def cellIndex (j : ℤ) : ℕ := if 0 ≤ j then Nat.size j.toNat else Nat.size (-j - 1).toNat

private theorem size_eq_of_bounds {a k : ℕ} (h1 : 2 ^ k ≤ a) (h2 : a < 2 ^ (k + 1)) :
    Nat.size a = k + 1 :=
  le_antisymm (Nat.size_le.2 h2) (Nat.lt_size.2 h1)

private theorem size_eq_succ_iff {a k : ℕ} :
    Nat.size a = k + 1 ↔ 2 ^ k ≤ a ∧ a < 2 ^ (k + 1) := by
  constructor
  · intro h
    exact ⟨Nat.lt_size.1 (by omega), Nat.size_le.1 (by omega)⟩
  · exact fun h => size_eq_of_bounds h.1 h.2

/-- `j ∈ Δ_n` iff `n` is the index of `j` (tex:721-726). -/
theorem mem_frequencyBlock_iff {n : ℕ} {j : ℤ} : j ∈ frequencyBlock n ↔ freqIndex j = n := by
  cases n with
  | zero =>
    simp only [frequencyBlock, Finset.mem_singleton, freqIndex, Nat.size_eq_zero,
      Int.natAbs_eq_zero]
  | succ n =>
    simp only [frequencyBlock, Finset.mem_filter, Finset.mem_Ioo, freqIndex, size_eq_succ_iff]
    have hc : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
    have e1 : 2 ^ n ≤ j.natAbs ↔ (2 : ℤ) ^ n ≤ |j| := by rw [← hc]; norm_cast
    have e2 : j.natAbs < 2 ^ (n + 1) ↔ (-(2 : ℤ) ^ (n + 1) < j ∧ j < 2 ^ (n + 1)) := by
      rw [← abs_lt, ← hc]; norm_cast
    rw [e1, e2, and_comm]

/-- For `j ≥ 0` the cell `(j, j+1)` lies in the block of `j`. -/
theorem cellIndex_of_nonneg {j : ℤ} (hj : 0 ≤ j) : cellIndex j = freqIndex j := by
  simp only [cellIndex, freqIndex, hj, ite_true]
  congr 1
  omega

/-- For `j < 0` the cell `(j-1, j)` lies in the block of `j`. -/
theorem cellIndex_sub_one_of_neg {j : ℤ} (hj : j < 0) : cellIndex (j - 1) = freqIndex j := by
  have h : ¬ (0 ≤ j - 1) := by omega
  simp only [cellIndex, freqIndex, h, ite_false]
  congr 1
  omega

/-- For `j < 0` the cell `(j, j+1)` lies in the block of `j+1`. -/
theorem cellIndex_of_neg {j : ℤ} (hj : j < 0) : cellIndex j = freqIndex (j + 1) := by
  have h : ¬ (0 ≤ j) := by omega
  simp only [cellIndex, freqIndex, h, ite_false]
  congr 1
  omega

/-- If `2^m < |ξ| ≤ 2^{m+1}` and `ξ` is not an integer, the cell containing `ξ` lies in the
block `Δ_{m+1}` (or `Δ_0` for `m < 0`). -/
theorem cellIndex_floor {m : ℤ} {ξ : ℝ} (h1 : (2 : ℝ) ^ m < |ξ|) (h2 : |ξ| ≤ (2 : ℝ) ^ (m + 1))
    (h3 : ∀ j : ℤ, (j : ℝ) ≠ ξ) : cellIndex ⌊ξ⌋ = (m + 1).toNat := by
  have hfl : (⌊ξ⌋ : ℝ) < ξ := lt_of_le_of_ne (Int.floor_le ξ) (h3 _)
  have hfl2 : ξ < ⌊ξ⌋ + 1 := Int.lt_floor_add_one ξ
  rcases lt_or_ge m 0 with hm | hm
  · -- `0 < |ξ| < 1`
    have hm1 : m + 1 ≤ 0 := by omega
    have hp : (2 : ℝ) ^ (m + 1) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hm1
    have hpos : 0 < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have hξ0 : 0 < |ξ| := lt_trans hpos h1
    have hξ1 : |ξ| < 1 := by
      refine lt_of_le_of_ne (h2.trans hp) fun h => ?_
      rcases abs_cases ξ with ⟨h', _⟩ | ⟨h', _⟩
      · exact h3 1 (by rw [← h']; exact_mod_cast h.symm)
      · exact h3 (-1) (by push_cast; linarith)
    have hto : (m + 1).toNat = 0 := by omega
    rw [hto]
    rcases lt_or_gt_of_ne (abs_pos.1 hξ0) with hneg | hpos'
    · have hb : -1 < ξ := by rw [abs_of_neg hneg] at hξ1; linarith
      have : ⌊ξ⌋ = -1 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
      rw [this]; rfl
    · have hb : ξ < 1 := by rw [abs_of_pos hpos'] at hξ1; linarith
      have : ⌊ξ⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
      rw [this]; rfl
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have hto : ((k : ℤ) + 1).toNat = k + 1 := by omega
    rw [hto]
    have e1 : (2 : ℝ) ^ ((k : ℤ)) = ((2 ^ k : ℕ) : ℝ) := by rw [zpow_natCast]; push_cast; rfl
    have e2 : (2 : ℝ) ^ ((k : ℤ) + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [zpow_add_one₀ (by norm_num), zpow_natCast]; push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    generalize hA : 2 ^ k = A at h1
    generalize hB : 2 ^ (k + 1) = B at h2
    rcases lt_or_gt_of_ne (abs_pos.1 (lt_of_le_of_lt (Nat.cast_nonneg _) h1)) with hneg | hpos
    · rw [abs_of_neg hneg] at h1 h2
      have hj : ⌊ξ⌋ < 0 := by
        rw [Int.floor_lt]; push_cast; linarith
      have hA' : (A : ℤ) < -⌊ξ⌋ := by
        have : (A : ℝ) < -⌊ξ⌋ := by linarith
        exact_mod_cast this
      have hB' : -⌊ξ⌋ - 1 < (B : ℤ) := by
        have : (-⌊ξ⌋ - 1 : ℝ) < B := by linarith
        exact_mod_cast this
      have hnn : ¬ (0 ≤ ⌊ξ⌋) := by omega
      simp only [cellIndex, hnn, ite_false]
      exact size_eq_of_bounds (by rw [hA]; omega) (by rw [hB]; omega)
    · rw [abs_of_pos hpos] at h1 h2
      have hA' : (A : ℤ) ≤ ⌊ξ⌋ := Int.le_floor.2 (by push_cast; exact h1.le)
      have hB' : ⌊ξ⌋ < (B : ℤ) := by
        have : (⌊ξ⌋ : ℝ) < B := by linarith
        exact_mod_cast this
      have hnn : 0 ≤ ⌊ξ⌋ := by omega
      simp only [cellIndex, hnn, ite_true]
      exact size_eq_of_bounds (by rw [hA]; omega) (by rw [hB]; omega)

end FourierHaarMultipliers
