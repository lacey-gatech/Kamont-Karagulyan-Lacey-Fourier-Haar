-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.HaarFunction

import FourierHaarMultipliers.DyadicIntervalAPI
import FourierHaarMultipliers.TensorHaarKernel
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Provider for the Haar block expansion

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/HaarBlockExpansion.lean`
(tex:201-202). The key one-dimensional identity is
`2^n 𝟙[⌊2^n y⌋ = ⌊2^n x⌋] - 2^{n-1} 𝟙[⌊2^{n-1} y⌋ = ⌊2^{n-1} x⌋]` = product of two Haar values:
the kernel of `ΔH_n` is `h_{n-1,k}(x) h_{n-1,k}(y)` with `k = ⌊2^{n-1} x⌋`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal

private lemma floor_two_mul (u : ℝ) :
    (u - ⌊u⌋ < 1 / 2 ∧ ⌊2 * u⌋ = 2 * ⌊u⌋) ∨ (1 / 2 ≤ u - ⌊u⌋ ∧ ⌊2 * u⌋ = 2 * ⌊u⌋ + 1) := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  rcases lt_or_ge (u - ⌊u⌋) (1 / 2) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  · refine Or.inr ⟨h, ?_⟩
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

private lemma mother_of_ne {v : ℝ} {k : ℤ} (h : ⌊v⌋ ≠ k) : haarMother (v - k) = 0 := by
  have : ¬ (0 ≤ v - k ∧ v - k < 1) := by
    rintro ⟨a, b⟩; exact h (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩)
  unfold haarMother
  have h1 : ¬ (0 ≤ v - k ∧ v - k < 1 / 2) := fun ⟨a, b⟩ => this ⟨a, by linarith⟩
  have h2 : ¬ (1 / 2 ≤ v - k ∧ v - k < 1) := fun ⟨a, b⟩ => this ⟨by linarith, b⟩
  simp only [h1, h2, ↓reduceIte]

private lemma mother_lt {v : ℝ} (h : v - ⌊v⌋ < 1 / 2) : haarMother (v - ⌊v⌋) = 1 := by
  unfold haarMother
  have h1 : 0 ≤ v - ⌊v⌋ ∧ v - ⌊v⌋ < 1 / 2 := ⟨by linarith [Int.floor_le v], h⟩
  simp only [h1, and_self, ↓reduceIte]

private lemma mother_ge {v : ℝ} (h : 1 / 2 ≤ v - ⌊v⌋) : haarMother (v - ⌊v⌋) = -1 := by
  unfold haarMother
  have h1 : ¬ (0 ≤ v - ⌊v⌋ ∧ v - ⌊v⌋ < 1 / 2) := fun a => absurd a.2 (not_lt.2 h)
  have h2 : 1 / 2 ≤ v - ⌊v⌋ ∧ v - ⌊v⌋ < 1 := ⟨h, by linarith [Int.lt_floor_add_one v]⟩
  simp only [h1, h2, and_self, ↓reduceIte]

private lemma mother_identity (u v : ℝ) :
    (if ⌊2 * v⌋ = ⌊2 * u⌋ then (2:ℝ) else 0) - (if ⌊v⌋ = ⌊u⌋ then 1 else 0) =
    haarMother (u - ⌊u⌋) * haarMother (v - ⌊u⌋) := by
  by_cases h : ⌊v⌋ = ⌊u⌋
  · rw [← h]
    rcases floor_two_mul u with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases floor_two_mul v with ⟨b, b'⟩ | ⟨b, b'⟩
    · rw [h, mother_lt a, ← h, mother_lt b, a', b', h]; norm_num
    · rw [h, mother_lt a, ← h, mother_ge b, a', b', h]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · rw [h, mother_ge a, ← h, mother_lt b, a', b', h]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · rw [h, mother_ge a, ← h, mother_ge b, a', b', h]; norm_num
  · have hne : ¬ (⌊2 * v⌋ = ⌊2 * u⌋) := by
      intro h2
      rcases floor_two_mul u with ⟨-, a'⟩ | ⟨-, a'⟩ <;>
        rcases floor_two_mul v with ⟨-, b'⟩ | ⟨-, b'⟩ <;> omega
    rw [mother_of_ne h, mul_zero]
    simp only [h, hne, ↓reduceIte, sub_zero]

private lemma haarKernel_eq_mother (n : ℤ) (x y : ℝ) : haarKernel n x y =
    ((((2:ℝ) ^ (((n - 1 : ℤ) : ℝ) / 2) *
        haarMother ((2:ℝ) ^ (n-1) * x - ⌊(2:ℝ) ^ (n-1) * x⌋)) *
     ((2:ℝ) ^ (((n - 1 : ℤ) : ℝ) / 2) *
        haarMother ((2:ℝ) ^ (n-1) * y - ⌊(2:ℝ) ^ (n-1) * x⌋)) : ℝ) : ℂ) := by
  have e2 : (2:ℝ) ^ n = 2 * 2 ^ (n-1) := by
    rw [← zpow_one_add₀ (two_ne_zero' ℝ)]; congr 1; ring
  have e1 : (2:ℝ) ^ (((n - 1 : ℤ) : ℝ) / 2) * (2:ℝ) ^ (((n - 1 : ℤ) : ℝ) / 2) = 2 ^ (n-1) := by
    rw [← Real.rpow_add two_pos, add_halves, Real.rpow_intCast]
  have h := mother_identity ((2:ℝ) ^ (n-1) * x) ((2:ℝ) ^ (n-1) * y)
  have : haarKernel n x y = (((2:ℝ) ^ (n-1) *
      ((if ⌊2 * ((2:ℝ) ^ (n-1) * y)⌋ = ⌊2 * ((2:ℝ) ^ (n-1) * x)⌋ then (2:ℝ) else 0)
      - (if ⌊(2:ℝ) ^ (n-1) * y⌋ = ⌊(2:ℝ) ^ (n-1) * x⌋ then 1 else 0)) : ℝ) : ℂ) := by
    classical
    unfold haarKernel
    simp only [Set.indicator_apply, mem_dyadicInterval_iff_floor_eq]
    rw [e2, mul_assoc, mul_assoc]
    split_ifs <;> push_cast <;> ring
  rw [this, h, ← e1]
  congr 1; ring

/-- `ΔH_𝐧` is the projection onto the Haar block `{h_{𝐧-𝟏,𝐤} : 𝐤 ∈ ℤ^d}` (tex:201-202). At each
`𝐱` at most one term of the sum is not zero. Provider of the frozen
`FourierHaarMultipliers.haarBlock_ae_eq_tsum_haarFunction`. -/
theorem haarBlock_ae_eq_tsum_haarFunction :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (n : Fin d → ℤ) (f : LpSpace d p),
      haarBlock n f =ᵐ[volume] fun x =>
        ∑' k : Fin d → ℤ,
          (∫ y, (haarFunction (n - 1) k y : ℂ) * f y) * haarFunction (n - 1) k x := by
  intro d p _ hp hp' n f
  rw [haarBlock_eq_haarL hp hp']
  refine (coeFn_tensorL hp hp' (fun j => isSchurKernel_haarKernel _) f).trans
    (Filter.Eventually.of_forall fun x => ?_)
  set k0 : Fin d → ℤ := fun j => ⌊(2:ℝ) ^ (n j - 1) * x j⌋
  change _ = ∑' k : Fin d → ℤ, _
  rw [tsum_eq_single k0]
  · unfold tensorIntegral
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [haarKernel_eq_mother, haarFunction, Pi.sub_apply, Pi.one_apply]
    push_cast
    rw [Finset.prod_mul_distrib]
    ring
  · intro k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
    have : haarFunction (n - 1) k x = 0 := by
      unfold haarFunction
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [Pi.sub_apply, Pi.one_apply, mother_of_ne (Ne.symm hj), mul_zero]
    rw [this, Complex.ofReal_zero, mul_zero]

end FourierHaarMultipliers.Internal
