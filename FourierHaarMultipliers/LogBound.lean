-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.BoundedArrays
public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.MaximalSum

import FourierHaarMultipliers.LogUpperBound
import FourierHaarMultipliers.RademacherExample
import FourierHaarMultipliers.Frozen.MaximalEquivalence

/-!
# The sharp logarithmic bound for `N` multipliers

Theorem T4 (tex:248-255). The upper bound for `ℋ*_Λ` is `exists_maximalSum_haarBlock_le_log`, the
lower bound is the Rademacher example `exists_boundedArrays_haarBlock_ge_log`, and the bounds for
`𝒯*_Λ` follow from the frozen Theorem T1.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- Theorem T4 (tex:248-255): for `N ≥ 2` the suprema over `Λ ∈ 𝕃_N^d` of the norms of `ℋ*_Λ` and
of `𝒯*_Λ` on `L^p(ℝ^d)` are both comparable to `(1 + log N)^{d/2}`, with a constant `C` that
depends on `d` and `p` only. The first two clauses are the upper bounds for every `Λ`; the last one
gives one `Λ`, with entries `0` and `1`, for which both norms are that large. All sums converge, by
`maximalSum_blockMultiplier_equiv_haar`. -/
theorem maximalSum_boundedArrays_log_bounds :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∃ C : ℝ≥0,
      ∀ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) → ∀ N : ℕ, 2 ≤ N →
        (∀ Λ ∈ boundedArrays N d, ∀ f : LpSpace d p,
          eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤
            C * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume) ∧
        (∀ Λ ∈ boundedArrays N d, ∀ f : LpSpace d p,
          eLpNorm (maximalSum Λ fun n => T n f) p volume ≤
            C * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume) ∧
        ∃ Λ ∈ boundedArrays N d, (∀ k n, Λ k n = 0 ∨ Λ k n = 1) ∧ ∀ A : ℝ≥0∞,
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤ A * eLpNorm f p volume) →
            ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) ≤ C * A) ∧
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => T n f) p volume ≤ A * eLpNorm f p volume) →
            ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) ≤ C * A) := by
  intro d p _ hp hp'
  obtain ⟨C₁, h₁⟩ := exists_maximalSum_haarBlock_le_log d hp hp'
  obtain ⟨C₂, h₂⟩ := exists_boundedArrays_haarBlock_ge_log d hp hp'
  obtain ⟨C₃, h₃⟩ := FourierHaarMultipliers.maximalSum_blockMultiplier_equiv_haar d hp hp'
  refine ⟨C₁ + C₃ * C₁ + C₂ + C₂ * C₃, fun T hT N hN => ?_⟩
  set L : ℝ≥0∞ := ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) with hL
  have c₁ : (C₁ : ℝ≥0∞) ≤ ((C₁ + C₃ * C₁ + C₂ + C₂ * C₃ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_add_right (le_add_right le_self_add)
  have c₂ : (C₃ : ℝ≥0∞) * C₁ ≤ ((C₁ + C₃ * C₁ + C₂ + C₂ * C₃ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_add_right (le_add_right le_add_self)
  have c₃ : (C₂ : ℝ≥0∞) ≤ ((C₁ + C₃ * C₁ + C₂ + C₂ * C₃ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_add_right le_add_self
  have c₄ : (C₂ : ℝ≥0∞) * C₃ ≤ ((C₁ + C₃ * C₁ + C₂ + C₂ * C₃ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_add_self
  have lower : ∀ Λ : ℕ → (Fin d → ℤ) → ℂ, ∀ f : LpSpace d p, f ≠ 0 →
      L * eLpNorm f p volume ≤ C₂ * eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume →
      ∀ A : ℝ≥0∞, (∀ g : LpSpace d p,
        eLpNorm (maximalSum Λ fun n => haarBlock n g) p volume ≤ A * eLpNorm g p volume) →
      L ≤ C₂ * A := by
    intro Λ f hf hfL A hA
    have h0 : eLpNorm f p volume ≠ 0 := by
      rw [← Lp.eNorm_def]
      exact eNorm_ne_zero.2 hf
    refine (ENNReal.mul_le_mul_iff_left h0 (Lp.eLpNorm_ne_top f)).1 ?_
    calc L * eLpNorm f p volume
        ≤ C₂ * eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume := hfL
      _ ≤ C₂ * (A * eLpNorm f p volume) := by gcongr; exact hA f
      _ = C₂ * A * eLpNorm f p volume := by ring
  refine ⟨fun Λ hΛ f => ?_, fun Λ hΛ f => ?_, ?_⟩
  · refine (h₁ N (by omega) Λ hΛ f).trans ?_
    gcongr
  · obtain ⟨-, -, h⟩ := h₃ T hT Λ hΛ.1
    refine ((h (C₁ * L)).1 (h₁ N (by omega) Λ hΛ) f).trans ?_
    rw [← mul_assoc]
    gcongr
  · obtain ⟨Λ, hΛ, h01, f, hf, hfL⟩ := h₂ N hN
    obtain ⟨-, -, h⟩ := h₃ T hT Λ hΛ.1
    refine ⟨Λ, hΛ, h01, fun A => ⟨fun hA => ?_, fun hA => ?_⟩⟩
    · refine (lower Λ f hf hfL A hA).trans ?_
      gcongr
    · refine (lower Λ f hf hfL (C₃ * A) ((h A).2.1 hA)).trans ?_
      rw [← mul_assoc]
      gcongr

end FourierHaarMultipliers
