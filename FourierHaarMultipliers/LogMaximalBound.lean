-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The maximal inequality (t8) for all rearrangements of a sequence in `L²`

`HasLogMaximalBound φ C` is the inequality (t8) of the proof of Corollary C1 (tex:1310-1314) for all
finite sequences of distinct members of `φ`, with the constant `C` for the squares. This is the only
property of the system that the passage to a.e. convergence uses, besides orthonormality
(`WeylMultiplier`, `UCMultiplier`).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- (t8), tex:1310-1314, for every choice of finitely many distinct members of `φ`, in any order:
`‖max_{M ≤ N} |∑_{i < M} a_i φ_{τ(i)}|‖_2² ≤ C (1 + log N) ∑_{i < N} |a_i|²`. -/
def HasLogMaximalBound (φ : ℕ → Lp ℂ 2 μ) (C : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (τ : ℕ → ℕ) (a : ℕ → ℂ), 1 ≤ N → Set.InjOn τ (Set.Iio N) →
    ∫⁻ x, (⨆ M ∈ Set.Iic N, ‖∑ i ∈ Finset.range M, a i * φ (τ i) x‖ₑ) ^ 2 ∂μ ≤
      C * ENNReal.ofReal (1 + Real.log N) * ∑ i ∈ Finset.range N, ‖a i‖ₑ ^ 2

/-- The inequality passes to every subsequence, in any order. -/
theorem HasLogMaximalBound.comp {φ : ℕ → Lp ℂ 2 μ} {C : ℝ≥0} (h : HasLogMaximalBound φ C)
    {σ : ℕ → ℕ} (hσ : Function.Injective σ) : HasLogMaximalBound (fun k => φ (σ k)) C :=
  fun N τ a hN hτ => h N (fun i => σ (τ i)) a hN fun _ hi _ hj hij => hτ hi hj (hσ hij)

end FourierHaarMultipliers
