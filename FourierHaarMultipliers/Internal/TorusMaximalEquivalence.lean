-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
public import FourierHaarMultipliers.Frozen.TorusWeakLpNorm
import FourierHaarMultipliers.TorusMaximal

/-!
# Provider for Theorem T3

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TorusMaximalEquivalence.lean`
(tex:734-741). It is `torusMaximalSum_equiv`, which deduces T3 from Theorem T1 by transference
between `𝕋^d` and `ℝ^d`. This is not the proof of the source (tex:743-1006).
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Theorem T3 (tex:734-741). The constant `C` depends on `d` and `p` only. Provider of the frozen
`FourierHaarMultipliers.torusMaximalSum_torusBlock_equiv_haar`. -/
theorem torusMaximalSum_torusBlock_equiv_haar :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ Λ : ℕ → (Fin d → ℕ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) →
      (∀ k (f : TorusLp d p), Summable fun n => Λ k n • torusBlock n f) ∧
      (∀ k (f : TorusLp d p), Summable fun n => Λ k n • torusHaarBlock n f) ∧
      ∀ A : ℝ≥0∞,
        ((∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure d) ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure d) ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure d) ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure d) ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
              C * A * eLpNorm f p (torusMeasure d)) :=
  fun d _ _ hp hp' => torusMaximalSum_equiv d hp hp'

end FourierHaarMultipliers.Internal
