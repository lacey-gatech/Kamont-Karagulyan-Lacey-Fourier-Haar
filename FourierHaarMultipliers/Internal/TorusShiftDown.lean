-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.ShiftArray
public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
import FourierHaarMultipliers.TorusShifts

/-!
# Provider for Lemma `down`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TorusShiftDown.lean`
(tex:881-884). It is `torusBlock_shift_down`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Lemma `down` (tex:881-884), for arrays with `|λ_k(n)| ≤ 1`. Provider of the frozen
`FourierHaarMultipliers.torusMaximalSum_shiftArray_le_add_two`. -/
theorem torusMaximalSum_shiftArray_le_add_two :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (h : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ), (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray (fun _ => (h : ℤ)) Λ) fun n => torusBlock n f) p
          (torusMeasure 1) ≤ (A + 2) * eLpNorm f p (torusMeasure 1) :=
  fun hp hp' => torusBlock_shift_down hp hp'

end FourierHaarMultipliers.Internal
