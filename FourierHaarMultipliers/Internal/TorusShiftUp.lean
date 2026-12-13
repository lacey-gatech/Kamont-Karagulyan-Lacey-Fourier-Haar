-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.ShiftArray
public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
import FourierHaarMultipliers.TorusShiftsHaar

/-!
# Provider for Lemma `up`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TorusShiftUp.lean`
(tex:900-906). It is `torusBlock_shift_up_of_all`, which follows from Theorem T3 and Lemma
`haarshift`. This is not the proof of the source.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Lemma `up` (tex:900-906), for every array, with a constant that does not depend on `h`. The
source has `C_p` for `h = 1` and `C_p^h` for general `h`. Provider of the frozen
`FourierHaarMultipliers.torusMaximalSum_shiftArray_neg_le`. -/
theorem torusMaximalSum_shiftArray_neg_le :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ (h : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (A : ℝ≥0∞),
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray (fun _ => -(h : ℤ)) Λ) fun n => torusBlock n f) p
          (torusMeasure 1) ≤ C * (A + 1) * eLpNorm f p (torusMeasure 1) :=
  fun hp hp' => torusBlock_shift_up_of_all hp hp'

end FourierHaarMultipliers.Internal
