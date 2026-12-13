-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.ShiftArray
public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
import FourierHaarMultipliers.TorusShiftsHaar

/-!
# Provider for Lemma `haarshift`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TorusHaarShift.lean`
(tex:827-833). It is `torusHaar_shift`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Lemma `haarshift` (tex:827-833), for arrays with `|λ_k(n)| ≤ 1`: the norm of `ℋ*_{Λ_h}` on
`L^p(𝕋)` is at most the norm of `ℋ*_Λ` plus a constant that depends on `p` only.
Provider of the frozen
`FourierHaarMultipliers.torusMaximalSum_haar_shiftArray_le`. -/
theorem torusMaximalSum_haar_shiftArray_le :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ (h : Fin 1 → ℤ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ), (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray h Λ) fun n => torusHaarBlock n f) p
          (torusMeasure 1) ≤ (A + C) * eLpNorm f p (torusMeasure 1) :=
  fun hp hp' => torusHaar_shift hp hp'

end FourierHaarMultipliers.Internal
