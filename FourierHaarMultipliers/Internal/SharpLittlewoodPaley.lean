-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.SquareFunction
import FourierHaarMultipliers.BlockMultiplier
import FourierHaarMultipliers.SharpTransference

/-!
# Provider for the sharp Littlewood-Paley inequality

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/SharpLittlewoodPaley.lean`
(tex:699-704). It is `squareFunction_sharpBlock_equiv` read through
`isBlockMultiplier_iff_hasSymbol`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- The Littlewood-Paley inequality for the sharp dyadic decomposition, (sharpLP)
(tex:699-704). Provider of the
frozen `FourierHaarMultipliers.blockMultiplier_squareFunction_equiv`. -/
theorem blockMultiplier_squareFunction_equiv :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) → ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => T n f) p volume ≤ C * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ C * eLpNorm (squareFunction fun n => T n f) p volume := by
  intro d p _ hp hp'
  obtain ⟨C, hC⟩ := squareFunction_sharpBlock_equiv d hp hp'
  exact ⟨C, fun T hT f =>
    hC T (fun n => (isBlockMultiplier_iff_hasSymbol hp hp' n).1 (hT n)) f⟩

end FourierHaarMultipliers.Internal
