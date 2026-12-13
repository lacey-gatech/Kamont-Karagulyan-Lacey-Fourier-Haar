-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE4-2026-12-12.md),
-- audited in docs/AUDIT-PHASE4-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.SquareFunction
public import FourierHaarMultipliers.Internal.SharpLittlewoodPaley

/-!
# The sharp Littlewood-Paley inequality (frozen)

Source: tex:699-704, pinned in `docs/SOURCE.md`. Rulings R24 and R26.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- The Littlewood-Paley inequality for the sharp dyadic decomposition, (sharpLP)
(tex:699-704). -/
theorem blockMultiplier_squareFunction_equiv :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) → ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => T n f) p volume ≤ C * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ C * eLpNorm (squareFunction fun n => T n f) p volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.blockMultiplier_squareFunction_equiv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
