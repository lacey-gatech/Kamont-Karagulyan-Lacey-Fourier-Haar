-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# The space `L^p(𝕋^d)` (frozen)

Source: tex:728, 738, pinned in `docs/SOURCE.md`. Ruling R29.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

/-- The complex space `L^p(𝕋^d)`. -/
abbrev TorusLp (d : ℕ) (p : ℝ≥0∞) : Type :=
  Lp ℂ p (torusMeasure d)

end FourierHaarMultipliers
