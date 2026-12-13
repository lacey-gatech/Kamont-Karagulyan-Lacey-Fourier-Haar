-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Norm

/-!
# The space `L^p(ℝ^d)` (frozen)

Source: tex:498-499, pinned in `docs/SOURCE.md`. Ruling R13: `ℝ^d` is
`Fin d → ℝ` with Lebesgue measure.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

/-- The complex space `L^p(ℝ^d)`. -/
abbrev LpSpace (d : ℕ) (p : ℝ≥0∞) : Type :=
  Lp ℂ p (volume : Measure (Fin d → ℝ))

end FourierHaarMultipliers
