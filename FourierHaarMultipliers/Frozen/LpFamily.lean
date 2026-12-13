-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.LpSpace
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Families of bounded operators on `L^p(ℝ^d)` (frozen)

Source: tex:498-499, pinned in `docs/SOURCE.md`. Ruling R13.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

/-- A family `{S_𝐧}`, `𝐧 ∈ ℤ^d`, of bounded operators on `L^p(ℝ^d)`. -/
abbrev LpFamily (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type :=
  (Fin d → ℤ) → LpSpace d p →L[ℂ] LpSpace d p

end FourierHaarMultipliers
