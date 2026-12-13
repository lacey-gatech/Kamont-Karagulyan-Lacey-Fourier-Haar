-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The weak `L^p` quasi-norm on `𝕋^d` (frozen)

Source: tex:734-741, pinned in `docs/SOURCE.md`. Ruling R33.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The quasi-norm of weak `L^p(𝕋^d)`: `sup_t t |{F > t}|^{1/p}`. -/
noncomputable def torusWeakLpNorm (F : UnitAddTorus (Fin d) → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * torusMeasure d {x | (t : ℝ≥0∞) < F x} ^ (1 / p.toReal)

end FourierHaarMultipliers
