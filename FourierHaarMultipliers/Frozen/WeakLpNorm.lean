-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The quasi-norm of weak `L^p` (frozen)

Source: tex:228-231, pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The quasi-norm of weak `L^p`: `sup_t t |{F > t}|^{1/p}`. -/
noncomputable def weakLpNorm (F : (Fin d → ℝ) → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * volume {x | (t : ℝ≥0∞) < F x} ^ (1 / p.toReal)

end FourierHaarMultipliers
