-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The measure of `𝕋^d` (frozen)

Source: tex:721, 728, pinned in `docs/SOURCE.md`. Ruling R29.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory

/-- The Haar probability measure of `𝕋^d = (ℝ/ℤ)^d` (tex:721). -/
noncomputable abbrev torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

end FourierHaarMultipliers
