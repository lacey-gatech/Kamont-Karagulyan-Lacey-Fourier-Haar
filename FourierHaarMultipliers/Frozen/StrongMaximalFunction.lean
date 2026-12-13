-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.CoordMaximalFunction
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.Complex.Norm

/-!
# The strong maximal operator `M_q^S` (frozen)

Source: tex:385-387, pinned in `docs/SOURCE.md`. Ruling R6: coordinate `0`
outermost, coordinate `d - 1` applied first.
-/

@[expose] public section

namespace FourierHaarMultipliers

open scoped ENNReal

/-- The strong maximal operator `M_q^S` (tex:385-387): the one-dimensional
operators `M_q` iterated in each coordinate, coordinate `0` outermost. -/
noncomputable def strongMaximalFunction {d : ℕ} (q : ℝ) (g : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℝ≥0∞ :=
  (List.finRange d).foldr (coordMaximalFunction q) (fun t => ‖g t‖ₑ)

end FourierHaarMultipliers
