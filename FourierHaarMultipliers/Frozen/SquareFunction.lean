-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Complex.Norm

/-!
# The square function of a sequence (frozen)

Source: tex:503-506, pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The square function `(∑_𝐧 |F_𝐧|²)^{1/2}`, with values in `[0,∞]` (tex:503-506). -/
noncomputable def squareFunction (F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    ℝ≥0∞ :=
  (∑' n, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

end FourierHaarMultipliers
