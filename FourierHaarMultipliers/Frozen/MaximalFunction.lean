-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE1-2026-12-11.md).
-- One declaration per file; see docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Complex.Norm

/-!
# The maximal function `M_q` (frozen)

Source: tex:381-385, display (r24), pinned in `docs/SOURCE.md`. Rulings
(docs/AUDIT-PHASE1-2026-12-11.md): R2 (ℂ-valued `g`), R4 (`ℝ≥0∞`-valued via
`lintegral`, so no integrability side conditions appear in statements), R5
(defined literally for every real `q`, though the source restricts to
`1 ≤ q < ∞` and only `q > 1` is consumed; there is no fallback branch).
-/

@[expose] public section

namespace FourierHaarMultipliers

open scoped ENNReal

/-- The maximal function `M_q` (tex:381-385): supremum of `q`-averages of
`‖g‖` over open intervals containing `x`, valued in `ℝ≥0∞`. For `q = 1` this
is the Hardy–Littlewood maximal function `M`. -/
noncomputable def maximalFunction (q : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < x) (_ : x < b),
    ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ q) ^ (1 / q)

end FourierHaarMultipliers
