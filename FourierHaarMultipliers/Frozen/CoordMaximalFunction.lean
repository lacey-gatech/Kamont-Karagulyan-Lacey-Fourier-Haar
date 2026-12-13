-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The operator `M_q` in one coordinate (frozen)

Source: tex:381-387, display (r24), pinned in `docs/SOURCE.md`. Ruling R7:
`ℝ≥0∞`-valued functions.
-/

@[expose] public section

namespace FourierHaarMultipliers

open scoped ENNReal

/-- The one-dimensional operator `M_q` of (r24) acting in the variable `x_j` of
a function on `ℝ^d`, with values in `ℝ≥0∞` so that it can be iterated
(tex:381-387). -/
noncomputable def coordMaximalFunction {d : ℕ} (q : ℝ) (j : Fin d)
    (φ : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < x j) (_ : x j < b),
    ((ENNReal.ofReal (b - a))⁻¹ *
      ∫⁻ t in Set.Ioo a b, φ (Function.update x j t) ^ q) ^ (1 / q)

end FourierHaarMultipliers
