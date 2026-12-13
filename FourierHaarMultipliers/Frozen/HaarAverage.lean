-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.DyadicInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Norm

/-!
# The Haar averaging operators `H_n` (frozen)

Source: tex:285-289, display (r15), pinned in `docs/SOURCE.md`. A divergent
integral has the value `0` (ruling R8).
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The Haar averaging operators `H_n` of display (r15), tex:285-289: the mean
value of `f` over the dyadic interval `I_n(x)`, whose length is `2^{-n}`. -/
noncomputable def haarAverage (n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 : ℝ) ^ n • ∫ t in dyadicInterval n x, f t

end FourierHaarMultipliers
