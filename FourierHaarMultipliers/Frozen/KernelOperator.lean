-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Norm

/-!
# The kernel operators `𝒰_n` (frozen)

Source: tex:277-280, display (y26), pinned in `docs/SOURCE.md`. A divergent
integral has the value `0` (ruling R8).
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The kernel operators `𝒰_n` of display (y26), tex:277-280:
`𝒰_n f(x) = ∫ K_n(x,y) f(y) dy`. -/
noncomputable def kernelOperator (K : ℤ → ℝ → ℝ → ℂ) (n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, K n x y * f y

end FourierHaarMultipliers
