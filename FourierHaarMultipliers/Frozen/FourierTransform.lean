-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE4-2026-12-12.md),
-- audited in docs/AUDIT-PHASE4-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Fourier transform on `ℝ^d` (frozen)

Source: tex:204-206, pinned in `docs/SOURCE.md`. Ruling R23 (normalization).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory

variable {d : ℕ}

/-- The Fourier transform `∫ e^{-2πi x·ξ} f(x) dx` of an integrable function on `ℝ^d` (used in
tex:204-206; the normalization is ruling R23). -/
noncomputable def fourierTransform (f : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I * ∑ j, (x j : ℂ) * ξ j)) * f x

end FourierHaarMultipliers
