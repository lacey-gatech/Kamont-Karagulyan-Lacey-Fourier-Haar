-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The product operators `𝒰_𝐧` (frozen)

Source: tex:472-477, pinned in `docs/SOURCE.md`. A divergent integral has the
value `0` (ruling R8).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `𝒰_𝐧 f(𝐱) = ∫ K_𝐧(𝐱,𝐲) f(𝐲) d𝐲` with `K_𝐧(𝐱,𝐲) = ∏ K_{n_j}(x_j,y_j)` (tex:472-477). -/
noncomputable def tensorKernelOperator (K : ℤ → ℝ → ℝ → ℂ) (n : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y, (∏ j, K (n j) (x j) (y j)) * f y

end FourierHaarMultipliers
