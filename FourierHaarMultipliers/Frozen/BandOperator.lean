-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TensorKernelOperator
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval

/-!
# The band sums `𝒰^±_𝐧` (frozen)

Source: tex:493-497, pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The band sum `𝒰^±_𝐧 = ∑_{‖𝐣‖_∞ ≤ ν} 𝒰_{𝐧+𝐣}` (tex:494-497). -/
noncomputable def bandOperator (K : ℤ → ℝ → ℝ → ℂ) (ν : ℕ) (n : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(ν : ℤ)) ν,
    tensorKernelOperator K (n + i) f x

end FourierHaarMultipliers
