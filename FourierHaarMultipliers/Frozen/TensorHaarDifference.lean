-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarDifference
public import Mathlib.Data.List.FinRange

/-!
# The operators `ΔH_𝐧` on `ℝ^d` (frozen)

Source: tex:477-479, pinned in `docs/SOURCE.md`. Ruling R14.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `ΔH_𝐧` on `ℝ^d`: the composition of the one-dimensional `ΔH_{n_j}` acting in the
variables `x_j` (tex:477-479), the first variable outermost. -/
noncomputable def tensorHaarDifference (n : Fin d → ℤ) (f : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℂ :=
  (List.finRange d).foldr
    (fun j g x => haarDifference (n j) (fun s => g (Function.update x j s)) (x j)) f

end FourierHaarMultipliers
