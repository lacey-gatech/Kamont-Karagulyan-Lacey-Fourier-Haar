-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE4-2026-12-12.md),
-- audited in docs/AUDIT-PHASE4-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Basic.Real.Basic

/-!
# The dyadic rectangles `D_𝐧` (frozen)

Source: tex:207-210, pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

variable {d : ℕ}

/-- The dyadic rectangle `D_𝐧` (tex:207-210). -/
def dyadicRectangle (n : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {ξ | ∀ j, (2 : ℝ) ^ n j < |ξ j| ∧ |ξ j| ≤ (2 : ℝ) ^ (n j + 1)}

end FourierHaarMultipliers
