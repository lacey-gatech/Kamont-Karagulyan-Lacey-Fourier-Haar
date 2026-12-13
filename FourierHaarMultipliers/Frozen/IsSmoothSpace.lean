-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE6-2026-12-12.md),
-- audited in docs/AUDIT-PHASE6-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# `D`-smooth spaces (frozen)

Source: tex:1047-1050, pinned in `docs/SOURCE.md`. Ruling R38.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- `X` is `D`-smooth: `‖x+y‖² + ‖x-y‖² ≤ 2‖x‖² + 2D²‖y‖²` for all `x, y ∈ X` (tex:1047-1050). -/
def IsSmoothSpace (D : ℝ) (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * D ^ 2 * ‖y‖ ^ 2

end FourierHaarMultipliers
