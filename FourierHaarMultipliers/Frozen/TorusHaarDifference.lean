-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusHaarAverage

/-!
# The differences `ΔH_n` on `𝕋` (frozen)

Source: tex:728-730, pinned in `docs/SOURCE.md`. Ruling R31.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory

/-- On `𝕋`: `ΔH_0 f = ∫ f` and `ΔH_n = H_n - H_{n-1}` for `n ≥ 1` (tex:728-730). -/
noncomputable def torusHaarDifference :
    ℕ → (UnitAddCircle → ℂ) → UnitAddCircle → ℂ
  | 0, f, _ => ∫ t, f t ∂AddCircle.haarAddCircle
  | n + 1, f, x => torusHaarAverage (n + 1) f x - torusHaarAverage n f x

end FourierHaarMultipliers
