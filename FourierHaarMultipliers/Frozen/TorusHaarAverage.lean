-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarAverage
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The averages `H_n` on `𝕋` (frozen)

Source: tex:285-289, 728-730, pinned in `docs/SOURCE.md`. Ruling R31.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The mean value of `f` over the dyadic interval of length `2^{-n}` of `[0,1)` that contains
`x`, for `f` on `𝕋 = ℝ/ℤ` (the averaging operator `H_n` of tex:285-289 on `[0,1)`). -/
noncomputable def torusHaarAverage (n : ℕ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  haarAverage n (fun t => f t) (AddCircle.equivIco 1 0 x)

end FourierHaarMultipliers
