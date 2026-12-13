-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE1-2026-12-11.md).
-- One declaration per file; see docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.DyadicLeft
public import Mathlib.Order.Interval.Set.Defs

/-!
# The dyadic interval `I_n(x)` (frozen)

Source: tex:285-290, pinned in `docs/SOURCE.md`. Ruling R1
(docs/AUDIT-PHASE1-2026-12-11.md): dyadic intervals are half-open,
`[k·2^{-n}, (k+1)·2^{-n})`, forced by "the *unique* dyadic interval of length
`2^{-n}` containing `x`".
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The dyadic interval of generation `n ∈ ℤ` containing `x`: the unique
half-open interval `[k 2^{-n}, (k+1) 2^{-n})`, `k ∈ ℤ`, containing `x`
(tex:285-290). -/
noncomputable def dyadicInterval (n : ℤ) (x : ℝ) : Set ℝ :=
  Set.Ico (dyadicLeft n x) (dyadicLeft n x + (2 : ℝ) ^ (-n))

end FourierHaarMultipliers
