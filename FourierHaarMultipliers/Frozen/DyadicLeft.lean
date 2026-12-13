-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE1-2026-12-11.md).
-- One declaration per file; see docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Left endpoint of a dyadic interval (frozen)

Source: tex:285-290, pinned in `docs/SOURCE.md`: "`I_n(x)` is the unique
dyadic interval of length `2^{-n}` containing `x`". This is the helper fixing
that interval's left endpoint on the standard dyadic grid `2^{-n}ℤ`.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- Left endpoint of the dyadic interval of generation `n` containing `x`:
the unique point of `2^{-n}ℤ` with `dyadicLeft n x ≤ x < dyadicLeft n x +
2^{-n}` (tex:285-290). -/
noncomputable def dyadicLeft (n : ℤ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-n) * (⌊(2 : ℝ) ^ n * x⌋ : ℝ)

end FourierHaarMultipliers
