-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Data.Int.Interval

/-!
# The dyadic blocks `Δ_n` of `ℤ` (frozen)

Source: tex:721-726, pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The dyadic blocks `Δ_0 = {0}` and `Δ_n = {j : 2^{n-1} ≤ |j| < 2^n}`, `n ≥ 1`, of `ℤ`
(tex:721-726). -/
def frequencyBlock : ℕ → Finset ℤ
  | 0 => {0}
  | n + 1 => {j ∈ Finset.Ioo (-(2 : ℤ) ^ (n + 1)) (2 ^ (n + 1)) | 2 ^ n ≤ |j|}

end FourierHaarMultipliers
