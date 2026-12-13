-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-13 (docs/PROPOSAL-PHASE7-2026-12-12.md),
-- audited in docs/AUDIT-PHASE7-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The shells of the coordinate rectangles (frozen)

Source: tex:1270-1275, pinned in `docs/SOURCE.md`. Ruling R43.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The shells `U_0 = R_0`, `U_{m+1} = R_{m+1} ∖ R_m` of the coordinate rectangles
`R_m = {𝐧 ∈ ℕ^d : n_i ≤ r_i(m)}`, (rect), tex:1270-1275. The paper numbers them from `1`. -/
def rectangleShell {d : ℕ} (r : ℕ → Fin d → ℕ) : ℕ → Finset (Fin d → ℕ)
  | 0 => Finset.Iic (r 0)
  | m + 1 => Finset.Iic (r (m + 1)) \ Finset.Iic (r m)

end FourierHaarMultipliers
