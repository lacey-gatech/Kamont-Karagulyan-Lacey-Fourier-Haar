-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE6-2026-12-12.md),
-- audited in docs/AUDIT-PHASE6-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Product systems (frozen)

Source: tex:1023-1027, pinned in `docs/SOURCE.md`. Ruling R41.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The product system `g_𝐧(𝐱) = g^{(1)}_{n_1}(x_1) ⋯ g^{(d)}_{n_d}(x_d)`, (t2), tex:1023-1027. -/
def productSystem {d : ℕ} {𝕜 : Type*} [CommMonoid 𝕜] (g : Fin d → ℤ → ℝ → 𝕜) (n : Fin d → ℤ)
    (x : Fin d → ℝ) : 𝕜 :=
  ∏ j, g j (n j) (x j)

end FourierHaarMultipliers
