-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Basic.Complex.Basic

/-!
# Shifted arrays (frozen)

Source: tex:805-807, pinned in `docs/SOURCE.md`. Ruling R34.
-/

@[expose] public section

namespace FourierHaarMultipliers

variable {d : ℕ}

/-- The shifted array `Λ_𝐡 = {λ_k(𝐧+𝐡)}`, with `λ_k(𝐦) = 0` for `𝐦 ∉ ℕ^d` (tex:805-807). -/
def shiftArray (h : Fin d → ℤ) (Λ : ℕ → (Fin d → ℕ) → ℂ) (k : ℕ) (n : Fin d → ℕ) : ℂ :=
  if ∀ i, 0 ≤ (n i : ℤ) + h i then Λ k fun i => ((n i : ℤ) + h i).toNat else 0

end FourierHaarMultipliers
