-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.LpSpace

/-!
# The maximal operators `S*_Λ` and `ℋ*_Λ` (frozen)

Source: tex:221-226, 579, pinned in `docs/SOURCE.md`. Ruling R18.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The maximal function `sup_k |∑_𝐧 λ_k(𝐧) u_𝐧|` of a sequence `u` in `L^p` (tex:221-226,
579); the inner sum is the unconditional sum in `L^p`. With `u_𝐧 = S_𝐧 f` it is `S*_Λ f`, with
`u_𝐧 = ΔH_𝐧 f` it is `ℋ*_Λ f`. -/
noncomputable def maximalSum {p : ℝ≥0∞} [Fact (1 ≤ p)] (Λ : ℕ → (Fin d → ℤ) → ℂ)
    (u : (Fin d → ℤ) → LpSpace d p) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k, ‖(∑' n, Λ k n • u n : LpSpace d p) x‖ₑ

end FourierHaarMultipliers
