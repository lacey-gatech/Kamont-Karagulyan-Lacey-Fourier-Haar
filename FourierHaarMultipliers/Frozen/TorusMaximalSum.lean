-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusLp

/-!
# The maximal operators on `𝕋^d` (frozen)

Source: tex:224-226, 734-741, pinned in `docs/SOURCE.md`. Ruling R33.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The maximal function `sup_k |∑_𝐧 λ_k(𝐧) u_𝐧|` of a sequence `u` in `L^p(𝕋^d)`, `𝐧 ∈ ℕ^d`; the
inner sum is the unconditional sum in `L^p`. With `u_𝐧 = 𝒯_𝐧 f` it is `𝒯*_Λ f`, with
`u_𝐧 = ΔH_𝐧 f` it is `ℋ*_Λ f` (tex:224-226, 734-741). -/
noncomputable def torusMaximalSum {p : ℝ≥0∞} [Fact (1 ≤ p)] (Λ : ℕ → (Fin d → ℕ) → ℂ)
    (u : (Fin d → ℕ) → TorusLp d p) (x : UnitAddTorus (Fin d)) : ℝ≥0∞ :=
  ⨆ k, ‖(∑' n, Λ k n • u n : TorusLp d p) x‖ₑ

end FourierHaarMultipliers
