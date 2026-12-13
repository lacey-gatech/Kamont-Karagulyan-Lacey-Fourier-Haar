-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-13 (docs/PROPOSAL-PHASE7-2026-12-12.md),
-- audited in docs/AUDIT-PHASE7-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.IsWeylMultiplier

/-!
# RC-multipliers (frozen)

Source: tex:1221-1222, pinned in `docs/SOURCE.md`. Rulings R43, R44 and R45.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory

/-- `w` is an RC-multiplier for `φ` (tex:1221-1222): it is a Weyl multiplier for every subsequence
of `φ`, taken in an arbitrary order. -/
def IsRCMultiplier {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (φ : ℕ → Lp ℂ 2 μ)
    (w : ℕ → ℝ) : Prop :=
  ∀ σ : ℕ → ℕ, Function.Injective σ → IsWeylMultiplier (fun k => φ (σ k)) w

end FourierHaarMultipliers
