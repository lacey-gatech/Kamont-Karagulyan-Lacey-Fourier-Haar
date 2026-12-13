-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-13 (docs/PROPOSAL-PHASE7-2026-12-12.md),
-- audited in docs/AUDIT-PHASE7-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# UC-multipliers (frozen)

Source: tex:1222-1224, pinned in `docs/SOURCE.md`. Rulings R43, R44 and R45.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Topology

/-- `w` is a UC-multiplier for `φ` (tex:1222-1224): if `∑ |a_n|² w_n < ∞`, then `∑ a_n φ_n`
converges a.e. after every rearrangement `σ` of its terms. The exceptional null set may depend
on `σ`. -/
def IsUCMultiplier {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (φ : ℕ → Lp ℂ 2 μ)
    (w : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℂ, Summable (fun n => ‖a n‖ ^ 2 * w n) → ∀ σ : Equiv.Perm ℕ,
    ∀ᵐ x ∂μ, ∃ s : ℂ,
      Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n) * φ (σ n) x) atTop (𝓝 s)

end FourierHaarMultipliers
