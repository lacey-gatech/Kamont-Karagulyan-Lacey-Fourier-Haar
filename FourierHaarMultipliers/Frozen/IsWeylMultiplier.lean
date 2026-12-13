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
# Weyl multipliers (frozen)

Source: tex:1208-1217, pinned in `docs/SOURCE.md`. Rulings R43 and R44.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Topology

/-- `w` is an a.e. convergence Weyl multiplier for the sequence `φ` in `L²(μ)` (tex:1208-1217):
every series `∑ a_n φ_n` with `∑ |a_n|² w_n < ∞` converges a.e. -/
def IsWeylMultiplier {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (φ : ℕ → Lp ℂ 2 μ)
    (w : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℂ, Summable (fun n => ‖a n‖ ^ 2 * w n) →
    ∀ᵐ x ∂μ, ∃ s : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, a n * φ n x) atTop (𝓝 s)

end FourierHaarMultipliers
