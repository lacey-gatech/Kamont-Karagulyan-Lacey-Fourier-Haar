-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-13 (docs/PROPOSAL-PHASE7-2026-12-12.md),
-- audited in docs/AUDIT-PHASE7-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.IsWeylMultiplier
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# PC-multipliers (frozen)

Source: tex:1256-1262, pinned in `docs/SOURCE.md`. Rulings R43, R44 and R45.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory

/-- `w` is a PC-multiplier for `φ` (tex:1256-1262): it is a Weyl multiplier for every orthonormal
system of non-overlapping polynomials `p_m = ∑_{j ∈ G_m} a_j φ_j`, where the `G_m` are pairwise
disjoint finite sets of indices. In the source `φ` is orthonormal; here this is not part of the
definition, and without it there may be no such system. -/
def IsPCMultiplier {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (φ : ℕ → Lp ℂ 2 μ)
    (w : ℕ → ℝ) : Prop :=
  ∀ (G : ℕ → Finset ℕ) (a : ℕ → ℂ), Pairwise (Function.onFun Disjoint G) →
    Orthonormal ℂ (fun m => ∑ j ∈ G m, a j • φ j) →
      IsWeylMultiplier (fun m => ∑ j ∈ G m, a j • φ j) w

end FourierHaarMultipliers
