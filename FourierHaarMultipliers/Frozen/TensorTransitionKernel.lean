-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TransitionKernel

/-!
# The product kernel `K_{𝐡,𝐧}` (frozen)

Source: tex:483-486, display (prodker), pinned in `docs/SOURCE.md`. Ruling R10:
the product formula is the definition.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The product kernel `K_{𝐡,𝐧}(𝐱,𝐭) = ∏_j K_{h_j,n_j}(x_j,t_j)` of display
(prodker), tex:483-486. That this is the integral kernel of `ΔH_𝐧 ∘ 𝒰_{𝐧+𝐡}`
(tex:479-486) is not proved here. -/
noncomputable def tensorTransitionKernel {d : ℕ} (K : ℤ → ℝ → ℝ → ℂ) (h n : Fin d → ℤ)
    (x t : Fin d → ℝ) : ℂ :=
  ∏ j, transitionKernel K (h j) (n j) (x j) (t j)

end FourierHaarMultipliers
