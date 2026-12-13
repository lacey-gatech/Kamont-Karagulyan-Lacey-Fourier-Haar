-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarDifference
public import FourierHaarMultipliers.Frozen.KernelOperator

/-!
# The transition operators `T_{h,n}` (frozen)

Source: tex:291-293, display (Thn), pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The transition operators `T_{h,n} = ΔH_n ∘ 𝒰_{n+h}` of display (Thn),
tex:291-293. -/
noncomputable def transitionOperator (K : ℤ → ℝ → ℝ → ℂ) (h n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  haarDifference n (kernelOperator K (n + h) f) x

end FourierHaarMultipliers
