-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarAverage

/-!
# The Haar difference operators `ΔH_n` (frozen)

Source: tex:285-289, display (r15), pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The Haar difference operators `ΔH_n = H_n - H_{n-1}` of display (r15),
tex:285-289. -/
noncomputable def haarDifference (n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  haarAverage n f x - haarAverage (n - 1) f x

end FourierHaarMultipliers
