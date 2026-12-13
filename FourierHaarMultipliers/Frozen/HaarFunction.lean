-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE4-2026-12-12.md),
-- audited in docs/AUDIT-PHASE4-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarMother
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Haar functions `h_{𝐧,𝐤}` (frozen)

Source: tex:193-200, pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

variable {d : ℕ}

/-- The Haar functions `h_{𝐧,𝐤}(𝐱) = ∏_j 2^{n_j/2} h(2^{n_j} x_j - k_j)` (tex:193-200). -/
noncomputable def haarFunction (n k : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, (2 : ℝ) ^ ((n j : ℝ) / 2) * haarMother ((2 : ℝ) ^ n j * x j - k j)

end FourierHaarMultipliers
