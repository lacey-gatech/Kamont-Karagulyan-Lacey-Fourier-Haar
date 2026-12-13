-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarMother
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Haar system of `[0,1)^d` on `𝕋^d` (frozen)

Source: tex:728-731, pinned in `docs/SOURCE.md`. Ruling R31.
-/

@[expose] public section

namespace FourierHaarMultipliers

variable {d : ℕ}

/-- The Haar system of `[0,1)^d` as functions on `𝕋^d` (tex:728-731): the product over `j` of
`1` if `n_j = 0`, and of `h_{n_j-1,k_j}(x_j)`, with `x_j` represented in `[0,1)`, if `n_j ≥ 1`. -/
noncomputable def torusHaarFunction (n k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∏ j, if n j = 0 then 1 else (2 : ℝ) ^ (((n j : ℝ) - 1) / 2) *
    haarMother ((2 : ℝ) ^ (n j - 1) * (AddCircle.equivIco 1 0 (x j) : ℝ) - k j)

end FourierHaarMultipliers
