-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusHaarDifference

/-!
# The tensor products `ΔH_𝐧` on `𝕋^d` (frozen)

Source: tex:730-731, pinned in `docs/SOURCE.md`. Ruling R31.
-/

@[expose] public section

namespace FourierHaarMultipliers

variable {d : ℕ}

/-- `ΔH_𝐧` on `𝕋^d`: the composition of the one-dimensional `ΔH_{n_j}` acting in the variables
`x_j`, the first variable outermost (tex:730-731). -/
noncomputable def torusTensorHaarDifference (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    UnitAddTorus (Fin d) → ℂ :=
  (List.finRange d).foldr
    (fun j g x => torusHaarDifference (n j) (fun s => g (Function.update x j s)) (x j)) f

end FourierHaarMultipliers
