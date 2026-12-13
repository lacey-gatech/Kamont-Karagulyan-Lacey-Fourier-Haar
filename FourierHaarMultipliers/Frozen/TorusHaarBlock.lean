-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusLp
public import FourierHaarMultipliers.Frozen.TorusTensorHaarDifference

/-!
# `ΔH_𝐧` on `L^p(𝕋^d)` (frozen)

Source: tex:728-731, pinned in `docs/SOURCE.md`. Ruling R31.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `ΔH_𝐧 f` as an element of `L^p(𝕋^d)`. The value `0` in the second case is not used for
`1 < p < ∞`. -/
noncomputable def torusHaarBlock {p : ℝ≥0∞} (n : Fin d → ℕ) (f : TorusLp d p) : TorusLp d p :=
  open scoped Classical in
  if hf : MemLp (torusTensorHaarDifference n f) p (torusMeasure d) then hf.toLp _ else 0

end FourierHaarMultipliers
