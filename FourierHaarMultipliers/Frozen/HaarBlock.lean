-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.LpSpace
public import FourierHaarMultipliers.Frozen.TensorHaarDifference

/-!
# `ΔH_𝐧` on `L^p(ℝ^d)` (frozen)

Source: tex:201-202, 477-479, pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `ΔH_𝐧 f` as an element of `L^p(ℝ^d)`. The value `0` in the second case
is not used for `1 < p < ∞`; this is the first claim of `hasSum_haarBlock`. -/
noncomputable def haarBlock {p : ℝ≥0∞} (n : Fin d → ℤ) (f : LpSpace d p) : LpSpace d p :=
  open scoped Classical in
  if hf : MemLp (tensorHaarDifference n f) p volume then hf.toLp _ else 0

end FourierHaarMultipliers
