-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.FrequencyBlock
public import FourierHaarMultipliers.Frozen.TorusLp

/-!
# The block projections `𝒯_𝐧` on `𝕋^d` (frozen)

Source: tex:726-728, pinned in `docs/SOURCE.md`. Ruling R30.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `𝒯_𝐧 f = ∑_{𝐣 ∈ Δ_𝐧} f^(𝐣) e^{2πi 𝐣·𝐱}` as an element of `L^p(𝕋^d)` (tex:726-728). -/
noncomputable def torusBlock {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : Fin d → ℕ) (f : TorusLp d p) :
    TorusLp d p :=
  ∑ j ∈ Fintype.piFinset fun i => frequencyBlock (n i),
    UnitAddTorus.mFourierCoeff f j •
      ContinuousMap.toLp p (torusMeasure d) ℂ (UnitAddTorus.mFourier j)

end FourierHaarMultipliers
