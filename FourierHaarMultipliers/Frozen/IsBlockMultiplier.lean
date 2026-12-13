-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE4-2026-12-12.md),
-- audited in docs/AUDIT-PHASE4-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.LpSpace
public import FourierHaarMultipliers.Frozen.DyadicRectangle
public import FourierHaarMultipliers.Frozen.FourierTransform
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The block multipliers `𝒯_𝐧` (frozen)

Source: tex:204-206, pinned in `docs/SOURCE.md`. Ruling R24.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `T` is the block multiplier `𝒯_𝐧` on `L^p(ℝ^d)` (tex:204-206): for `f ∈ L^1 ∩ L^p`, `T f` is
the inverse Fourier integral of `𝟙_{D_𝐧} f^`. By `exists_unique_blockMultiplier` there is exactly
one such bounded operator when `1 < p < ∞`. -/
def IsBlockMultiplier {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : Fin d → ℤ)
    (T : LpSpace d p →L[ℂ] LpSpace d p) : Prop :=
  ∀ f : LpSpace d p, Integrable f volume →
    T f =ᵐ[volume] fun x => ∫ ξ in dyadicRectangle n,
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (x j : ℂ) * ξ j) * fourierTransform f ξ

end FourierHaarMultipliers
