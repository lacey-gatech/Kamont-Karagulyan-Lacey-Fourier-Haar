-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE4-2026-12-12.md),
-- audited in docs/AUDIT-PHASE4-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.HaarFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import FourierHaarMultipliers.Internal.HaarBlockExpansion

/-!
# `ΔH_𝐧` is the projection onto the Haar block (frozen)

Source: tex:201-202, pinned in `docs/SOURCE.md`. Ruling R27.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- `ΔH_𝐧` is the projection onto the Haar block `{h_{𝐧-𝟏,𝐤} : 𝐤 ∈ ℤ^d}` (tex:201-202). At each
`𝐱` at most one term of the sum is not zero. -/
theorem haarBlock_ae_eq_tsum_haarFunction :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (n : Fin d → ℤ) (f : LpSpace d p),
      haarBlock n f =ᵐ[volume] fun x => ∑' k : Fin d → ℤ,
        (∫ y, (haarFunction (n - 1) k y : ℂ) * f y) * haarFunction (n - 1) k x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.haarBlock_ae_eq_tsum_haarFunction
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
