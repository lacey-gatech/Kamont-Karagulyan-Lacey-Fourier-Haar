-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import FourierHaarMultipliers.Internal.HaarResolution

/-!
# `∑ ΔH_𝐧 = I` in `L^p(ℝ^d)` (frozen)

Source: tex:211-214, pinned in `docs/SOURCE.md`. Ruling R18.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

/-- Unconditional convergence of Haar multiplier series in `L^p`, `1 < p < ∞`, and
`∑_𝐧 ΔH_𝐧 = I` (tex:211-214). -/
theorem hasSum_haarBlock :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ f : LpSpace d p,
      (∀ n, (haarBlock n f : LpSpace d p) =ᵐ[volume] tensorHaarDifference n f) ∧
      HasSum (fun n => haarBlock n f) f ∧
      ∀ lam : (Fin d → ℤ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) → Summable fun n => lam n • haarBlock n f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.hasSum_haarBlock
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
