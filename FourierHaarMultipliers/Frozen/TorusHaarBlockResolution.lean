-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Internal.TorusHaarBlockResolution

/-!
# The projections `ΔH_𝐧` on `𝕋^d` are a resolution of the identity (frozen)

Source: tex:728-732, pinned in `docs/SOURCE.md`. Ruling R32.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- `{ΔH_𝐧}`, `𝐧 ∈ ℕ^d`, is a complete family of mutually orthogonal projections on `𝕋^d`
(tex:728-732), in the same sense as in `torusBlock_resolution`. The first claim says that
`torusHaarBlock` is `ΔH_𝐧` and not the junk value `0`. -/
theorem torusHaarBlock_resolution :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
      (∀ n (f : TorusLp d p),
        torusHaarBlock n f =ᵐ[torusMeasure d] torusTensorHaarDifference n f) ∧
      (∀ m n (f : TorusLp d p),
        torusHaarBlock m (torusHaarBlock n f) = if m = n then torusHaarBlock n f else 0) ∧
      (∀ n (f g : TorusLp d p),
        ∫ t, torusHaarBlock n f t * conj (g t) ∂torusMeasure d =
          ∫ t, f t * conj (torusHaarBlock n g t) ∂torusMeasure d) ∧
      ∀ f : TorusLp d p, HasSum (fun n => torusHaarBlock n f) f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.torusHaarBlock_resolution
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
