-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Internal.TorusBlockResolution

/-!
# The projections `𝒯_𝐧` on `𝕋^d` are a resolution of the identity (frozen)

Source: tex:726-732, pinned in `docs/SOURCE.md`. Ruling R32.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- `{𝒯_𝐧}`, `𝐧 ∈ ℕ^d`, is a complete family of mutually orthogonal projections on `𝕋^d`
(tex:726-732): `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for `f, g ∈ L^p`, where
`⟨f, g⟩` is the integral of `f` times the conjugate of `g`. Moreover `∑_𝐧 𝒯_𝐧 f = f`
unconditionally in `L^p`, `1 < p < ∞`. The source states the case `p = 2`. -/
theorem torusBlock_resolution :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
      (∀ m n (f : TorusLp d p),
        torusBlock m (torusBlock n f) = if m = n then torusBlock n f else 0) ∧
      (∀ n (f g : TorusLp d p),
        ∫ t, torusBlock n f t * conj (g t) ∂torusMeasure d =
          ∫ t, f t * conj (torusBlock n g t) ∂torusMeasure d) ∧
      ∀ f : TorusLp d p, HasSum (fun n => torusBlock n f) f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.torusBlock_resolution
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
