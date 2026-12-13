-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusHaarFunction
public import FourierHaarMultipliers.Internal.TorusHaarBlockExpansion

/-!
# `ΔH_𝐧` on `𝕋^d` is the projection onto the Haar block (frozen)

Source: tex:728-731, pinned in `docs/SOURCE.md`. Ruling R31.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- `ΔH_𝐧` on `𝕋^d` is the projection onto the span of the `𝐧`-th Haar block of `[0,1)^d`
(tex:728-731): `0 ≤ k_j < 2^{n_j-1}` if `n_j ≥ 1`, and `k_j = 0` if `n_j = 0`. -/
theorem torusHaarBlock_ae_eq_sum_torusHaarFunction :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (n : Fin d → ℕ) (f : TorusLp d p),
      torusHaarBlock n f =ᵐ[torusMeasure d] fun x =>
        ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
          (∫ y, (torusHaarFunction n k y : ℂ) * f y ∂torusMeasure d) *
            torusHaarFunction n k x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.torusHaarBlock_ae_eq_sum_torusHaarFunction
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
