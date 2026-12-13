-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.MaximalFunction
public import FourierHaarMultipliers.Frozen.TransitionOperator
public import FourierHaarMultipliers.KernelFamily
public import FourierHaarMultipliers.Internal.TransitionOperatorBound

/-!
# Lemma 2.3 `pointwise`, operator bound (frozen)

Source: tex:411-413, the sentence "In particular", pinned in `docs/SOURCE.md`.
Ruling R11: second of the two anchors for Lemma 2.3.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open scoped ENNReal

/-- Second conclusion of Lemma 2.3 (tex:411-413, the sentence "In particular"):
`|T_{h,n} g(x)| ≲ γ^{|h|} M_q(g)(x)` with `γ = 2^{-min{δ/2, 1, 1/q'}}`. The
hypothesis `2(q-1) ≤ δq` is `q'δ ≥ 2`, and `(q-1)/q` is `1/q'`. When
`M_q(g)(x) = ⊤` nothing is claimed; otherwise all the integrals defining
`T_{h,n} g(x)` converge. -/
theorem eNorm_transitionOperator_le :
    ∀ {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ), AEMeasurable g →
          ∀ (n h : ℤ) (x : ℝ),
            ‖transitionOperator K h n g x‖ₑ ≤
              C * (2 : ℝ≥0∞) ^ (-(min (δ / 2) (min 1 ((q - 1) / q))) * |(h : ℝ)|) *
                maximalFunction q g x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.eNorm_transitionOperator_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
