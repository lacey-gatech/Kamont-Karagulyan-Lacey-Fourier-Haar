-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
public import FourierHaarMultipliers.Frozen.TorusWeakLpNorm
public import FourierHaarMultipliers.Internal.TorusMaximalEquivalence

/-!
# Theorem T3 (frozen)

Source: tex:734-741, pinned in `docs/SOURCE.md`. Rulings R18, R19 and R33.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Theorem T3 (tex:734-741). The constant `C` depends on `d` and `p` only. -/
theorem torusMaximalSum_torusBlock_equiv_haar :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ Λ : ℕ → (Fin d → ℕ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) →
      (∀ k (f : TorusLp d p), Summable fun n => Λ k n • torusBlock n f) ∧
      (∀ k (f : TorusLp d p), Summable fun n => Λ k n • torusHaarBlock n f) ∧
      ∀ A : ℝ≥0∞,
        ((∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure d) ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure d) ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure d) ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure d) ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p,
            torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
              C * A * eLpNorm f p (torusMeasure d)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.torusMaximalSum_torusBlock_equiv_haar
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
