-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.ShiftArray
public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
public import FourierHaarMultipliers.Internal.TorusHaarShift

/-!
# Lemma `haarshift` (frozen)

Source: tex:827-833, pinned in `docs/SOURCE.md`. Ruling R34.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Lemma `haarshift` (tex:827-833), for arrays with `|λ_k(n)| ≤ 1`: the norm of `ℋ*_{Λ_h}` on
`L^p(𝕋)` is at most the norm of `ℋ*_Λ` plus a constant that depends on `p` only. -/
theorem torusMaximalSum_haar_shiftArray_le :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ (h : Fin 1 → ℤ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ), (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray h Λ) fun n => torusHaarBlock n f) p
          (torusMeasure 1) ≤ (A + C) * eLpNorm f p (torusMeasure 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.torusMaximalSum_haar_shiftArray_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
