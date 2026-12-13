-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE5-2026-12-12.md),
-- audited in docs/AUDIT-PHASE5-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.ShiftArray
public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
public import FourierHaarMultipliers.Internal.TorusShiftDown

/-!
# Lemma `down` (frozen)

Source: tex:881-884, pinned in `docs/SOURCE.md`. Ruling R34.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Lemma `down` (tex:881-884), for arrays with `|λ_k(n)| ≤ 1`. -/
theorem torusMaximalSum_shiftArray_le_add_two :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ (h : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ), (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray (fun _ => (h : ℤ)) Λ) fun n => torusBlock n f) p
          (torusMeasure 1) ≤ (A + 2) * eLpNorm f p (torusMeasure 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.torusMaximalSum_shiftArray_le_add_two
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
