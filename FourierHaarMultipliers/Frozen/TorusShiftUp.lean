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
public import FourierHaarMultipliers.Internal.TorusShiftUp

/-!
# Lemma `up` (frozen)

Source: tex:900-906, pinned in `docs/SOURCE.md`. Rulings R34 and R35.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- Lemma `up` (tex:900-906), for every array, with a constant that does not depend on `h`. The
source has `C_p` for `h = 1` and `C_p^h` for general `h`. -/
theorem torusMaximalSum_shiftArray_neg_le :
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ C : ℝ≥0, ∀ (h : ℕ) (Λ : ℕ → (Fin 1 → ℕ) → ℂ) (A : ℝ≥0∞),
      (∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p (torusMeasure 1) ≤
          A * eLpNorm f p (torusMeasure 1)) →
      ∀ f : TorusLp 1 p,
        eLpNorm (torusMaximalSum (shiftArray (fun _ => -(h : ℤ)) Λ) fun n => torusBlock n f) p
          (torusMeasure 1) ≤ C * (A + 1) * eLpNorm f p (torusMeasure 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.torusMaximalSum_shiftArray_neg_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
