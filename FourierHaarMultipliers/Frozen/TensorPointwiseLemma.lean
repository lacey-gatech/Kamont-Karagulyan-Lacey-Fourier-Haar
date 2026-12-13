-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE2-2026-12-12.md),
-- audited in docs/AUDIT-PHASE2-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.StrongMaximalFunction
public import FourierHaarMultipliers.Frozen.TensorTransitionKernel
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.MeasureTheory.Constructions.Pi
public import FourierHaarMultipliers.Internal.TensorPointwiseLemma

/-!
# The `d`-dimensional pointwise bound `pointd` (frozen)

Source: tex:487-491, display (pointd), pinned in `docs/SOURCE.md`. Rulings R9
(constants, range of `q`) and R10 (a bound for the product kernel).
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open scoped ENNReal

/-- The `d`-dimensional pointwise bound (pointd), tex:487-491:
`∫ |K_{𝐡,𝐧}(𝐱,𝐭)| |g(𝐭)| d𝐭 ≲ γ^{‖𝐡‖₁} M_q^S(g)(𝐱)` with
`γ = 2^{-min{δ/2, 1, 1/q'}}`. This is a bound for the product kernel; no
`d`-dimensional operator is involved. The source's extra restriction
`q < min{2,p,p'}` is not needed. -/
theorem tensorTransitionKernel_lintegral_le :
    ∀ (d : ℕ) {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : (Fin d → ℝ) → ℂ), AEMeasurable g →
          ∀ (n h : Fin d → ℤ) (x : Fin d → ℝ),
            (∫⁻ t, ‖tensorTransitionKernel K h n x t‖ₑ * ‖g t‖ₑ) ≤
              C * (2 : ℝ≥0∞) ^
                  (-(min (δ / 2) (min 1 ((q - 1) / q))) * ∑ j, |((h j : ℤ) : ℝ)|) *
                strongMaximalFunction q g x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.tensorTransitionKernel_lintegral_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
