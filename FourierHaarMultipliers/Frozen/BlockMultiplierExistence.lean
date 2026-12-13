-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE4-2026-12-12.md),
-- audited in docs/AUDIT-PHASE4-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Internal.BlockMultiplierExistence

/-!
# The multipliers `𝒯_𝐧` on `L^p(ℝ^d)` (frozen)

Source: tex:204-214, pinned in `docs/SOURCE.md`. Rulings R24 and R28.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- The multipliers `𝒯_𝐧` exist on `L^p`, `1 < p < ∞`, and are unique. They are mutually
orthogonal projections: `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for
`f, g ∈ L^p ∩ L^2`, where `⟨f, g⟩` is the integral of `f` times the conjugate of `g`. Moreover
`∑_𝐧 𝒯_𝐧 f = f` unconditionally in `L^p` (tex:204-214, the statements about `𝒯_𝐧`). -/
theorem exists_unique_blockMultiplier :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) ∧
      (∀ n (R : LpSpace d p →L[ℂ] LpSpace d p), IsBlockMultiplier n R → R = T n) ∧
      (∀ m n f, T m (T n f) = if m = n then T n f else 0) ∧
      (∀ n (f g : LpSpace d p), MemLp f 2 volume → MemLp g 2 volume →
        ∫ x, T n f x * conj (g x) = ∫ x, f x * conj (T n g x)) ∧
      ∀ f, HasSum (fun n => T n f) f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.exists_unique_blockMultiplier
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
