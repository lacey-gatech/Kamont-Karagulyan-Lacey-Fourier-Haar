-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.BandOperator
public import FourierHaarMultipliers.Frozen.SquareFunction

/-!
# Subordinate families, Definition `subord` (frozen)

Source: tex:498-508, pinned in `docs/SOURCE.md`. Rulings R15 (adjoints), R16
((S2) at the second exponent), R17 (the constant `B`).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Definition `subord` (tex:498-508). The family `S` on `L^p` is subordinate to the kernel
family `K` with band `ν`; `S'` is its family of adjoints on `L^{p'}` for the pairing `∫ f g`,
and `B` is the constant of (S2). That `p`, `p'` are conjugate and that `K` satisfies K1)-K4)
is not part of the structure; the theorems assume it. -/
structure IsSubordinate (K : ℤ → ℝ → ℝ → ℂ) (ν : ℕ) (B : ℝ≥0) {p p' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] (S : LpFamily d p) (S' : LpFamily d p') : Prop where
  integral_mul_eq : ∀ n (f : LpSpace d p) (g : LpSpace d p'),
    ∫ x, S n f x * g x = ∫ x, f x * S' n g x
  band_left : ∀ n (f : LpSpace d p), S n f =ᵐ[volume] bandOperator K ν n (S n f)
  band_right : ∀ n (f g : LpSpace d p), g =ᵐ[volume] bandOperator K ν n f → S n g = S n f
  square_le : ∀ f : LpSpace d p,
    eLpNorm (squareFunction fun n => S n f) p volume ≤ B * eLpNorm f p volume
  square_le_conj : ∀ f : LpSpace d p, MemLp f p' volume →
    eLpNorm (squareFunction fun n => S n f) p' volume ≤ B * eLpNorm f p' volume
  adjoint_square_le : ∀ g : LpSpace d p', MemLp g p volume →
    eLpNorm (squareFunction fun n => S' n g) p volume ≤ B * eLpNorm g p volume
  adjoint_square_le_conj : ∀ g : LpSpace d p',
    eLpNorm (squareFunction fun n => S' n g) p' volume ≤ B * eLpNorm g p' volume

end FourierHaarMultipliers
