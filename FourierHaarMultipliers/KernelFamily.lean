-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- The structure `IsAdaptedKernelFamily` is author-approved
-- (docs/PROPOSAL-PHASE1-2026-12-11.md, 2026-12-12) and pinned by signature
-- hash in docs/frozen-structures.json; it falls outside the definition-anchor
-- manifest, whose checker admits only a literal `def`. Do not edit the
-- structure without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Norm

/-!
# Kernel conditions K1)–K4) (approved structure)

Source: tex:265-276, pinned in `docs/SOURCE.md`. Rulings
(docs/AUDIT-PHASE1-2026-12-11.md): R2 (ℂ-valued kernels), R3
(everywhere-pointwise K1)–K4) and genuine joint measurability as the reading
of "`K_n(x,y) ∈ L^∞(ℝ²)`", tex:266-268; an a.e.-defined kernel would need a
representative lemma before entering this class).
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- Conditions K1)–K4) of tex:265-276: a family `K n` of kernels at dyadic
scale `2^n` with size constant `μ` and smoothness exponent `δ`. `norm_le` is
K1); `norm_sub_snd_le` is K2); `integral_snd_eq_zero` is K3); the remaining
two fields are the non-symmetric half of K4) (K1) interchanged is K1)
itself). -/
structure IsAdaptedKernelFamily (μ δ : ℝ) (K : ℤ → ℝ → ℝ → ℂ) : Prop where
  measurable : ∀ n, Measurable (Function.uncurry (K n))
  norm_le : ∀ n (x y : ℝ),
    ‖K n x y‖ ≤ μ * 2 ^ n / (1 + 2 ^ n * |x - y|) ^ (1 + δ)
  norm_sub_snd_le : ∀ n (x y y' : ℝ), 2 * |y - y'| < |x - y| →
    ‖K n x y - K n x y'‖ ≤
      μ * 2 ^ n * (2 ^ n * |y - y'|) ^ δ / (1 + 2 ^ n * |x - y|) ^ (1 + δ)
  integral_snd_eq_zero : ∀ n (x : ℝ), ∫ y, K n x y = 0
  norm_sub_fst_le : ∀ n (x x' y : ℝ), 2 * |x - x'| < |x - y| →
    ‖K n x y - K n x' y‖ ≤
      μ * 2 ^ n * (2 ^ n * |x - x'|) ^ δ / (1 + 2 ^ n * |x - y|) ^ (1 + δ)
  integral_fst_eq_zero : ∀ n (y : ℝ), ∫ x, K n x y = 0

end FourierHaarMultipliers
