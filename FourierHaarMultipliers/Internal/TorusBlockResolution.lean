-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusBlock
import FourierHaarMultipliers.TorusFourier
import FourierHaarMultipliers.TorusSeries

/-!
# Provider for the resolution of the identity by `𝒯_𝐧` on `𝕋^d`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TorusBlockResolution.lean`
(tex:726-732). Orthogonality and self-adjointness are read off Fourier coefficients
(`TorusFourier.lean`); the sum converges by `exists_summable_torusBlock`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- `{𝒯_𝐧}`, `𝐧 ∈ ℕ^d`, is a complete family of mutually orthogonal projections on `𝕋^d`
(tex:726-732): `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for `f, g ∈ L^p`, where
`⟨f, g⟩` is the integral of `f` times the conjugate of `g`. Moreover `∑_𝐧 𝒯_𝐧 f = f`
unconditionally in `L^p`, `1 < p < ∞`. The source states the case `p = 2`. Provider of the frozen
`FourierHaarMultipliers.torusBlock_resolution`. -/
theorem torusBlock_resolution :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
      (∀ m n (f : TorusLp d p),
        torusBlock m (torusBlock n f) = if m = n then torusBlock n f else 0) ∧
      (∀ n (f g : TorusLp d p),
        ∫ t, torusBlock n f t * conj (g t) ∂torusMeasure d =
          ∫ t, f t * conj (torusBlock n g t) ∂torusMeasure d) ∧
      ∀ f : TorusLp d p, HasSum (fun n => torusBlock n f) f := by
  intro d p _ hp hp'
  obtain ⟨C, hC⟩ := exists_summable_torusBlock (p := p) d hp hp'
  exact ⟨torusBlock_torusBlock, integral_torusBlock_mul_conj, fun f => (hC f).1⟩

end FourierHaarMultipliers.Internal
