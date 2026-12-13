-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusHaarBlock
import FourierHaarMultipliers.TorusHaar
import FourierHaarMultipliers.TorusHaarFunction

/-!
# Provider for the resolution of the identity by `ΔH_𝐧` on `𝕋^d`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TorusHaarBlockResolution.lean`
(tex:728-732). The operators on `𝕋^d` are restrictions to the unit cube of sums of Haar blocks
of `ℝ^d` (`TorusHaar.lean`).
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- `{ΔH_𝐧}`, `𝐧 ∈ ℕ^d`, is a complete family of mutually orthogonal projections on `𝕋^d`
(tex:728-732), in the same sense as in `torusBlock_resolution`. The first claim says that
`torusHaarBlock` is `ΔH_𝐧` and not the junk value `0`. Provider of the frozen
`FourierHaarMultipliers.torusHaarBlock_resolution`. -/
theorem torusHaarBlock_resolution :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
      (∀ n (f : TorusLp d p),
        torusHaarBlock n f =ᵐ[torusMeasure d] torusTensorHaarDifference n f) ∧
      (∀ m n (f : TorusLp d p),
        torusHaarBlock m (torusHaarBlock n f) = if m = n then torusHaarBlock n f else 0) ∧
      (∀ n (f g : TorusLp d p),
        ∫ t, torusHaarBlock n f t * conj (g t) ∂torusMeasure d =
          ∫ t, f t * conj (torusHaarBlock n g t) ∂torusMeasure d) ∧
      ∀ f : TorusLp d p, HasSum (fun n => torusHaarBlock n f) f := by
  intro d p _ hp hp'
  exact ⟨coeFn_torusHaarBlock hp hp', torusHaarBlock_torusHaarBlock hp hp',
    integral_torusHaarBlock_mul_conj_of_lp hp hp', fun f => (hasSum_torusHaarBlock hp hp' f).1⟩

end FourierHaarMultipliers.Internal
