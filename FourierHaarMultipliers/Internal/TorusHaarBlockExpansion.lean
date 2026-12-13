-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusHaarFunction
import FourierHaarMultipliers.TorusHaarFunction

/-!
# Provider for the Haar block expansion on `𝕋^d`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/TorusHaarBlockExpansion.lean`
(tex:728-731). It is `torusHaarBlock_eq_sum_torusHaarFunction`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- `ΔH_𝐧` on `𝕋^d` is the projection onto the span of the `𝐧`-th Haar block of `[0,1)^d`
(tex:728-731): `0 ≤ k_j < 2^{n_j-1}` if `n_j ≥ 1`, and `k_j = 0` if `n_j = 0`.
Provider of the frozen
`FourierHaarMultipliers.torusHaarBlock_ae_eq_sum_torusHaarFunction`. -/
theorem torusHaarBlock_ae_eq_sum_torusHaarFunction :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∀ (n : Fin d → ℕ) (f : TorusLp d p),
      torusHaarBlock n f =ᵐ[torusMeasure d] fun x =>
        ∑ k ∈ Fintype.piFinset fun j => Finset.range (2 ^ (n j - 1)),
          (∫ y, (torusHaarFunction n k y : ℂ) * f y ∂torusMeasure d) *
            torusHaarFunction n k x :=
  fun _ _ _ hp hp' n f => torusHaarBlock_eq_sum_torusHaarFunction hp hp' n f

end FourierHaarMultipliers.Internal
