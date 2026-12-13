-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.BoundedArrays
public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.MaximalSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FourierHaarMultipliers.LogBound

/-!
# Provider for Theorem T4

The proof of the frozen theorem in
`FourierHaarMultipliers/Frozen/LogarithmicBound.lean` (tex:248-255). It is
`maximalSum_boundedArrays_log_bounds`. The lower bound is proved with sums of Rademacher
functions, not as in the source (tex:1147-1195).
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- Theorem T4 (tex:248-255): for `N ≥ 2` the suprema over `Λ ∈ 𝕃_N^d` of the norms of `ℋ*_Λ` and
of `𝒯*_Λ` on `L^p(ℝ^d)` are both comparable to `(1 + log N)^{d/2}`, with a constant `C` that
depends on `d` and `p` only. The first two clauses are the upper bounds for every `Λ`; the last one
gives one `Λ`, with entries `0` and `1`, for which both norms are that large. All sums converge, by
`maximalSum_blockMultiplier_equiv_haar`. Provider of the frozen
`FourierHaarMultipliers.maximalSum_boundedArrays_equiv_log`. -/
theorem maximalSum_boundedArrays_equiv_log :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ → ∃ C : ℝ≥0,
      ∀ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) → ∀ N : ℕ, 2 ≤ N →
        (∀ Λ ∈ boundedArrays N d, ∀ f : LpSpace d p,
          eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤
            C * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume) ∧
        (∀ Λ ∈ boundedArrays N d, ∀ f : LpSpace d p,
          eLpNorm (maximalSum Λ fun n => T n f) p volume ≤
            C * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume) ∧
        ∃ Λ ∈ boundedArrays N d, (∀ k n, Λ k n = 0 ∨ Λ k n = 1) ∧ ∀ A : ℝ≥0∞,
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => haarBlock n f) p volume ≤ A * eLpNorm f p volume) →
            ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) ≤ C * A) ∧
          ((∀ f : LpSpace d p,
              eLpNorm (maximalSum Λ fun n => T n f) p volume ≤ A * eLpNorm f p volume) →
            ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) ≤ C * A) :=
  maximalSum_boundedArrays_log_bounds

end FourierHaarMultipliers.Internal
