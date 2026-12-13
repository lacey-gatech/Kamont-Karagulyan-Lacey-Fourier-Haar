-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsSmoothSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
import FourierHaarMultipliers.SmoothSpace

/-!
# Provider for Lemma `ell2smooth`

The proof of the frozen theorem in
`FourierHaarMultipliers/Frozen/SmoothSpaceLpTwo.lean` (tex:1060-1062). It is `IsSmoothSpace.lp_two`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open scoped ENNReal

/-- Lemma `ell2smooth` (tex:1060-1062): if `X` is `D`-smooth, so is `ℓ²(X)`, with the same `D`.
Provider of the frozen
`FourierHaarMultipliers.isSmoothSpace_lp_two`. -/
theorem isSmoothSpace_lp_two :
    ∀ {ι X : Type*} [NormedAddCommGroup X] (D : ℝ),
      IsSmoothSpace D X → IsSmoothSpace D (lp (fun _ : ι => X) 2) :=
  fun _ h => h.lp_two

end FourierHaarMultipliers.Internal
