-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsPCMultiplier
public import FourierHaarMultipliers.Frozen.IsRCMultiplier
public import FourierHaarMultipliers.Frozen.IsShellPolynomialSystem
public import FourierHaarMultipliers.Frozen.IsWeylMultiplier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FourierHaarMultipliers.WeylCorollaries

/-!
# Provider for Corollary C1

The proof of the frozen theorem in
`FourierHaarMultipliers/Frozen/LogPCMultiplier.lean` (tex:1298-1308). It is
`shellPolynomials_log_multiplier`. The theorem of Karagulyan that the source cites is not used.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

/-- Corollary C1 (tex:1298-1308): `log n` is a PC-multiplier, and in particular a Weyl multiplier
and an RC-multiplier, for every system `{P_m}` as in (r33). The sequences are numbered from `0`, so
the paper's `log n`, `n ≥ 1`, is `log (n + 1)`. Provider of the frozen
`FourierHaarMultipliers.isPCMultiplier_log_of_isShellPolynomialSystem`. -/
theorem isPCMultiplier_log_of_isShellPolynomialSystem :
    ∀ {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      IsPCMultiplier P (fun n => Real.log (n + 1)) ∧
        IsWeylMultiplier P (fun n => Real.log (n + 1)) ∧
        IsRCMultiplier P fun n => Real.log (n + 1) :=
  shellPolynomials_log_multiplier

end FourierHaarMultipliers.Internal
