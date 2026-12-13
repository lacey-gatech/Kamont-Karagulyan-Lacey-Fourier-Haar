-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsShellPolynomialSystem
public import FourierHaarMultipliers.Frozen.IsUCMultiplier
import FourierHaarMultipliers.WeylCorollaries

/-!
# Provider for Corollary C2

The proof of the frozen theorem in
`FourierHaarMultipliers/Frozen/ShellUCMultiplier.lean` (tex:1363-1366). It is
`shellPolynomials_unconditional_multiplier`. The theorem of Poleshchuk that the source cites is not
used.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

/-- Corollary C2 (tex:1363-1366): a non-decreasing sequence `w` of positive numbers with
`∑ 1/(n w(n)) < ∞`, (a4), is a UC-multiplier for every system `{P_m}` as in Corollary C1. The
sequences are numbered from `0`. Provider of the frozen
`FourierHaarMultipliers.isUCMultiplier_of_isShellPolynomialSystem`. -/
theorem isUCMultiplier_of_isShellPolynomialSystem :
    ∀ {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → Monotone w →
        Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) * w n)) → IsUCMultiplier P w :=
  shellPolynomials_unconditional_multiplier

end FourierHaarMultipliers.Internal
