-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsPCMultiplier
public import FourierHaarMultipliers.Frozen.IsRCMultiplier
public import FourierHaarMultipliers.Frozen.IsShellPolynomialSystem
public import FourierHaarMultipliers.Frozen.IsUCMultiplier
public import FourierHaarMultipliers.Frozen.IsWeylMultiplier

import FourierHaarMultipliers.ShellPolynomials
import FourierHaarMultipliers.UCMultiplier
import FourierHaarMultipliers.WeylMultiplier

/-!
# Corollaries C1 and C2

Source: tex:1298-1366. Both follow from the inequality (t8) for the systems (r33)
(`exists_hasLogMaximalBound_shellPolynomials`): C1 with the stability of these systems under passing
to non-overlapping polynomials (tex:1352-1357) and the passage from (t8) to a.e. convergence in
`WeylMultiplier`, C2 with the one in `UCMultiplier`. The theorem of Poleshchuk, from which the paper
deduces C2 (tex:1244-1246, 1362), is not used.
-/

public section

namespace FourierHaarMultipliers

/-- Corollary C1 (tex:1298-1308): `log n` is a PC-multiplier, and in particular a Weyl multiplier
and an RC-multiplier, for every system `{P_m}` as in (r33). The sequences are numbered from `0`, so
the paper's `log n`, `n ≥ 1`, is `log (n + 1)`. -/
theorem shellPolynomials_log_multiplier :
    ∀ {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      IsPCMultiplier P (fun n => Real.log (n + 1)) ∧
        IsWeylMultiplier P (fun n => Real.log (n + 1)) ∧
        IsRCMultiplier P fun n => Real.log (n + 1) := by
  intro d r P h
  obtain ⟨C, hC⟩ := exists_hasLogMaximalBound_shellPolynomials d
  have hPC : IsPCMultiplier P fun n => Real.log (n + 1) := fun G a hG ho =>
    (hC r _ (h.sum_smul hG ho)).isWeylMultiplier_log ho
  have hRC := hPC.isRCMultiplier h.2.2.1
  exact ⟨hPC, hRC.isWeylMultiplier, hRC⟩

/-- Corollary C2 (tex:1363-1366): a non-decreasing sequence `w` of positive numbers with
`∑ 1/(n w(n)) < ∞`, (a4), is a UC-multiplier for every system `{P_m}` as in Corollary C1. The
sequences are numbered from `0`. -/
theorem shellPolynomials_unconditional_multiplier :
    ∀ {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → Monotone w →
        Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) * w n)) → IsUCMultiplier P w := by
  intro d r P h w hw hmono hsum
  obtain ⟨C, hC⟩ := exists_hasLogMaximalBound_shellPolynomials d
  exact (hC r P h).isUCMultiplier hw hmono hsum

end FourierHaarMultipliers
