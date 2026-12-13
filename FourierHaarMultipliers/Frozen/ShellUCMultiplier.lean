-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-13 (docs/PROPOSAL-PHASE7-2026-12-12.md),
-- audited in docs/AUDIT-PHASE7-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.IsShellPolynomialSystem
public import FourierHaarMultipliers.Frozen.IsUCMultiplier
public import FourierHaarMultipliers.Internal.ShellUCMultiplier

/-!
# Corollary C2 (frozen)

Source: tex:1363-1366, pinned in `docs/SOURCE.md`. Rulings R43 to R47.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

/-- Corollary C2 (tex:1363-1366): a non-decreasing sequence `w` of positive numbers with
`∑ 1/(n w(n)) < ∞`, (a4), is a UC-multiplier for every system `{P_m}` as in Corollary C1. The
sequences are numbered from `0`. -/
theorem isUCMultiplier_of_isShellPolynomialSystem :
    ∀ {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → Monotone w →
        Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) * w n)) → IsUCMultiplier P w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.isUCMultiplier_of_isShellPolynomialSystem
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
