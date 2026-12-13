-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-13 (docs/PROPOSAL-PHASE7-2026-12-12.md),
-- audited in docs/AUDIT-PHASE7-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.IsPCMultiplier
public import FourierHaarMultipliers.Frozen.IsRCMultiplier
public import FourierHaarMultipliers.Frozen.IsShellPolynomialSystem
public import FourierHaarMultipliers.Frozen.IsWeylMultiplier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import FourierHaarMultipliers.Internal.LogPCMultiplier

/-!
# Corollary C1 (frozen)

Source: tex:1298-1308, pinned in `docs/SOURCE.md`. Rulings R43, R44, R45 and R46.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

/-- Corollary C1 (tex:1298-1308): `log n` is a PC-multiplier, and in particular a Weyl multiplier
and an RC-multiplier, for every system `{P_m}` as in (r33). The sequences are numbered from `0`, so
the paper's `log n`, `n ≥ 1`, is `log (n + 1)`. -/
theorem isPCMultiplier_log_of_isShellPolynomialSystem :
    ∀ {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      IsPCMultiplier P (fun n => Real.log (n + 1)) ∧
        IsWeylMultiplier P (fun n => Real.log (n + 1)) ∧
        IsRCMultiplier P fun n => Real.log (n + 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.isPCMultiplier_log_of_isShellPolynomialSystem
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
