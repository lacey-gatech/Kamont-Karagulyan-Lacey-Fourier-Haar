-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE6-2026-12-12.md),
-- audited in docs/AUDIT-PHASE6-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.IsSmoothSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import FourierHaarMultipliers.Internal.SmoothSpaceLpTwo

/-!
# Lemma `ell2smooth` (frozen)

Source: tex:1060-1062, pinned in `docs/SOURCE.md`. Ruling R42.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open scoped ENNReal

/-- Lemma `ell2smooth` (tex:1060-1062): if `X` is `D`-smooth, so is `ℓ²(X)`, with the same `D`. -/
theorem isSmoothSpace_lp_two :
    ∀ {ι X : Type*} [NormedAddCommGroup X] (D : ℝ),
      IsSmoothSpace D X → IsSmoothSpace D (lp (fun _ : ι => X) 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.isSmoothSpace_lp_two
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
