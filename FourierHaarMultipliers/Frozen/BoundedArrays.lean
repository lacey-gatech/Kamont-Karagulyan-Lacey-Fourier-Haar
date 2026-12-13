-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE6-2026-12-12.md),
-- audited in docs/AUDIT-PHASE6-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.Analysis.Complex.Norm

/-!
# The arrays `𝕃_N^d` (frozen)

Source: tex:245-247, pinned in `docs/SOURCE.md`. Ruling R39.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The set `𝕃_N^d` of the arrays `{λ_k(𝐧) : 1 ≤ k ≤ N}` with `|λ_k(𝐧)| ≤ 1` (tex:245-247). The rows
are numbered `0, …, N-1`, and the rows with `k ≥ N` are `0`. -/
def boundedArrays (N d : ℕ) : Set (ℕ → (Fin d → ℤ) → ℂ) :=
  {Λ | (∀ k n, ‖Λ k n‖ ≤ 1) ∧ ∀ k, N ≤ k → Λ k = 0}

end FourierHaarMultipliers
