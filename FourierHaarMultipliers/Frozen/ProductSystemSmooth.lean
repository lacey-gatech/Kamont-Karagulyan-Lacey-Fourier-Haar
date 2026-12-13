-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE6-2026-12-12.md),
-- audited in docs/AUDIT-PHASE6-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.IsMartingaleDifference
public import FourierHaarMultipliers.Frozen.IsSmoothSpace
public import FourierHaarMultipliers.Frozen.ProductSystem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import FourierHaarMultipliers.Internal.ProductSystemSmooth

/-!
# Theorem T5 (frozen)

Source: tex:1072-1077, pinned in `docs/SOURCE.md`. Rulings R36, R37, R38 and R41.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- Theorem T5 (tex:1072-1077): `‖∑ λ_𝐧 g_𝐧‖_{L^p(ℝ^d, X)} ≲ D^d ‖∑ g_𝐧‖_{L^p(ℝ^d)}` for a
`D`-smooth Banach space `X`, a product martingale difference system `(g_𝐧)` and `λ_𝐧 ∈ X`,
`‖λ_𝐧‖ ≤ 1`. The sum `f = ∑ g_𝐧` is the limit in `L^p` of the sums over the cubes `[-N,N]^d`; the
sum `F = ∑ λ_𝐧 g_𝐧` then converges unconditionally in `L^p`. The constant `C` depends on `d` and
`p` only. -/
theorem exists_productSystem_smooth_le :
    ∀ (d : ℕ) {p : ℝ≥0∞}, 1 < p → p < ⊤ → ∃ C : ℝ≥0,
      ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (D : ℝ≥0), IsSmoothSpace D X →
      ∀ ℱ : Fin d → Filtration ℤ (inferInstance : MeasurableSpace ℝ),
      ∀ g : Fin d → ℤ → ℝ → 𝕜, (∀ j, IsMartingaleDifference (ℱ j) volume (g j)) →
        (∀ j n, MemLp (g j n) p volume) →
      ∀ f : (Fin d → ℝ) → 𝕜, MemLp f p volume →
        Tendsto (fun N : ℕ => eLpNorm
          (f - ∑ n ∈ Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N, productSystem g n) p volume)
          atTop (𝓝 0) →
      ∀ c : (Fin d → ℤ) → X, (∀ n, ‖c n‖ ≤ 1) →
        ∃ F : (Fin d → ℝ) → X, MemLp F p volume ∧
          Tendsto (fun s : Finset (Fin d → ℤ) => eLpNorm
            (F - ∑ n ∈ s, fun x => productSystem g n x • c n) p volume) atTop (𝓝 0) ∧
          eLpNorm F p volume ≤ C * D ^ d * eLpNorm f p volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.exists_productSystem_smooth_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
