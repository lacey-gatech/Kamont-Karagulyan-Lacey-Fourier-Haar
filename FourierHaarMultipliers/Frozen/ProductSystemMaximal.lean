-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE6-2026-12-12.md),
-- audited in docs/AUDIT-PHASE6-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.BoundedArrays
public import FourierHaarMultipliers.Frozen.IsMartingaleDifference
public import FourierHaarMultipliers.Frozen.ProductSystem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import FourierHaarMultipliers.Internal.ProductSystemMaximal

/-!
# Theorem T8 (frozen)

Source: tex:1028-1033, pinned in `docs/SOURCE.md`. Rulings R36, R37, R39 and R41.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- Theorem T8 (tex:1028-1033): `‖max_{k≤N} |∑ λ_k(𝐧) g_𝐧|‖_p ≲ (1 + log N)^{d/2} ‖∑ g_𝐧‖_p` for a
product martingale difference system and `Λ ∈ 𝕃_N^d`. Here `f = ∑ g_𝐧` and `F k = ∑ λ_k(𝐧) g_𝐧`,
understood as in `exists_productSystem_smooth_le`. The constant `C` depends on `d` and `p` only. -/
theorem exists_productSystem_maximal_le :
    ∀ (d : ℕ) {p : ℝ≥0∞}, 1 < p → p < ⊤ → ∃ C : ℝ≥0,
      ∀ ℱ : Fin d → Filtration ℤ (inferInstance : MeasurableSpace ℝ),
      ∀ g : Fin d → ℤ → ℝ → ℂ, (∀ j, IsMartingaleDifference (ℱ j) volume (g j)) →
        (∀ j n, MemLp (g j n) p volume) →
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        Tendsto (fun N : ℕ => eLpNorm
          (f - ∑ n ∈ Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N, productSystem g n) p volume)
          atTop (𝓝 0) →
      ∀ N : ℕ, 1 ≤ N → ∀ Λ ∈ boundedArrays N d,
        ∃ F : ℕ → (Fin d → ℝ) → ℂ,
          (∀ k, MemLp (F k) p volume ∧ Tendsto (fun s : Finset (Fin d → ℤ) => eLpNorm
            (F k - ∑ n ∈ s, Λ k n • productSystem g n) p volume) atTop (𝓝 0)) ∧
          eLpNorm (fun x => ⨆ k, ‖F k x‖ₑ) p volume ≤
            C * ENNReal.ofReal ((1 + Real.log N) ^ ((d : ℝ) / 2)) * eLpNorm f p volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.exists_productSystem_maximal_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
