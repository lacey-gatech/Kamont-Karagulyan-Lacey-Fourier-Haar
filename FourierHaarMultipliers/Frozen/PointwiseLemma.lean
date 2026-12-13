-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
--
-- FROZEN ANCHOR. Author-approved 2026-12-12
-- (docs/PROPOSAL-PHASE1-2026-12-11.md) and independently audited
-- (docs/AUDIT-PHASE1-2026-12-11.md).
-- STATE: DRAFT_SORRY. This theorem is UNPROVED; the body between the markers
-- is the single authorized `by sorry`, its proof is to be developed in
-- FourierHaarMultipliers.Internal.PointwiseLemma, and no module outside the
-- manifest allowlist may import this file or name its export. See
-- docs/frozen-anchors.json. The statement may not change without renewed
-- author approval and a renewed audit; only the proof body between the
-- markers is mutable.
module

public import FourierHaarMultipliers.Frozen.MaximalFunction
public import FourierHaarMultipliers.Frozen.TransitionKernel
public import FourierHaarMultipliers.KernelFamily
public import FourierHaarMultipliers.Internal.PointwiseLemma

/-!
# Lemma 2.3 `pointwise` (frozen, unproved)

Source: tex:405-414 with Remark `gammap` tex:460-467, pinned in
`docs/SOURCE.md`.
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace FourierHaarMultipliers

open scoped ENNReal

/-- **Lemma 2.3** (`pointwise`, tex:405-414), the key lemma of the paper:
`∫ |K_{h,n}(x,t)| |g(t)| dt ≲ γ^{|h|} M_q(g)(x)` with
`γ = 2^{-min{δ/2, 1, 1/q'}}`, uniformly over kernels satisfying K1)–K4) with
constants `(μ, δ)`, over `g`, and over `n, h ∈ ℤ`, `x ∈ ℝ`.

Recorded conventions (docs/AUDIT-PHASE1-2026-12-11.md):

1. The hypothesis `2(q−1) ≤ δq` is the source's `q'δ ≥ 2`, and `(q−1)/q` is
   `1/q'`, for `q' = q/(q−1)` (tex:406-407).
2. The decay rate is the explicit one of the lemma's final sentence,
   "One may take `γ = 2^{-c}` with `c = min{δ/2, 1, 1/q'}`" (tex:412-413).
3. `C` is existentially bound after `(μ, δ, q)` and before `K`, `g`, `n`,
   `h`, `x`: the implied constant of tex:409 depends only on the kernel
   parameters and `q` (tex:215-217, tex:460-467).
4. Ruling R4: the source states the bound "for every `g ∈ L^q_loc(ℝ)` for
   which the right hand side is finite" (tex:410-411); this `ℝ≥0∞`
   inequality is unconditional and implies that statement — for `g` not in
   `L^q_loc` the right-hand side is `⊤`.
5. The source's secondary conclusion "`|T_{h,n}g(x)| ≲ γ^{|h|} M_q(g)(x)`"
   (tex:411-412) is not part of this anchor; it becomes an ordinary corollary
   once the operators `ΔH_n`, `𝒰_n` exist (Phase 2/3).

UNPROVED (`DRAFT_SORRY`). The proof will be developed in
`FourierHaarMultipliers.Internal.PointwiseLemma`. -/
theorem transitionKernel_lintegral_le :
    ∀ {μ δ q : ℝ}, 0 < μ → 0 < δ → 1 < q → 2 * (q - 1) ≤ δ * q →
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      ∀ (K : ℤ → ℝ → ℝ → ℂ), IsAdaptedKernelFamily μ δ K →
        ∀ (g : ℝ → ℂ), AEMeasurable g →
          ∀ (n h : ℤ) (x : ℝ),
            (∫⁻ t, ‖transitionKernel K h n x t‖ₑ * ‖g t‖ₑ) ≤
              C * (2 : ℝ≥0∞) ^ (-(min (δ / 2) (min 1 ((q - 1) / q))) * |(h : ℝ)|) *
                maximalFunction q g x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FourierHaarMultipliers.Internal.transitionKernel_lintegral_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end FourierHaarMultipliers
-- FROZEN_ANCHOR_SUFFIX_END
