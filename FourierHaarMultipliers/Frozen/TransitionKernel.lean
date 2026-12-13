-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE1-2026-12-11.md).
-- One declaration per file; see docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.DyadicInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Norm

/-!
# The transition kernel `K_{h,n}` (frozen)

Source: tex:301-309, displays (repn) and (y19), pinned in `docs/SOURCE.md`.
Ruling R2 (docs/AUDIT-PHASE1-2026-12-11.md): ℂ-valued kernels.
-/

@[expose] public section

namespace FourierHaarMultipliers

/-- The transition kernel `K_{h,n}(x,t)` of tex:301-309: the kernel of
`ΔH_n ∘ 𝒰_{n+h}`, namely the difference of the averages of `K_{n+h}(·,t)`
over `I_n(x)` and over `I_{n-1}(x)`, in the form of display (y19):
`2^n ∫_{I_n(x)} K_{n+h}(u,t) du − 2^{n-1} ∫_{I_{n-1}(x)} K_{n+h}(u,t) du`. -/
noncomputable def transitionKernel (K : ℤ → ℝ → ℝ → ℂ) (h n : ℤ) (x t : ℝ) : ℂ :=
  (2 : ℝ) ^ n • (∫ u in dyadicInterval n x, K (n + h) u t) -
    (2 : ℝ) ^ (n - 1) • (∫ u in dyadicInterval (n - 1) x, K (n + h) u t)

end FourierHaarMultipliers
