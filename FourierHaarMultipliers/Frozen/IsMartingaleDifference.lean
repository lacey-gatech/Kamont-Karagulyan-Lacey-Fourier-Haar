-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE6-2026-12-12.md),
-- audited in docs/AUDIT-PHASE6-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Process.Filtration

/-!
# Martingale difference sequences (frozen)

Source: tex:1023, pinned in `docs/SOURCE.md`. Ruling R36.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory

/-- `(g_n)_{n ∈ ℤ}` is a martingale difference sequence for the filtration `ℱ` (tex:1023): `g_n` is
`ℱ_n`-measurable up to a null set, and integrable with integral `0` over every set of `ℱ_{n-1}` of
finite measure. -/
def IsMartingaleDifference {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℱ : Filtration ℤ m) (μ : Measure Ω) (g : ℤ → Ω → E) : Prop :=
  ∀ n : ℤ, AEStronglyMeasurable[ℱ n] (g n) μ ∧
    ∀ s : Set Ω, MeasurableSet[ℱ (n - 1)] s → μ s < ⊤ →
      IntegrableOn (g n) s μ ∧ ∫ x in s, g n x ∂μ = 0

end FourierHaarMultipliers
