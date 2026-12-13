-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail integrals of `(1 + c s) ^ (-ρ)`

Elementary calculus lemma used at tex:362-373 and tex:448-452: for `c > 0`, `ρ > 1`, `a ≥ 0`,
`∫_a^∞ (1 + c s)^(-ρ) ds = (1 + c a)^(1-ρ) / (c (ρ - 1))`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Topology
open scoped ENNReal

private lemma hasDerivAt_antideriv_one_add_mul {c ρ : ℝ} (hc : 0 < c) (hρ : 1 < ρ) {s : ℝ}
    (hs : 0 ≤ s) :
    HasDerivAt (fun t : ℝ => -(1 + c * t) ^ (1 - ρ) / (c * (ρ - 1)))
      ((1 + c * s) ^ (-ρ)) s := by
  have hu : 0 < 1 + c * s := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + c * t) c s := by
    simpa using ((hasDerivAt_id s).const_mul c).const_add 1
  have h2 := (h1.rpow_const (p := 1 - ρ) (Or.inl hu.ne')).neg.div_const (c * (ρ - 1))
  convert h2 using 1
  have hρ' : ρ - 1 ≠ 0 := by linarith
  have : (1 + c * s) ^ (1 - ρ - 1) = (1 + c * s) ^ (-ρ) := by congr 1; ring
  rw [this]
  field_simp
  ring

private lemma tendsto_antideriv_one_add_mul {c ρ : ℝ} (hc : 0 < c) (hρ : 1 < ρ) :
    Tendsto (fun t : ℝ => -(1 + c * t) ^ (1 - ρ) / (c * (ρ - 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 + c * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hc)
  have h2 : Tendsto (fun u : ℝ => u ^ (1 - ρ)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := ρ - 1) (by linarith)
    simpa using this
  have h3 := ((h2.comp h1).neg).div_const (c * (ρ - 1))
  simpa using h3

/-- The tail `s ↦ (1 + c s) ^ (-ρ)` is integrable on `(a, ∞)` for `c > 0`, `ρ > 1`, `a ≥ 0`
(tex:362-373, tex:448-452). -/
theorem integrableOn_Ioi_one_add_mul_rpow_neg {c ρ a : ℝ} (hc : 0 < c) (hρ : 1 < ρ)
    (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn (fun s : ℝ => (1 + c * s) ^ (-ρ)) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => hasDerivAt_antideriv_one_add_mul hc hρ (ha.trans hx))
    (fun x hx => by
      have : 0 < 1 + c * x := by
        have := ha.trans (le_of_lt hx); positivity
      exact (Real.rpow_pos_of_pos this _).le)
    (tendsto_antideriv_one_add_mul hc hρ)

/-- Tail integral of `(1 + c s) ^ (-ρ)` over `(a, ∞)` as a lower Lebesgue integral
(tex:362-373, tex:448-452). -/
theorem lintegral_Ioi_one_add_mul_rpow_neg {c ρ a : ℝ} (hc : 0 < c) (hρ : 1 < ρ) (ha : 0 ≤ a) :
    ∫⁻ s in Set.Ioi a, ENNReal.ofReal ((1 + c * s) ^ (-ρ)) =
      ENNReal.ofReal ((1 + c * a) ^ (1 - ρ) / (c * (ρ - 1))) := by
  have hnn : ∀ x ∈ Set.Ici a, 0 ≤ (1 + c * x) ^ (-ρ) := fun x hx =>
    (Real.rpow_pos_of_pos (by have := ha.trans hx; positivity) _).le
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_one_add_mul_rpow_neg hc hρ ha)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => hnn x hx.le))]
  congr 1
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx => hasDerivAt_antideriv_one_add_mul hc hρ (ha.trans hx))
    (fun x hx => hnn x hx.le) (tendsto_antideriv_one_add_mul hc hρ)]
  ring

end FourierHaarMultipliers
