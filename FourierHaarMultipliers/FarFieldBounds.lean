-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.KernelEstimates
public import FourierHaarMultipliers.NearField

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Far-field bounds for the transition kernel (tex:338-351)

The two far-field estimates of Lemma 2.3, step 4, for the transition kernel
`K_{h,n}(x,t)` at points `t` outside the near field `J_0(n, x)`:

* `norm_transitionKernel_le_farField_of_nonneg` (display (y12), tex:338-345):
  for `h ≥ 0`,
  `‖K_{h,n}(x,t)‖ ≤ C₁ · 2^{-nδ} · 2^{-hδ/2} / |x-t|^{1+δ}` with the explicit
  constant `C₁ = (1 + 2^{1+δ}) · μ · 2^{1+3δ/2}`;
* `norm_transitionKernel_le_farField_of_neg` (display (y14), tex:346-351):
  for `h < 0`,
  `‖K_{h,n}(x,t)‖ ≤ C₂ · 2^{hδ} · 2^{n+h} / (1 + 2^{n+h}|x-t|)^{1+δ}` with
  the explicit constant `C₂ = (1 + 2^{1+δ}) · μ · 2^{1+2δ}`.

Both proofs run through the oscillation bound (osc, tex:310-315,
`norm_transitionKernel_le_of_osc`) and the interpolated first-variable
regularity (u2, tex:317-323, `IsAdaptedKernelFamily.norm_sub_fst_le_rpow`)
at level `n + h`, with exponent `β = δ/2` for `h ≥ 0` and the full `β = δ`
for `h < 0`; the far-field geometry comes from `farcond` (tex:330-336).

The frozen files under `FourierHaarMultipliers/Frozen/` are not modified;
everything here is derived.
-/

public section

namespace FourierHaarMultipliers

variable {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}

/-- Points of `I_{n-1}(x)` are within `2^{1-n}` of each other, so the scaled
oscillation variable obeys `(2^{n+h}|u - u'|)^β ≤ 2^{(h+1)β}` for every
`β ≥ 0` (tex:338-351: `2^{n+h}|u-u'| ≤ 2^{h+1}`). -/
private theorem rpow_osc_le {n h : ℤ} {x u u' : ℝ}
    (hu : u ∈ dyadicInterval (n - 1) x) (hu' : u' ∈ dyadicInterval (n - 1) x)
    {β : ℝ} (hβ : 0 ≤ β) :
    ((2 : ℝ) ^ (n + h) * |u - u'|) ^ β ≤ (2 : ℝ) ^ (((h : ℝ) + 1) * β) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hA : (0 : ℝ) < (2 : ℝ) ^ (n + h) := zpow_pos h2 _
  have huu' : |u - u'| ≤ (2 : ℝ) ^ (-(n - 1)) := by
    rw [abs_sub_comm]
    exact (abs_sub_lt_of_mem_dyadicInterval
      (by rw [dyadicInterval_eq_of_mem hu']; exact hu)).le
  have hprod : (2 : ℝ) ^ (n + h) * |u - u'| ≤ (2 : ℝ) ^ (h + 1) :=
    calc (2 : ℝ) ^ (n + h) * |u - u'|
        ≤ (2 : ℝ) ^ (n + h) * (2 : ℝ) ^ (-(n - 1)) :=
          mul_le_mul_of_nonneg_left huu' hA.le
      _ = (2 : ℝ) ^ (h + 1) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          ring
  have h1 : ((2 : ℝ) ^ (n + h) * |u - u'|) ^ β ≤ ((2 : ℝ) ^ ((h + 1 : ℤ) : ℝ)) ^ β := by
    rw [Real.rpow_intCast]
    exact Real.rpow_le_rpow (by positivity) hprod hβ
  rwa [← Real.rpow_mul h2.le, Int.cast_add, Int.cast_one] at h1

/-- The far-field bound for nonnegative `h` (display (y12), tex:338-345):
for `t ∉ J_0(n, x)`,
`‖K_{h,n}(x,t)‖ ≤ (1 + 2^{1+δ}) μ 2^{1+3δ/2} · 2^{-nδ} · 2^{-hδ/2} / |x-t|^{1+δ}`.
The source's implied constant is landed as the explicit
`C₁ = (1 + 2^{1+δ}) · μ · 2^{1+3δ/2}`. The proof applies the oscillation
bound (osc) with the interpolated regularity (u2) in the first variable at
level `n + h` with `β = δ/2`, dropping the `1` in the far-field denominator
via `2^{n+h}|u-t| ≥ 2^{n+h}|x-t|/2` (farcond). -/
theorem norm_transitionKernel_le_farField_of_nonneg (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) {h n : ℤ} (hh : 0 ≤ h) {x t : ℝ}
    (ht : t ∉ nearField n x) :
    ‖transitionKernel K h n x t‖ ≤
      (1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 3 * δ / 2) * (2 : ℝ) ^ (-(n : ℝ) * δ) *
        (2 : ℝ) ^ (-(h : ℝ) * δ / 2) / |x - t| ^ (1 + δ) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hA : (0 : ℝ) < (2 : ℝ) ^ (n + h) := zpow_pos h2 _
  have hx := mem_dyadicInterval_self (n - 1) x
  have hx8 : 8 * (2 : ℝ) ^ (-n) ≤ |x - t| := (farcond ht hx hx).1
  have hxt0 : (0 : ℝ) < |x - t| := lt_of_lt_of_le (by positivity) hx8
  have hXv : (0 : ℝ) < |x - t| ^ (1 + δ) := Real.rpow_pos_of_pos hxt0 _
  have hAr : (2 : ℝ) ^ (n + h) = (2 : ℝ) ^ ((n : ℝ) + (h : ℝ)) := by
    rw [← Real.rpow_intCast 2 (n + h), Int.cast_add]
  -- collect the three powers of two of the target into a single exponent
  have hEsplit : (1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 3 * δ / 2) * (2 : ℝ) ^ (-(n : ℝ) * δ) *
        (2 : ℝ) ^ (-(h : ℝ) * δ / 2) / |x - t| ^ (1 + δ)
      = (1 + 2 ^ (1 + δ)) * μ *
          (2 : ℝ) ^ (1 + 3 * δ / 2 + -(n : ℝ) * δ + -(h : ℝ) * δ / 2) /
            |x - t| ^ (1 + δ) := by
    rw [Real.rpow_add h2 (1 + 3 * δ / 2 + -(n : ℝ) * δ) (-(h : ℝ) * δ / 2),
      Real.rpow_add h2 (1 + 3 * δ / 2) (-(n : ℝ) * δ)]
    ring
  rw [hEsplit]
  refine norm_transitionKernel_le_of_osc hK hμ hδ ?_ ?_
  · positivity
  intro u hu u' hu'
  obtain ⟨-, hreg, -, hc2⟩ := farcond ht hu hu'
  have hut : |x - t| / 2 ≤ |u - t| := by linarith
  -- (u2) in the first variable at level `n + h` with `β = δ/2`
  have key := hK.norm_sub_fst_le_rpow hμ hδ (half_pos hδ) (half_le_self hδ.le)
    (n := n + h) hreg
  have hnum := rpow_osc_le (h := h) hu hu' (by positivity : (0 : ℝ) ≤ δ / 2)
  have hDu : (0 : ℝ) < (1 + (2 : ℝ) ^ (n + h) * |u - t|) ^ (1 + δ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hden0 : (0 : ℝ) < (2 : ℝ) ^ (n + h) * |x - t| / 2 := by positivity
  have hDx : (0 : ℝ) < ((2 : ℝ) ^ (n + h) * |x - t| / 2) ^ (1 + δ) :=
    Real.rpow_pos_of_pos hden0 _
  -- drop the `1`: `1 + 2^{n+h}|u-t| ≥ 2^{n+h}|x-t|/2`
  have hdenle : (2 : ℝ) ^ (n + h) * |x - t| / 2 ≤ 1 + (2 : ℝ) ^ (n + h) * |u - t| := by
    have hm := mul_le_mul_of_nonneg_left hut hA.le
    linarith
  have hdenpow : ((2 : ℝ) ^ (n + h) * |x - t| / 2) ^ (1 + δ) ≤
      (1 + (2 : ℝ) ^ (n + h) * |u - t|) ^ (1 + δ) :=
    Real.rpow_le_rpow hden0.le hdenle (by linarith)
  calc ‖K (n + h) u t - K (n + h) u' t‖
      ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ (n + h) *
          ((2 : ℝ) ^ (n + h) * |u - u'|) ^ (δ / 2) /
            (1 + 2 ^ (n + h) * |u - t|) ^ (1 + δ) := key
    _ ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ (n + h) * (2 : ℝ) ^ (((h : ℝ) + 1) * (δ / 2)) /
          (1 + 2 ^ (n + h) * |u - t|) ^ (1 + δ) := by
        rw [div_le_div_iff_of_pos_right hDu]
        exact mul_le_mul_of_nonneg_left hnum (by positivity)
    _ ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ (n + h) * (2 : ℝ) ^ (((h : ℝ) + 1) * (δ / 2)) /
          ((2 : ℝ) ^ (n + h) * |x - t| / 2) ^ (1 + δ) :=
        div_le_div_of_nonneg_left (by positivity) hDx hdenpow
    _ = (1 + 2 ^ (1 + δ)) * μ *
          (2 : ℝ) ^ (1 + 3 * δ / 2 + -(n : ℝ) * δ + -(h : ℝ) * δ / 2) /
            |x - t| ^ (1 + δ) := by
        have hq : (0 : ℝ) < (2 : ℝ) ^ (((n : ℝ) + (h : ℝ) - 1) * (1 + δ)) :=
          Real.rpow_pos_of_pos h2 _
        have hden_eq : ((2 : ℝ) ^ (n + h) * |x - t| / 2) ^ (1 + δ)
            = (2 : ℝ) ^ (((n : ℝ) + (h : ℝ) - 1) * (1 + δ)) * |x - t| ^ (1 + δ) := by
          have h1 : (2 : ℝ) ^ (n + h) * |x - t| / 2
              = (2 : ℝ) ^ ((n : ℝ) + (h : ℝ) - 1) * |x - t| := by
            rw [Real.rpow_sub h2, Real.rpow_one, hAr]
            ring
          rw [h1, Real.mul_rpow (Real.rpow_nonneg h2.le _) (abs_nonneg _),
            ← Real.rpow_mul h2.le]
        have hcollect : (2 : ℝ) ^ ((n : ℝ) + (h : ℝ)) * (2 : ℝ) ^ (((h : ℝ) + 1) * (δ / 2))
            = (2 : ℝ) ^ (1 + 3 * δ / 2 + -(n : ℝ) * δ + -(h : ℝ) * δ / 2) *
              (2 : ℝ) ^ (((n : ℝ) + (h : ℝ) - 1) * (1 + δ)) := by
          rw [← Real.rpow_add h2, ← Real.rpow_add h2]
          congr 1
          ring
        rw [hden_eq, hAr, div_eq_div_iff (mul_pos hq hXv).ne' hXv.ne']
        linear_combination ((1 + (2 : ℝ) ^ (1 + δ)) * μ * |x - t| ^ (1 + δ)) * hcollect

/-- The far-field bound for negative `h` (display (y14), tex:346-351): for
`t ∉ J_0(n, x)`,
`‖K_{h,n}(x,t)‖ ≤ (1 + 2^{1+δ}) μ 2^{1+2δ} · 2^{hδ} · 2^{n+h} / (1 + 2^{n+h}|x-t|)^{1+δ}`.
The source's implied constant is landed as the explicit
`C₂ = (1 + 2^{1+δ}) · μ · 2^{1+2δ}`. The proof applies the oscillation bound
(osc) with the interpolated regularity (u2) in the first variable at level
`n + h` with the full exponent `β = δ`, keeping the complete denominator via
`1 + 2^{n+h}|u-t| ≥ (1 + 2^{n+h}|x-t|)/2` (farcond). -/
theorem norm_transitionKernel_le_farField_of_neg (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) {h n : ℤ} (hh : h < 0) {x t : ℝ}
    (ht : t ∉ nearField n x) :
    ‖transitionKernel K h n x t‖ ≤
      (1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 2 * δ) * (2 : ℝ) ^ ((h : ℝ) * δ) *
        (2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hA : (0 : ℝ) < (2 : ℝ) ^ (n + h) := zpow_pos h2 _
  have hbx : (0 : ℝ) < 1 + (2 : ℝ) ^ (n + h) * |x - t| := by positivity
  have hDx : (0 : ℝ) < (1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ) :=
    Real.rpow_pos_of_pos hbx _
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos h2 _
  -- collect the two powers of two of the target constant into a single exponent
  have hEsplit : (1 + 2 ^ (1 + δ)) * μ * 2 ^ (1 + 2 * δ) * (2 : ℝ) ^ ((h : ℝ) * δ) *
        (2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ)
      = (1 + 2 ^ (1 + δ)) * μ * (2 : ℝ) ^ (1 + 2 * δ + (h : ℝ) * δ) * (2 : ℝ) ^ (n + h) /
          (1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ) := by
    rw [Real.rpow_add h2 (1 + 2 * δ) ((h : ℝ) * δ)]
    ring
  rw [hEsplit]
  refine norm_transitionKernel_le_of_osc hK hμ hδ ?_ ?_
  · positivity
  intro u hu u' hu'
  obtain ⟨-, hreg, -, hc2⟩ := farcond ht hu hu'
  have hut : |x - t| / 2 ≤ |u - t| := by linarith
  -- (u2) in the first variable at level `n + h` with the full `β = δ`
  have key := hK.norm_sub_fst_le_rpow hμ hδ hδ le_rfl (n := n + h) hreg
  have hnum := rpow_osc_le (h := h) hu hu' hδ.le
  have hDu : (0 : ℝ) < (1 + (2 : ℝ) ^ (n + h) * |u - t|) ^ (1 + δ) :=
    Real.rpow_pos_of_pos (by positivity) _
  -- keep the full denominator: `1 + 2^{n+h}|u-t| ≥ (1 + 2^{n+h}|x-t|)/2`
  have hhalf : (1 + (2 : ℝ) ^ (n + h) * |x - t|) / 2 ≤
      1 + (2 : ℝ) ^ (n + h) * |u - t| := by
    have hm := mul_le_mul_of_nonneg_left hut hA.le
    linarith
  have hdenpow : (1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ) / (2 : ℝ) ^ (1 + δ) ≤
      (1 + (2 : ℝ) ^ (n + h) * |u - t|) ^ (1 + δ) := by
    rw [← Real.div_rpow hbx.le h2.le]
    exact Real.rpow_le_rpow (by positivity) hhalf (by linarith)
  calc ‖K (n + h) u t - K (n + h) u' t‖
      ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ (n + h) * ((2 : ℝ) ^ (n + h) * |u - u'|) ^ δ /
          (1 + 2 ^ (n + h) * |u - t|) ^ (1 + δ) := key
    _ ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ (n + h) * (2 : ℝ) ^ (((h : ℝ) + 1) * δ) /
          (1 + 2 ^ (n + h) * |u - t|) ^ (1 + δ) := by
        rw [div_le_div_iff_of_pos_right hDu]
        exact mul_le_mul_of_nonneg_left hnum (by positivity)
    _ ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ (n + h) * (2 : ℝ) ^ (((h : ℝ) + 1) * δ) /
          ((1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ) / (2 : ℝ) ^ (1 + δ)) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hDx h2d) hdenpow
    _ = (1 + 2 ^ (1 + δ)) * μ * (2 : ℝ) ^ (1 + 2 * δ + (h : ℝ) * δ) * (2 : ℝ) ^ (n + h) /
          (1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ) := by
        rw [div_div_eq_mul_div]
        have hcollect : (2 : ℝ) ^ (((h : ℝ) + 1) * δ) * (2 : ℝ) ^ (1 + δ)
            = (2 : ℝ) ^ (1 + 2 * δ + (h : ℝ) * δ) := by
          rw [← Real.rpow_add h2]
          congr 1
          ring
        rw [div_eq_div_iff hDx.ne' hDx.ne']
        linear_combination ((1 + (2 : ℝ) ^ (1 + δ)) * μ * (2 : ℝ) ^ (n + h) *
          (1 + (2 : ℝ) ^ (n + h) * |x - t|) ^ (1 + δ)) * hcollect

end FourierHaarMultipliers
