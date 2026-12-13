-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TransitionKernel
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import FourierHaarMultipliers.DyadicIntervalAPI
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic estimates for adapted kernels and the transition kernel

Estimates from Section 2 ("Preliminary estimates") of the source for a
kernel family satisfying K1)–K4) (`IsAdaptedKernelFamily`, tex:265-276) and
for the transition kernel `K_{h,n}` (tex:301-309):

* `IsAdaptedKernelFamily.norm_le_mul_zpow`: the sup bound
  `‖K_m(u,t)‖ ≤ μ 2^m` extracted from K1);
* `IsAdaptedKernelFamily.integrableOn_of_volume_ne_top` and
  `IsAdaptedKernelFamily.integrableOn_dyadicInterval`: integrability of
  `K_m(·,t)` on finite-volume sets, in particular on dyadic intervals;
* `norm_transitionKernel_le_of_osc`: the oscillation bound (osc, tex:310-315)
  `‖K_{h,n}(x,t)‖ ≤ C` whenever the oscillation of `K_{n+h}(·,t)` on
  `I_{n-1}(x)` is at most `C`;
* `norm_transitionKernel_le`: the trivial bound (trivbd, tex:352-358)
  `‖K_{h,n}(x,t)‖ ≤ 2 μ 2^{n+h}`;
* `IsAdaptedKernelFamily.norm_sub_snd_le_rpow` and
  `IsAdaptedKernelFamily.norm_sub_fst_le_rpow`: the interpolated regularity
  (u2, tex:317-323) with exponent `0 < β ≤ δ` and the explicit constant
  `1 + 2^(1+δ)`.

The frozen files under `FourierHaarMultipliers/Frozen/` are not modified;
everything here is derived.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory

variable {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}

/-- Unfolding lemma for the frozen definition `transitionKernel`. -/
theorem transitionKernel_def (K : ℤ → ℝ → ℝ → ℂ) (h n : ℤ) (x t : ℝ) :
    transitionKernel K h n x t =
      (2 : ℝ) ^ n • (∫ u in dyadicInterval n x, K (n + h) u t) -
        (2 : ℝ) ^ (n - 1) • ∫ u in dyadicInterval (n - 1) x, K (n + h) u t :=
  rfl

/-- The sup bound contained in K1): since the decay factor is at least `1`,
`‖K_m(u,t)‖ ≤ μ 2^m` (used at tex:352-358). -/
theorem IsAdaptedKernelFamily.norm_le_mul_zpow (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) (m : ℤ) (u t : ℝ) :
    ‖K m u t‖ ≤ μ * (2 : ℝ) ^ m := by
  refine (hK.norm_le m u t).trans ?_
  have hb : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ m * |u - t|) ^ (1 + δ) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by linarith)
  exact div_le_self (mul_nonneg hμ.le (zpow_pos (by norm_num) m).le) hb

/-- A kernel satisfying K1) is integrable in its first variable over any set
of finite volume: it is measurable and bounded by `μ 2^m`. -/
theorem IsAdaptedKernelFamily.integrableOn_of_volume_ne_top
    (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ) (hδ : 0 < δ) (m : ℤ) (t : ℝ)
    {s : Set ℝ} (hs : volume s ≠ ⊤) :
    IntegrableOn (fun u => K m u t) s := by
  refine Measure.integrableOn_of_bounded (M := μ * (2 : ℝ) ^ m) hs
    ((hK.measurable m).comp measurable_prodMk_right).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  exact hK.norm_le_mul_zpow hμ hδ m u t

/-- A kernel satisfying K1) is integrable in its first variable over every
dyadic interval. -/
theorem IsAdaptedKernelFamily.integrableOn_dyadicInterval
    (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 < μ) (hδ : 0 < δ) (m k : ℤ) (x t : ℝ) :
    IntegrableOn (fun u => K m u t) (dyadicInterval k x) :=
  hK.integrableOn_of_volume_ne_top hμ hδ m t
    (by rw [volume_dyadicInterval]; exact ENNReal.ofReal_ne_top)

/-- A dyadic interval minus its left or right half of the next generation has
volume `2^{-n}`: `|I_{n-1}(x) \ I_n(x)| = 2^{-n}` (used at tex:310-315). -/
theorem volume_dyadicInterval_diff (n : ℤ) (x : ℝ) :
    volume (dyadicInterval (n - 1) x \ dyadicInterval n x) =
      ENNReal.ofReal ((2 : ℝ) ^ (-n)) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hIne : volume (dyadicInterval n x) ≠ ⊤ := by
    rw [volume_dyadicInterval]; exact ENNReal.ofReal_ne_top
  rw [measure_sdiff (dyadicInterval_subset n x)
      (measurableSet_dyadicInterval n x).nullMeasurableSet hIne,
    volume_dyadicInterval, volume_dyadicInterval, ← ENNReal.ofReal_sub _ h2n.le]
  congr 1
  have hpow : (2 : ℝ) ^ (-(n - 1)) = 2 * (2 : ℝ) ^ (-n) := by
    have hexp : -(n - 1) = 1 + -n := by ring
    calc (2 : ℝ) ^ (-(n - 1)) = (2 : ℝ) ^ ((1 : ℤ) + -n) := by rw [hexp]
      _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-n) :=
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _
      _ = 2 * (2 : ℝ) ^ (-n) := by norm_num
  linarith

/-- The oscillation bound (osc, tex:310-315): the transition kernel
`K_{h,n}(x,t)` is the difference of the averages of `K_{n+h}(·,t)` over the
nested intervals `I_n(x) ⊆ I_{n-1}(x)`, so it is bounded by any bound `C` on
the oscillation of `K_{n+h}(·,t)` over `I_{n-1}(x)`. -/
theorem norm_transitionKernel_le_of_osc (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) {C : ℝ} (_hC : 0 ≤ C) {h n : ℤ} {x t : ℝ}
    (hosc : ∀ u ∈ dyadicInterval (n - 1) x, ∀ u' ∈ dyadicInterval (n - 1) x,
      ‖K (n + h) u t - K (n + h) u' t‖ ≤ C) :
    ‖transitionKernel K h n x t‖ ≤ C := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h2n : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos h2 _
  have hIJ : dyadicInterval n x ⊆ dyadicInterval (n - 1) x := dyadicInterval_subset n x
  have hImeas := measurableSet_dyadicInterval n x
  have hJmeas := measurableSet_dyadicInterval (n - 1) x
  have hDmeas : MeasurableSet (dyadicInterval (n - 1) x \ dyadicInterval n x) :=
    hJmeas.diff hImeas
  have hIvol := volume_dyadicInterval n x
  have hDvol := volume_dyadicInterval_diff n x
  have hIne : volume (dyadicInterval n x) ≠ ⊤ := by
    rw [hIvol]; exact ENNReal.ofReal_ne_top
  have hDne : volume (dyadicInterval (n - 1) x \ dyadicInterval n x) ≠ ⊤ := by
    rw [hDvol]; exact ENNReal.ofReal_ne_top
  have hIntI : IntegrableOn (fun u => K (n + h) u t) (dyadicInterval n x) :=
    hK.integrableOn_dyadicInterval hμ hδ _ n x t
  have hIntD : IntegrableOn (fun u => K (n + h) u t)
      (dyadicInterval (n - 1) x \ dyadicInterval n x) :=
    hK.integrableOn_of_volume_ne_top hμ hδ _ t hDne
  -- split the coarse integral along `I_{n-1}(x) = I_n(x) ∪ (I_{n-1}(x) \ I_n(x))`
  have hsplit := setIntegral_union (μ := volume) (f := fun u => K (n + h) u t)
    Set.disjoint_sdiff_right hDmeas hIntI hIntD
  rw [Set.union_sdiff_cancel hIJ] at hsplit
  -- the transition kernel as `2^{n-1}` times a difference over sets of equal volume
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have hexp : n = 1 + (n - 1) := by ring
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ ((1 : ℤ) + (n - 1)) := by rw [← hexp]
      _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (n - 1) :=
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _
      _ = 2 * (2 : ℝ) ^ (n - 1) := by norm_num
  have hkey : transitionKernel K h n x t =
      (2 : ℝ) ^ (n - 1) •
        ((∫ u in dyadicInterval n x, K (n + h) u t) -
          ∫ u in dyadicInterval (n - 1) x \ dyadicInterval n x, K (n + h) u t) := by
    rw [transitionKernel_def, hsplit, h2pow]
    module
  -- recenter at the value at `x` and cancel the equal constant terms
  have hxJ : x ∈ dyadicInterval (n - 1) x := mem_dyadicInterval_self _ _
  have hIc : IntegrableOn (fun _ : ℝ => K (n + h) x t) (dyadicInterval n x) :=
    integrableOn_const hIne
  have hDc : IntegrableOn (fun _ : ℝ => K (n + h) x t)
      (dyadicInterval (n - 1) x \ dyadicInterval n x) :=
    integrableOn_const hDne
  have hIsub : (∫ u in dyadicInterval n x, (K (n + h) u t - K (n + h) x t)) =
      (∫ u in dyadicInterval n x, K (n + h) u t) - (2 : ℝ) ^ (-n) • K (n + h) x t := by
    rw [integral_sub hIntI hIc, setIntegral_const, measureReal_def, hIvol,
      ENNReal.toReal_ofReal h2n.le]
  have hDsub : (∫ u in dyadicInterval (n - 1) x \ dyadicInterval n x,
        (K (n + h) u t - K (n + h) x t)) =
      (∫ u in dyadicInterval (n - 1) x \ dyadicInterval n x, K (n + h) u t) -
        (2 : ℝ) ^ (-n) • K (n + h) x t := by
    rw [integral_sub hIntD hDc, setIntegral_const, measureReal_def, hDvol,
      ENNReal.toReal_ofReal h2n.le]
  have hdiff : (∫ u in dyadicInterval n x, K (n + h) u t) -
      (∫ u in dyadicInterval (n - 1) x \ dyadicInterval n x, K (n + h) u t) =
      (∫ u in dyadicInterval n x, (K (n + h) u t - K (n + h) x t)) -
        ∫ u in dyadicInterval (n - 1) x \ dyadicInterval n x,
          (K (n + h) u t - K (n + h) x t) := by
    rw [hIsub, hDsub]
    abel
  -- bound each centered integral by `C · 2^{-n}`
  have hbI : ‖∫ u in dyadicInterval n x, (K (n + h) u t - K (n + h) x t)‖ ≤
      C * (2 : ℝ) ^ (-n) := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (lt_top_iff_ne_top.mpr hIne) (fun u hu => hosc u (hIJ hu) x hxJ)
    rwa [measureReal_def, hIvol, ENNReal.toReal_ofReal h2n.le] at hb
  have hbD : ‖∫ u in dyadicInterval (n - 1) x \ dyadicInterval n x,
      (K (n + h) u t - K (n + h) x t)‖ ≤ C * (2 : ℝ) ^ (-n) := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (lt_top_iff_ne_top.mpr hDne) (fun u hu => hosc u hu.1 x hxJ)
    rwa [measureReal_def, hDvol, ENNReal.toReal_ofReal h2n.le] at hb
  -- assemble
  rw [hkey, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos h2 (n - 1))]
  calc (2 : ℝ) ^ (n - 1) *
      ‖(∫ u in dyadicInterval n x, (K (n + h) u t - K (n + h) x t)) -
        ∫ u in dyadicInterval (n - 1) x \ dyadicInterval n x,
          (K (n + h) u t - K (n + h) x t)‖
      ≤ (2 : ℝ) ^ (n - 1) * (C * (2 : ℝ) ^ (-n) + C * (2 : ℝ) ^ (-n)) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hbI hbD))
          (zpow_pos h2 (n - 1)).le
    _ = C := by
        have hcancel : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-n) = 2⁻¹ := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show n - 1 + -n = -1 by ring, zpow_neg_one]
        linear_combination (2 * C) * hcancel

/-- The trivial bound (trivbd, tex:352-358): by the triangle inequality and
the sup bound from K1), `‖K_{h,n}(x,t)‖ ≤ 2 μ 2^{n+h}` for every `t`. -/
theorem norm_transitionKernel_le (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) (h n : ℤ) (x t : ℝ) :
    ‖transitionKernel K h n x t‖ ≤ 2 * μ * (2 : ℝ) ^ (n + h) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hIlt : volume (dyadicInterval n x) < ⊤ := by
    rw [volume_dyadicInterval]; exact ENNReal.ofReal_lt_top
  have hJlt : volume (dyadicInterval (n - 1) x) < ⊤ := by
    rw [volume_dyadicInterval]; exact ENNReal.ofReal_lt_top
  have hbI : ‖∫ u in dyadicInterval n x, K (n + h) u t‖ ≤
      μ * (2 : ℝ) ^ (n + h) * (2 : ℝ) ^ (-n) := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) hIlt
      (fun u _ => hK.norm_le_mul_zpow hμ hδ (n + h) u t)
    rwa [measureReal_def, volume_dyadicInterval,
      ENNReal.toReal_ofReal (zpow_pos h2 (-n)).le] at hb
  have hbJ : ‖∫ u in dyadicInterval (n - 1) x, K (n + h) u t‖ ≤
      μ * (2 : ℝ) ^ (n + h) * (2 : ℝ) ^ (-(n - 1)) := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) hJlt
      (fun u _ => hK.norm_le_mul_zpow hμ hδ (n + h) u t)
    rwa [measureReal_def, volume_dyadicInterval,
      ENNReal.toReal_ofReal (zpow_pos h2 (-(n - 1))).le] at hb
  rw [transitionKernel_def]
  calc ‖(2 : ℝ) ^ n • (∫ u in dyadicInterval n x, K (n + h) u t) -
        (2 : ℝ) ^ (n - 1) • ∫ u in dyadicInterval (n - 1) x, K (n + h) u t‖
      ≤ ‖(2 : ℝ) ^ n • (∫ u in dyadicInterval n x, K (n + h) u t)‖ +
        ‖(2 : ℝ) ^ (n - 1) • ∫ u in dyadicInterval (n - 1) x, K (n + h) u t‖ :=
        norm_sub_le _ _
    _ = (2 : ℝ) ^ n * ‖∫ u in dyadicInterval n x, K (n + h) u t‖ +
        (2 : ℝ) ^ (n - 1) * ‖∫ u in dyadicInterval (n - 1) x, K (n + h) u t‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (zpow_pos h2 n), abs_of_pos (zpow_pos h2 (n - 1))]
    _ ≤ (2 : ℝ) ^ n * (μ * (2 : ℝ) ^ (n + h) * (2 : ℝ) ^ (-n)) +
        (2 : ℝ) ^ (n - 1) * (μ * (2 : ℝ) ^ (n + h) * (2 : ℝ) ^ (-(n - 1))) := by
        have hm1 := mul_le_mul_of_nonneg_left hbI (zpow_pos h2 n).le
        have hm2 := mul_le_mul_of_nonneg_left hbJ (zpow_pos h2 (n - 1)).le
        linarith
    _ = 2 * μ * (2 : ℝ) ^ (n + h) := by
        have hc1 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-n) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        have hc2 : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-(n - 1)) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        linear_combination (μ * (2 : ℝ) ^ (n + h)) * hc1 +
          (μ * (2 : ℝ) ^ (n + h)) * hc2

/-- The interpolated regularity in the second variable (u2, tex:317-323):
for `0 < β ≤ δ`, a kernel satisfying K1) and K2) satisfies the K2) estimate
with `δ` replaced by `β`, at the cost of the explicit constant `1 + 2^(1+δ)`.
When `2^n |y - y'| ≤ 1` this is K2) together with monotonicity of `s ↦ a^s`
for `a ≤ 1`; otherwise it follows from K1) at `y` and at `y'`, using
`1 + 2^n |x - y'| ≥ (1 + 2^n |x - y|)/2`. -/
theorem IsAdaptedKernelFamily.norm_sub_snd_le_rpow (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) {β : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ)
    {n : ℤ} {x y y' : ℝ} (hreg : 2 * |y - y'| < |x - y|) :
    ‖K n x y - K n x y'‖ ≤
      (1 + 2 ^ (1 + δ)) * μ * 2 ^ n * ((2 : ℝ) ^ n * |y - y'|) ^ β /
        (1 + 2 ^ n * |x - y|) ^ (1 + δ) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hn2 : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos h2 n
  have hbase : (0 : ℝ) < 1 + (2 : ℝ) ^ n * |x - y| := by positivity
  have hA : (0 : ℝ) < (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ) :=
    Real.rpow_pos_of_pos hbase _
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos h2 _
  rcases eq_or_ne y y' with rfl | hyy
  · rw [sub_self, norm_zero]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hμ.le) hn2.le)
        (Real.rpow_nonneg (by positivity) _)) hA.le
  have ha0 : (0 : ℝ) < (2 : ℝ) ^ n * |y - y'| :=
    mul_pos hn2 (abs_pos.mpr (sub_ne_zero.mpr hyy))
  rcases le_or_gt ((2 : ℝ) ^ n * |y - y'|) 1 with hle | hgt
  · -- small increments: K2) and `a^δ ≤ a^β` for `a ≤ 1`
    refine (hK.norm_sub_snd_le n x y y' hreg).trans ?_
    rw [div_le_div_iff_of_pos_right hA]
    have h1 : ((2 : ℝ) ^ n * |y - y'|) ^ δ ≤ ((2 : ℝ) ^ n * |y - y'|) ^ β :=
      Real.rpow_le_rpow_of_exponent_ge ha0 hle hβδ
    have h2' : (0 : ℝ) ≤ ((2 : ℝ) ^ n * |y - y'|) ^ β := Real.rpow_nonneg ha0.le _
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hμ.le hn2.le),
      mul_nonneg (mul_nonneg (mul_nonneg h2d.le hμ.le) hn2.le) h2']
  · -- large increments: K1) at `y` and `y'`, with `|x - y'| ≥ |x - y|/2`
    have htri := abs_sub_le x y' y
    rw [abs_sub_comm y' y] at htri
    have hxy' : |x - y| / 2 ≤ |x - y'| := by linarith
    have hbase' : (0 : ℝ) < 1 + (2 : ℝ) ^ n * |x - y'| := by positivity
    have hhalf : (1 + (2 : ℝ) ^ n * |x - y|) / 2 ≤ 1 + (2 : ℝ) ^ n * |x - y'| := by
      have hm := mul_le_mul_of_nonneg_left hxy' hn2.le
      linarith
    have hArel : (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ) / (2 : ℝ) ^ (1 + δ) ≤
        (1 + (2 : ℝ) ^ n * |x - y'|) ^ (1 + δ) := by
      rw [← Real.div_rpow hbase.le h2.le]
      exact Real.rpow_le_rpow (by positivity) hhalf (by linarith)
    have hsecond : μ * (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n * |x - y'|) ^ (1 + δ) ≤
        μ * (2 : ℝ) ^ n * (2 : ℝ) ^ (1 + δ) /
          (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ) := by
      have hstep := div_le_div_of_nonneg_left (mul_nonneg hμ.le hn2.le)
        (div_pos hA h2d) hArel
      rwa [div_div_eq_mul_div] at hstep
    have hone : (1 : ℝ) ≤ ((2 : ℝ) ^ n * |y - y'|) ^ β := Real.one_le_rpow hgt.le hβ.le
    calc ‖K n x y - K n x y'‖ ≤ ‖K n x y‖ + ‖K n x y'‖ := norm_sub_le _ _
      _ ≤ μ * 2 ^ n / (1 + 2 ^ n * |x - y|) ^ (1 + δ) +
          μ * 2 ^ n / (1 + 2 ^ n * |x - y'|) ^ (1 + δ) :=
          add_le_add (hK.norm_le n x y) (hK.norm_le n x y')
      _ ≤ μ * 2 ^ n / (1 + 2 ^ n * |x - y|) ^ (1 + δ) +
          μ * 2 ^ n * 2 ^ (1 + δ) / (1 + 2 ^ n * |x - y|) ^ (1 + δ) := by linarith
      _ = (1 + 2 ^ (1 + δ)) * μ * 2 ^ n / (1 + 2 ^ n * |x - y|) ^ (1 + δ) := by ring
      _ ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ n * ((2 : ℝ) ^ n * |y - y'|) ^ β /
          (1 + 2 ^ n * |x - y|) ^ (1 + δ) := by
          rw [div_le_div_iff_of_pos_right hA]
          exact le_mul_of_one_le_right
            (mul_nonneg (mul_nonneg (by linarith) hμ.le) hn2.le) hone

/-- The interpolated regularity in the first variable (u2 "with `x` and `y`
interchanged", tex:317-323, from the K4) half `norm_sub_fst_le`): for
`0 < β ≤ δ`, the first-variable smoothness estimate holds with `δ` replaced
by `β` and the explicit constant `1 + 2^(1+δ)`. -/
theorem IsAdaptedKernelFamily.norm_sub_fst_le_rpow (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 < μ) (hδ : 0 < δ) {β : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ)
    {n : ℤ} {x x' y : ℝ} (hreg : 2 * |x - x'| < |x - y|) :
    ‖K n x y - K n x' y‖ ≤
      (1 + 2 ^ (1 + δ)) * μ * 2 ^ n * ((2 : ℝ) ^ n * |x - x'|) ^ β /
        (1 + 2 ^ n * |x - y|) ^ (1 + δ) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hn2 : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos h2 n
  have hbase : (0 : ℝ) < 1 + (2 : ℝ) ^ n * |x - y| := by positivity
  have hA : (0 : ℝ) < (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ) :=
    Real.rpow_pos_of_pos hbase _
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos h2 _
  rcases eq_or_ne x x' with rfl | hxx
  · rw [sub_self, norm_zero]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hμ.le) hn2.le)
        (Real.rpow_nonneg (by positivity) _)) hA.le
  have ha0 : (0 : ℝ) < (2 : ℝ) ^ n * |x - x'| :=
    mul_pos hn2 (abs_pos.mpr (sub_ne_zero.mpr hxx))
  rcases le_or_gt ((2 : ℝ) ^ n * |x - x'|) 1 with hle | hgt
  · -- small increments: the K4) smoothness half and `a^δ ≤ a^β` for `a ≤ 1`
    refine (hK.norm_sub_fst_le n x x' y hreg).trans ?_
    rw [div_le_div_iff_of_pos_right hA]
    have h1 : ((2 : ℝ) ^ n * |x - x'|) ^ δ ≤ ((2 : ℝ) ^ n * |x - x'|) ^ β :=
      Real.rpow_le_rpow_of_exponent_ge ha0 hle hβδ
    have h2' : (0 : ℝ) ≤ ((2 : ℝ) ^ n * |x - x'|) ^ β := Real.rpow_nonneg ha0.le _
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hμ.le hn2.le),
      mul_nonneg (mul_nonneg (mul_nonneg h2d.le hμ.le) hn2.le) h2']
  · -- large increments: K1) at `x` and `x'`, with `|x' - y| ≥ |x - y|/2`
    have htri := abs_sub_le x x' y
    have hxy' : |x - y| / 2 ≤ |x' - y| := by linarith
    have hbase' : (0 : ℝ) < 1 + (2 : ℝ) ^ n * |x' - y| := by positivity
    have hhalf : (1 + (2 : ℝ) ^ n * |x - y|) / 2 ≤ 1 + (2 : ℝ) ^ n * |x' - y| := by
      have hm := mul_le_mul_of_nonneg_left hxy' hn2.le
      linarith
    have hArel : (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ) / (2 : ℝ) ^ (1 + δ) ≤
        (1 + (2 : ℝ) ^ n * |x' - y|) ^ (1 + δ) := by
      rw [← Real.div_rpow hbase.le h2.le]
      exact Real.rpow_le_rpow (by positivity) hhalf (by linarith)
    have hsecond : μ * (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n * |x' - y|) ^ (1 + δ) ≤
        μ * (2 : ℝ) ^ n * (2 : ℝ) ^ (1 + δ) /
          (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ) := by
      have hstep := div_le_div_of_nonneg_left (mul_nonneg hμ.le hn2.le)
        (div_pos hA h2d) hArel
      rwa [div_div_eq_mul_div] at hstep
    have hone : (1 : ℝ) ≤ ((2 : ℝ) ^ n * |x - x'|) ^ β := Real.one_le_rpow hgt.le hβ.le
    calc ‖K n x y - K n x' y‖ ≤ ‖K n x y‖ + ‖K n x' y‖ := norm_sub_le _ _
      _ ≤ μ * 2 ^ n / (1 + 2 ^ n * |x - y|) ^ (1 + δ) +
          μ * 2 ^ n / (1 + 2 ^ n * |x' - y|) ^ (1 + δ) :=
          add_le_add (hK.norm_le n x y) (hK.norm_le n x' y)
      _ ≤ μ * 2 ^ n / (1 + 2 ^ n * |x - y|) ^ (1 + δ) +
          μ * 2 ^ n * 2 ^ (1 + δ) / (1 + 2 ^ n * |x - y|) ^ (1 + δ) := by linarith
      _ = (1 + 2 ^ (1 + δ)) * μ * 2 ^ n / (1 + 2 ^ n * |x - y|) ^ (1 + δ) := by ring
      _ ≤ (1 + 2 ^ (1 + δ)) * μ * 2 ^ n * ((2 : ℝ) ^ n * |x - x'|) ^ β /
          (1 + 2 ^ n * |x - y|) ^ (1 + δ) := by
          rw [div_le_div_iff_of_pos_right hA]
          exact le_mul_of_one_le_right
            (mul_nonneg (mul_nonneg (by linarith) hμ.le) hn2.le) hone

end FourierHaarMultipliers
