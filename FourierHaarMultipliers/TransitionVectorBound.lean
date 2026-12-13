-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.PointwiseLemma
public import FourierHaarMultipliers.MaximalFunctionENNReal
public import FourierHaarMultipliers.MaximalTheorem
public import FourierHaarMultipliers.PositiveKernel

import FourierHaarMultipliers.ApproxIdentity
import FourierHaarMultipliers.DyadicIntervalAPI
import FourierHaarMultipliers.TensorIteration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vector bounds for the transition kernels `K_{h,n}` in one dimension

Blueprint §3 (`docs/BLUEPRINT-PHASE3-2026-12-12.md`, with the referee's repair in
`docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md`): groundwork for Proposition P1
(tex:536-563) and Corollary C-smooth (tex:658-667).
For `1 < p < ∞`, `δ > 0` there is a rate `c > 0` depending only on
`(δ, p)` such that, for every `μ`, the square function of `∫ |K_{h,n_i}(x,t)| φ_i(t) dt`
over a finite family `n_i` is bounded on `L^p` with norm `C 2^{-c|h|}`, uniformly in the adapted
family and in the `n_i`; the same for the transposed kernel.

The rows (Lemma 2.3, tex:405-414, with `g = 1`), the columns, the pointwise domination by `M_q`
(Lemma 2.3) and the co-pointwise domination by `M ∘ M` (tex:427-432, averages moved onto the
weight by Tonelli) feed the positive-kernel square-function theorems of `PositiveKernel`
(`p > 2`, `p = 2`, and `p < 2` by duality) and the maximal theorem of `MaximalTheorem`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

private noncomputable def rate (δ q : ℝ) : ℝ := min (δ / 2) (min 1 ((q - 1) / q))

private lemma rate_pos {δ q : ℝ} (hδ : 0 < δ) (hq : 1 < q) : 0 < rate δ q := by
  unfold rate
  have hq0 : 0 < q := by linarith
  exact lt_min (by linarith) (lt_min one_pos (div_pos (by linarith) hq0))

private lemma two_rpow_neg_le_one {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ≥0∞) ^ (-r) ≤ 1 := by
  calc (2 : ℝ≥0∞) ^ (-r) ≤ 2 ^ (0 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 := ENNReal.rpow_zero

private lemma two_rpow_ne_top (r : ℝ) (hr : r ≤ 0) : (2 : ℝ≥0∞) ^ r ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (by simpa using two_rpow_neg_le_one (r := -r) (by linarith))

/-! ### Dyadic averages: measurability and the symmetry `u ∈ I_l(x) ↔ x ∈ I_l(u)` -/

private lemma measurable_dyadicPair (l : ℤ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ =>
      if ⌊(2 : ℝ) ^ l * p.2⌋ = ⌊(2 : ℝ) ^ l * p.1⌋ then f p.2 else 0 := by
  have h1 : Measurable fun p : ℝ × ℝ => ⌊(2 : ℝ) ^ l * p.2⌋ :=
    Int.measurable_floor.comp (measurable_const.mul measurable_snd)
  have h2 : Measurable fun p : ℝ × ℝ => ⌊(2 : ℝ) ^ l * p.1⌋ :=
    Int.measurable_floor.comp (measurable_const.mul measurable_fst)
  exact Measurable.ite (measurableSet_eq_fun h1 h2) (hf.comp measurable_snd) measurable_const

private lemma lintegral_dyadic_eq (l : ℤ) (x : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in dyadicInterval l x, f u =
      ∫⁻ u, if ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * x⌋ then f u else 0 := by
  rw [← lintegral_indicator (measurableSet_dyadicInterval l x)]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ dyadicInterval l x
  · rw [Set.indicator_of_mem hu]
    simp only [mem_dyadicInterval_iff_floor_eq.mp hu, ↓reduceIte]
  · rw [Set.indicator_of_notMem hu]
    have : ¬ ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * x⌋ :=
      fun e => hu (mem_dyadicInterval_iff_floor_eq.mpr e)
    simp only [this, ↓reduceIte]

private lemma measurable_dyadicAvg (l : ℤ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x => ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ u in dyadicInterval l x, f u := by
  have e : (fun x => ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ u in dyadicInterval l x, f u) =
      fun x => ENNReal.ofReal ((2 : ℝ) ^ l) *
        ∫⁻ u, if ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * x⌋ then f u else 0 := by
    funext x
    rw [lintegral_dyadic_eq]
  rw [e]
  exact (Measurable.lintegral_prod_right' (ν := volume) (measurable_dyadicPair l hf)).const_mul _

private lemma lintegral_dyadicAvg_mul (l : ℤ) {f w : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hw : Measurable w) :
    ∫⁻ x, (ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ u in dyadicInterval l x, f u) * w x =
      ∫⁻ u, f u * (ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ x in dyadicInterval l u, w x) := by
  have hmeas : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ x : ℝ, Measurable fun u : ℝ =>
      if ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * x⌋ then g u else 0 := fun g hg x =>
    (measurable_dyadicPair l hg).comp (measurable_prodMk_left (x := x))
  set c := ENNReal.ofReal ((2 : ℝ) ^ l) with hc
  set G : ℝ → ℝ → ℝ≥0∞ := fun x u =>
    c * ((if ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * x⌋ then f u else 0) * w x) with hG
  have hL : ∀ x, (c * ∫⁻ u in dyadicInterval l x, f u) * w x = ∫⁻ u, G x u := by
    intro x
    simp only [hG]
    rw [lintegral_dyadic_eq, lintegral_const_mul _ ((hmeas f hf x).mul_const _),
      lintegral_mul_const _ (hmeas f hf x), mul_assoc]
  have hR : ∀ u, f u * (c * ∫⁻ x in dyadicInterval l u, w x) = ∫⁻ x, G x u := by
    intro u
    have : ∀ x, G x u = f u * (c * (if ⌊(2 : ℝ) ^ l * x⌋ = ⌊(2 : ℝ) ^ l * u⌋ then w x else 0)) := by
      intro x
      simp only [hG]
      by_cases h : ⌊(2 : ℝ) ^ l * x⌋ = ⌊(2 : ℝ) ^ l * u⌋
      · simp only [h, ite_true]
        ring
      · have h' : ¬ ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * x⌋ := fun e => h e.symm
        simp only [h, h', ite_false, zero_mul, mul_zero]
    simp only [this]
    rw [lintegral_const_mul _ ((hmeas w hw u).const_mul _), lintegral_const_mul _ (hmeas w hw u),
      lintegral_dyadic_eq]
  have hGm : AEMeasurable (Function.uncurry G) (volume.prod volume) := by
    refine Measurable.aemeasurable ?_
    exact ((measurable_dyadicPair l hf).mul (hw.comp measurable_fst)).const_mul c
  calc ∫⁻ x, (c * ∫⁻ u in dyadicInterval l x, f u) * w x = ∫⁻ x, ∫⁻ u, G x u :=
        lintegral_congr hL
    _ = ∫⁻ u, ∫⁻ x, G x u := lintegral_lintegral_swap hGm
    _ = _ := (lintegral_congr hR).symm

/-! ### Maximal function facts -/

private lemma setLIntegral_le_eM (φ : ℝ → ℝ≥0∞) {x a b : ℝ} {J : Set ℝ}
    (hJ : J ⊆ Set.Ioo a b) (hax : a < x) (hxb : x < b) :
    ∫⁻ t in J, φ t ≤ ENNReal.ofReal (b - a) * eMaximalFunction 1 φ x := by
  have h0 : ENNReal.ofReal (b - a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hax.trans hxb))).ne'
  have h : ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, φ t ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤
      eMaximalFunction 1 φ x := by
    unfold eMaximalFunction
    exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hax <|
      le_iSup_of_le hxb le_rfl
  simp only [ENNReal.rpow_one, one_div_one] at h
  calc ∫⁻ t in J, φ t ≤ ∫⁻ t in Set.Ioo a b, φ t := lintegral_mono_set hJ
    _ = ENNReal.ofReal (b - a) * ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Ioo a b, φ t) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (b - a) * eMaximalFunction 1 φ x := by gcongr

private lemma eMaximalFunction_const_one_le {q : ℝ} (x : ℝ) :
    eMaximalFunction q (fun _ => 1) x ≤ 1 := by
  unfold eMaximalFunction
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hax => iSup_le fun hxb => ?_
  have h0 : ENNReal.ofReal (b - a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hax.trans hxb))).ne'
  simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioo]
  rw [ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, ENNReal.one_rpow]

private lemma dyadicAvg_le_eM (l : ℤ) (w : ℝ → ℝ≥0∞) (u : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ x in dyadicInterval l u, w x ≤
      3 * eMaximalFunction 1 w u := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ (-l) := zpow_pos (by norm_num) _
  have hsub : dyadicInterval l u ⊆
      Set.Ioo (dyadicLeft l u - (2 : ℝ) ^ (-l)) (dyadicLeft l u + 2 * (2 : ℝ) ^ (-l)) := by
    intro y hy
    rw [dyadicInterval_eq, Set.mem_Ico] at hy
    constructor <;> linarith [hy.1, hy.2]
  have h1 := setLIntegral_le_eM w hsub (x := u) (by linarith [dyadicLeft_le l u])
    (by linarith [lt_dyadicLeft_add l u])
  have h3 : ENNReal.ofReal ((2 : ℝ) ^ l) * ENNReal.ofReal
      (dyadicLeft l u + 2 * (2 : ℝ) ^ (-l) - (dyadicLeft l u - (2 : ℝ) ^ (-l))) = 3 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have : (2 : ℝ) ^ l * (dyadicLeft l u + 2 * (2 : ℝ) ^ (-l) -
        (dyadicLeft l u - (2 : ℝ) ^ (-l))) = 3 := by
      rw [zpow_neg]
      have : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp
      ring
    rw [this]
    exact ENNReal.ofReal_ofNat 3
  calc ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ x in dyadicInterval l u, w x
      ≤ ENNReal.ofReal ((2 : ℝ) ^ l) * (ENNReal.ofReal
        (dyadicLeft l u + 2 * (2 : ℝ) ^ (-l) - (dyadicLeft l u - (2 : ℝ) ^ (-l))) *
          eMaximalFunction 1 w u) := by gcongr
    _ = 3 * eMaximalFunction 1 w u := by rw [← mul_assoc, h3]

private lemma dyadicAvg_one (l : ℤ) (u : ℝ) :
    ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ _x in dyadicInterval l u, (1 : ℝ≥0∞) = 1 := by
  rw [setLIntegral_const, one_mul, volume_dyadicInterval, ← ENNReal.ofReal_mul (by positivity),
    ← zpow_add₀ (by norm_num)]
  simp

/-! ### Joint measurability, domination, the decay kernel -/

private lemma setIntegral_dyadic_eq (l : ℤ) (x : ℝ) (F : ℝ → ℂ) :
    ∫ u in dyadicInterval l x, F u =
      ∫ u, if ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * x⌋ then F u else 0 := by
  rw [← integral_indicator (measurableSet_dyadicInterval l x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ dyadicInterval l x
  · rw [Set.indicator_of_mem hu]
    simp only [mem_dyadicInterval_iff_floor_eq.mp hu, ↓reduceIte]
  · rw [Set.indicator_of_notMem hu]
    have : ¬ ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * x⌋ :=
      fun e => hu (mem_dyadicInterval_iff_floor_eq.mpr e)
    simp only [this, ↓reduceIte]

private lemma measurable_uncurry_transitionKernel {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K) (h n : ℤ) :
    Measurable (Function.uncurry (transitionKernel K h n)) := by
  have hi : ∀ l m : ℤ, Measurable fun p : ℝ × ℝ => ∫ u in dyadicInterval l p.1, K m u p.2 := by
    intro l m
    simp only [setIntegral_dyadic_eq]
    refine StronglyMeasurable.measurable ?_
    refine StronglyMeasurable.integral_prod_right (f := fun (p : ℝ × ℝ) (u : ℝ) =>
      if ⌊(2 : ℝ) ^ l * u⌋ = ⌊(2 : ℝ) ^ l * p.1⌋ then K m u p.2 else 0) ?_
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable fun r : (ℝ × ℝ) × ℝ => ⌊(2 : ℝ) ^ l * r.2⌋ :=
      Int.measurable_floor.comp (measurable_const.mul measurable_snd)
    have h2 : Measurable fun r : (ℝ × ℝ) × ℝ => ⌊(2 : ℝ) ^ l * r.1.1⌋ :=
      Int.measurable_floor.comp (measurable_const.mul (measurable_fst.comp measurable_fst))
    exact Measurable.ite (measurableSet_eq_fun h1 h2)
      ((hK.measurable m).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      measurable_const
  have : Function.uncurry (transitionKernel K h n) = fun p : ℝ × ℝ =>
      (2 : ℝ) ^ n • (∫ u in dyadicInterval n p.1, K (n + h) u p.2) -
        (2 : ℝ) ^ (n - 1) • (∫ u in dyadicInterval (n - 1) p.1, K (n + h) u p.2) := by
    funext p
    rfl
  rw [this]
  exact ((hi n _).const_smul ((2 : ℝ) ^ n)).sub ((hi (n - 1) _).const_smul ((2 : ℝ) ^ (n - 1)))

private lemma enorm_transitionKernel_le (K : ℤ → ℝ → ℝ → ℂ) (h n : ℤ) (x t : ℝ) :
    ‖transitionKernel K h n x t‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) * (∫⁻ u in dyadicInterval n x, ‖K (n + h) u t‖ₑ) +
        ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) *
          ∫⁻ u in dyadicInterval (n - 1) x, ‖K (n + h) u t‖ₑ := by
  have key : ∀ (l : ℤ) (F : ℝ → ℂ), ‖(2 : ℝ) ^ l • ∫ u in dyadicInterval l x, F u‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ u in dyadicInterval l x, ‖F u‖ₑ := by
    intro l F
    rw [eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm F
  unfold transitionKernel
  exact eNorm_sub_le.trans
    (add_le_add (key n fun u => K (n + h) u t) (key (n - 1) fun u => K (n + h) u t))

private lemma enorm_K_le {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} (hK : IsAdaptedKernelFamily μ δ K)
    (hμ : 0 ≤ μ) (m : ℤ) (t u : ℝ) :
    ‖K m u t‖ₑ ≤ ENNReal.ofReal μ *
      ENNReal.ofReal ((2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |t - u|) ^ (1 + δ)) := by
  rw [← ENNReal.ofReal_mul hμ, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have := hK.norm_le m u t
  rw [abs_sub_comm] at this
  rw [← mul_div_assoc]
  exact this

private lemma lintegral_decay_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ (m : ℤ) (t : ℝ) (φ : ℝ → ℝ≥0∞), AEMeasurable φ →
      ∫⁻ u, ENNReal.ofReal ((2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |t - u|) ^ (1 + δ)) * φ u ≤
        C * eMaximalFunction 1 φ t := by
  obtain ⟨C, hC0, hCt, hC⟩ := lintegral_enorm_mul_decay_le_maximalFunction hδ
  refine ⟨C, hC0, hCt, fun m t φ hφ => ?_⟩
  have hk : ∀ u : ℝ, ‖((((2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |t - u|) ^ (1 + δ) : ℝ)) : ℂ)‖ₑ =
      ENNReal.ofReal ((2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |t - u|) ^ (1 + δ)) := fun u => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have := lintegral_eNorm_mul_le_eMaximalFunction (q := 1) (x := t) (B := C)
    (k := fun u => ((((2 : ℝ) ^ m / (1 + (2 : ℝ) ^ m * |t - u|) ^ (1 + δ) : ℝ)) : ℂ)) hC0
    one_pos (fun g _ => by simpa only [hk] using hC m t g) hφ
  simpa only [hk] using this



/-! ### The domination lemma -/

private lemma lintegral_transitionKernel_mul_le {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K) (hμ : 0 ≤ μ) (h n : ℤ) (t : ℝ) {w ψ : ℝ → ℝ≥0∞}
    (hw : Measurable w)
    (hψ : ∀ l u, ENNReal.ofReal ((2 : ℝ) ^ l) * ∫⁻ x in dyadicInterval l u, w x ≤ ψ u) :
    ∫⁻ x, ‖transitionKernel K h n x t‖ₑ * w x ≤ (2 * ENNReal.ofReal μ) *
      ∫⁻ u, ENNReal.ofReal ((2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |t - u|) ^ (1 + δ)) *
        ψ u := by
  have hfm : Measurable fun u : ℝ => ‖K (n + h) u t‖ₑ :=
    ((hK.measurable (n + h)).comp (measurable_id.prodMk measurable_const)).eNorm
  calc ∫⁻ x, ‖transitionKernel K h n x t‖ₑ * w x
      ≤ ∫⁻ x, (ENNReal.ofReal ((2 : ℝ) ^ n) * (∫⁻ u in dyadicInterval n x, ‖K (n + h) u t‖ₑ) +
          ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) *
            ∫⁻ u in dyadicInterval (n - 1) x, ‖K (n + h) u t‖ₑ) * w x :=
        lintegral_mono fun x => by
          gcongr
          exact enorm_transitionKernel_le K h n x t
    _ = (∫⁻ x, (ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ u in dyadicInterval n x, ‖K (n + h) u t‖ₑ) *
          w x) + ∫⁻ x, (ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) *
            ∫⁻ u in dyadicInterval (n - 1) x, ‖K (n + h) u t‖ₑ) * w x := by
        simp only [add_mul]
        exact lintegral_add_left ((measurable_dyadicAvg n hfm).mul hw) _
    _ = (∫⁻ u, ‖K (n + h) u t‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ n) *
            ∫⁻ x in dyadicInterval n u, w x)) +
          ∫⁻ u, ‖K (n + h) u t‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) *
            ∫⁻ x in dyadicInterval (n - 1) u, w x) := by
        rw [lintegral_dyadicAvg_mul n hfm hw, lintegral_dyadicAvg_mul (n - 1) hfm hw]
    _ ≤ ∫⁻ u, (2 * ENNReal.ofReal μ) * (ENNReal.ofReal
          ((2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |t - u|) ^ (1 + δ)) * ψ u) := by
        rw [← lintegral_add_left (f := fun u => ‖K (n + h) u t‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ n) *
          ∫⁻ x in dyadicInterval n u, w x)) (hfm.mul (measurable_dyadicAvg n hw))]
        refine lintegral_mono fun u => ?_
        calc ‖K (n + h) u t‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ n) *
              ∫⁻ x in dyadicInterval n u, w x) +
            ‖K (n + h) u t‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) *
              ∫⁻ x in dyadicInterval (n - 1) u, w x)
            ≤ (ENNReal.ofReal μ * ENNReal.ofReal
                ((2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |t - u|) ^ (1 + δ))) * ψ u +
              (ENNReal.ofReal μ * ENNReal.ofReal
                ((2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |t - u|) ^ (1 + δ))) * ψ u :=
              add_le_add (mul_le_mul' (enorm_K_le hK hμ _ t u) (hψ n u))
                (mul_le_mul' (enorm_K_le hK hμ _ t u) (hψ (n - 1) u))
          _ = _ := by ring
    _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)

/-! ### The four estimates, uniform in `n` -/

private theorem estimates {δ μ q : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hq : 1 < q)
    (hqδ : 2 * (q - 1) ≤ δ * q) :
    ∃ Ar Acol Acop : ℝ≥0∞, Ar ≠ ⊤ ∧ Acol ≠ ⊤ ∧ Acop ≠ ⊤ ∧
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K → ∀ h n : ℤ,
        (∀ t, ∫⁻ x, ‖transitionKernel K h n x t‖ₑ ≤ Acol) ∧
        (∀ w : ℝ → ℝ≥0∞, Measurable w → ∀ t, ∫⁻ x, ‖transitionKernel K h n x t‖ₑ * w x ≤
          Acop * eMaximalFunction 1 (eMaximalFunction 1 w) t) ∧
        (∀ w : ℝ → ℝ≥0∞, Measurable w → ∀ x, ∫⁻ t, ‖transitionKernel K h n x t‖ₑ * w t ≤
          Ar * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|) * eMaximalFunction q w x) ∧
        (∀ x, ∫⁻ t, ‖transitionKernel K h n x t‖ₑ ≤
          Ar * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|)) := by
  obtain ⟨Cai, hCai0, hCait, hCai⟩ := lintegral_decay_le hδ
  obtain ⟨Cp, hCp0, hCpt, hCp⟩ := FourierHaarMultipliers.transitionKernel_lintegral_le hμ hδ hq hqδ
  have hq0 : 0 < q := by linarith
  have hμ' : ENNReal.ofReal μ ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨Cp, 2 * ENNReal.ofReal μ * Cai, 2 * ENNReal.ofReal μ * (3 * Cai), hCpt,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hμ') hCait,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hμ')
      (ENNReal.mul_ne_top (by norm_num) hCait), ?_⟩
  intro K hK h n
  have hpt : ∀ w : ℝ → ℝ≥0∞, Measurable w → ∀ x, ∫⁻ t, ‖transitionKernel K h n x t‖ₑ * w t ≤
      Cp * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|) * eMaximalFunction q w x := by
    intro w hw x
    have hB : Cp * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|) ≠ 0 :=
      mul_ne_zero hCp0 (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
    exact lintegral_eNorm_mul_le_eMaximalFunction hB hq0
      (fun g hg => hCp K hK g hg n h x) hw.aemeasurable
  refine ⟨?_, ?_, hpt, ?_⟩
  · intro t
    have h1 := lintegral_transitionKernel_mul_le hK hμ.le h n t (w := fun _ => 1)
      (ψ := fun _ => 1) measurable_const (fun l u => (dyadicAvg_one l u).le)
    have h2 := hCai (n + h) t (fun _ => 1) aemeasurable_const
    have h3 := eMaximalFunction_const_one_le (q := 1) t
    simp only [mul_one] at h1 h2
    calc ∫⁻ x, ‖transitionKernel K h n x t‖ₑ
        ≤ (2 * ENNReal.ofReal μ) * ∫⁻ u, ENNReal.ofReal
          ((2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |t - u|) ^ (1 + δ)) := by
          simpa only [mul_one] using h1
      _ ≤ (2 * ENNReal.ofReal μ) * (Cai * 1) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = 2 * ENNReal.ofReal μ * Cai := by rw [mul_one]
  · intro w hw t
    have hMw : Measurable (eMaximalFunction 1 w) := measurable_eMaximalFunction one_pos w
    have h1 := lintegral_transitionKernel_mul_le hK hμ.le h n t (w := w)
      (ψ := fun u => 3 * eMaximalFunction 1 w u) hw (fun l u => dyadicAvg_le_eM l w u)
    have h2 := hCai (n + h) t (eMaximalFunction 1 w) hMw.aemeasurable
    calc ∫⁻ x, ‖transitionKernel K h n x t‖ₑ * w x
        ≤ (2 * ENNReal.ofReal μ) * ∫⁻ u, ENNReal.ofReal
          ((2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |t - u|) ^ (1 + δ)) *
            (3 * eMaximalFunction 1 w u) := h1
      _ = (2 * ENNReal.ofReal μ) * (3 * ∫⁻ u, ENNReal.ofReal
          ((2 : ℝ) ^ (n + h) / (1 + (2 : ℝ) ^ (n + h) * |t - u|) ^ (1 + δ)) *
            eMaximalFunction 1 w u) := by
          congr 1
          rw [← lintegral_const_mul' _ _ (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)]
          refine lintegral_congr fun u => ?_
          ring
      _ ≤ (2 * ENNReal.ofReal μ) * (3 * (Cai * eMaximalFunction 1 (eMaximalFunction 1 w) t)) := by
          gcongr
      _ = _ := by ring
  · intro x
    have := hpt (fun _ => 1) measurable_const x
    simp only [mul_one] at this
    refine this.trans ?_
    calc Cp * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|) * eMaximalFunction q (fun _ => 1) x
        ≤ Cp * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|) * 1 := by
          gcongr
          exact eMaximalFunction_const_one_le x
      _ = _ := mul_one _

/-! ### The vector bounds -/

private def DirectStmt (δ p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ μ : ℝ, 0 < μ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
      ∀ (ι : Type) [Fintype ι] (n : ι → ℤ) (h : ℤ) (φ : ι → ℝ → ℝ≥0∞),
        (∀ i, Measurable (φ i)) →
        ∫⁻ x, (∑ i, (∫⁻ t, ‖transitionKernel K h (n i) x t‖ₑ * φ i t) ^ (2 : ℝ)) ^ (p / 2) ≤
          C * (2 : ℝ≥0∞) ^ (-c * |(h : ℝ)|) * ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ (p / 2)

private def TransStmt (δ p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ μ : ℝ, 0 < μ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
      ∀ (ι : Type) [Fintype ι] (n : ι → ℤ) (h : ℤ) (φ : ι → ℝ → ℝ≥0∞),
        (∀ i, Measurable (φ i)) →
        ∫⁻ t, (∑ i, (∫⁻ x, ‖transitionKernel K h (n i) x t‖ₑ * φ i x) ^ (2 : ℝ)) ^ (p / 2) ≤
          C * (2 : ℝ≥0∞) ^ (-c * |(h : ℝ)|) * ∫⁻ x, (∑ i, φ i x ^ (2 : ℝ)) ^ (p / 2)

private lemma two_rpow_decay_le_one {r : ℝ} (hr : 0 ≤ r) (h : ℤ) :
    (2 : ℝ≥0∞) ^ (-r * |(h : ℝ)|) ≤ 1 := by
  rw [neg_mul]
  exact two_rpow_neg_le_one (mul_nonneg hr (abs_nonneg _))

private lemma two_rpow_decay_ne_top {r : ℝ} (hr : 0 ≤ r) (h : ℤ) :
    (2 : ℝ≥0∞) ^ (-r * |(h : ℝ)|) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (two_rpow_decay_le_one hr h)

private lemma assemble_pow {p r : ℝ} (hp : 0 ≤ p) (X Y I : ℝ≥0∞) (h : ℤ) :
    ((X * (2 : ℝ≥0∞) ^ (-r * |(h : ℝ)|)) ^ p * Y) * I =
      ((X ^ p * Y) * (2 : ℝ≥0∞) ^ (-(r * p) * |(h : ℝ)|)) * I := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_mul,
    show -r * |(h : ℝ)| * p = -(r * p) * |(h : ℝ)| by ring]
  ring

private lemma exists_admissible {δ p : ℝ} (hδ : 0 < δ) (hp : 2 < p) :
    ∃ q : ℝ, 1 < q ∧ 2 * (q - 1) ≤ δ * q ∧ q < p / (p - 2) := by
  have hp2 : 0 < p - 2 := by linarith
  have hm0 : 0 < min (δ / 4) (1 / (p - 2)) := lt_min (by linarith) (one_div_pos.mpr hp2)
  have hm1 : min (δ / 4) (1 / (p - 2)) ≤ δ / 4 := min_le_left _ _
  have hm2 : min (δ / 4) (1 / (p - 2)) ≤ 1 / (p - 2) := min_le_right _ _
  refine ⟨1 + min (δ / 4) (1 / (p - 2)), by linarith, by nlinarith [mul_pos hδ hm0], ?_⟩
  rw [lt_div_iff₀ hp2]
  have : min (δ / 4) (1 / (p - 2)) * (p - 2) ≤ 1 := by rwa [le_div_iff₀ hp2] at hm2
  nlinarith

private lemma exists_admissible_one {δ : ℝ} (hδ : 0 < δ) :
    1 < 1 + δ / 4 ∧ 2 * ((1 + δ / 4) - 1) ≤ δ * (1 + δ / 4) :=
  ⟨by linarith, by nlinarith [sq_nonneg δ]⟩

private lemma two_lt_conjExponent {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    2 < Real.conjExponent p := by
  unfold Real.conjExponent
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma measurable_uncurry_transpose {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K) (h n : ℤ) :
    Measurable (Function.uncurry fun x t : ℝ => ‖transitionKernel K h n t x‖ₑ) :=
  ((measurable_uncurry_transitionKernel hK h n).comp measurable_swap).eNorm

private theorem direct_of_two_lt {δ p : ℝ} (hδ : 0 < δ) (hp : 2 < p) : DirectStmt δ p := by
  obtain ⟨q, hq1, hqδ, -⟩ := exists_admissible hδ hp
  have hp2 : 0 < p - 2 := by linarith
  have hs1 : 1 < p / (p - 2) := by rw [lt_div_iff₀ hp2]; linarith
  obtain ⟨C1, hC1t, hC1⟩ :=
    lintegral_eMaximalFunction_rpow_le (q := 1) (s := p / (p - 2)) one_pos hs1
  refine ⟨rate δ q * (p / 2), mul_pos (rate_pos hδ hq1) (by linarith), fun μ hμ => ?_⟩
  obtain ⟨Ar, Acol, Acop, hAr, hAcol, hAcop, E⟩ := estimates hδ hμ hq1 hqδ
  refine ⟨(Ar * Acop) ^ (p / 2) * (C1 * C1) ^ (p / 2 - 1), ?_, ?_⟩
  · exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top hAr hAcop))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top hC1t hC1t))
  intro K hK ι _ n h φ hφ
  have hTt := two_rpow_decay_ne_top (rate_pos hδ hq1).le h
  have key := lintegral_sum_sq_kernel_le_of_two_lt (ν := volume)
    (k := fun i x t => ‖transitionKernel K h (n i) x t‖ₑ) (a := Ar * (2 : ℝ≥0∞) ^
      (-(rate δ q) * |(h : ℝ)|)) (a' := Acol) (b := Acop) (c := C1 * C1)
    (N := fun w => eMaximalFunction 1 (eMaximalFunction 1 w)) hp
    (fun i => (measurable_uncurry_transitionKernel hK h (n i)).eNorm)
    (ENNReal.mul_ne_top hAr hTt) hAcol hAcop (ENNReal.mul_ne_top hC1t hC1t)
    (fun i x => (E K hK h (n i)).2.2.2 x) (fun i t => (E K hK h (n i)).1 t)
    (fun w _ => measurable_eMaximalFunction one_pos _)
    (fun i w hw t => (E K hK h (n i)).2.1 w hw t)
    (fun w hw => by
      calc ∫⁻ t, eMaximalFunction 1 (eMaximalFunction 1 w) t ^ (p / (p - 2))
          ≤ C1 * ∫⁻ t, eMaximalFunction 1 w t ^ (p / (p - 2)) :=
            hC1 _ (measurable_eMaximalFunction one_pos _).aemeasurable
        _ ≤ C1 * (C1 * ∫⁻ t, w t ^ (p / (p - 2))) := by
            gcongr
            exact hC1 w hw.aemeasurable
        _ = (C1 * C1) * ∫⁻ t, w t ^ (p / (p - 2)) := by ring)
    hφ
  refine key.trans (le_of_eq ?_)
  rw [show Ar * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|) * Acop =
    (Ar * Acop) * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|) by ring]
  exact assemble_pow (by linarith) _ _ _ h

private theorem trans_of_two_lt {δ p : ℝ} (hδ : 0 < δ) (hp : 2 < p) : TransStmt δ p := by
  obtain ⟨q, hq1, hqδ, hqs⟩ := exists_admissible hδ hp
  have hp2 : 0 < p - 2 := by linarith
  obtain ⟨C2, hC2t, hC2⟩ :=
    lintegral_eMaximalFunction_rpow_le (q := q) (s := p / (p - 2)) (by linarith) hqs
  refine ⟨rate δ q * (p / 2), mul_pos (rate_pos hδ hq1) (by linarith), fun μ hμ => ?_⟩
  obtain ⟨Ar, Acol, Acop, hAr, hAcol, hAcop, E⟩ := estimates hδ hμ hq1 hqδ
  refine ⟨(Acol * Ar) ^ (p / 2) * C2 ^ (p / 2 - 1), ?_, ?_⟩
  · exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top hAcol hAr))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hC2t)
  intro K hK ι _ n h φ hφ
  have hTt := two_rpow_decay_ne_top (rate_pos hδ hq1).le h
  have key := lintegral_sum_sq_kernel_le_of_two_lt (ν := volume)
    (k := fun i x t => ‖transitionKernel K h (n i) t x‖ₑ) (a := Acol) (a' := Ar *
      (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|)) (b := Ar * (2 : ℝ≥0∞) ^
      (-(rate δ q) * |(h : ℝ)|)) (c := C2) (N := fun w => eMaximalFunction q w) hp
    (fun i => measurable_uncurry_transpose hK h (n i))
    hAcol (ENNReal.mul_ne_top hAr hTt) (ENNReal.mul_ne_top hAr hTt) hC2t
    (fun i x => (E K hK h (n i)).1 x) (fun i t => (E K hK h (n i)).2.2.2 t)
    (fun w _ => measurable_eMaximalFunction (by linarith) _)
    (fun i w hw t => (E K hK h (n i)).2.2.1 w hw t)
    (fun w hw => hC2 w hw.aemeasurable)
    hφ
  refine key.trans (le_of_eq ?_)
  rw [show Acol * (Ar * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|)) =
    (Acol * Ar) * (2 : ℝ≥0∞) ^ (-(rate δ q) * |(h : ℝ)|) by ring]
  exact assemble_pow (by linarith) _ _ _ h

private theorem direct_of_eq_two {δ p : ℝ} (hδ : 0 < δ) (hp : p = 2) : DirectStmt δ p := by
  subst hp
  obtain ⟨hq1, hqδ⟩ := exists_admissible_one hδ
  refine ⟨rate δ (1 + δ / 4), rate_pos hδ hq1, fun μ hμ => ?_⟩
  obtain ⟨Ar, Acol, Acop, hAr, hAcol, hAcop, E⟩ := estimates hδ hμ hq1 hqδ
  refine ⟨Acol * Ar, ENNReal.mul_ne_top hAcol hAr, ?_⟩
  intro K hK ι _ n h φ hφ
  have key := lintegral_sum_sq_kernel_le_two (ν := volume)
    (k := fun i x t => ‖transitionKernel K h (n i) x t‖ₑ) (a := Ar * (2 : ℝ≥0∞) ^
      (-(rate δ (1 + δ / 4)) * |(h : ℝ)|)) (a' := Acol)
    (fun i => (measurable_uncurry_transitionKernel hK h (n i)).eNorm)
    (fun i x => (E K hK h (n i)).2.2.2 x) (fun i t => (E K hK h (n i)).1 t) hφ
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.rpow_one]
  refine key.trans (le_of_eq ?_)
  ring

private theorem trans_of_eq_two {δ p : ℝ} (hδ : 0 < δ) (hp : p = 2) : TransStmt δ p := by
  subst hp
  obtain ⟨hq1, hqδ⟩ := exists_admissible_one hδ
  refine ⟨rate δ (1 + δ / 4), rate_pos hδ hq1, fun μ hμ => ?_⟩
  obtain ⟨Ar, Acol, Acop, hAr, hAcol, hAcop, E⟩ := estimates hδ hμ hq1 hqδ
  refine ⟨Acol * Ar, ENNReal.mul_ne_top hAcol hAr, ?_⟩
  intro K hK ι _ n h φ hφ
  have key := lintegral_sum_sq_kernel_le_two (ν := volume)
    (k := fun i x t => ‖transitionKernel K h (n i) t x‖ₑ) (a := Acol) (a' := Ar *
      (2 : ℝ≥0∞) ^ (-(rate δ (1 + δ / 4)) * |(h : ℝ)|))
    (fun i => measurable_uncurry_transpose hK h (n i))
    (fun i x => (E K hK h (n i)).1 x) (fun i t => (E K hK h (n i)).2.2.2 t) hφ
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.rpow_one]
  refine key.trans (le_of_eq ?_)
  ring

private theorem direct_of_lt_two {δ p : ℝ} (hδ : 0 < δ) (hp1 : 1 < p)
    (hT : TransStmt δ (Real.conjExponent p)) : DirectStmt δ p := by
  obtain ⟨c', hc', H⟩ := hT
  have hHC := Real.HolderConjugate.conjExponent hp1
  have hp'pos : 0 < Real.conjExponent p := by
    unfold Real.conjExponent
    exact div_pos (by linarith) (by linarith)
  have hpp : 0 ≤ p / Real.conjExponent p := div_nonneg (by linarith) hp'pos.le
  obtain ⟨hq1, hqδ⟩ := exists_admissible_one hδ
  refine ⟨c' * (p / Real.conjExponent p), mul_pos hc' (div_pos (by linarith) hp'pos),
    fun μ hμ => ?_⟩
  obtain ⟨C', hC't, hC'⟩ := H μ hμ
  obtain ⟨Ar, Acol, Acop, hAr, hAcol, hAcop, E⟩ := estimates hδ hμ hq1 hqδ
  refine ⟨C' ^ (p / Real.conjExponent p), ENNReal.rpow_ne_top_of_nonneg hpp hC't, ?_⟩
  intro K hK ι _ n h φ hφ
  have hrow : ∀ i x, ∫⁻ t, ‖transitionKernel K h (n i) x t‖ₑ ≤ Ar := fun i x =>
    ((E K hK h (n i)).2.2.2 x).trans (by
      calc Ar * (2 : ℝ≥0∞) ^ (-(rate δ (1 + δ / 4)) * |(h : ℝ)|) ≤ Ar * 1 := by
            gcongr
            exact two_rpow_decay_le_one (rate_pos hδ hq1).le h
        _ = Ar := mul_one _)
  have key := lintegral_sum_sq_kernel_le_of_transpose (ν := volume) hHC
    (k := fun i x t => ‖transitionKernel K h (n i) x t‖ₑ) (a := Ar) (a' := Acol)
    (D := C' * (2 : ℝ≥0∞) ^ (-c' * |(h : ℝ)|))
    (fun i => (measurable_uncurry_transitionKernel hK h (n i)).eNorm)
    hAr hAcol (ENNReal.mul_ne_top hC't (two_rpow_decay_ne_top hc'.le h))
    hrow (fun i t => (E K hK h (n i)).1 t)
    (fun ψ hψ => hC' K hK ι n h ψ hψ) hφ
  refine key.trans (le_of_eq ?_)
  have := assemble_pow (p := p / Real.conjExponent p) (r := c') hpp C' 1
    (∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ (p / 2)) h
  simpa only [mul_one] using this

private theorem trans_of_lt_two {δ p : ℝ} (hδ : 0 < δ) (hp1 : 1 < p)
    (hT : DirectStmt δ (Real.conjExponent p)) : TransStmt δ p := by
  obtain ⟨c', hc', H⟩ := hT
  have hHC := Real.HolderConjugate.conjExponent hp1
  have hp'pos : 0 < Real.conjExponent p := by
    unfold Real.conjExponent
    exact div_pos (by linarith) (by linarith)
  have hpp : 0 ≤ p / Real.conjExponent p := div_nonneg (by linarith) hp'pos.le
  obtain ⟨hq1, hqδ⟩ := exists_admissible_one hδ
  refine ⟨c' * (p / Real.conjExponent p), mul_pos hc' (div_pos (by linarith) hp'pos),
    fun μ hμ => ?_⟩
  obtain ⟨C', hC't, hC'⟩ := H μ hμ
  obtain ⟨Ar, Acol, Acop, hAr, hAcol, hAcop, E⟩ := estimates hδ hμ hq1 hqδ
  refine ⟨C' ^ (p / Real.conjExponent p), ENNReal.rpow_ne_top_of_nonneg hpp hC't, ?_⟩
  intro K hK ι _ n h φ hφ
  have hcol : ∀ i t, ∫⁻ x, ‖transitionKernel K h (n i) t x‖ₑ ≤ Ar := fun i t =>
    ((E K hK h (n i)).2.2.2 t).trans (by
      calc Ar * (2 : ℝ≥0∞) ^ (-(rate δ (1 + δ / 4)) * |(h : ℝ)|) ≤ Ar * 1 := by
            gcongr
            exact two_rpow_decay_le_one (rate_pos hδ hq1).le h
        _ = Ar := mul_one _)
  have key := lintegral_sum_sq_kernel_le_of_transpose (ν := volume) hHC
    (k := fun i x t => ‖transitionKernel K h (n i) t x‖ₑ) (a := Acol) (a' := Ar)
    (D := C' * (2 : ℝ≥0∞) ^ (-c' * |(h : ℝ)|))
    (fun i => measurable_uncurry_transpose hK h (n i))
    hAcol hAr (ENNReal.mul_ne_top hC't (two_rpow_decay_ne_top hc'.le h))
    (fun i x => (E K hK h (n i)).1 x) hcol
    (fun ψ hψ => hC' K hK ι n h ψ hψ) hφ
  refine key.trans (le_of_eq ?_)
  have := assemble_pow (p := p / Real.conjExponent p) (r := c') hpp C' 1
    (∫⁻ x, (∑ i, φ i x ^ (2 : ℝ)) ^ (p / 2)) h
  simpa only [mul_one] using this

/-- **Vector bound for `T_{h,n}` in one dimension** (blueprint §3, via Lemma 2.3, tex:405-414):
for `1 < p`, `δ > 0` there is a rate `c > 0` (depending only on `(δ, p)`) such that, for every
`μ`, the square function of `∫ |K_{h,n_i}(x,t)| φ_i(t) dt` over a finite family of indices `n_i`
is bounded on `L^p` with norm `C 2^{-c|h|}`, uniformly in the adapted family and in the `n_i`. -/
theorem lintegral_sum_sq_transitionKernel_le {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : ℝ, 0 < μ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (ι : Type) [Fintype ι] (n : ι → ℤ) (h : ℤ) (φ : ι → ℝ → ℝ≥0∞),
          (∀ i, Measurable (φ i)) →
          ∫⁻ x, (∑ i, (∫⁻ t, ‖transitionKernel K h (n i) x t‖ₑ * φ i t) ^ (2 : ℝ)) ^ (p / 2) ≤
            C * (2 : ℝ≥0∞) ^ (-c * |(h : ℝ)|) * ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ (p / 2) := by
  rcases lt_trichotomy p 2 with h | h | h
  · exact direct_of_lt_two hδ hp (trans_of_two_lt hδ (two_lt_conjExponent hp h))
  · exact direct_of_eq_two hδ h
  · exact direct_of_two_lt hδ h

/-- **Vector bound for the transposed kernel** (blueprint §3): the same bound with
`K_{h,n_i}(t,x)` in place of `K_{h,n_i}(x,t)`. -/
theorem lintegral_sum_sq_transitionKernel_transpose_le {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : ℝ, 0 < μ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (ι : Type) [Fintype ι] (n : ι → ℤ) (h : ℤ) (φ : ι → ℝ → ℝ≥0∞),
          (∀ i, Measurable (φ i)) →
          ∫⁻ t, (∑ i, (∫⁻ x, ‖transitionKernel K h (n i) x t‖ₑ * φ i x) ^ (2 : ℝ)) ^ (p / 2) ≤
            C * (2 : ℝ≥0∞) ^ (-c * |(h : ℝ)|) * ∫⁻ x, (∑ i, φ i x ^ (2 : ℝ)) ^ (p / 2) := by
  rcases lt_trichotomy p 2 with h | h | h
  · exact trans_of_lt_two hδ hp (direct_of_two_lt hδ (two_lt_conjExponent hp h))
  · exact trans_of_eq_two hδ h
  · exact trans_of_two_lt hδ h

end FourierHaarMultipliers
