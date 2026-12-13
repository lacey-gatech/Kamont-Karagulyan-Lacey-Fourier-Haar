-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TensorOperator
public import FourierHaarMultipliers.KernelFamily
public import FourierHaarMultipliers.DyadicIntervalAPI
public import FourierHaarMultipliers.Frozen.TransitionKernel
public import FourierHaarMultipliers.Frozen.TensorHaarDifference
public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.TensorKernelOperator
public import FourierHaarMultipliers.Frozen.BandOperator
public import FourierHaarMultipliers.Frozen.LpSpace
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import FourierHaarMultipliers.ApproxIdentity
import FourierHaarMultipliers.Frozen.MaximalFunction
import FourierHaarMultipliers.Frozen.HaarDifference
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Kernel calculus for the Haar differences and adapted kernels

Source: tex:285-289 (the Haar differences `ΔH_n`), tex:301-309 (the transition kernel
`K_{h,n}`), tex:472-479 and 493-497 (the operators `𝒰_𝐧`, `ΔH_𝐧`, `𝒰^±_𝐧` on `ℝ^d`);
blueprint `docs/BLUEPRINT-PHASE3-RD-2026-12-12.md` §1.

In one variable `haarKernel n` is the kernel of `ΔH_n`: it is symmetric, of Schur class,
`ΔH_m ΔH_n = δ_{mn} ΔH_n` at the level of kernels (`kernelComp_haarKernel`), and composing
with an adapted family gives the transition kernel (`kernelComp_haarKernel_left`,
`kernelComp_haarKernel_right`). On `L^p(ℝ^d)`, `1 < p < ∞`, the operators `haarL`, `kernelL`,
`bandL` are the bounded operators of `tensorL` attached to the product kernels; they agree
a.e. with the frozen `tensorHaarDifference`, `tensorKernelOperator`, `bandOperator`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The kernel of `ΔH_n`: `2^n 1_{I_n(x)}(y) - 2^{n-1} 1_{I_{n-1}(x)}(y)` (tex:285-289). -/
noncomputable def haarKernel (n : ℤ) (x y : ℝ) : ℂ :=
  (dyadicInterval n x).indicator (fun _ => (((2 : ℝ) ^ n : ℝ) : ℂ)) y -
    (dyadicInterval (n - 1) x).indicator (fun _ => (((2 : ℝ) ^ (n - 1) : ℝ) : ℂ)) y

private theorem mem_dyadicInterval_comm {n : ℤ} {x y : ℝ} :
    y ∈ dyadicInterval n x ↔ x ∈ dyadicInterval n y := by
  rw [mem_dyadicInterval_iff_floor_eq, mem_dyadicInterval_iff_floor_eq]
  exact eq_comm

private theorem measurableSet_mem_dyadicInterval (n : ℤ) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ dyadicInterval n p.1} := by
  simp only [mem_dyadicInterval_iff_floor_eq]
  exact measurableSet_eq_fun
    (Int.measurable_floor.comp (measurable_const.mul measurable_snd))
    (Int.measurable_floor.comp (measurable_const.mul measurable_fst))

private theorem measurable_indicator_dyadic (n : ℤ) (c : ℂ) :
    Measurable fun p : ℝ × ℝ => (dyadicInterval n p.1).indicator (fun _ => c) p.2 := by
  have : (fun p : ℝ × ℝ => (dyadicInterval n p.1).indicator (fun _ => c) p.2) =
      {p : ℝ × ℝ | p.2 ∈ dyadicInterval n p.1}.indicator (fun _ => c) := by
    funext p
    rfl
  rw [this]
  exact measurable_const.indicator (measurableSet_mem_dyadicInterval n)

private theorem indicator_dyadic_comm (n : ℤ) (c : ℂ) (x y : ℝ) :
    (dyadicInterval n x).indicator (fun _ => c) y =
      (dyadicInterval n y).indicator (fun _ => c) x := by
  by_cases h : y ∈ dyadicInterval n x
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_dyadicInterval_comm.mp h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h (mem_dyadicInterval_comm.mpr h'))]

/-- The Haar kernel is symmetric, since `y ∈ I_n(x) ↔ x ∈ I_n(y)` (tex:285-290). -/
theorem haarKernel_comm (n : ℤ) (x y : ℝ) : haarKernel n x y = haarKernel n y x := by
  unfold haarKernel
  rw [indicator_dyadic_comm n _ x y, indicator_dyadic_comm (n - 1) _ x y]

private theorem measurable_haarKernel (n : ℤ) : Measurable (Function.uncurry (haarKernel n)) :=
  (measurable_indicator_dyadic n _).sub (measurable_indicator_dyadic (n - 1) _)

private theorem norm_haarKernel (n : ℤ) (x y : ℝ) :
    ‖haarKernel n x y‖ = (dyadicInterval (n - 1) x).indicator (fun _ => (2 : ℝ) ^ (n - 1)) y := by
  have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; field_simp
  unfold haarKernel
  by_cases h1 : y ∈ dyadicInterval n x
  · have h0 : y ∈ dyadicInterval (n - 1) x := dyadicInterval_subset n x h1
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h0, Set.indicator_of_mem h0, h2]
    rw [← Complex.ofReal_sub, Complex.norm_real]
    have : (0:ℝ) < 2 ^ (n - 1) := zpow_pos (by norm_num) _
    rw [Real.norm_of_nonneg (by linarith)]; ring
  · rw [Set.indicator_of_notMem h1]
    by_cases h0 : y ∈ dyadicInterval (n - 1) x
    · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h0]
      simp only [zero_sub, norm_neg, Complex.norm_real]
      exact Real.norm_of_nonneg (zpow_pos (by norm_num) _).le
    · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h0]; simp



private theorem lintegral_enorm_haarKernel (n : ℤ) (x : ℝ) :
    ∫⁻ y, ‖haarKernel n x y‖ₑ = 1 := by
  have : ∀ y, ‖haarKernel n x y‖ₑ =
      (dyadicInterval (n - 1) x).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (n - 1))) y := by
    intro y
    rw [← ofReal_norm, norm_haarKernel]
    by_cases h : y ∈ dyadicInterval (n - 1) x
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  simp only [this]
  rw [lintegral_indicator (measurableSet_dyadicInterval _ _), setLIntegral_const,
    volume_dyadicInterval, ← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ (by norm_num)]
  simp

/-- The Haar kernel is of Schur class: its rows and columns have `L¹` norm `1` (tex:285-289). -/
theorem isSchurKernel_haarKernel (n : ℤ) : IsSchurKernel (haarKernel n) :=
  ⟨measurable_haarKernel n, 1, ENNReal.one_ne_top, fun x => (lintegral_enorm_haarKernel n x).le,
    fun y => by
      simp only [haarKernel_comm n _ y, lintegral_enorm_haarKernel]
      exact le_rfl⟩



private theorem indicator_mul (s : Set ℝ) (c : ℂ) (φ : ℝ → ℂ) (y : ℝ) :
    s.indicator (fun _ => c) y * φ y = s.indicator (fun y => c * φ y) y := by
  by_cases h : y ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]

/-- Integrating the Haar kernel against a function integrable on `I_{n-1}(x)` gives the
Haar difference `ΔH_n φ (x)` (tex:285-289, display (r15)). -/
theorem integral_haarKernel_mul {n : ℤ} {x : ℝ} {φ : ℝ → ℂ}
    (hφ : IntegrableOn φ (dyadicInterval (n - 1) x)) :
    ∫ y, haarKernel n x y * φ y =
      (2 : ℝ) ^ n • (∫ u in dyadicInterval n x, φ u) -
        (2 : ℝ) ^ (n - 1) • ∫ u in dyadicInterval (n - 1) x, φ u := by
  have h1 : IntegrableOn φ (dyadicInterval n x) := hφ.mono_set (dyadicInterval_subset n x)
  have e : ∀ y, haarKernel n x y * φ y =
      (dyadicInterval n x).indicator (fun y => (((2 : ℝ) ^ n : ℝ) : ℂ) * φ y) y -
        (dyadicInterval (n - 1) x).indicator
          (fun y => (((2 : ℝ) ^ (n - 1) : ℝ) : ℂ) * φ y) y := by
    intro y
    unfold haarKernel
    rw [sub_mul, indicator_mul, indicator_mul]
  simp only [e]
  rw [integral_sub, integral_indicator (measurableSet_dyadicInterval _ _),
    integral_indicator (measurableSet_dyadicInterval _ _), integral_const_mul, integral_const_mul]
  · simp only [Complex.real_smul]
  · exact (integrable_indicator_iff (measurableSet_dyadicInterval _ _)).mpr
      (h1.const_mul _)
  · exact (integrable_indicator_iff (measurableSet_dyadicInterval _ _)).mpr
      (hφ.const_mul _)



/-- Integrability of `haarKernel n x · * φ` gives integrability of `φ` on `I_{n-1}(x)`, since
`|haarKernel n x| = 2^{n-1}` there (tex:285-289). -/
theorem integrableOn_of_integrable_haarKernel_mul {n : ℤ} {x : ℝ} {φ : ℝ → ℂ}
    (h : Integrable (fun s => haarKernel n x s * φ s)) :
    IntegrableOn φ (dyadicInterval (n - 1) x) := by
  have hm : Measurable fun s => (haarKernel n x s)⁻¹ :=
    ((measurable_haarKernel n).comp measurable_prodMk_left).inv
  have hb : ∀ᵐ s ∂(volume : Measure ℝ).restrict (dyadicInterval (n - 1) x),
      ‖(haarKernel n x s)⁻¹‖ ≤ (2 : ℝ) ^ (1 - n) := by
    refine (ae_restrict_iff' (measurableSet_dyadicInterval _ _)).mpr
      (Filter.Eventually.of_forall fun s hs => ?_)
    rw [norm_inv, norm_haarKernel, Set.indicator_of_mem hs, ← zpow_neg]
    simp
  have h2 : IntegrableOn (fun s => (haarKernel n x s)⁻¹ * (haarKernel n x s * φ s))
      (dyadicInterval (n - 1) x) :=
    Integrable.bdd_mul h.integrableOn hm.aestronglyMeasurable.restrict hb
  refine h2.congr_fun (fun s hs => ?_) (measurableSet_dyadicInterval _ _)
  have : haarKernel n x s ≠ 0 := by
    intro h0
    have := norm_haarKernel n x s
    rw [h0, norm_zero, Set.indicator_of_mem hs] at this
    exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne this
  simp only [← mul_assoc, inv_mul_cancel₀ this, one_mul]



private noncomputable def eKer (k : ℤ) (x y : ℝ) : ℂ :=
  (dyadicInterval k x).indicator (fun _ => (((2 : ℝ) ^ k : ℝ) : ℂ)) y

private theorem haarKernel_eq_eKer (n : ℤ) (x y : ℝ) :
    haarKernel n x y = eKer n x y - eKer (n - 1) x y := rfl

private theorem eKer_comm (k : ℤ) (x y : ℝ) : eKer k x y = eKer k y x :=
  indicator_dyadic_comm k _ x y

private theorem volume_real_dyadicInterval (n : ℤ) (x : ℝ) :
    volume.real (dyadicInterval n x) = (2 : ℝ) ^ (-n) := by
  rw [measureReal_def, volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity)]

/-- `E_m` applied to the `k`-th dyadic kernel is the kernel of generation `min m k`. -/
private theorem avg_eKer (m k : ℤ) (x z : ℝ) :
    (2 : ℝ) ^ m • (∫ u in dyadicInterval m x, eKer k u z) = eKer (min m k) x z := by
  have e1 : ∀ u, eKer k u z = (dyadicInterval k z).indicator
      (fun _ => (((2 : ℝ) ^ k : ℝ) : ℂ)) u := fun u => by
    rw [eKer_comm]; rfl
  simp only [e1]
  rw [setIntegral_indicator (measurableSet_dyadicInterval _ _), setIntegral_const]
  have hc : ∀ n : ℤ, (2 : ℂ) ^ n ≠ 0 := fun n => zpow_ne_zero n two_ne_zero
  rcases le_total m k with hmk | hkm
  · rw [min_eq_left hmk]
    by_cases hz : z ∈ dyadicInterval m x
    · have hI : dyadicInterval m x ∩ dyadicInterval k z = dyadicInterval k z := by
        apply Set.inter_eq_right.mpr
        have := dyadicInterval_subset_of_le hmk z
        rwa [dyadicInterval_eq_of_mem hz] at this
      rw [hI, volume_real_dyadicInterval]
      unfold eKer
      rw [Set.indicator_of_mem hz]
      simp only [Complex.real_smul]
      push_cast
      rw [zpow_neg, inv_mul_cancel₀ (hc k), mul_one]
    · have hI : dyadicInterval m x ∩ dyadicInterval k z = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun u ⟨hu1, hu2⟩ => hz ?_
        have h3 : u ∈ dyadicInterval m z :=
          dyadicInterval_subset_of_le hmk z
            (dyadicInterval_eq_of_mem hu2 ▸ mem_dyadicInterval_self k u)
        rw [← dyadicInterval_eq_of_mem hu1, dyadicInterval_eq_of_mem h3]
        exact mem_dyadicInterval_self m z
      rw [hI]
      unfold eKer
      rw [Set.indicator_of_notMem hz]
      simp
  · rw [min_eq_right hkm]
    by_cases hz : z ∈ dyadicInterval k x
    · have hI : dyadicInterval m x ∩ dyadicInterval k z = dyadicInterval m x := by
        apply Set.inter_eq_left.mpr
        have := dyadicInterval_subset_of_le hkm x
        have hz' : x ∈ dyadicInterval k z := mem_dyadicInterval_comm.mp hz
        rwa [dyadicInterval_eq_of_mem hz'] at this
      rw [hI, volume_real_dyadicInterval]
      unfold eKer
      rw [Set.indicator_of_mem hz]
      simp only [Complex.real_smul]
      push_cast
      rw [zpow_neg, mul_inv_cancel_left₀ (hc m)]
    · have hI : dyadicInterval m x ∩ dyadicInterval k z = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun u ⟨hu1, hu2⟩ => hz ?_
        have h3 : u ∈ dyadicInterval k x := dyadicInterval_subset_of_le hkm x hu1
        rw [← dyadicInterval_eq_of_mem h3, dyadicInterval_eq_of_mem hu2]
        exact mem_dyadicInterval_self k z
      rw [hI]
      unfold eKer
      rw [Set.indicator_of_notMem hz]
      simp



private theorem integrable_eKer (k : ℤ) (z : ℝ) : Integrable fun u => eKer k u z := by
  have e1 : ∀ u, eKer k u z = (dyadicInterval k z).indicator
      (fun _ => (((2 : ℝ) ^ k : ℝ) : ℂ)) u := fun u => by
    rw [eKer_comm]; rfl
  simp only [e1]
  refine (integrable_indicator_iff (measurableSet_dyadicInterval _ _)).mpr
    (integrableOn_const ?_)
  rw [volume_dyadicInterval]
  exact ENNReal.ofReal_ne_top

/-- `ΔH_m ΔH_n = δ_{mn} ΔH_n` at the level of kernels (tex:285-289). -/
theorem kernelComp_haarKernel (m n : ℤ) (x z : ℝ) :
    kernelComp (haarKernel m) (haarKernel n) x z = if m = n then haarKernel n x z else 0 := by
  unfold kernelComp
  have hφ : Integrable fun y => haarKernel n y z := by
    simp only [haarKernel_eq_eKer]
    exact (integrable_eKer n z).sub (integrable_eKer (n - 1) z)
  rw [integral_haarKernel_mul hφ.integrableOn]
  have key : ∀ l : ℤ, (2 : ℝ) ^ l • (∫ u in dyadicInterval l x, haarKernel n u z) =
      eKer (min l n) x z - eKer (min l (n - 1)) x z := by
    intro l
    simp only [haarKernel_eq_eKer]
    rw [integral_sub (integrable_eKer n z).integrableOn (integrable_eKer (n - 1) z).integrableOn,
      smul_sub, avg_eKer, avg_eKer]
  rw [key, key]
  rcases lt_trichotomy m n with h | h | h
  · simp only [h.ne, ↓reduceIte]
    rw [min_eq_left (by omega : m ≤ n), min_eq_left (by omega : m ≤ n - 1),
      min_eq_left (by omega : m - 1 ≤ n), min_eq_left (by omega : m - 1 ≤ n - 1)]
    ring
  · subst h
    simp only [↓reduceIte]
    rw [min_self, min_eq_right (by omega : m - 1 ≤ m), min_eq_left (by omega : m - 1 ≤ m),
      min_self, haarKernel_eq_eKer]
    ring
  · simp only [h.ne', ↓reduceIte]
    rw [min_eq_right (by omega : n ≤ m), min_eq_right (by omega : n - 1 ≤ m),
      min_eq_right (by omega : n ≤ m - 1), min_eq_right (by omega : n - 1 ≤ m - 1)]
    ring



/-- The transposed kernel family `K^T_n(x,y) = K_n(y,x)` is again adapted (tex:265-276, K4)). -/
theorem IsAdaptedKernelFamily.transpose {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K) : IsAdaptedKernelFamily μ δ fun n x y => K n y x where
  measurable n := (hK.measurable n).comp measurable_swap
  norm_le n x y := by
    have := hK.norm_le n y x
    rwa [abs_sub_comm] at this
  norm_sub_snd_le n x y y' h := by
    have := hK.norm_sub_fst_le n y y' x (by rwa [abs_sub_comm y x])
    rwa [abs_sub_comm y x] at this
  integral_snd_eq_zero n x := hK.integral_fst_eq_zero n x
  norm_sub_fst_le n x x' y h := by
    have := hK.norm_sub_snd_le n y x x' (by rwa [abs_sub_comm y x])
    rwa [abs_sub_comm y x] at this
  integral_fst_eq_zero n y := hK.integral_snd_eq_zero n y

private theorem maximalFunction_const_le_one (x : ℝ) :
    maximalFunction 1 (fun _ => (1 : ℂ)) x ≤ 1 := by
  unfold maximalFunction
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hax => iSup_le fun hxb => ?_
  have h0 : ENNReal.ofReal (b - a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hax.trans hxb))).ne'
  simp only [eNorm_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo, div_one]
  rw [ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top]
  simp only [ENNReal.one_rpow, le_refl]



private theorem nonneg_of_adapted {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K) : 0 ≤ μ := by
  have h1 := hK.norm_le 0 0 0
  simp only [zpow_zero, sub_self, abs_zero, mul_zero, add_zero, Real.one_rpow, div_one,
    mul_one] at h1
  exact (norm_nonneg _).trans h1

private theorem norm_adapted_le {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) (n : ℤ) (x y : ℝ) : ‖K n x y‖ ≤ μ * 2 ^ n := by
  have h1 := hK.norm_le n x y
  have h2 : (1 : ℝ) ≤ (1 + 2 ^ n * |x - y|) ^ (1 + δ) :=
    Real.one_le_rpow (by have : (0 : ℝ) ≤ 2 ^ n * |x - y| := by positivity
                         linarith) (by linarith)
  have hμ : 0 ≤ μ := nonneg_of_adapted hK
  refine h1.trans ?_
  rw [div_le_iff₀ (lt_of_lt_of_le one_pos h2)]
  have : (0 : ℝ) ≤ μ * 2 ^ n := by positivity
  nlinarith

private theorem integrableOn_adapted_fst {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) (n : ℤ) (t : ℝ) {S : Set ℝ} (hS : volume S ≠ ⊤) :
    IntegrableOn (fun u => K n u t) S := by
  refine Measure.integrableOn_of_bounded (M := μ * 2 ^ n) hS ?_ ?_
  · exact ((hK.measurable n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u => norm_adapted_le hδ hK n u t

private theorem integrableOn_adapted_snd {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) (n : ℤ) (x : ℝ) {S : Set ℝ} (hS : volume S ≠ ⊤) :
    IntegrableOn (fun u => K n x u) S := by
  refine Measure.integrableOn_of_bounded (M := μ * 2 ^ n) hS ?_ ?_
  · exact ((hK.measurable n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u => norm_adapted_le hδ hK n x u

private theorem volume_dyadicInterval_ne_top (n : ℤ) (x : ℝ) : volume (dyadicInterval n x) ≠ ⊤ := by
  rw [volume_dyadicInterval]; exact ENNReal.ofReal_ne_top

/-- `ΔH_n ∘ 𝒰_{n+h}` has kernel the transition kernel `K_{h,n}` (tex:301-309). -/
theorem kernelComp_haarKernel_left {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) (h n : ℤ) (x t : ℝ) :
    kernelComp (haarKernel n) (K (n + h)) x t = transitionKernel K h n x t := by
  unfold kernelComp transitionKernel
  exact integral_haarKernel_mul
    (integrableOn_adapted_fst hδ hK (n + h) t (volume_dyadicInterval_ne_top _ _))

/-- `𝒰_{n+h} ∘ ΔH_n` has the transposed transition kernel (tex:301-309). -/
theorem kernelComp_haarKernel_right {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) (h n : ℤ) (x t : ℝ) :
    kernelComp (K (n + h)) (haarKernel n) x t =
      transitionKernel (fun n x y => K n y x) h n t x := by
  unfold kernelComp transitionKernel
  have : ∀ y, K (n + h) x y * haarKernel n y t = haarKernel n t y * K (n + h) x y := fun y => by
    rw [haarKernel_comm n y t, mul_comm]
  simp only [this]
  exact integral_haarKernel_mul
    (integrableOn_adapted_snd hδ hK (n + h) x (volume_dyadicInterval_ne_top _ _))

/-- Each kernel of an adapted family is of Schur class (tex:265-276, K1)). -/
theorem IsAdaptedKernelFamily.isSchurKernel {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) (n : ℤ) : IsSchurKernel (K n) := by
  have hμ := nonneg_of_adapted hK
  obtain ⟨C, -, hCt, hC⟩ := lintegral_enorm_mul_decay_le_maximalFunction hδ
  have hb : ∀ (t u : ℝ), ‖K n u t‖ₑ ≤ ENNReal.ofReal μ *
      ENNReal.ofReal ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n * |t - u|) ^ (1 + δ)) := by
    intro t u
    rw [← ENNReal.ofReal_mul hμ, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have := hK.norm_le n u t
    rw [abs_sub_comm] at this
    rw [← mul_div_assoc]
    exact this
  have key : ∀ (t : ℝ), ∫⁻ u, ‖K n u t‖ₑ ≤ ENNReal.ofReal μ * C := by
    intro t
    calc ∫⁻ u, ‖K n u t‖ₑ
        ≤ ∫⁻ u, ENNReal.ofReal μ *
            ENNReal.ofReal ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n * |t - u|) ^ (1 + δ)) :=
          lintegral_mono (hb t)
      _ = ENNReal.ofReal μ * ∫⁻ u,
            ENNReal.ofReal ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n * |t - u|) ^ (1 + δ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal μ * (C * 1) := by
          gcongr
          have := hC n t (fun _ => (1 : ℂ))
          simp only [eNorm_one, mul_one] at this
          exact this.trans (by gcongr; exact maximalFunction_const_le_one t)
      _ = _ := by rw [mul_one]
  refine ⟨hK.measurable n, ENNReal.ofReal μ * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt,
    fun x => ?_, key⟩
  have hb' : ∀ y, ‖K n x y‖ₑ ≤ ENNReal.ofReal μ *
      ENNReal.ofReal ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ)) := by
    intro y
    rw [← ENNReal.ofReal_mul hμ, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc]
    exact hK.norm_le n x y
  calc ∫⁻ y, ‖K n x y‖ₑ
      ≤ ∫⁻ y, ENNReal.ofReal μ *
          ENNReal.ofReal ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ)) :=
        lintegral_mono hb'
    _ = ENNReal.ofReal μ * ∫⁻ y,
          ENNReal.ofReal ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n * |x - y|) ^ (1 + δ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal μ * (C * 1) := by
        gcongr
        have := hC n x (fun _ => (1 : ℂ))
        simp only [eNorm_one, mul_one] at this
        exact this.trans (by gcongr; exact maximalFunction_const_le_one x)
    _ = _ := by rw [mul_one]



/-- `ΔH_𝐧` as a bounded operator on `L^p(ℝ^d)`. -/
noncomputable def haarL (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : Fin d → ℤ) :
    LpSpace d p →L[ℂ] LpSpace d p := tensorL p fun j => haarKernel (n j)

/-- `𝒰_𝐧` as a bounded operator on `L^p(ℝ^d)` (tex:472-477). -/
noncomputable def kernelL (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : ℤ → ℝ → ℝ → ℂ) (n : Fin d → ℤ) :
    LpSpace d p →L[ℂ] LpSpace d p := tensorL p fun j => K (n j)

/-- `𝒰^±_𝐧` as a bounded operator on `L^p(ℝ^d)` (tex:493-497). -/
noncomputable def bandL (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : ℤ → ℝ → ℝ → ℂ) (ν : ℕ) (n : Fin d → ℤ) :
    LpSpace d p →L[ℂ] LpSpace d p :=
  ∑ i ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(ν : ℤ)) ν, kernelL p K (n + i)

section HaarL

variable {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]

/-- `haarL` agrees almost everywhere with the iterated Haar differences `ΔH_𝐧` (tex:477-479). -/
theorem coeFn_haarL (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℤ) (f : LpSpace d p) :
    haarL p n f =ᵐ[volume] tensorHaarDifference n f := by
  have hk : ∀ j, IsSchurKernel (haarKernel (n j)) := fun j => isSchurKernel_haarKernel _
  refine (coeFn_tensorL hp hp' hk f).trans ?_
  refine Filter.EventuallyEq.symm ?_
  exact foldr_update_ae_eq_tensorIntegral hp hp' hk (fun j => haarDifference (n j))
    (fun j φ x hφ => by
      rw [integral_haarKernel_mul (integrableOn_of_integrable_haarKernel_mul hφ)]
      rfl)
    (Lp.stronglyMeasurable f) (Lp.memLp f)

/-- The frozen block `ΔH_𝐧 f` is `haarL p n f` for `1 < p < ∞` (tex:477-479). -/
theorem haarBlock_eq_haarL (hp : 1 < p) (hp' : p < ⊤) (n : Fin d → ℤ) (f : LpSpace d p) :
    haarBlock n f = haarL p n f := by
  have h : MemLp (tensorHaarDifference n f) p volume :=
    (Lp.memLp (haarL p n f)).ae_eq (coeFn_haarL hp hp' n f)
  unfold haarBlock
  simp only [h, ↓reduceDIte]
  refine Lp.ext ?_
  exact (MemLp.coeFn_toLp h).trans (coeFn_haarL hp hp' n f).symm

/-- `ΔH_𝐦 ΔH_𝐧 = δ_{𝐦𝐧} ΔH_𝐧` on `L^p(ℝ^d)` (tex:477-479). -/
theorem haarL_haarL (hp : 1 < p) (hp' : p < ⊤) (m n : Fin d → ℤ) (f : LpSpace d p) :
    haarL p m (haarL p n f) = if m = n then haarL p n f else 0 := by
  have hk : ∀ j, IsSchurKernel (haarKernel (m j)) := fun j => isSchurKernel_haarKernel _
  have hl : ∀ j, IsSchurKernel (haarKernel (n j)) := fun j => isSchurKernel_haarKernel _
  unfold haarL
  rw [tensorL_comp hp hp' hk hl]
  split_ifs with h
  · subst h
    have : (fun j => kernelComp (haarKernel (m j)) (haarKernel (m j))) =
        fun j => haarKernel (m j) := by
      funext j x z
      rw [kernelComp_haarKernel]
      simp only [↓reduceIte]
    rw [this]
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ n j := by
      by_contra hcon
      exact h (funext fun j => by_contra fun hj => hcon ⟨j, hj⟩)
    have hs : ∀ j, IsSchurKernel (kernelComp (haarKernel (m j)) (haarKernel (n j))) :=
      fun j => (hk j).kernelComp (hl j)
    refine Lp.ext ?_
    refine (coeFn_tensorL hp hp' hs f).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    refine Filter.Eventually.of_forall fun x => ?_
    unfold tensorIntegral
    have : ∀ y : Fin d → ℝ, (∏ j', kernelComp (haarKernel (m j')) (haarKernel (n j'))
        (x j') (y j')) * f y = 0 := fun y => by
      rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
      rw [kernelComp_haarKernel]
      simp only [hj, ↓reduceIte]
    simp only [this, integral_zero]
    rfl

/-- `ΔH_𝐧` is self-adjoint for the pairing `∫ f g` (tex:477-479). -/
theorem integral_haarL_mul [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    (n : Fin d → ℤ) (f : LpSpace d p) (g : LpSpace d p') :
    ∫ x, haarL p n f x * g x = ∫ x, f x * haarL p' n g x := by
  have hk : ∀ j, IsSchurKernel (haarKernel (n j)) := fun j => isSchurKernel_haarKernel _
  have := integral_tensorL_mul hp hp' hk f g
  have e : (fun j x y => haarKernel (n j) y x) = fun j => haarKernel (n j) := by
    funext j x y; exact haarKernel_comm _ _ _
  rw [e] at this
  exact this

variable {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}

/-- `kernelL` agrees almost everywhere with the frozen `tensorKernelOperator` (tex:472-477). -/
theorem coeFn_kernelL (hp : 1 < p) (hp' : p < ⊤) (hδ : 0 < δ) (hK : IsAdaptedKernelFamily μ δ K)
    (n : Fin d → ℤ) (f : LpSpace d p) :
    kernelL p K n f =ᵐ[volume] tensorKernelOperator K n f :=
  coeFn_tensorL hp hp' (fun j => hK.isSchurKernel hδ (n j)) f

omit [Fact (1 ≤ p)] [Fact (1 ≤ p')] in
private theorem coeFn_finset_sum {ι : Type*} (s : Finset ι) (F : ι → LpSpace d p) :
    ⇑(∑ i ∈ s, F i) =ᵐ[volume] ∑ i ∈ s, ⇑(F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℂ p (volume : Measure (Fin d → ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [ih] with x hx
    simp only [Pi.add_apply, hx]

/-- `bandL` agrees almost everywhere with the frozen `bandOperator` (tex:493-497). -/
theorem coeFn_bandL (hp : 1 < p) (hp' : p < ⊤) (hδ : 0 < δ) (hK : IsAdaptedKernelFamily μ δ K)
    (ν : ℕ) (n : Fin d → ℤ) (f : LpSpace d p) :
    bandL p K ν n f =ᵐ[volume] bandOperator K ν n f := by
  unfold bandL
  rw [sum_apply]
  refine (coeFn_finset_sum _ _).trans ?_
  have : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ i ∈ Fintype.piFinset
      fun _ : Fin d => Finset.Icc (-(ν : ℤ)) ν, kernelL p K (n + i) f x =
        tensorKernelOperator K (n + i) f x :=
    (Filter.eventually_all_finset _).mpr fun i _ => coeFn_kernelL hp hp' hδ hK (n + i) f
  filter_upwards [this] with x hx
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl hx

/-- The adjoint of `𝒰^±_𝐧` for the pairing `∫ f g` is the band operator of the transposed
family (tex:493-497). -/
theorem integral_bandL_mul [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    (hδ : 0 < δ) (hK : IsAdaptedKernelFamily μ δ K) (ν : ℕ) (n : Fin d → ℤ) (f : LpSpace d p)
    (g : LpSpace d p') :
    ∫ x, bandL p K ν n f x * g x = ∫ x, f x * bandL p' (fun n x y => K n y x) ν n g x := by
  unfold bandL
  generalize Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(ν : ℤ)) ν) = s
  have e1 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      (∑ i ∈ s, kernelL p K (n + i)) f x * g x = ∑ i ∈ s, kernelL p K (n + i) f x * g x := by
    have := coeFn_finset_sum s fun i => kernelL p K (n + i) f
    rw [sum_apply]
    filter_upwards [this] with x hx
    simp only [hx, Finset.sum_apply, Finset.sum_mul]
  have e2 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      f x * (∑ i ∈ s, kernelL p' (fun n x y => K n y x) (n + i)) g x =
        ∑ i ∈ s, f x * kernelL p' (fun n x y => K n y x) (n + i) g x := by
    have := coeFn_finset_sum s fun i => kernelL p' (fun n x y => K n y x) (n + i) g
    rw [sum_apply]
    filter_upwards [this] with x hx
    simp only [hx, Finset.sum_apply, Finset.mul_sum]
  rw [integral_congr_ae e1, integral_congr_ae e2, integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_tensorL_mul hp hp' (fun j => hK.isSchurKernel hδ ((n + i) j)) f g
  · intro i _
    exact (Lp.memLp f).integrable_mul
      (Lp.memLp (kernelL p' (fun n x y => K n y x) (n + i) g))
  · intro i _
    exact (Lp.memLp (kernelL p K (n + i) f)).integrable_mul (Lp.memLp g)

/-- `ΔH_𝐧 ∘ 𝒰_{𝐧+𝐡}` has the product of the transition kernels `K_{h_j,n_j}` (tex:301-309,
472-477). -/
theorem haarL_kernelL (hp : 1 < p) (hp' : p < ⊤) (hδ : 0 < δ) (hK : IsAdaptedKernelFamily μ δ K)
    (h n : Fin d → ℤ) (f : LpSpace d p) :
    haarL p n (kernelL p K (n + h) f) =
      tensorL p (fun j => transitionKernel K (h j) (n j)) f := by
  unfold haarL kernelL
  rw [tensorL_comp hp hp' (fun j => isSchurKernel_haarKernel _)
    (fun j => hK.isSchurKernel hδ ((n + h) j))]
  have e : (fun j => kernelComp (haarKernel (n j)) (K ((n + h) j))) =
      fun j => transitionKernel K (h j) (n j) := by
    funext j x t
    exact kernelComp_haarKernel_left hδ hK (h j) (n j) x t
  rw [e]

/-- `𝒰_{𝐧+𝐡} ∘ ΔH_𝐧` has the product of the transposed transition kernels (tex:301-309,
472-477). -/
theorem kernelL_haarL (hp : 1 < p) (hp' : p < ⊤) (hδ : 0 < δ) (hK : IsAdaptedKernelFamily μ δ K)
    (h n : Fin d → ℤ) (f : LpSpace d p) :
    kernelL p K (n + h) (haarL p n f) =
      tensorL p (fun j x t => transitionKernel (fun n x y => K n y x) (h j) (n j) t x) f := by
  unfold haarL kernelL
  rw [tensorL_comp hp hp' (fun j => hK.isSchurKernel hδ ((n + h) j))
    (fun j => isSchurKernel_haarKernel _)]
  have e : (fun j => kernelComp (K ((n + h) j)) (haarKernel (n j))) =
      fun j x t => transitionKernel (fun n x y => K n y x) (h j) (n j) t x := by
    funext j x t
    exact kernelComp_haarKernel_right hδ hK (h j) (n j) x t
  rw [e]

/-- The transition kernels are of Schur class. -/
theorem isSchurKernel_transitionKernel (hδ : 0 < δ) (hK : IsAdaptedKernelFamily μ δ K) (h n : ℤ) :
    IsSchurKernel (transitionKernel K h n) := by
  have : transitionKernel K h n = kernelComp (haarKernel n) (K (n + h)) := by
    funext x t
    exact (kernelComp_haarKernel_left hδ hK h n x t).symm
  rw [this]
  exact (isSchurKernel_haarKernel n).kernelComp (hK.isSchurKernel hδ _)

end HaarL


end FourierHaarMultipliers
