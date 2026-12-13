-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TensorHaarKernel
public import FourierHaarMultipliers.Frozen.SquareFunction
public import FourierHaarMultipliers.Frozen.KernelOperator

import FourierHaarMultipliers.LpSquareFunction
import FourierHaarMultipliers.LpSums
import FourierHaarMultipliers.TensorVectorBound
import FourierHaarMultipliers.HaarBlockEstimates
import FourierHaarMultipliers.Frozen.HaarResolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Square function bounds for the kernel operators `𝒰_𝐧`

Proof of Corollary `C-smooth` (tex:646-657), blueprint section 7
(`docs/BLUEPRINT-PHASE3-RD-2026-12-12.md`):
* `eLpNorm_squareFunction_tensorKernelOperator_le`: `‖(∑_𝐧 |𝒰_𝐧 f|²)^{1/2}‖_p ≤ C‖f‖_p` for
  `1 < p < ∞`, from `𝒰_𝐧 f = ∑_𝐡 𝒰_𝐧 ΔH_{𝐧-𝐡} f`, the `2^{-c|𝐡|}` decay of the transposed
  transition kernels (`TensorVectorBound`) and Minkowski's inequality in `L^p(ℓ²)`;
* `bandL_kernelL_of_forall`: the one-dimensional hypothesis K5) (tex:646-657) passes to `ℝ^d`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- An integrable function with zero integral over every rational interval vanishes a.e. -/
private lemma ae_zero_of_Ioc_rat (g : ℝ → ℂ) (hg : Integrable g)
    (h : ∀ q r : ℚ, ∫ z in Ioc (q : ℝ) r, g z = 0) : g =ᵐ[volume] 0 := by
  have hIic : ∀ q : ℚ, ∫ z in Iic (q : ℝ), g z = 0 := by
    intro q
    have hU : (⋃ n : ℕ, Ioc ((q : ℝ) - n) q) = Iic (q : ℝ) := by
      ext z
      simp only [mem_iUnion, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨n, -, h2⟩; exact h2
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_gt ((q : ℝ) - z)
        exact ⟨n, by linarith, hz⟩
    have hT := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
      (s := fun n : ℕ => Ioc ((q : ℝ) - n) q) (fun n => measurableSet_Ioc)
      (fun a b hab => Ioc_subset_Ioc_left (by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith)) (by rw [hU]; exact hg.integrableOn)
    rw [hU] at hT
    have h0 : (fun n : ℕ => ∫ z in Ioc ((q : ℝ) - n) q, g z) = fun _ => 0 := by
      funext n
      have := h (q - n) q
      push_cast at this
      exact this
    rw [h0] at hT
    exact tendsto_nhds_unique hT tendsto_const_nhds
  have hall : ∫ z, g z = 0 := by
    have hU : (⋃ n : ℕ, Iic (((n : ℚ) : ℝ))) = univ := by
      ext z
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt z
      exact ⟨n, by push_cast; exact hn.le⟩
    have hT := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
      (s := fun n : ℕ => Iic (((n : ℚ) : ℝ))) (fun n => measurableSet_Iic)
      (fun a b hab => Iic_subset_Iic.2 (by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        push_cast; exact this)) (by rw [hU]; exact hg.integrableOn)
    rw [hU, setIntegral_univ] at hT
    have h0 : (fun n : ℕ => ∫ z in Iic (((n : ℚ) : ℝ)), g z) = fun _ => 0 := by
      funext n; exact hIic n
    rw [h0] at hT
    exact tendsto_nhds_unique hT tendsto_const_nhds
  have hdyn : ∀ s, MeasurableSet s → ∫ z in s, g z = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => ∫ z in s, g z = 0)
      (s := ⋃ a : ℚ, {Iic (a : ℝ)}) ?_ Real.isPiSystem_Iic_rat ?_ ?_ ?_ ?_ s hs
    · exact BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat
    · simp
    · intro t ht
      simp only [mem_iUnion, mem_singleton_iff] at ht
      obtain ⟨q, rfl⟩ := ht
      exact hIic q
    · intro t htm ht
      have := integral_add_compl htm hg
      rw [ht, hall] at this
      simpa using this
    · intro f hd hm hf
      rw [integral_iUnion hm hd hg.integrableOn]
      simp [hf]
  exact ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => hg.integrableOn) (fun s hs _ => hdyn s hs)

private lemma integral_mul_indicator_one (f : ℝ → ℂ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ z, f z * s.indicator (fun _ => (1 : ℂ)) z = ∫ z in s, f z := by
  rw [← integral_indicator hs]
  congr 1
  funext z
  by_cases hz : z ∈ s <;> simp [Set.indicator, hz]

private lemma ae_ae_eq_of_Ioc (Φ k : ℝ → ℝ → ℂ) (hΦ : ∀ x, Integrable (Φ x))
    (hk : ∀ x, Integrable (k x))
    (h : ∀ q r : ℚ, ∀ᵐ x : ℝ, ∫ z, Φ x z * (Set.Ioc (q : ℝ) r).indicator (fun _ => (1 : ℂ)) z =
      ∫ z, k x z * (Set.Ioc (q : ℝ) r).indicator (fun _ => (1 : ℂ)) z) :
    ∀ᵐ x : ℝ, ∀ᵐ z : ℝ, Φ x z = k x z := by
  have hall := ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun r : ℚ => h q r
  filter_upwards [hall] with x hx
  have h0 := ae_zero_of_Ioc_rat (fun z => Φ x z - k x z) ((hΦ x).sub (hk x)) (by
    intro q r
    have := hx q r
    rw [integral_mul_indicator_one _ measurableSet_Ioc,
      integral_mul_indicator_one _ measurableSet_Ioc] at this
    rw [integral_sub ((hΦ x).integrableOn) ((hk x).integrableOn), this, sub_self])
  filter_upwards [h0] with z hz
  exact sub_eq_zero.1 hz

section Schur

variable {k l : ℝ → ℝ → ℂ}

private lemma measurable_slice_of_schur (hk : IsSchurKernel k) (x : ℝ) : Measurable (k x) :=
  hk.measurable.comp (measurable_prodMk_left (x := x))

private lemma integrable_slice_of_schur (hk : IsSchurKernel k) (x : ℝ) : Integrable (k x) := by
  obtain ⟨a, ha, hrow, -⟩ := hk.exists_bound
  refine ⟨(measurable_slice_of_schur hk x).aestronglyMeasurable, ?_⟩
  exact lt_of_le_of_lt (hrow x) (lt_top_iff_ne_top.2 ha)

private lemma integrable_prod_of_schur (hk : IsSchurKernel k) (hl : IsSchurKernel l) (x : ℝ) :
    Integrable (fun q : ℝ × ℝ => k x q.1 * l q.1 q.2) (volume.prod volume) := by
  obtain ⟨a, ha, hrow, -⟩ := hk.exists_bound
  obtain ⟨b, hb, hrow', -⟩ := hl.exists_bound
  have hm : Measurable fun q : ℝ × ℝ => k x q.1 * l q.1 q.2 :=
    ((measurable_slice_of_schur hk x).comp measurable_fst).mul hl.measurable
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  have : ∀ y, ∫⁻ z, ‖k x y * l y z‖ₑ ≤ ‖k x y‖ₑ * b := by
    intro y
    simp only [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact mul_le_mul_right (hrow' y) _
  calc ∫⁻ y, ∫⁻ z, ‖k x y * l y z‖ₑ ≤ ∫⁻ y, ‖k x y‖ₑ * b := lintegral_mono this
    _ = (∫⁻ y, ‖k x y‖ₑ) * b := lintegral_mul_const' _ _ hb
    _ ≤ a * b := mul_le_mul_left (hrow x) _
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ha) (lt_top_iff_ne_top.2 hb)

private lemma integrable_kernelComp_of_schur (hk : IsSchurKernel k) (hl : IsSchurKernel l) (x : ℝ) :
    Integrable (kernelComp k l x) :=
  (integrable_prod_of_schur hk hl x).integral_prod_right

end Schur

section Fubini

variable {k l : ℝ → ℝ → ℂ}

private lemma integrable_prod_ind (hk : IsSchurKernel k) (hl : IsSchurKernel l) (x : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    Integrable (fun q : ℝ × ℝ => k x q.1 * (l q.1 q.2 * s.indicator (fun _ => (1 : ℂ)) q.2))
      (volume.prod volume) := by
  have h1 := (integrable_prod_of_schur hk hl x).mul_bdd (c := 1)
    (g := fun q : ℝ × ℝ => s.indicator (fun _ => (1 : ℂ)) q.2)
    ((measurable_const.indicator hs).comp measurable_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      by_cases hq : q.2 ∈ s <;> simp [Set.indicator, hq])
  refine h1.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [mul_assoc]

private lemma integral_kernel_mul_integral (hk : IsSchurKernel k) (hl : IsSchurKernel l) (x : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ y, k x y * ∫ z, l y z * s.indicator (fun _ => (1 : ℂ)) z =
      ∫ z, kernelComp k l x z * s.indicator (fun _ => (1 : ℂ)) z := by
  have hint := integrable_prod_ind hk hl x hs
  calc ∫ y, k x y * ∫ z, l y z * s.indicator (fun _ => (1 : ℂ)) z
      = ∫ y, ∫ z, k x y * (l y z * s.indicator (fun _ => (1 : ℂ)) z) := by
        congr 1; funext y; rw [integral_const_mul]
    _ = ∫ z, ∫ y, k x y * (l y z * s.indicator (fun _ => (1 : ℂ)) z) :=
        integral_integral_swap (f := fun y z => k x y * (l y z * s.indicator (fun _ => (1 : ℂ)) z))
          hint
    _ = ∫ z, kernelComp k l x z * s.indicator (fun _ => (1 : ℂ)) z := by
        congr 1; funext z
        rw [kernelComp, ← integral_mul_const]
        congr 1; funext y; ring

private lemma integrable_kernel_mul_integral (hk : IsSchurKernel k) (hl : IsSchurKernel l) (x : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable fun y => k x y * ∫ z, l y z * s.indicator (fun _ => (1 : ℂ)) z := by
  have := (integrable_prod_ind hk hl x hs).integral_prod_left
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul]

private lemma integrable_kernelComp_mul (hk : IsSchurKernel k) (hl : IsSchurKernel l) (x : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable fun z => kernelComp k l x z * s.indicator (fun _ => (1 : ℂ)) z := by
  refine (integrable_kernelComp_of_schur hk hl x).mul_bdd (c := 1)
    (g := fun z => s.indicator (fun _ => (1 : ℂ)) z)
    ((measurable_const.indicator hs).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ s <;> simp [Set.indicator, hz]

end Fubini

section OneVariable

variable {K : ℤ → ℝ → ℝ → ℂ}

private lemma ae_ae_sum_kernelComp_left (hS : ∀ m, IsSchurKernel (K m)) (ν : ℕ) (n : ℤ)
    (h : ∀ q r : ℚ, kernelOperator K n (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν,
        kernelOperator K (n + i) ((Set.Ioc (q : ℝ) r).indicator (fun _ => (1 : ℂ))) x)
        =ᵐ[volume] kernelOperator K n ((Set.Ioc (q : ℝ) r).indicator (fun _ => (1 : ℂ)))) :
    ∀ᵐ x : ℝ, ∀ᵐ z : ℝ,
      ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelComp (K n) (K (n + i)) x z = K n x z := by
  refine ae_ae_eq_of_Ioc _ _ (fun x => ?_) (fun x => integrable_slice_of_schur (hS n) x)
    (fun q r => ?_)
  · exact integrable_finsetSum _ fun i _ => integrable_kernelComp_of_schur (hS n) (hS (n + i)) x
  · filter_upwards [h q r] with x hx
    have hs : MeasurableSet (Set.Ioc (q : ℝ) r) := measurableSet_Ioc
    simp only [kernelOperator] at hx
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ =>
      integrable_kernelComp_mul (hS n) (hS (n + i)) x hs]
    simp only [Finset.mul_sum] at hx
    rw [integral_finsetSum _ fun i _ =>
      integrable_kernel_mul_integral (hS n) (hS (n + i)) x hs] at hx
    simp only [← integral_kernel_mul_integral (hS n) (hS _) x hs]
    exact hx

private lemma ae_ae_sum_kernelComp_right (hS : ∀ m, IsSchurKernel (K m)) (ν : ℕ) (n : ℤ)
    (h : ∀ q r : ℚ, (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν,
        kernelOperator K (n + i) (kernelOperator K n ((Set.Ioc (q : ℝ) r).indicator
          (fun _ => (1 : ℂ)))) x)
        =ᵐ[volume] kernelOperator K n ((Set.Ioc (q : ℝ) r).indicator (fun _ => (1 : ℂ)))) :
    ∀ᵐ x : ℝ, ∀ᵐ z : ℝ,
      ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelComp (K (n + i)) (K n) x z = K n x z := by
  refine ae_ae_eq_of_Ioc _ _ (fun x => ?_) (fun x => integrable_slice_of_schur (hS n) x)
    (fun q r => ?_)
  · exact integrable_finsetSum _ fun i _ => integrable_kernelComp_of_schur (hS (n + i)) (hS n) x
  · filter_upwards [h q r] with x hx
    have hs : MeasurableSet (Set.Ioc (q : ℝ) r) := measurableSet_Ioc
    simp only [kernelOperator] at hx
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ =>
      integrable_kernelComp_mul (hS (n + i)) (hS n) x hs]
    simp only [← integral_kernel_mul_integral (hS (n + _)) (hS n) x hs]
    exact hx

end OneVariable

section KeyBound

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}

/-- The extended norm of a product kernel is the product of the extended norms. -/
private lemma eNorm_prod_eq {d : ℕ} (a : Fin d → ℂ) : ‖∏ j, a j‖ₑ = ∏ j, ‖a j‖ₑ := by
  simp only [← ofReal_norm, norm_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _]

/-- Pointwise bound for `𝒰_{𝐦+𝐡} ΔH_𝐦 f`. -/
private lemma ae_enorm_kernelL_haarL_le (hp : 1 < p) (hp' : p < ⊤) (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) (h m : Fin d → ℤ) (F : LpSpace d p) :
    ∀ᵐ x, ‖kernelL p K (m + h) (haarL p m F) x‖ₑ ≤
      ∫⁻ t, (∏ j, ‖transitionKernel (fun n x y => K n y x) (h j) (m j) (t j) (x j)‖ₑ) *
        ‖haarL p m F t‖ₑ := by
  have hKT := hK.transpose
  have hSch : ∀ j, IsSchurKernel
      (fun x t => transitionKernel (fun n x y => K n y x) (h j) (m j) t x) := fun j =>
    (isSchurKernel_transitionKernel hδ hKT (h j) (m j)).transpose
  have e1 : kernelL p K (m + h) (haarL p m F) =
      tensorL p (fun j x t => transitionKernel (fun n x y => K n y x) (h j) (m j) t x)
        (haarL p m F) := by
    have := kernelL_haarL hp hp' hδ hK h m (haarL p m F)
    rw [haarL_haarL hp hp'] at this
    simpa only [↓reduceIte] using this
  rw [e1]
  filter_upwards [coeFn_tensorL hp hp' hSch (haarL p m F)] with x hx
  rw [hx]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  congr 1
  funext t
  rw [eNorm_mul, eNorm_prod_eq]

end KeyBound

section KeyBound2

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}

/-- Exponent algebra for the `p`-th root of the decay factor. -/
private lemma rpow_root_mul {q : ℝ} (hq : 0 < q) (C : ℝ≥0∞) (e s : ℝ) (X : ℝ≥0∞) :
    (C ^ (1 / q) * (2 : ℝ≥0∞) ^ (-(e / q) * s) * X) ^ q =
      C * (2 : ℝ≥0∞) ^ (-e * s) * X ^ q := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have h1 : 1 / q * q = 1 := by field_simp
  have h2 : -(e / q) * s * q = -e * s := by field_simp
  rw [h1, h2, ENNReal.rpow_one]

end KeyBound2

section KeyBound3

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}

/-- For fixed `𝐡`, the square function of `𝐦 ↦ 𝒰_{𝐦+𝐡} ΔH_𝐦 f` decays like `2^{-c|𝐡|}`. -/
private lemma eLpNorm_sq_kernelL_haarL_le (hp : 1 < p) (hp' : p < ⊤) (hδ : 0 < δ)
    (hK : IsAdaptedKernelFamily μ δ K) {c : ℝ} {CT CY : ℝ≥0∞}
    (hTT : ∀ (E : Finset (Fin d → ℤ)) (h : Fin d → ℤ) (φ : (Fin d → ℤ) → (Fin d → ℝ) → ℝ≥0∞),
      (∀ n, Measurable (φ n)) →
      ∫⁻ t : Fin d → ℝ, (∑ n ∈ E,
          (∫⁻ x, (∏ j, ‖transitionKernel (fun n x y => K n y x) (h j) (n j) (x j) (t j)‖ₑ) *
            φ n x) ^ (2 : ℝ)) ^ (p.toReal / 2) ≤
        CT * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) *
          ∫⁻ x, (∑ n ∈ E, φ n x ^ (2 : ℝ)) ^ (p.toReal / 2))
    (hY : ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => haarL p n f) p volume ≤ CY * eLpNorm f p volume)
    (h : Fin d → ℤ) (F : LpSpace d p) :
    eLpNorm (squareFunction fun m => kernelL p K (m + h) (haarL p m F)) p volume ≤
      CT ^ (1 / p.toReal) * (2 : ℝ≥0∞) ^ (-(c / p.toReal) * ∑ j, |((h j : ℤ) : ℝ)|) *
        (CY * eLpNorm F p volume) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp'.ne
  have hpq : 1 ≤ p := hp.le
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => kernelL p K (n + h) (haarL p n F) x) volume :=
    fun n => (Lp.stronglyMeasurable _).aestronglyMeasurable
  have hmeasH : ∀ n, AEStronglyMeasurable (fun x => haarL p n F x) volume :=
    fun n => (Lp.stronglyMeasurable _).aestronglyMeasurable
  refine eLpNorm_squareFunction_le_of_finset hpq hp' hmeas fun E => ?_
  rw [rpow_root_mul hq]
  set φ : (Fin d → ℤ) → (Fin d → ℝ) → ℝ≥0∞ := fun n x => ‖haarL p n F x‖ₑ with hφ
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    (Lp.stronglyMeasurable (haarL p n F)).measurable.eNorm
  have hae : ∀ᵐ x, ∀ n : Fin d → ℤ, ‖kernelL p K (n + h) (haarL p n F) x‖ₑ ≤
      ∫⁻ t, (∏ j, ‖transitionKernel (fun n x y => K n y x) (h j) (n j) (t j) (x j)‖ₑ) *
        φ n t :=
    ae_all_iff.2 fun n => ae_enorm_kernelL_haarL_le hp hp' hδ hK h n F
  calc ∫⁻ x, (∑ n ∈ E, ‖kernelL p K (n + h) (haarL p n F) x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2)
      ≤ ∫⁻ x : Fin d → ℝ, (∑ n ∈ E, (∫⁻ t, (∏ j, ‖transitionKernel (fun n x y => K n y x) (h j)
            (n j) (t j) (x j)‖ₑ) * φ n t) ^ (2 : ℝ)) ^ (p.toReal / 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        gcongr with n hn
        exact hx n
    _ ≤ CT * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) *
          ∫⁻ x, (∑ n ∈ E, φ n x ^ (2 : ℝ)) ^ (p.toReal / 2) := hTT E h φ hφm
    _ ≤ CT * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) * (CY * eLpNorm F p volume) ^ p.toReal := by
        refine mul_le_mul_right (le_of_eq_of_le (lintegral_finset_sq_eq hpq hp' hmeasH E) ?_) _
        refine le_trans (ENNReal.rpow_le_rpow
          (eLpNorm_squareFunction_mono p (fun n => ?_) (fun n => ?_)) hq.le)
          (ENNReal.rpow_le_rpow (hY F) hq.le)
        · split_ifs
          · exact hmeasH n
          · exact aestronglyMeasurable_zero
        · exact Filter.Eventually.of_forall fun x => by split_ifs <;> simp

end KeyBound3

/-- `𝒰_𝐧` has square function bounded on `L^p(ℝ^d)`, `1 < p < ∞` (tex:646-657, the bound
`square_le` of `IsSubordinate`). The proof follows `𝒰_𝐧 f = ∑_𝐡 𝒰_𝐧 ΔH_{𝐧-𝐡} f`, the
`2^{-c|𝐡|}` decay of the transition kernels, and Minkowski's inequality in `L^p(ℓ²)`. -/
theorem eLpNorm_squareFunction_tensorKernelOperator_le (d : ℕ) {μ δ : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hμ : 0 < μ) (hδ : 0 < δ) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        eLpNorm (squareFunction fun n => tensorKernelOperator K n f) p volume ≤
          C * eLpNorm f p volume := by
  have hq : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hp'.ne hp
    simpa only [ENNReal.toReal_one] using this
  have hq0 : 0 < p.toReal := lt_trans zero_lt_one hq
  obtain ⟨c, hc, hT⟩ := lintegral_sum_sq_tensorTransition_transpose_le hδ hq
  obtain ⟨CT, hCT, hTT⟩ := hT d μ hμ
  obtain ⟨CY, hCY, hY⟩ := eLpNorm_squareFunction_haarL_le d hp hp'
  have hSg := tsum_two_rpow_neg_abs_ne_top d (div_pos hc hq0)
  set Sg : ℝ≥0∞ := ∑' h : Fin d → ℤ, (2 : ℝ≥0∞) ^ (-(c / p.toReal) * ∑ j, |((h j : ℤ) : ℝ)|)
    with hSgdef
  have hCc : CT ^ (1 / p.toReal) * CY * Sg ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hCT)
      hCY) hSg
  refine ⟨(CT ^ (1 / p.toReal) * CY * Sg).toNNReal, fun K hK f hf => ?_⟩
  set F : LpSpace d p := hf.toLp f with hFdef
  have hFf : (F : (Fin d → ℝ) → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  have hnorm : eLpNorm (F : (Fin d → ℝ) → ℂ) p volume = eLpNorm f p volume :=
    eLpNorm_congr_ae hFf
  have hae_eq : ∀ n, (kernelL p K n F : (Fin d → ℝ) → ℂ) =ᵐ[volume] tensorKernelOperator K n f :=
    fun n => (coeFn_kernelL hp hp' hδ hK n F).trans
      (Filter.EventuallyEq.of_eq (tensorIntegral_congr_ae (fun j => K (n j)) hFf))
  have hmeasG : ∀ n, AEStronglyMeasurable (fun x => kernelL p K n F x) volume :=
    fun n => (Lp.stronglyMeasurable _).aestronglyMeasurable
  have hmeasT : ∀ n, AEStronglyMeasurable (tensorKernelOperator K n f) volume :=
    fun n => (hmeasG n).congr (hae_eq n)
  -- step 1: pass from `tensorKernelOperator` to `kernelL`
  refine le_trans (eLpNorm_squareFunction_mono p hmeasT
    (G := fun n => kernelL p K n F) fun n => ?_) ?_
  · filter_upwards [hae_eq n] with x hx
    rw [← hx]
  -- step 2: Minkowski over `𝐡`
  set H : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℝ) → ℂ :=
    fun h m => kernelL p K (m + h) (haarL p m F) with hHdef
  have hmeasH : ∀ h n, AEStronglyMeasurable (fun x => H h n x) volume :=
    fun h n => (Lp.stronglyMeasurable _).aestronglyMeasurable
  have hsum : ∀ n, HasSum (fun m => kernelL p K n (haarL p m F)) (kernelL p K n F) := by
    intro n
    have h1 := (FourierHaarMultipliers.hasSum_haarBlock d hp hp' F).2.1
    simp only [haarBlock_eq_haarL hp hp'] at h1
    exact h1.mapL (kernelL p K n)
  have hMink := eLpNorm_squareFunction_le_tsum (p := p) (ι := Fin d → ℤ) hp.le
    (F := fun n => kernelL p K n F) (G := fun h n => H h (n + -h)) hmeasG
    (fun h n => hmeasH h (n + -h)) (fun n => by
      filter_upwards [enorm_le_tsum_of_hasSum (hsum n)] with x hx
      refine hx.trans (le_of_eq ?_)
      let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := (Equiv.neg _).trans (Equiv.addLeft n)
      rw [← e.tsum_eq]
      refine tsum_congr fun h => ?_
      simp only [hHdef, e, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft,
        neg_add_cancel_right])
  refine le_trans hMink ?_
  have hterm : ∀ h : Fin d → ℤ, eLpNorm (squareFunction fun n => H h (n + -h)) p volume ≤
      (2 : ℝ≥0∞) ^ (-(c / p.toReal) * ∑ j, |((h j : ℤ) : ℝ)|) *
        (CT ^ (1 / p.toReal) * (CY * eLpNorm f p volume)) := by
    intro h
    rw [squareFunction_comp_add (H h) (-h)]
    refine le_trans (eLpNorm_sq_kernelL_haarL_le hp hp' hδ hK
      (fun E h φ hφ => hTT (fun n x y => K n y x) hK.transpose E h φ hφ) hY h F) ?_
    rw [hnorm]
    exact le_of_eq (by ring)
  calc ∑' h, eLpNorm (squareFunction fun n => H h (n + -h)) p volume
      ≤ ∑' h : Fin d → ℤ, (2 : ℝ≥0∞) ^ (-(c / p.toReal) * ∑ j, |((h j : ℤ) : ℝ)|) *
          (CT ^ (1 / p.toReal) * (CY * eLpNorm f p volume)) := tsum_le_tsum hterm
    _ = (CT ^ (1 / p.toReal) * CY * Sg).toNNReal * eLpNorm f p volume := by
        rw [ENNReal.tsum_mul_right, ENNReal.coe_toNNReal hCc]
        ring

/-- The one-dimensional hypothesis K5) passes to `ℝ^d`. -/
theorem bandL_kernelL_of_forall {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hδ : 0 < δ) (hp : 1 < p) (hp' : p < ⊤) (hK : IsAdaptedKernelFamily μ δ K) (ν : ℕ)
    (h : ∀ n (f : ℝ → ℂ), MemLp f p volume →
      kernelOperator K n (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelOperator K (n + i) f x)
          =ᵐ[volume] kernelOperator K n f ∧
      (fun x => ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν, kernelOperator K (n + i) (kernelOperator K n f) x)
          =ᵐ[volume] kernelOperator K n f) (n : Fin d → ℤ) (f : LpSpace d p) :
    bandL p K ν n (kernelL p K n f) = kernelL p K n f ∧
      kernelL p K n (bandL p K ν n f) = kernelL p K n f := by
  have hS : ∀ m, IsSchurKernel (K m) := fun m => hK.isSchurKernel hδ m
  have hmem : ∀ q r : ℚ,
      MemLp ((Set.Ioc (q : ℝ) r).indicator fun _ => (1 : ℂ)) p volume := fun q r =>
    memLp_indicator_const p measurableSet_Ioc.nullMeasurableSet 1 (Or.inr (by simp))
  have hL : ∀ j, ∀ᵐ x : ℝ, ∀ᵐ z : ℝ, ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν,
      kernelComp (K (n j)) (K (n j + i)) x z = K (n j) x z := fun j =>
    ae_ae_sum_kernelComp_left hS ν (n j) fun q r => (h (n j) _ (hmem q r)).1
  have hR : ∀ j, ∀ᵐ x : ℝ, ∀ᵐ z : ℝ, ∑ i ∈ Finset.Icc (-(ν : ℤ)) ν,
      kernelComp (K (n j + i)) (K (n j)) x z = K (n j) x z := fun j =>
    ae_ae_sum_kernelComp_right hS ν (n j) fun q r => (h (n j) _ (hmem q r)).2
  constructor
  · have e1 : bandL p K ν n (kernelL p K n f) = tensorL p
        (fun j x y => ∑ a ∈ Finset.Icc (-(ν : ℤ)) ν, kernelComp (K (n j + a)) (K (n j)) x y) f := by
      rw [← sum_piFinset_tensorL (d := d) (p := p) hp hp'
        (k := fun j a => kernelComp (K (n j + a)) (K (n j)))
        (fun j a => IsSchurKernel.kernelComp (hS _) (hS _))]
      simp only [bandL, kernelL, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact tensorL_comp hp hp' (fun j => hS _) (fun j => hS _) f
    rw [e1]
    exact congrArg (fun T => T f) (tensorL_congr hp hp' (fun j => IsSchurKernel.sum _ fun a _ =>
        IsSchurKernel.kernelComp (hS _) (hS _)) (fun j => hS _) hR)
  · have e1 : kernelL p K n (bandL p K ν n f) = tensorL p
        (fun j x y => ∑ a ∈ Finset.Icc (-(ν : ℤ)) ν, kernelComp (K (n j)) (K (n j + a)) x y) f := by
      rw [← sum_piFinset_tensorL (d := d) (p := p) hp hp'
        (k := fun j a => kernelComp (K (n j)) (K (n j + a)))
        (fun j a => IsSchurKernel.kernelComp (hS _) (hS _))]
      simp only [bandL, kernelL, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact tensorL_comp hp hp' (fun j => hS _) (fun j => hS _) f
    rw [e1]
    exact congrArg (fun T => T f) (tensorL_congr hp hp' (fun j => IsSchurKernel.sum _ fun a _ =>
        IsSchurKernel.kernelComp (hS _) (hS _)) (fun j => hS _) hL)

end FourierHaarMultipliers
