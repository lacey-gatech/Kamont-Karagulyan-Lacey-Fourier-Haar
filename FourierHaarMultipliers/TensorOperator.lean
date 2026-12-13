-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.LpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import FourierHaarMultipliers.StrongMaximalFunctionAPI
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Operators with product kernels on `L^p(ℝ^d)`

Support for Phase 3 (the `ℝ^d` part, `docs/BLUEPRINT-PHASE3-RD-2026-12-12.md`, section 1; the
setting is the space `L^p(ℝ^d)` of tex:498-499). The source states none of this: it is the kernel
calculus used silently there. Every operator is `f ↦ ∫ ∏ⱼ kⱼ(xⱼ, yⱼ) f(y) dy` with one-variable
kernels of Schur class (`IsSchurKernel`).

* `memLp_tensorIntegral`, `tensorL`, `coeFn_tensorL`: Schur's test on the product kernel, and the
  bounded operator on `L^p`, `1 < p < ∞`;
* `tensorL_comp`, `integral_tensorL_mul`, `sum_piFinset_tensorL`, `tensorL_congr`: composition,
  adjoint, sums over boxes of index tuples, and independence of null sets (Fubini, once);
* `foldr_update_ae_eq_tensorIntegral`: operators acting in the separate variables compose to the
  product-kernel operator (induction on the dimension).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

/-- One-variable kernels with bounded row and column integrals (Schur class). -/
structure IsSchurKernel (k : ℝ → ℝ → ℂ) : Prop where
  measurable : Measurable (Function.uncurry k)
  exists_bound : ∃ a : ℝ≥0∞, a ≠ ⊤ ∧ (∀ x, ∫⁻ y, ‖k x y‖ₑ ≤ a) ∧ ∀ y, ∫⁻ x, ‖k x y‖ₑ ≤ a

/-- The kernel of the composition of two one-variable integral operators. -/
noncomputable def kernelComp (k l : ℝ → ℝ → ℂ) (x z : ℝ) : ℂ := ∫ y, k x y * l y z

/-- The integral operator on `ℝ^d` whose kernel is the product of one-variable kernels. -/
noncomputable def tensorIntegral (k : Fin d → ℝ → ℝ → ℂ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∫ y, (∏ j, k j (x j) (y j)) * f y

/-- The transpose of a Schur kernel is a Schur kernel (rows and columns swap). -/
theorem IsSchurKernel.transpose {k : ℝ → ℝ → ℂ} (hk : IsSchurKernel k) :
    IsSchurKernel fun x y => k y x := by
  obtain ⟨a, ha, hr, hc⟩ := hk.exists_bound
  exact ⟨hk.measurable.comp measurable_swap, a, ha, hc, hr⟩

/-- The composition of two Schur kernels is a Schur kernel (Tonelli). -/
theorem IsSchurKernel.kernelComp {k l : ℝ → ℝ → ℂ} (hk : IsSchurKernel k) (hl : IsSchurKernel l) :
    IsSchurKernel (kernelComp k l) := by
  obtain ⟨a, ha, hkr, hkc⟩ := hk.exists_bound
  obtain ⟨b, hb, hlr, hlc⟩ := hl.exists_bound
  have hkm := hk.measurable
  have hlm := hl.measurable
  have hmeas : Measurable (Function.uncurry (FourierHaarMultipliers.kernelComp k l)) := by
    have h : Measurable fun q : (ℝ × ℝ) × ℝ => k q.1.1 q.2 * l q.2 q.1.2 :=
      (hkm.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)).mul
        (hlm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (StronglyMeasurable.integral_prod_right' (ν := volume) h.stronglyMeasurable).measurable
  refine ⟨hmeas, a * b, ENNReal.mul_ne_top ha hb, fun x => ?_, fun z => ?_⟩
  · calc ∫⁻ z, ‖FourierHaarMultipliers.kernelComp k l x z‖ₑ
        ≤ ∫⁻ z, ∫⁻ y, ‖k x y‖ₑ * ‖l y z‖ₑ := by
          refine lintegral_mono fun z => ?_
          refine eNorm_integral_le_lintegral_eNorm _ |>.trans ?_
          simp only [eNorm_mul, le_refl]
      _ = ∫⁻ y, ∫⁻ z, ‖k x y‖ₑ * ‖l y z‖ₑ := by
          refine lintegral_lintegral_swap ?_
          have : Measurable fun p : ℝ × ℝ => ‖k x p.2‖ₑ * ‖l p.2 p.1‖ₑ :=
            (hkm.comp (measurable_const.prodMk measurable_snd)).eNorm.mul
              (hlm.comp (measurable_snd.prodMk measurable_fst)).eNorm
          exact this.aemeasurable
      _ = ∫⁻ y, ‖k x y‖ₑ * ∫⁻ z, ‖l y z‖ₑ := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul]
          exact (hlm.comp (measurable_const.prodMk measurable_id)).eNorm
      _ ≤ ∫⁻ y, ‖k x y‖ₑ * b := lintegral_mono fun y => by gcongr; exact hlr y
      _ = (∫⁻ y, ‖k x y‖ₑ) * b := lintegral_mul_const' _ _ hb
      _ ≤ a * b := by gcongr; exact hkr x
  · calc ∫⁻ x, ‖FourierHaarMultipliers.kernelComp k l x z‖ₑ
        ≤ ∫⁻ x, ∫⁻ y, ‖k x y‖ₑ * ‖l y z‖ₑ := by
          refine lintegral_mono fun x => ?_
          refine eNorm_integral_le_lintegral_eNorm _ |>.trans ?_
          simp only [eNorm_mul, le_refl]
      _ = ∫⁻ y, ∫⁻ x, ‖k x y‖ₑ * ‖l y z‖ₑ := by
          refine lintegral_lintegral_swap ?_
          have : Measurable fun p : ℝ × ℝ => ‖k p.1 p.2‖ₑ * ‖l p.2 z‖ₑ :=
            (hkm.eNorm).mul (hlm.comp (measurable_snd.prodMk measurable_const)).eNorm
          exact this.aemeasurable
      _ = ∫⁻ y, (∫⁻ x, ‖k x y‖ₑ) * ‖l y z‖ₑ := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_mul_const]
          exact (hkm.comp (measurable_id.prodMk measurable_const)).eNorm
      _ ≤ ∫⁻ y, a * ‖l y z‖ₑ := lintegral_mono fun y => by gcongr; exact hkc y
      _ = a * ∫⁻ y, ‖l y z‖ₑ := by
          rw [lintegral_const_mul]
          exact (hlm.comp (measurable_id.prodMk measurable_const)).eNorm
      _ ≤ a * b := by gcongr; exact hlc z

/-- A finite sum of Schur kernels is a Schur kernel. -/
theorem IsSchurKernel.sum {ι : Type*} (s : Finset ι) {k : ι → ℝ → ℝ → ℂ}
    (hk : ∀ i ∈ s, IsSchurKernel (k i)) : IsSchurKernel fun x y => ∑ i ∈ s, k i x y := by
  choose! a ha hr hc using fun i (hi : i ∈ s) => (hk i hi).exists_bound
  refine ⟨?_, ∑ i ∈ s, a i, ENNReal.sum_ne_top.2 fun i hi => ha i hi, fun x => ?_, fun y => ?_⟩
  · have : Measurable fun p : ℝ × ℝ => ∑ i ∈ s, k i p.1 p.2 :=
      Finset.measurable_sum _ fun i hi => (hk i hi).measurable
    exact this
  · calc ∫⁻ y, ‖∑ i ∈ s, k i x y‖ₑ ≤ ∫⁻ y, ∑ i ∈ s, ‖k i x y‖ₑ :=
          lintegral_mono fun y => eNorm_sum_le _ _
      _ = ∑ i ∈ s, ∫⁻ y, ‖k i x y‖ₑ :=
          lintegral_finsetSum _ fun i hi =>
            ((hk i hi).measurable.comp (measurable_const.prodMk measurable_id)).eNorm
      _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum fun i hi => hr i hi x
  · calc ∫⁻ x, ‖∑ i ∈ s, k i x y‖ₑ ≤ ∫⁻ x, ∑ i ∈ s, ‖k i x y‖ₑ :=
          lintegral_mono fun x => eNorm_sum_le _ _
      _ = ∑ i ∈ s, ∫⁻ x, ‖k i x y‖ₑ :=
          lintegral_finsetSum _ fun i hi =>
            ((hk i hi).measurable.comp (measurable_id.prodMk measurable_const)).eNorm
      _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum fun i hi => hc i hi y


section Schur

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]

private lemma lintegral_rpow_le_measure_univ {m : Measure α} {r : ℝ} (hr : 1 ≤ r)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂m) ^ r ≤ m Set.univ ^ (r - 1) * ∫⁻ x, f x ^ r ∂m := by
  rcases hr.eq_or_lt with rfl | hr1
  · simp only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, one_mul, le_refl]
  have hpq : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m hpq.symm (f := fun _ => (1 : ℝ≥0∞)) (g := f)
    aemeasurable_const hf.aemeasurable
  have h1 : ∫⁻ x, f x ∂m ≤ m Set.univ ^ ((r - 1) / r) * (∫⁻ x, f x ^ r ∂m) ^ (1 / r) := by
    have e : 1 / (r / (r - 1)) = (r - 1) / r := by
      field_simp
    simpa [Pi.mul_apply, e] using h
  have hr0 : 0 < r := by linarith
  calc (∫⁻ x, f x ∂m) ^ r ≤ (m Set.univ ^ ((r - 1) / r) * (∫⁻ x, f x ^ r ∂m) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow h1 hr0.le
    _ = m Set.univ ^ (r - 1) * ∫⁻ x, f x ^ r ∂m := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have e1 : (r - 1) / r * r = r - 1 := by field_simp
        have e2 : 1 / r * r = 1 := by field_simp
        rw [e1, e2, ENNReal.rpow_one]

omit [SFinite ν] in
private lemma rpow_lintegral_mul_le {k : α → ℝ≥0∞} (hk : Measurable k) {r : ℝ} (hr : 1 ≤ r)
    {φ : α → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ t, k t * φ t ∂ν) ^ r ≤ (∫⁻ t, k t ∂ν) ^ (r - 1) * ∫⁻ t, k t * φ t ^ r ∂ν := by
  have h := lintegral_rpow_le_measure_univ (m := ν.withDensity k) hr hφ
  have e1 : ∫⁻ t, φ t ∂ν.withDensity k = ∫⁻ t, k t * φ t ∂ν :=
    lintegral_withDensity_eq_lintegral_mul ν hk hφ
  have e2 : ∫⁻ t, φ t ^ r ∂ν.withDensity k = ∫⁻ t, k t * φ t ^ r ∂ν :=
    lintegral_withDensity_eq_lintegral_mul ν hk (hφ.pow_const r)
  have e3 : ν.withDensity k Set.univ = ∫⁻ t, k t ∂ν := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rwa [e1, e2, e3] at h

private lemma measurable_lintegral_kernel {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    {φ : α → ℝ≥0∞} (hφ : Measurable φ) : Measurable fun x => ∫⁻ t, k x t * φ t ∂ν := by
  have : Measurable fun z : α × α => k z.1 z.2 * φ z.2 :=
    (hk.mul (hφ.comp measurable_snd))
  exact this.lintegral_prod_right'

private lemma lintegral_duality {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    {φ ψ : α → ℝ≥0∞} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫⁻ x, ψ x * ∫⁻ t, k x t * φ t ∂ν ∂ν = ∫⁻ t, φ t * ∫⁻ x, k x t * ψ x ∂ν ∂ν := by
  have hm : Measurable (Function.uncurry fun x t => ψ x * (k x t * φ t)) := by
    have : Measurable fun z : α × α => ψ z.1 * (k z.1 z.2 * φ z.2) :=
      (hψ.comp measurable_fst).mul (hk.mul (hφ.comp measurable_snd))
    exact this
  calc ∫⁻ x, ψ x * ∫⁻ t, k x t * φ t ∂ν ∂ν
      = ∫⁻ x, ∫⁻ t, ψ x * (k x t * φ t) ∂ν ∂ν := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul]
        exact (hk.comp (measurable_prodMk_left)).mul hφ
    _ = ∫⁻ t, ∫⁻ x, ψ x * (k x t * φ t) ∂ν ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_const_mul]
        · refine lintegral_congr fun x => ?_
          ring
        · exact (hk.comp (measurable_prodMk_right)).mul hψ

private lemma lintegral_rpow_kernel_le {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    {a a' : ℝ≥0∞} (hrow : ∀ x, ∫⁻ t, k x t ∂ν ≤ a) (hcol : ∀ t, ∫⁻ x, k x t ∂ν ≤ a')
    {r : ℝ} (hr : 1 ≤ r) {φ : α → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, (∫⁻ t, k x t * φ t ∂ν) ^ r ∂ν ≤ a ^ (r - 1) * a' * ∫⁻ t, φ t ^ r ∂ν := by
  have hkx : ∀ x, Measurable (k x) := fun x => hk.comp measurable_prodMk_left
  calc ∫⁻ x, (∫⁻ t, k x t * φ t ∂ν) ^ r ∂ν
      ≤ ∫⁻ x, a ^ (r - 1) * ∫⁻ t, k x t * φ t ^ r ∂ν ∂ν := by
        refine lintegral_mono fun x => ?_
        refine (rpow_lintegral_mul_le (hkx x) hr hφ).trans ?_
        exact mul_le_mul_left (ENNReal.rpow_le_rpow (hrow x) (by linarith)) _
    _ = a ^ (r - 1) * ∫⁻ x, 1 * ∫⁻ t, k x t * φ t ^ r ∂ν ∂ν := by
        simp only [one_mul]
        rw [lintegral_const_mul]
        exact measurable_lintegral_kernel hk (hφ.pow_const r)
    _ = a ^ (r - 1) * ∫⁻ t, φ t ^ r * ∫⁻ x, k x t * 1 ∂ν ∂ν := by
        rw [lintegral_duality hk (hφ.pow_const r) measurable_const]
    _ ≤ a ^ (r - 1) * ∫⁻ t, φ t ^ r * a' ∂ν := by
        refine mul_le_mul' le_rfl (lintegral_mono fun t => ?_)
        simpa [mul_comm] using mul_le_mul' le_rfl (hcol t) (a := φ t ^ r)
    _ = a ^ (r - 1) * a' * ∫⁻ t, φ t ^ r ∂ν := by
        rw [lintegral_mul_const _ (hφ.pow_const r)]
        ring

end Schur

section ProductKernel

variable {k : Fin d → ℝ → ℝ → ℂ}

private lemma lintegral_prod_pi_aux :
    ∀ {d : ℕ} (g : Fin d → ℝ → ℝ≥0∞), (∀ j, Measurable (g j)) →
      ∫⁻ y : Fin d → ℝ, ∏ j, g j (y j) = ∏ j, ∫⁻ t, g j t := by
  intro d
  induction d with
  | zero =>
    intro g _
    rw [volume_pi, Measure.pi_of_empty _ (fun i => i.elim0)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, measure_univ, mul_one]
  | succ d ih =>
    intro g hg
    have hF : Measurable fun y : Fin (d + 1) → ℝ => ∏ j, g j (y j) :=
      Finset.measurable_prod _ fun j _ => (hg j).comp (measurable_pi_apply j)
    rw [← (measurePreserving_finCons d).lintegral_comp hF, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × (Fin d → ℝ) => ∏ j, g j ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j))
        (hF.comp (measurePreserving_finCons d).measurable).aemeasurable]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hm : Measurable fun t : Fin d → ℝ => ∏ j : Fin d, g j.succ (t j) :=
      Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
    have e : ∀ s : ℝ, ∫⁻ t : Fin d → ℝ, g 0 s * ∏ j : Fin d, g j.succ (t j) =
        g 0 s * ∏ j : Fin d, ∫⁻ t, g j.succ t := fun s => by
      rw [lintegral_const_mul _ hm, ih (fun j => g j.succ) fun j => hg j.succ]
    simp only [e]
    rw [lintegral_mul_const _ (hg 0)]


private lemma eNorm_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, eNorm_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]

private lemma measurable_prodKernel (hk : ∀ j, IsSchurKernel (k j)) :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => ∏ j, k j (p.1 j) (p.2 j) :=
  Finset.measurable_prod _ fun j _ => by
    have h1 : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 j :=
      (measurable_pi_apply j).comp measurable_fst
    have h2 : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    exact (hk j).measurable.comp (h1.prodMk h2)

private lemma measurable_prodKernel_right (hk : ∀ j, IsSchurKernel (k j)) (x : Fin d → ℝ) :
    Measurable fun y : Fin d → ℝ => ∏ j, k j (x j) (y j) :=
  (measurable_prodKernel hk).comp (measurable_const.prodMk measurable_id)

private lemma exists_prod_bound (hk : ∀ j, IsSchurKernel (k j)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ (∀ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, ∏ j, ‖k j (x j) (y j)‖ₑ ≤ A) ∧
      ∀ y : Fin d → ℝ, ∫⁻ x : Fin d → ℝ, ∏ j, ‖k j (x j) (y j)‖ₑ ≤ A := by
  choose a ha hr hc using fun j => (hk j).exists_bound
  refine ⟨∏ j, a j, ENNReal.prod_ne_top fun j _ => ha j, fun x => ?_, fun y => ?_⟩
  · rw [lintegral_prod_pi_aux (fun j t => ‖k j (x j) t‖ₑ) fun j =>
      ((hk j).measurable.comp (measurable_const.prodMk measurable_id)).eNorm]
    exact Finset.prod_le_prod fun j _ => hr j (x j)
  · rw [lintegral_prod_pi_aux (fun j t => ‖k j t (y j)‖ₑ) fun j =>
      ((hk j).measurable.comp (measurable_id.prodMk measurable_const)).eNorm]
    exact Finset.prod_le_prod fun j _ => hc j (y j)


private lemma measurable_enormKernel (hk : ∀ j, IsSchurKernel (k j)) :
    Measurable (Function.uncurry fun x y : Fin d → ℝ => ∏ j, ‖k j (x j) (y j)‖ₑ) := by
  have : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => ‖∏ j, k j (p.1 j) (p.2 j)‖ₑ :=
    (measurable_prodKernel hk).eNorm
  simp only [eNorm_prod_complex] at this
  exact this

private lemma schur_prod (hk : ∀ j, IsSchurKernel (k j)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ {φ : (Fin d → ℝ) → ℝ≥0∞}, Measurable φ →
      ∫⁻ x : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, (∏ j, ‖k j (x j) (y j)‖ₑ) * φ y) ^ r ≤
        A ^ r * ∫⁻ y, φ y ^ r := by
  obtain ⟨A, hA, hrow, hcol⟩ := exists_prod_bound hk
  refine ⟨A, hA, fun {r} hr {φ} hφ => ?_⟩
  have hm := measurable_enormKernel hk
  have h := lintegral_rpow_kernel_le hm hrow hcol hr hφ
  have e : A ^ (r - 1) * A = A ^ r := by
    have := ENNReal.rpow_add_of_nonneg (x := A) (r - 1) 1 (by linarith) zero_le_one
    rw [ENNReal.rpow_one] at this
    rw [← this]
    congr 1; ring
  rwa [e] at h

end ProductKernel

/-- `tensorIntegral k f` only depends on the a.e.-class of `f`. -/
theorem tensorIntegral_congr_ae (k : Fin d → ℝ → ℝ → ℂ) {f g : (Fin d → ℝ) → ℂ}
    (h : f =ᵐ[volume] g) : tensorIntegral k f = tensorIntegral k g := by
  funext x
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- Changing each `k j` on a null set changes `tensorIntegral` only on a null set. -/
theorem tensorIntegral_congr_kernel {k l : Fin d → ℝ → ℝ → ℂ}
    (h : ∀ j, ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, k j x y = l j x y) (f : (Fin d → ℝ) → ℂ) :
    tensorIntegral k f =ᵐ[volume] tensorIntegral l f := by
  have hx : ∀ᵐ x : Fin d → ℝ, ∀ j, ∀ᵐ y : ℝ, k j (x j) y = l j (x j) y := by
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => (volume : Measure ℝ)) j).ae
      (h j)
  filter_upwards [hx] with x hx
  refine integral_congr_ae ?_
  have hy : ∀ᵐ y : Fin d → ℝ, ∀ j, k j (x j) (y j) = l j (x j) (y j) := by
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => (volume : Measure ℝ)) j).ae
      (hx j)
  filter_upwards [hy] with y hy
  simp only [hy]


section Core

variable {k : Fin d → ℝ → ℝ → ℂ} {p : ℝ≥0∞}

private lemma one_le_toReal (hp : 1 < p) (hp' : p < ⊤) : 1 ≤ p.toReal := by
  have := ENNReal.toReal_mono hp'.ne hp.le
  simpa only [ENNReal.toReal_one] using this

private lemma measurable_absOp (hk : ∀ j, IsSchurKernel (k j)) {φ : (Fin d → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) :
    Measurable fun x : Fin d → ℝ => ∫⁻ y, (∏ j, ‖k j (x j) (y j)‖ₑ) * φ y :=
  measurable_lintegral_kernel (measurable_enormKernel hk) hφ

private lemma lintegral_absOp_rpow_ne_top (hk : ∀ j, IsSchurKernel (k j)) (hp : 1 < p)
    (hp' : p < ⊤) {f : (Fin d → ℝ) → ℂ} (hfm : StronglyMeasurable f) (hf : MemLp f p volume) :
    ∫⁻ x : Fin d → ℝ, (∫⁻ y, (∏ j, ‖k j (x j) (y j)‖ₑ) * ‖f y‖ₑ) ^ p.toReal ≠ ⊤ := by
  obtain ⟨A, hA, hS⟩ := schur_prod hk
  have hr := one_le_toReal hp hp'
  have hfin : ∫⁻ y, ‖f y‖ₑ ^ p.toReal < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans hp).ne' hp'.ne
      hf.eLpNorm_lt_top
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hA)
    hfin.ne) (hS hr hfm.measurable.eNorm)

private lemma ae_lintegral_kernel_lt_top_of_ne_top (hk : ∀ j, IsSchurKernel (k j)) {r : ℝ}
    (hr : 1 ≤ r) {φ : (Fin d → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (h : ∫⁻ y : Fin d → ℝ, φ y ^ r ≠ ⊤) :
    ∀ᵐ x : Fin d → ℝ, ∫⁻ y, (∏ j, ‖k j (x j) (y j)‖ₑ) * φ y < ⊤ := by
  obtain ⟨A, hA, hS⟩ := schur_prod hk
  have h2 : ∫⁻ x : Fin d → ℝ, (∫⁻ y, (∏ j, ‖k j (x j) (y j)‖ₑ) * φ y) ^ r ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hA) h)
      (hS hr hφ)
  have hmeas := (measurable_absOp hk hφ).pow_const r
  filter_upwards [ae_lt_top hmeas h2] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos (by linarith)).1 hx

private lemma ae_lintegral_kernel_lt_top (hk : ∀ j, IsSchurKernel (k j)) (hp : 1 < p)
    (hp' : p < ⊤) {f : (Fin d → ℝ) → ℂ} (hfm : StronglyMeasurable f) (hf : MemLp f p volume) :
    ∀ᵐ x : Fin d → ℝ, ∫⁻ y, (∏ j, ‖k j (x j) (y j)‖ₑ) * ‖f y‖ₑ < ⊤ :=
  ae_lintegral_kernel_lt_top_of_ne_top hk (one_le_toReal hp hp') hfm.measurable.eNorm
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans hp).ne' hp'.ne
      hf.eLpNorm_lt_top).ne

private lemma integrable_prod_aux {F : (Fin d → ℝ) × (Fin d → ℝ) → ℂ}
    (hF : StronglyMeasurable F)
    (h : ∫⁻ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, ‖F (x, y)‖ₑ ≠ ⊤) :
    Integrable F (volume.prod volume) :=
  ⟨hF.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_prod _ hF.measurable.eNorm.aemeasurable]
    exact h.lt_top⟩

private lemma tensorIntegral_comp_ae (hk : ∀ j, IsSchurKernel (k j))
    {l : Fin d → ℝ → ℝ → ℂ} (hl : ∀ j, IsSchurKernel (l j)) (hp : 1 < p) (hp' : p < ⊤)
    {f : (Fin d → ℝ) → ℂ} (hfm : StronglyMeasurable f) (hf : MemLp f p volume) :
    ∀ᵐ x : Fin d → ℝ, tensorIntegral k (tensorIntegral l f) x =
      tensorIntegral (fun j => kernelComp (k j) (l j)) f x := by
  have hGm : Measurable fun y : Fin d → ℝ =>
      ∫⁻ w, (∏ j, ‖l j (y j) (w j)‖ₑ) * ‖f w‖ₑ := measurable_absOp hl hfm.measurable.eNorm
  filter_upwards [ae_lintegral_kernel_lt_top_of_ne_top hk (one_le_toReal hp hp') hGm
    (lintegral_absOp_rpow_ne_top hl hp hp' hfm hf)] with x hx
  have hmk := measurable_prodKernel hk
  have hml := measurable_prodKernel hl
  have hG : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
      (∏ j, k j (x j) (q.1 j)) * ((∏ j, l j (q.1 j) (q.2 j)) * f q.2))
      (volume.prod volume) := by
    refine integrable_prod_aux ?_ ?_
    · exact (measurable_prodKernel_right hk x |>.comp measurable_fst).stronglyMeasurable.mul
        (hml.stronglyMeasurable.mul (hfm.comp_measurable measurable_snd))
    · simp only [eNorm_mul, eNorm_prod_complex]
      have e : ∀ y : Fin d → ℝ, ∫⁻ w : Fin d → ℝ,
          (∏ i, ‖k i (x i) (y i)‖ₑ) * ((∏ i, ‖l i (y i) (w i)‖ₑ) * ‖f w‖ₑ) =
          (∏ i, ‖k i (x i) (y i)‖ₑ) * ∫⁻ w, (∏ i, ‖l i (y i) (w i)‖ₑ) * ‖f w‖ₑ := fun y =>
        lintegral_const_mul _ ((measurable_enormKernel hl).comp
          (measurable_const.prodMk measurable_id) |>.mul hfm.measurable.eNorm)
      simp only [e]
      exact hx.ne
  have hx2 : ∀ w : Fin d → ℝ,
      ∫ y : Fin d → ℝ, (∏ j, k j (x j) (y j)) * ((∏ j, l j (y j) (w j)) * f w) =
      (∏ j, kernelComp (k j) (l j) (x j) (w j)) * f w := fun w => by
    have : ∫ y : Fin d → ℝ, (∏ j, k j (x j) (y j)) * ((∏ j, l j (y j) (w j)) * f w) =
        (∫ y : Fin d → ℝ, ∏ j, (k j (x j) (y j) * l j (y j) (w j))) * f w := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Finset.prod_mul_distrib]
      ring
    have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (E := fun _ : Fin d => ℝ)
      (fun j t => k j (x j) t * l j t (w j))
    rw [this, h]
    rfl
  calc tensorIntegral k (tensorIntegral l f) x
      = ∫ y : Fin d → ℝ, ∫ w : Fin d → ℝ,
          (∏ j, k j (x j) (y j)) * ((∏ j, l j (y j) (w j)) * f w) := by
        simp only [tensorIntegral]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [integral_const_mul]
    _ = ∫ w : Fin d → ℝ, ∫ y : Fin d → ℝ,
          (∏ j, k j (x j) (y j)) * ((∏ j, l j (y j) (w j)) * f w) :=
        integral_integral_swap (f := fun y w : Fin d → ℝ => (∏ j, k j (x j) (y j)) *
          ((∏ j, l j (y j) (w j)) * f w)) hG
    _ = tensorIntegral (fun j => kernelComp (k j) (l j)) f x := by
        simp only [tensorIntegral, hx2]

private lemma ae_integrable_kernel_mul (hk : ∀ j, IsSchurKernel (k j)) (hp : 1 < p)
    (hp' : p < ⊤) {f : (Fin d → ℝ) → ℂ} (hfm : StronglyMeasurable f) (hf : MemLp f p volume) :
    ∀ᵐ x : Fin d → ℝ, Integrable (fun y => (∏ j, k j (x j) (y j)) * f y) := by
  filter_upwards [ae_lintegral_kernel_lt_top hk hp hp' hfm hf] with x hx
  refine ⟨((measurable_prodKernel_right hk x).stronglyMeasurable.mul hfm).aestronglyMeasurable,
    ?_⟩
  simp only [HasFiniteIntegral, eNorm_mul, eNorm_prod_complex]
  exact hx

private lemma aestronglyMeasurable_tensorIntegral (hk : ∀ j, IsSchurKernel (k j))
    {f : (Fin d → ℝ) → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (tensorIntegral k f) volume := by
  rw [tensorIntegral_congr_ae k hf.ae_eq_mk]
  have h : StronglyMeasurable fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
      (∏ j, k j (q.1 j) (q.2 j)) * hf.mk f q.2 :=
    (measurable_prodKernel hk).stronglyMeasurable.mul
      (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact (h.integral_prod_right' (ν := volume)).aestronglyMeasurable

private lemma eLpNorm_tensorIntegral_le (hk : ∀ j, IsSchurKernel (k j)) (hp : 1 < p)
    (hp' : p < ⊤) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f : (Fin d → ℝ) → ℂ, StronglyMeasurable f →
      eLpNorm (tensorIntegral k f) p volume ≤ A * eLpNorm f p volume := by
  obtain ⟨A, hA, hS⟩ := schur_prod hk
  refine ⟨A, hA, fun f hfm => ?_⟩
  have hr := one_le_toReal hp hp'
  have hr0 : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne
      (aestronglyMeasurable_tensorIntegral hk hfm.aestronglyMeasurable),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hfm.aestronglyMeasurable]
  have hφ : Measurable fun y => ‖f y‖ₑ := hfm.measurable.eNorm
  have hpt : ∀ x, ‖tensorIntegral k f x‖ₑ ≤ ∫⁻ y, (∏ j, ‖k j (x j) (y j)‖ₑ) * ‖f y‖ₑ := by
    intro x
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp only [eNorm_mul, eNorm_prod_complex, le_refl]
  calc (∫⁻ x, ‖tensorIntegral k f x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (A ^ p.toReal * ∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        exact (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hr0.le).trans (hS hr hφ)
    _ = A * (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        have : p.toReal * (1 / p.toReal) = 1 := by field_simp
        rw [this, ENNReal.rpow_one]

/-- **Schur's test** on the product kernel: `tensorIntegral k` maps `L^p` to `L^p`, `1 < p < ∞`. -/
theorem memLp_tensorIntegral (hp : 1 < p) (hp' : p < ⊤) {k : Fin d → ℝ → ℝ → ℂ}
    (hk : ∀ j, IsSchurKernel (k j)) {f : (Fin d → ℝ) → ℂ} (hf : MemLp f p volume) :
    MemLp (tensorIntegral k f) p volume := by
  obtain ⟨A, hA, hB⟩ := eLpNorm_tensorIntegral_le (k := k) hk hp hp'
  have hfa := hf.aestronglyMeasurable
  have hg : MemLp (hfa.mk f) p volume := hf.ae_eq hfa.ae_eq_mk
  rw [tensorIntegral_congr_ae k hfa.ae_eq_mk]
  exact (hB _ hfa.stronglyMeasurable_mk).trans_lt
    (ENNReal.mul_lt_top hA.lt_top hg.eLpNorm_lt_top)


private lemma real_holderConjugate {p p' : ℝ≥0∞} [ENNReal.HolderConjugate p p'] (hp : 1 < p)
    (hp' : p < ⊤) : p.toReal.HolderConjugate p'.toReal := by
  have h1 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h2 : p' ≠ 0 := ENNReal.HolderConjugate.ne_zero p' p
  have h3 : p' ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp).ne
  have h4 := ENNReal.HolderConjugate.inv_add_inv_eq_one p p'
  rw [Real.holderConjugate_iff]
  refine ⟨?_, ?_⟩
  · have := ENNReal.toReal_strict_mono hp'.ne hp
    simpa only [ENNReal.toReal_one] using this
  · have := congrArg ENNReal.toReal h4
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 h1) (ENNReal.inv_ne_top.2 h2),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this

private lemma integral_adjoint_aux {p p' : ℝ≥0∞} [ENNReal.HolderConjugate p p']
    (hk : ∀ j, IsSchurKernel (k j)) (hp : 1 < p) (hp' : p < ⊤) {f g : (Fin d → ℝ) → ℂ}
    (hfm : StronglyMeasurable f) (hgm : StronglyMeasurable g) (hf : MemLp f p volume)
    (hg : MemLp g p' volume) :
    ∫ x, tensorIntegral k f x * g x =
      ∫ y, f y * tensorIntegral (fun j a b => k j b a) g y := by
  have hq : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp'
  have hq' : p' < ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp
  have hR := real_holderConjugate (p := p) (p' := p') hp hp'
  obtain ⟨A, hA, hS⟩ := schur_prod hk
  have hfin : ∫⁻ y, ‖f y‖ₑ ^ p.toReal < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans hp).ne' hp'.ne
      hf.eLpNorm_lt_top
  have hgfin : ∫⁻ y, ‖g y‖ₑ ^ p'.toReal < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans hq).ne' hq'.ne
      hg.eLpNorm_lt_top
  have hΦm := measurable_absOp hk hfm.measurable.eNorm
  have hΦ := lintegral_absOp_rpow_ne_top hk hp hp' hfm hf
  have hH : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
      (∏ j, k j (q.1 j) (q.2 j)) * f q.2 * g q.1) (volume.prod volume) := by
    refine integrable_prod_aux ?_ ?_
    · exact ((measurable_prodKernel hk).stronglyMeasurable.mul
        (hfm.comp_measurable measurable_snd)).mul (hgm.comp_measurable measurable_fst)
    · simp only [eNorm_mul, eNorm_prod_complex]
      have e : ∀ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ,
          (∏ i, ‖k i (x i) (y i)‖ₑ) * ‖f y‖ₑ * ‖g x‖ₑ =
          (∫⁻ y, (∏ i, ‖k i (x i) (y i)‖ₑ) * ‖f y‖ₑ) * ‖g x‖ₑ := fun x =>
        lintegral_mul_const _ ((measurable_enormKernel hk).comp
          (measurable_const.prodMk measurable_id) |>.mul hfm.measurable.eNorm)
      simp only [e]
      have hH1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hR hΦm.aemeasurable
        hgm.measurable.eNorm.aemeasurable
      refine ne_top_of_le_ne_top ?_ hH1
      exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΦ)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hgfin.ne)
  have e1 : ∫ x : Fin d → ℝ, tensorIntegral k f x * g x =
      ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, (∏ j, k j (x j) (y j)) * f y * g x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [tensorIntegral]
    rw [← integral_mul_const]
  have e2 : ∫ y : Fin d → ℝ, f y * tensorIntegral (fun j a b => k j b a) g y =
      ∫ y : Fin d → ℝ, ∫ x : Fin d → ℝ, (∏ j, k j (x j) (y j)) * f y * g x := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [tensorIntegral]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [e1, e2]
  exact integral_integral_swap (f := fun x y : Fin d → ℝ => (∏ j, k j (x j) (y j)) * f y * g x)
    hH

end Core

section Operator

variable {k : Fin d → ℝ → ℝ → ℂ} {p : ℝ≥0∞}

private lemma tensorIntegral_add_of_integrable {f g : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hf : Integrable (fun y => (∏ j, k j (x j) (y j)) * f y))
    (hg : Integrable (fun y => (∏ j, k j (x j) (y j)) * g y)) :
    tensorIntegral k (f + g) x = tensorIntegral k f x + tensorIntegral k g x := by
  simp only [tensorIntegral, Pi.add_apply, mul_add]
  exact integral_add hf hg

private lemma tensorIntegral_smul (c : ℂ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    tensorIntegral k (c • f) x = c * tensorIntegral k f x := by
  simp only [tensorIntegral, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

/-- The linear map `f ↦ tensorIntegral k f` on `L^p`, as a function. -/
private noncomputable def tensorLinear [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    (hk : ∀ j, IsSchurKernel (k j)) : LpSpace d p →ₗ[ℂ] LpSpace d p where
  toFun f := (memLp_tensorIntegral hp hp' hk (Lp.memLp f)).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    have h1 := ae_integrable_kernel_mul hk hp hp' (Lp.stronglyMeasurable f) (Lp.memLp f)
    have h2 := ae_integrable_kernel_mul hk hp hp' (Lp.stronglyMeasurable g) (Lp.memLp g)
    filter_upwards [MemLp.coeFn_toLp (memLp_tensorIntegral hp hp' hk (Lp.memLp (f + g))),
      Lp.coeFn_add (((memLp_tensorIntegral hp hp' hk (Lp.memLp f)).toLp _))
        (((memLp_tensorIntegral hp hp' hk (Lp.memLp g)).toLp _)),
      MemLp.coeFn_toLp (memLp_tensorIntegral hp hp' hk (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_tensorIntegral hp hp' hk (Lp.memLp g)), h1, h2] with
      x e1 e2 e3 e4 i1 i2
    rw [e1, e2, Pi.add_apply, e3, e4, tensorIntegral_congr_ae k (Lp.coeFn_add f g)]
    exact tensorIntegral_add_of_integrable i1 i2
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_tensorIntegral hp hp' hk (Lp.memLp (c • f))),
      Lp.coeFn_smul c (((memLp_tensorIntegral hp hp' hk (Lp.memLp f)).toLp _)),
      MemLp.coeFn_toLp (memLp_tensorIntegral hp hp' hk (Lp.memLp f))] with x e1 e2 e3
    rw [e1, RingHom.id_apply, e2, Pi.smul_apply, e3, smul_eq_mul,
      tensorIntegral_congr_ae k (Lp.coeFn_smul c f)]
    exact tensorIntegral_smul c _ x


private lemma coeFn_tensorLinear [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    (hk : ∀ j, IsSchurKernel (k j)) (f : LpSpace d p) :
    tensorLinear hp hp' hk f =ᵐ[volume] tensorIntegral k f :=
  MemLp.coeFn_toLp (memLp_tensorIntegral hp hp' hk (Lp.memLp f))

private noncomputable def tensorLAux [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    (hk : ∀ j, IsSchurKernel (k j)) : LpSpace d p →L[ℂ] LpSpace d p :=
  LinearMap.mkContinuous (tensorLinear hp hp' hk)
    (Classical.choose (eLpNorm_tensorIntegral_le (k := k) hk hp hp')).toReal fun f => by
    obtain ⟨hA, hB⟩ := Classical.choose_spec (eLpNorm_tensorIntegral_le (k := k) hk hp hp')
    set A := Classical.choose (eLpNorm_tensorIntegral_le (k := k) hk hp hp')
    have h1 := hB f (Lp.stronglyMeasurable f)
    have h2 : tensorIntegral k f =ᵐ[volume] tensorLinear hp hp' hk f :=
      (coeFn_tensorLinear hp hp' hk f).symm
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_tensorLinear hp hp' hk f)]
    have h3 : eLpNorm (f : (Fin d → ℝ) → ℂ) p volume ≠ ⊤ := (Lp.memLp f).ne
    calc (eLpNorm (tensorIntegral k f) p volume).toReal
        ≤ (A * eLpNorm (f : (Fin d → ℝ) → ℂ) p volume).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hA h3) h1
      _ = A.toReal * (eLpNorm (f : (Fin d → ℝ) → ℂ) p volume).toReal := ENNReal.toReal_mul

end Operator

open scoped Classical in
/-- The bounded operator on `L^p(ℝ^d)` given by `tensorIntegral k`; it is `0` outside the range
`1 < p < ∞`, `k j` of Schur class, where nothing is claimed. Body free, pinned by
`coeFn_tensorL`. -/
@[no_expose] noncomputable def tensorL (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin d → ℝ → ℝ → ℂ) :
    LpSpace d p →L[ℂ] LpSpace d p :=
  if h : 1 < p ∧ p < ⊤ ∧ ∀ j, IsSchurKernel (k j) then tensorLAux h.1 h.2.1 h.2.2 else 0

section TensorL

variable {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]

/-- `tensorL p k` is given a.e. by `tensorIntegral k`. -/
theorem coeFn_tensorL (hp : 1 < p) (hp' : p < ⊤) {k : Fin d → ℝ → ℝ → ℂ}
    (hk : ∀ j, IsSchurKernel (k j)) (f : LpSpace d p) :
    tensorL p k f =ᵐ[volume] tensorIntegral k f := by
  rw [tensorL]
  split_ifs with h
  · exact coeFn_tensorLinear h.1 h.2.1 h.2.2 f
  · exact absurd ⟨hp, hp', hk⟩ h


/-- `tensorL` is unchanged when each `k j` is changed on a null set. -/
theorem tensorL_congr (hp : 1 < p) (hp' : p < ⊤) {k l : Fin d → ℝ → ℝ → ℂ}
    (hk : ∀ j, IsSchurKernel (k j)) (hl : ∀ j, IsSchurKernel (l j))
    (h : ∀ j, ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, k j x y = l j x y) : tensorL p k = tensorL p l := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  exact (coeFn_tensorL hp hp' hk f).trans
    ((tensorIntegral_congr_kernel h f).trans (coeFn_tensorL hp hp' hl f).symm)

/-- `∑_{i ∈ s^d} ∏ⱼ k j (i j) = ∏ⱼ ∑_{a ∈ s} k j a` at the level of operators. -/
theorem sum_piFinset_tensorL (hp : 1 < p) (hp' : p < ⊤) {k : Fin d → ℤ → ℝ → ℝ → ℂ}
    (hk : ∀ j a, IsSchurKernel (k j a)) (s : Finset ℤ) (f : LpSpace d p) :
    ∑ i ∈ Fintype.piFinset (fun _ : Fin d => s), tensorL p (fun j => k j (i j)) f =
      tensorL p (fun j x y => ∑ a ∈ s, k j a x y) f := by
  classical
  have hks : ∀ j, IsSchurKernel fun x y => ∑ a ∈ s, k j a x y := fun j =>
    IsSchurKernel.sum s fun a _ => hk j a
  refine Lp.ext ?_
  have h1 : ∀ᵐ x : Fin d → ℝ, ∀ i ∈ Fintype.piFinset (fun _ : Fin d => s),
      Integrable (fun y => (∏ j, k j (i j) (x j) (y j)) * f y) := by
    refine (Filter.eventually_all_finset _).2 fun i _ => ?_
    exact ae_integrable_kernel_mul (k := fun j => k j (i j)) (fun j => hk j (i j)) hp hp'
      (Lp.stronglyMeasurable f) (Lp.memLp f)
  have h2 : ∀ᵐ x : Fin d → ℝ, ∀ i ∈ Fintype.piFinset (fun _ : Fin d => s),
      tensorL p (fun j => k j (i j)) f x = tensorIntegral (fun j => k j (i j)) f x := by
    refine (Filter.eventually_all_finset _).2 fun i _ => ?_
    exact coeFn_tensorL hp hp' (fun j => hk j (i j)) f
  filter_upwards [Lp.coeFn_finsetSum (Fintype.piFinset (fun _ : Fin d => s))
      (fun i => tensorL p (fun j => k j (i j)) f), coeFn_tensorL hp hp' hks f, h1, h2] with
    x e1 e2 i1 i2
  rw [e1, e2, Finset.sum_apply]
  rw [Finset.sum_congr rfl i2]
  simp only [tensorIntegral]
  simp_rw [Finset.prod_univ_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  exact i1


/-- Composition of product-kernel operators is the product of the one-variable compositions. -/
theorem tensorL_comp (hp : 1 < p) (hp' : p < ⊤) {k l : Fin d → ℝ → ℝ → ℂ}
    (hk : ∀ j, IsSchurKernel (k j)) (hl : ∀ j, IsSchurKernel (l j)) (f : LpSpace d p) :
    tensorL p k (tensorL p l f) = tensorL p (fun j => kernelComp (k j) (l j)) f := by
  have hkl : ∀ j, IsSchurKernel (kernelComp (k j) (l j)) := fun j =>
    IsSchurKernel.kernelComp (hk j) (hl j)
  refine Lp.ext ?_
  filter_upwards [coeFn_tensorL hp hp' hk (tensorL p l f),
    tensorIntegral_comp_ae hk hl hp hp' (Lp.stronglyMeasurable f) (Lp.memLp f),
    coeFn_tensorL hp hp' hkl f] with x e1 e2 e3
  rw [e1, e3, tensorIntegral_congr_ae k (coeFn_tensorL hp hp' hl f), e2]

/-- The adjoint of a product-kernel operator has the transposed kernels:
`∫ (T f) g = ∫ f (Tᵀ g)`. -/
theorem integral_tensorL_mul [ENNReal.HolderConjugate p p'] (hp : 1 < p) (hp' : p < ⊤)
    {k : Fin d → ℝ → ℝ → ℂ} (hk : ∀ j, IsSchurKernel (k j)) (f : LpSpace d p)
    (g : LpSpace d p') :
    ∫ x, tensorL p k f x * g x = ∫ x, f x * tensorL p' (fun j x y => k j y x) g x := by
  have hq : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp'
  have hq' : p' < ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp
  have hkT : ∀ j, IsSchurKernel fun x y => k j y x := fun j => (hk j).transpose
  have e1 : ∫ x, tensorL p k f x * g x = ∫ x, tensorIntegral k f x * g x :=
    integral_congr_ae ((coeFn_tensorL hp hp' hk f).mono fun x hx => by simp only [hx])
  have e2 : ∫ x, f x * tensorL p' (fun j x y => k j y x) g x =
      ∫ x, f x * tensorIntegral (fun j x y => k j y x) g x :=
    integral_congr_ae ((coeFn_tensorL hq hq' hkT g).mono fun x hx => by simp only [hx])
  rw [e1, e2]
  exact integral_adjoint_aux hk hp hp' (Lp.stronglyMeasurable f) (Lp.stronglyMeasurable g)
    (Lp.memLp f) (Lp.memLp g)

end TensorL



section Separate

private noncomputable def finConsEquiv (d : ℕ) :
    (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm

private lemma finConsEquiv_apply (p : ℝ × (Fin d → ℝ)) :
    finConsEquiv d p = Fin.cons p.1 p.2 := by
  simp only [finConsEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

private lemma measurePreserving_finConsEquiv (d : ℕ) :
    MeasurePreserving (finConsEquiv d) (volume : Measure (ℝ × (Fin d → ℝ))) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm _

private lemma integral_finCons (g : (Fin (d + 1) → ℝ) → ℂ) :
    ∫ y, g y = ∫ p : ℝ × (Fin d → ℝ), g (Fin.cons p.1 p.2) := by
  rw [← (measurePreserving_finConsEquiv d).integral_comp' g]
  simp only [finConsEquiv_apply]

private lemma integrable_finCons {g : (Fin (d + 1) → ℝ) → ℂ} (hg : Integrable g) :
    Integrable (fun p : ℝ × (Fin d → ℝ) => g (Fin.cons p.1 p.2)) (volume.prod volume) := by
  have := ((measurePreserving_finConsEquiv d).integrable_comp_emb
    (finConsEquiv d).measurableEmbedding).2 hg
  rw [← Measure.volume_eq_prod]
  simpa only [Function.comp_def, finConsEquiv_apply] using this


private lemma integral_finCons_iter {g : (Fin (d + 1) → ℝ) → ℂ} (hg : Integrable g) :
    ∫ y, g y = ∫ s : ℝ, ∫ t : Fin d → ℝ, g (Fin.cons s t) := by
  have h := integrable_finCons hg
  rw [integral_finCons g, Measure.volume_eq_prod]
  exact integral_prod _ h

private lemma measurable_finCons' (s : ℝ) :
    Measurable fun t : Fin d → ℝ => (Fin.cons s t : Fin (d + 1) → ℝ) :=
  (measurePreserving_finCons d).measurable.comp (measurable_const.prodMk measurable_id)

private lemma foldr_map_succ_cons {d : ℕ} (O : Fin (d + 1) → (ℝ → ℂ) → ℝ → ℂ)
    (g : (Fin (d + 1) → ℝ) → ℂ) (s : ℝ) :
    ∀ (l : List (Fin d)) (t : Fin d → ℝ),
    (l.map Fin.succ).foldr (fun j g x => O j (fun s => g (Function.update x j s)) (x j)) g
        (Fin.cons s t : Fin (d + 1) → ℝ) =
      l.foldr (fun j g' t => O j.succ (fun r => g' (Function.update t j r)) (t j))
        (fun t => g (Fin.cons s t)) t := by
  intro l
  induction l with
  | nil => intro t; rfl
  | cons a l ih =>
    intro t
    simp only [List.map_cons, List.foldr_cons]
    have e : ∀ r : ℝ, Function.update (Fin.cons s t : Fin (d + 1) → ℝ) a.succ r =
        Fin.cons s (Function.update t a r) := fun r =>
      (Fin.cons_update (α := fun _ => ℝ) s t a r).symm
    simp only [e, ih, Fin.cons_succ]

private lemma foldr_eq_tensorIntegral_aux : ∀ {d : ℕ} (k : Fin d → ℝ → ℝ → ℂ),
    (∀ j x, Measurable (k j x)) → ∀ (O : Fin d → (ℝ → ℂ) → ℝ → ℂ),
    (∀ j (φ : ℝ → ℂ) (x : ℝ), Integrable (fun s => k j x s * φ s) →
      O j φ x = ∫ s, k j x s * φ s) →
    ∀ {f : (Fin d → ℝ) → ℂ}, StronglyMeasurable f → ∀ x : Fin d → ℝ,
    ∫⁻ y : Fin d → ℝ, (∏ j, ‖k j (x j) (y j)‖ₑ) * ‖f y‖ₑ ≠ ⊤ →
    (List.finRange d).foldr (fun j g x => O j (fun s => g (Function.update x j s)) (x j)) f x =
      tensorIntegral k f x := by
  intro d
  induction d with
  | zero =>
    intro k hkm O hO f hfm x hx
    simp only [List.finRange_zero, List.foldr_nil, tensorIntegral, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    rw [volume_pi, Measure.pi_of_empty _ x, integral_dirac]
  | succ d ih =>
    intro k hkm O hO f hfm x hx
    -- notation
    have hxc : (Fin.cons (x 0) (Fin.tail x) : Fin (d + 1) → ℝ) = x := Fin.cons_self_tail x
    have hupd : ∀ s : ℝ, Function.update x 0 s = (Fin.cons s (Fin.tail x) : Fin (d + 1) → ℝ) :=
      fun s => by
        conv_lhs => rw [← Fin.cons_self_tail x]
        exact Fin.update_cons_zero _ _ _
    have hfs : ∀ s : ℝ, StronglyMeasurable fun t : Fin d → ℝ => f (Fin.cons s t) := fun s =>
      hfm.comp_measurable (measurable_finCons' s)
    have hkm' : ∀ (j : Fin d) (y : ℝ), Measurable (k j.succ y) := fun j y => hkm j.succ y
    have hP : Measurable fun t : Fin d → ℝ => ∏ j : Fin d, ‖k j.succ (x j.succ) (t j)‖ₑ :=
      Finset.measurable_prod _ fun j _ => ((hkm j.succ _).comp (measurable_pi_apply j)).eNorm
    have hK0 : Measurable (k 0 (x 0)) := hkm 0 (x 0)
    -- absolute slice integral
    set Ψabs : ℝ → ℝ≥0∞ := fun s =>
      ∫⁻ t : Fin d → ℝ, (∏ j : Fin d, ‖k j.succ (x j.succ) (t j)‖ₑ) * ‖f (Fin.cons s t)‖ₑ
      with hΨabs
    have hfm0 : Measurable f := hfm.measurable
    have hF : Measurable fun y : Fin (d + 1) → ℝ => (∏ j, ‖k j (x j) (y j)‖ₑ) * ‖f y‖ₑ :=
      (Finset.measurable_prod _ fun j _ =>
        ((hkm j (x j)).comp (measurable_pi_apply j)).eNorm).mul hfm0.eNorm
    have hF1 : ∫⁻ y : Fin (d + 1) → ℝ, (∏ j, ‖k j (x j) (y j)‖ₑ) * ‖f y‖ₑ =
        ∫⁻ s, ‖k 0 (x 0) s‖ₑ * Ψabs s := by
      rw [← (measurePreserving_finCons d).lintegral_comp hF, Measure.volume_eq_prod,
        lintegral_prod (fun p : ℝ × (Fin d → ℝ) =>
          (∏ j, ‖k j (x j) ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j)‖ₑ) *
            ‖f (Fin.cons p.1 p.2)‖ₑ)
          (hF.comp (measurePreserving_finCons d).measurable).aemeasurable]
      refine lintegral_congr fun s => ?_
      have e : ∀ t : Fin d → ℝ,
          (∏ j, ‖k j (x j) ((Fin.cons s t : Fin (d + 1) → ℝ) j)‖ₑ) *
            ‖f (Fin.cons s t)‖ₑ =
          ‖k 0 (x 0) s‖ₑ * ((∏ j : Fin d, ‖k j.succ (x j.succ) (t j)‖ₑ) *
            ‖f (Fin.cons s t)‖ₑ) := fun t => by
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [mul_assoc]
      simp only [e]
      have hm2 : Measurable fun t : Fin d → ℝ =>
          (∏ j : Fin d, ‖k j.succ (x j.succ) (t j)‖ₑ) * ‖f (Fin.cons s t)‖ₑ :=
        hP.mul (hfs s).measurable.eNorm
      rw [lintegral_const_mul _ hm2]
    have hΨm : Measurable Ψabs := by
      have : Measurable fun p : ℝ × (Fin d → ℝ) =>
          (∏ j : Fin d, ‖k j.succ (x j.succ) (p.2 j)‖ₑ) * ‖f (Fin.cons p.1 p.2)‖ₑ :=
        (hP.comp measurable_snd).mul
          (hfm0.comp (measurePreserving_finCons d).measurable).eNorm
      exact this.lintegral_prod_right'
    have hx1 : ∫⁻ s, ‖k 0 (x 0) s‖ₑ * Ψabs s ≠ ⊤ := hF1 ▸ hx
    have hae : ∀ᵐ s : ℝ, k 0 (x 0) s ≠ 0 → Ψabs s ≠ ⊤ := by
      filter_upwards [ae_lt_top (hK0.eNorm.mul hΨm) hx1] with s hs h0 h1
      have hs' : ‖k 0 (x 0) s‖ₑ * Ψabs s < ⊤ := hs
      rw [h1] at hs'
      have : ‖k 0 (x 0) s‖ₑ ≠ 0 := by simpa using h0
      simp only [ne_eq, this, not_false_eq_true, ENNReal.mul_top, lt_self_iff_false] at hs'
    set Ψ : ℝ → ℂ := fun s => ∫ t : Fin d → ℝ,
      (∏ j : Fin d, k j.succ (x j.succ) (t j)) * f (Fin.cons s t) with hΨ
    have hFint : Integrable (fun y : Fin (d + 1) → ℝ => (∏ j, k j (x j) (y j)) * f y) := by
      refine ⟨?_, ?_⟩
      · exact ((Finset.measurable_prod _ fun j _ =>
          (hkm j (x j)).comp (measurable_pi_apply j)).stronglyMeasurable.mul
          hfm).aestronglyMeasurable
      · simp only [HasFiniteIntegral, eNorm_mul, eNorm_prod_complex]
        exact hx.lt_top
    have hslice : ∀ s : ℝ, ∫ t : Fin d → ℝ,
        (∏ j, k j (x j) ((Fin.cons s t : Fin (d + 1) → ℝ) j)) * f (Fin.cons s t) =
        k 0 (x 0) s * Ψ s := fun s => by
      rw [hΨ]
      simp only []
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have hΨint : Integrable (fun s => k 0 (x 0) s * Ψ s) := by
      have h1 := (integrable_finCons hFint).integral_prod_left
      refine h1.congr (Eventually.of_forall fun s => ?_)
      exact hslice s
    set H : (Fin (d + 1) → ℝ) → ℂ := ((List.finRange d).map Fin.succ).foldr
      (fun j g x => O j (fun s => g (Function.update x j s)) (x j)) f with hHdef
    have hH : ∀ s : ℝ, H (Function.update x 0 s) = (List.finRange d).foldr
        (fun j g' t => O j.succ (fun r => g' (Function.update t j r)) (t j))
        (fun t => f (Fin.cons s t)) (Fin.tail x) := fun s => by
      rw [hupd, hHdef]
      exact foldr_map_succ_cons O f s (List.finRange d) (Fin.tail x)
    have hgood : ∀ᵐ s : ℝ, k 0 (x 0) s * H (Function.update x 0 s) = k 0 (x 0) s * Ψ s := by
      filter_upwards [hae] with s hs
      by_cases h0 : k 0 (x 0) s = 0
      · simp only [h0, zero_mul]
      · congr 1
        rw [hH s]
        exact ih (fun j => k j.succ) hkm' (fun j => O j.succ) (fun j φ y => hO j.succ φ y)
          (hfs s) (Fin.tail x) (hs h0)
    rw [List.finRange_succ, List.foldr_cons]
    refine (hO 0 _ _ ?_).trans ?_
    · exact hΨint.congr (hgood.mono fun s hs => hs.symm)
    · calc ∫ s : ℝ, k 0 (x 0) s * H (Function.update x 0 s)
          = ∫ s : ℝ, k 0 (x 0) s * Ψ s := integral_congr_ae hgood
        _ = ∫ s : ℝ, ∫ t : Fin d → ℝ,
              (∏ j, k j (x j) ((Fin.cons s t : Fin (d + 1) → ℝ) j)) * f (Fin.cons s t) := by
            simp only [hslice]
        _ = ∫ y : Fin (d + 1) → ℝ, (∏ j, k j (x j) (y j)) * f y :=
            (integral_finCons_iter hFint).symm
        _ = tensorIntegral k f x := rfl

end Separate

section Final

variable {p : ℝ≥0∞}

/-- Operators acting in the separate variables compose to the product-kernel operator. -/
theorem foldr_update_ae_eq_tensorIntegral (hp : 1 < p) (hp' : p < ⊤) {k : Fin d → ℝ → ℝ → ℂ}
    (hk : ∀ j, IsSchurKernel (k j)) (O : Fin d → (ℝ → ℂ) → ℝ → ℂ)
    (hO : ∀ j (φ : ℝ → ℂ) (x : ℝ), Integrable (fun s => k j x s * φ s) →
      O j φ x = ∫ s, k j x s * φ s)
    {f : (Fin d → ℝ) → ℂ} (hfm : StronglyMeasurable f) (hf : MemLp f p volume) :
    (List.finRange d).foldr (fun j g x => O j (fun s => g (Function.update x j s)) (x j)) f
      =ᵐ[volume] tensorIntegral k f := by
  filter_upwards [ae_lintegral_kernel_lt_top hk hp hp' hfm hf] with x hx
  exact foldr_eq_tensorIntegral_aux k
    (fun j y => (hk j).measurable.comp (measurable_const.prodMk measurable_id)) O hO hfm x
    hx.ne

end Final

end FourierHaarMultipliers
