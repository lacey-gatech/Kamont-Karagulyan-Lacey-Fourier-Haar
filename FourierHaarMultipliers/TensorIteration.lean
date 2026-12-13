-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.KernelFamily
public import FourierHaarMultipliers.MaximalFunctionENNReal
public import FourierHaarMultipliers.StrongMaximalFunctionAPI
public import FourierHaarMultipliers.Frozen.TransitionKernel

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterating one-dimensional kernel bounds over the coordinates

Support for the `d`-dimensional pointwise bound (pointd), tex:487-491. If the one-dimensional
kernels `k j` satisfy `∫ ‖k j‖ φ ≤ B * P j * M_q φ (x j)` for every `ℝ≥0∞`-valued `φ`, then the
product kernel satisfies the corresponding bound against the iterated maximal function
`eStrongMaximalFunction` (Tonelli plus induction on the dimension).
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

/-- The transition kernel `t ↦ K_{h,n}(x,t)` of an adapted kernel family is measurable. -/
theorem IsAdaptedKernelFamily.measurable_transitionKernel {μ δ : ℝ} {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K) (h n : ℤ) (x : ℝ) :
    Measurable (transitionKernel K h n x) := by
  unfold transitionKernel
  have hi : ∀ s : Set ℝ, Measurable fun t : ℝ => ∫ u in s, K (n + h) u t := fun s =>
    (StronglyMeasurable.integral_prod_left' (μ := volume.restrict s)
      (f := fun p : ℝ × ℝ => K (n + h) p.1 p.2)
      (hK.measurable _).stronglyMeasurable).measurable
  exact ((hi _).const_smul ((2 : ℝ) ^ n)).sub ((hi _).const_smul ((2 : ℝ) ^ (n - 1)))

private lemma measurable_prod_eNorm {m : ℕ} {k : Fin m → ℝ → ℂ} (hk : ∀ j, Measurable (k j)) :
    Measurable fun t : Fin m → ℝ => ∏ j, ‖k j (t j)‖ₑ :=
  Finset.measurable_prod _ fun j _ => ((hk j).comp (measurable_pi_apply j)).eNorm

private lemma measurable_finCons (d : ℕ) :
    Measurable fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) :=
  (measurePreserving_finCons d).measurable

/-- The inner integral for a fixed value `s` of the outer variable: the first factor is pulled
out and the induction hypothesis is applied to the remaining coordinates. -/
private lemma lintegral_slice_le {q : ℝ} {B : ℝ≥0∞} {d : ℕ} {k : Fin (d + 1) → ℝ → ℂ}
    (hk : ∀ j, Measurable (k j)) {P : Fin (d + 1) → ℝ≥0∞} {x : Fin (d + 1) → ℝ}
    (ih : ∀ ψ : (Fin d → ℝ) → ℝ≥0∞, Measurable ψ →
      ∫⁻ t, (∏ j : Fin d, ‖k j.succ (t j)‖ₑ) * ψ t ≤
        B ^ d * (∏ j : Fin d, P j.succ) * eStrongMaximalFunction q ψ (Fin.tail x))
    {φ : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (s : ℝ) :
    ∫⁻ t : Fin d → ℝ, (∏ j, ‖k j ((Fin.cons s t : Fin (d + 1) → ℝ) j)‖ₑ) * φ (Fin.cons s t) ≤
      (B ^ d * ∏ j : Fin d, P j.succ) *
        (‖k 0 s‖ₑ * eStrongMaximalFunction q (fun t => φ (Fin.cons s t)) (Fin.tail x)) := by
  have hm : Measurable fun t : Fin d → ℝ => φ (Fin.cons s t) :=
    hφ.comp ((measurable_finCons d).comp measurable_prodMk_left)
  have e : ∀ t : Fin d → ℝ,
      (∏ j, ‖k j ((Fin.cons s t : Fin (d + 1) → ℝ) j)‖ₑ) * φ (Fin.cons s t) =
      ‖k 0 s‖ₑ * ((∏ j : Fin d, ‖k j.succ (t j)‖ₑ) * φ (Fin.cons s t)) := fun t => by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc]
  simp only [e]
  have hm2 : Measurable fun t : Fin d → ℝ =>
      (∏ j : Fin d, ‖k j.succ (t j)‖ₑ) * φ (Fin.cons s t) :=
    (measurable_prod_eNorm fun j => hk j.succ).mul hm
  rw [lintegral_const_mul _ hm2]
  calc _ ≤ ‖k 0 s‖ₑ * (B ^ d * (∏ j : Fin d, P j.succ) *
          eStrongMaximalFunction q (fun t => φ (Fin.cons s t)) (Fin.tail x)) := by
        gcongr
        exact ih _ hm
    _ = _ := by ring

/-- **Iterated kernel bound** (Tonelli and induction on `d`; the mechanism behind (pointd),
tex:487-491): one-dimensional bounds `∫ ‖k j‖ φ ≤ B P_j M_q φ (x_j)` in each coordinate give
`∫ ∏_j ‖k j (t j)‖ φ ≤ B^d ∏ P_j · (M_q^S φ)(x)` for the iterated maximal function. -/
theorem lintegral_prod_eNorm_mul_le {q : ℝ} (hq : 0 < q) (B : ℝ≥0∞) {d : ℕ}
    {k : Fin d → ℝ → ℂ} (hk : ∀ j, Measurable (k j)) (P : Fin d → ℝ≥0∞) (x : Fin d → ℝ)
    (H : ∀ j (φ : ℝ → ℝ≥0∞), AEMeasurable φ →
      ∫⁻ t, ‖k j t‖ₑ * φ t ≤ B * P j * eMaximalFunction q φ (x j))
    {φ : (Fin d → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, (∏ j, ‖k j (t j)‖ₑ) * φ t ≤
      B ^ d * (∏ j, P j) * eStrongMaximalFunction q φ x := by
  induction d with
  | zero =>
    rw [volume_pi, Measure.pi_of_empty _ x]
    simp only [lintegral_dirac, Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero,
      eStrongMaximalFunction_zero]
    exact le_rfl
  | succ d ih =>
    have hF : Measurable fun t : Fin (d + 1) → ℝ => (∏ j, ‖k j (t j)‖ₑ) * φ t :=
      (measurable_prod_eNorm hk).mul hφ
    rw [← (measurePreserving_finCons d).lintegral_comp hF, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × (Fin d → ℝ) =>
        (∏ j, ‖k j ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) j)‖ₑ) * φ (Fin.cons p.1 p.2))
        (hF.comp (measurable_finCons d)).aemeasurable]
    set ψ : ℝ → ℝ≥0∞ := fun s =>
      eStrongMaximalFunction q (fun t => φ (Fin.cons s t)) (Fin.tail x) with hψ
    have hψm : Measurable ψ :=
      (measurable_eStrongMaximalFunction hq (Φ := fun p : ℝ × (Fin d → ℝ) => φ (Fin.cons p.1 p.2))
        (hφ.comp (measurable_finCons d))).comp (measurable_id.prodMk measurable_const)
    have ih' := fun ψ' (hψ' : Measurable ψ') =>
      ih (fun j => hk j.succ) (fun j => P j.succ) (Fin.tail x) (fun j => H j.succ) hψ'
    calc _ ≤ ∫⁻ s, (B ^ d * ∏ j : Fin d, P j.succ) * (‖k 0 s‖ₑ * ψ s) :=
          lintegral_mono fun s => lintegral_slice_le hk ih' hφ s
      _ = (B ^ d * ∏ j : Fin d, P j.succ) * ∫⁻ s, ‖k 0 s‖ₑ * ψ s :=
          lintegral_const_mul _ ((hk 0).eNorm.mul hψm)
      _ ≤ (B ^ d * ∏ j : Fin d, P j.succ) * (B * P 0 * eMaximalFunction q ψ (x 0)) := by
          gcongr
          exact H 0 ψ hψm.aemeasurable
      _ = _ := by rw [eStrongMaximalFunction_succ, Fin.prod_univ_succ]; ring

end FourierHaarMultipliers
