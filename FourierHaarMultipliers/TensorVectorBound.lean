-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TransitionVectorBound

import FourierHaarMultipliers.DyadicIntervalAPI
import FourierHaarMultipliers.StrongMaximalFunctionAPI
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor

/-!
# Tensor-product vector bounds for the transition kernels

Blueprint §2, first bullet (`docs/BLUEPRINT-PHASE3-RD-2026-12-12.md`): support for the
proofs of Proposition P1 (tex:536-563) and Corollary C-smooth (tex:658-667).
The one-dimensional vector bounds of `TransitionVectorBound`
are iterated over the `d` coordinates (Tonelli and induction on `d`): the square function of
`∫ ∏_j |K_{h_j,n_j}(x_j,t_j)| φ_n(t) dt` is bounded on `L^p(ℝ^d)` with norm `C^d 2^{-c|h|_1}`,
and likewise for the transposed kernel.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

private lemma measurable_finCons' (d : ℕ) :
    Measurable fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) :=
  (measurePreserving_finCons d).measurable

private lemma lintegral_cons {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t = ∫⁻ s, ∫⁻ t' : Fin d → ℝ, F (Fin.cons s t') := by
  rw [← (measurePreserving_finCons d).lintegral_comp hF, Measure.volume_eq_prod,
    lintegral_prod (fun p : ℝ × (Fin d → ℝ) => F (Fin.cons p.1 p.2))
      (hF.comp (measurable_finCons' d)).aemeasurable]

private lemma lintegral_cons' {d : ℕ} {F : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t = ∫⁻ t' : Fin d → ℝ, ∫⁻ s, F (Fin.cons s t') := by
  rw [← (measurePreserving_finCons d).lintegral_comp hF, Measure.volume_eq_prod,
    lintegral_prod_symm (fun p : ℝ × (Fin d → ℝ) => F (Fin.cons p.1 p.2))
      (hF.comp (measurable_finCons' d)).aemeasurable]

private lemma measurable_prod_kernel {N : Type*} {d : ℕ} {κ : Fin d → N → ℝ → ℝ → ℝ≥0∞}
    (hκ : ∀ j n, Measurable (Function.uncurry (κ j n))) (n : N) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) => ∏ j, κ j n (q.1 j) (q.2 j) :=
  Finset.measurable_prod _ fun j _ =>
    (hκ j n).comp (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) => (q.1 j, q.2 j))
      (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))

private lemma measurable_outer {N : Type*} {p : ℝ} (E : Finset N) {d : ℕ}
    {κ : Fin d → N → ℝ → ℝ → ℝ≥0∞} (hκ : ∀ j n, Measurable (Function.uncurry (κ j n)))
    {φ : N → (Fin d → ℝ) → ℝ≥0∞} (hφ : ∀ n, Measurable (φ n)) :
    Measurable fun x : Fin d → ℝ =>
      (∑ n ∈ E, (∫⁻ t, (∏ j, κ j n (x j) (t j)) * φ n t) ^ (2 : ℝ)) ^ (p / 2) := by
  refine Measurable.pow_const (Finset.measurable_sum _ fun n _ => Measurable.pow_const ?_ _) _
  exact ((measurable_prod_kernel hκ n).mul ((hφ n).comp measurable_snd)).lintegral_prod_right'

private theorem tensor_abstract {N : Type*} {p : ℝ} (E : Finset N) (d : ℕ) :
    ∀ (κ : Fin d → N → ℝ → ℝ → ℝ≥0∞),
      (∀ j n, Measurable (Function.uncurry (κ j n))) → ∀ (D : Fin d → ℝ≥0∞),
      (∀ j (ψ : N → ℝ → ℝ≥0∞), (∀ n, Measurable (ψ n)) →
        ∫⁻ x, (∑ n ∈ E, (∫⁻ t, κ j n x t * ψ n t) ^ (2 : ℝ)) ^ (p / 2) ≤
          D j * ∫⁻ t, (∑ n ∈ E, ψ n t ^ (2 : ℝ)) ^ (p / 2)) →
      ∀ φ : N → (Fin d → ℝ) → ℝ≥0∞, (∀ n, Measurable (φ n)) →
        ∫⁻ x : Fin d → ℝ, (∑ n ∈ E, (∫⁻ t, (∏ j, κ j n (x j) (t j)) * φ n t) ^ (2 : ℝ)) ^ (p / 2) ≤
          (∏ j, D j) * ∫⁻ t, (∑ n ∈ E, φ n t ^ (2 : ℝ)) ^ (p / 2) := by
  induction d with
  | zero =>
    intro κ hκ D hD φ hφ
    rw [volume_pi, Measure.pi_of_empty _ (fun i => i.elim0)]
    simp only [lintegral_dirac, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact le_rfl
  | succ d ih =>
    intro κ hκ D hD φ hφ
    set ψ : N → (Fin d → ℝ) → ℝ → ℝ≥0∞ := fun n x' s =>
      ∫⁻ t' : Fin d → ℝ, (∏ j : Fin d, κ j.succ n (x' j) (t' j)) * φ n (Fin.cons s t') with hψ
    have hψm : ∀ n, Measurable fun z : (Fin d → ℝ) × ℝ => ψ n z.1 z.2 := by
      intro n
      have h1 : Measurable fun w : ((Fin d → ℝ) × ℝ) × (Fin d → ℝ) =>
          (∏ j : Fin d, κ j.succ n (w.1.1 j) (w.2 j)) * φ n (Fin.cons w.1.2 w.2) :=
        ((measurable_prod_kernel (κ := fun j => κ j.succ) (fun j => hκ j.succ) n).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          ((hφ n).comp ((measurable_finCons' d).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      exact h1.lintegral_prod_right'
    have hψs : ∀ n x', Measurable (ψ n x') := fun n x' =>
      (hψm n).comp (measurable_prodMk_left (x := x'))
    have hΦ : Measurable fun z : (Fin d → ℝ) × ℝ =>
        (∑ n ∈ E, ψ n z.1 z.2 ^ (2 : ℝ)) ^ (p / 2) :=
      Measurable.pow_const (Finset.measurable_sum _ fun n _ => (hψm n).pow_const _) _
    -- the splitting of the inner integral
    have hsplit : ∀ (x0 : ℝ) (x' : Fin d → ℝ),
        (∑ n ∈ E, (∫⁻ t, (∏ j, κ j n ((Fin.cons x0 x' : Fin (d + 1) → ℝ) j) (t j)) * φ n t)
          ^ (2 : ℝ)) ^ (p / 2) =
        (∑ n ∈ E, (∫⁻ s, κ 0 n x0 s * ψ n x' s) ^ (2 : ℝ)) ^ (p / 2) := by
      intro x0 x'
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      have hF : Measurable fun t : Fin (d + 1) → ℝ =>
          (∏ j, κ j n ((Fin.cons x0 x' : Fin (d + 1) → ℝ) j) (t j)) * φ n t :=
        (Finset.measurable_prod _ fun j _ =>
          (hκ j n).comp (measurable_const.prodMk (measurable_pi_apply j))).mul (hφ n)
      rw [lintegral_cons hF]
      refine lintegral_congr fun s => ?_
      have hm : Measurable fun t' : Fin d → ℝ =>
          (∏ j : Fin d, κ j.succ n (x' j) (t' j)) * φ n (Fin.cons s t') :=
        ((Finset.measurable_prod _ fun j _ =>
          (hκ j.succ n).comp (measurable_const.prodMk (measurable_pi_apply j)))).mul
          ((hφ n).comp ((measurable_finCons' d).comp (measurable_const.prodMk measurable_id)))
      have e : ∀ t' : Fin d → ℝ,
          (∏ j, κ j n ((Fin.cons x0 x' : Fin (d + 1) → ℝ) j) ((Fin.cons s t' : Fin (d + 1) → ℝ) j))
            * φ n (Fin.cons s t') =
          κ 0 n x0 s * ((∏ j : Fin d, κ j.succ n (x' j) (t' j)) * φ n (Fin.cons s t')) :=
        fun t' => by
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [mul_assoc]
      simp only [e]
      rw [lintegral_const_mul _ hm]
    have hA := measurable_outer (p := p) E hκ hφ
    calc ∫⁻ x : Fin (d + 1) → ℝ, (∑ n ∈ E, (∫⁻ t, (∏ j, κ j n (x j) (t j)) * φ n t) ^ (2 : ℝ))
          ^ (p / 2)
        = ∫⁻ x' : Fin d → ℝ, ∫⁻ x0, (∑ n ∈ E, (∫⁻ s, κ 0 n x0 s * ψ n x' s) ^ (2 : ℝ))
          ^ (p / 2) := by
          rw [lintegral_cons' hA]
          simp only [hsplit]
      _ ≤ ∫⁻ x' : Fin d → ℝ, D 0 * ∫⁻ s, (∑ n ∈ E, ψ n x' s ^ (2 : ℝ)) ^ (p / 2) :=
          lintegral_mono fun x' => hD 0 (fun n => ψ n x') (fun n => hψs n x')
      _ = D 0 * ∫⁻ x' : Fin d → ℝ, ∫⁻ s, (∑ n ∈ E, ψ n x' s ^ (2 : ℝ)) ^ (p / 2) :=
          lintegral_const_mul _ hΦ.lintegral_prod_right'
      _ = D 0 * ∫⁻ s, ∫⁻ x' : Fin d → ℝ, (∑ n ∈ E, ψ n x' s ^ (2 : ℝ)) ^ (p / 2) := by
          rw [lintegral_lintegral_swap hΦ.aemeasurable]
      _ ≤ D 0 * ∫⁻ s, (∏ j : Fin d, D j.succ) *
            ∫⁻ t' : Fin d → ℝ, (∑ n ∈ E, φ n (Fin.cons s t') ^ (2 : ℝ)) ^ (p / 2) := by
          gcongr with s
          exact ih (fun j => κ j.succ) (fun j n => hκ j.succ n) (fun j => D j.succ)
            (fun j ψ' hψ' => hD j.succ ψ' hψ') (fun n t' => φ n (Fin.cons s t'))
            (fun n => (hφ n).comp ((measurable_finCons' d).comp
              (measurable_const.prodMk measurable_id)))
      _ = (∏ j, D j) * ∫⁻ t, (∑ n ∈ E, φ n t ^ (2 : ℝ)) ^ (p / 2) := by
          have hG : Measurable fun t : Fin (d + 1) → ℝ => (∑ n ∈ E, φ n t ^ (2 : ℝ)) ^ (p / 2) :=
            Measurable.pow_const (Finset.measurable_sum _ fun n _ => (hφ n).pow_const _) _
          have hs : Measurable fun s : ℝ => ∫⁻ t' : Fin d → ℝ,
              (∑ n ∈ E, φ n (Fin.cons s t') ^ (2 : ℝ)) ^ (p / 2) :=
            (hG.comp (measurable_finCons' d)).lintegral_prod_right'
          rw [lintegral_const_mul _ hs, lintegral_cons hG, Fin.prod_univ_succ, mul_assoc]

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

private lemma prod_two_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ j ∈ s, (2 : ℝ≥0∞) ^ (f j) = (2 : ℝ≥0∞) ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, ENNReal.rpow_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ENNReal.rpow_add _ _ (by norm_num)
      (by norm_num), ih]

/-- **Tensor vector bound** (blueprint §2, first bullet; tex:547-562): the one-dimensional
vector bound `lintegral_sum_sq_transitionKernel_le` iterated over the `d` coordinates. -/
theorem lintegral_sum_sq_tensorTransition_le {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (μ : ℝ), 0 < μ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (E : Finset (Fin d → ℤ)) (h : Fin d → ℤ) (φ : (Fin d → ℤ) → (Fin d → ℝ) → ℝ≥0∞),
          (∀ n, Measurable (φ n)) →
          ∫⁻ x : Fin d → ℝ, (∑ n ∈ E,
              (∫⁻ t, (∏ j, ‖transitionKernel K (h j) (n j) (x j) (t j)‖ₑ) * φ n t)
              ^ (2 : ℝ)) ^ (p / 2) ≤
            C * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) *
              ∫⁻ t, (∑ n ∈ E, φ n t ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨c, hc, H⟩ := lintegral_sum_sq_transitionKernel_le hδ hp
  refine ⟨c, hc, fun d μ hμ => ?_⟩
  obtain ⟨C, hC, H1⟩ := H μ hμ
  refine ⟨C ^ d, ENNReal.pow_ne_top hC, fun K hK E h φ hφ => ?_⟩
  have key := tensor_abstract (p := p) E d
    (fun j (n : Fin d → ℤ) x t => ‖transitionKernel K (h j) (n j) x t‖ₑ)
    (fun j n => (measurable_uncurry_transitionKernel hK (h j) (n j)).eNorm)
    (fun j => C * (2 : ℝ≥0∞) ^ (-c * |((h j : ℤ) : ℝ)|)) ?_ φ hφ
  · refine key.trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [prod_two_rpow, ← Finset.mul_sum]
  · intro j ψ hψ
    have := H1 K hK E (fun i => i.1 j) (h j) (fun i => ψ i.1) (fun i => hψ i.1)
    refine (lintegral_congr fun x => ?_).trans_le (this.trans_eq ?_)
    · exact congrArg (· ^ (p / 2)) (Finset.sum_coe_sort E (fun n =>
        (∫⁻ t, ‖transitionKernel K (h j) (n j) x t‖ₑ * ψ n t) ^ (2 : ℝ))).symm
    · exact congrArg (C * 2 ^ (-c * |((h j : ℤ) : ℝ)|) * ·) (lintegral_congr fun t =>
        congrArg (· ^ (p / 2)) (Finset.sum_coe_sort E (fun n => ψ n t ^ (2 : ℝ))))

/-- **Tensor vector bound, transposed kernel** (blueprint §2, first bullet), used for Corollary
C-smooth (tex:658-667). -/
theorem lintegral_sum_sq_tensorTransition_transpose_le {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (μ : ℝ), 0 < μ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (E : Finset (Fin d → ℤ)) (h : Fin d → ℤ) (φ : (Fin d → ℤ) → (Fin d → ℝ) → ℝ≥0∞),
          (∀ n, Measurable (φ n)) →
          ∫⁻ t : Fin d → ℝ, (∑ n ∈ E,
              (∫⁻ x, (∏ j, ‖transitionKernel K (h j) (n j) (x j) (t j)‖ₑ) * φ n x)
              ^ (2 : ℝ)) ^ (p / 2) ≤
            C * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) *
              ∫⁻ x, (∑ n ∈ E, φ n x ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨c, hc, H⟩ := lintegral_sum_sq_transitionKernel_transpose_le hδ hp
  refine ⟨c, hc, fun d μ hμ => ?_⟩
  obtain ⟨C, hC, H1⟩ := H μ hμ
  refine ⟨C ^ d, ENNReal.pow_ne_top hC, fun K hK E h φ hφ => ?_⟩
  have key := tensor_abstract (p := p) E d
    (fun j (n : Fin d → ℤ) a b => ‖transitionKernel K (h j) (n j) b a‖ₑ)
    (fun j n => ((measurable_uncurry_transitionKernel hK (h j) (n j)).comp
      measurable_swap).eNorm)
    (fun j => C * (2 : ℝ≥0∞) ^ (-c * |((h j : ℤ) : ℝ)|)) ?_ φ hφ
  · refine key.trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [prod_two_rpow, ← Finset.mul_sum]
  · intro j ψ hψ
    have := H1 K hK E (fun i => i.1 j) (h j) (fun i => ψ i.1) (fun i => hψ i.1)
    refine (lintegral_congr fun x => ?_).trans_le (this.trans_eq ?_)
    · exact congrArg (· ^ (p / 2)) (Finset.sum_coe_sort E (fun n =>
        (∫⁻ t, ‖transitionKernel K (h j) (n j) t x‖ₑ * ψ n t) ^ (2 : ℝ))).symm
    · exact congrArg (C * 2 ^ (-c * |((h j : ℤ) : ℝ)|) * ·) (lintegral_congr fun t =>
        congrArg (· ^ (p / 2)) (Finset.sum_coe_sort E (fun n => ψ n t ^ (2 : ℝ))))

end FourierHaarMultipliers
