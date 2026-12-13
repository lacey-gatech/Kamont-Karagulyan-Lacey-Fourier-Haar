-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.StrongMaximalFunction
public import FourierHaarMultipliers.MaximalFunctionENNReal
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# API for the strong maximal operator on `ℝ≥0∞`-valued functions

Source: the strong maximal operator `M_q^S`, tex:385-387, in the form fixed by the author
rulings R6 (coordinate `0` is outermost) and R7 (iteration on `ℝ≥0∞`-valued functions), see
`docs/PROPOSAL-PHASE2-2026-12-12.md`. This module feeds the `d`-dimensional bound (pointd),
tex:487-491, which is proved by induction on `d`: peel off coordinate `0`.

* `eStrongMaximalFunction`: the iteration of the coordinate operators `M_q` on an
  `ℝ≥0∞`-valued function (project helper, not frozen); it agrees with the frozen
  `strongMaximalFunction` on `‖g‖ₑ` (`strongMaximalFunction_eq_eStrongMaximalFunction`);
* `eStrongMaximalFunction_zero`, `eStrongMaximalFunction_succ`: the recursion in the dimension,
  the inductive step being `M_q` in coordinate `0` of the `d`-dimensional operator applied to the
  slices `t ↦ φ (s, t)`;
* `measurePreserving_finCons`: splitting off coordinate `0` preserves Lebesgue measure;
* `eStrongMaximalFunction_congr_ae`: the operator only depends on the a.e.-class of `φ`;
* `measurable_eStrongMaximalFunction`: joint measurability in `(a, x)` of
  `eStrongMaximalFunction q (Φ (a, ·)) x` for jointly measurable `Φ`.

Joint measurability in a parameter `a` is needed because in the induction for (pointd) the
slice in coordinate `0` is the function `s ↦ eStrongMaximalFunction q (φ (s, ·)) x'`, where `s`
is an *outer* variable of the inner operator (it is not a maximal variable of it). To measure
the outer one-dimensional maximal function of this slice, and to apply Tonelli to it, one needs
the map `(s, x') ↦ eStrongMaximalFunction q (φ (s, ·)) x'` to be measurable on the product.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The strong maximal operator `M_q^S` (tex:385-387) on `ℝ≥0∞`-valued functions: the
coordinate operators `M_q` iterated, coordinate `0` outermost (project helper, not frozen). -/
noncomputable def eStrongMaximalFunction (q : ℝ) (φ : (Fin d → ℝ) → ℝ≥0∞) :
    (Fin d → ℝ) → ℝ≥0∞ :=
  (List.finRange d).foldr (coordMaximalFunction q) φ

/-- The frozen `strongMaximalFunction` is `eStrongMaximalFunction` of the norms (tex:385-387). -/
theorem strongMaximalFunction_eq_eStrongMaximalFunction (q : ℝ) (g : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    strongMaximalFunction q g x = eStrongMaximalFunction q (fun t => ‖g t‖ₑ) x := rfl

/-- In dimension `0` the operator is the identity (tex:385-387). -/
theorem eStrongMaximalFunction_zero (q : ℝ) (φ : (Fin 0 → ℝ) → ℝ≥0∞) (x : Fin 0 → ℝ) :
    eStrongMaximalFunction q φ x = φ x := by
  simp only [eStrongMaximalFunction, List.finRange_zero, List.foldr_nil]

private theorem foldr_coordMaximalFunction_slice (q : ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ≥0∞)
    (s : ℝ) (l : List (Fin d)) : ∀ x : Fin d → ℝ,
    (l.map Fin.succ).foldr (coordMaximalFunction q) φ (Fin.cons s x) =
      l.foldr (coordMaximalFunction q) (fun t => φ (Fin.cons s t)) x := by
  induction l with
  | nil => intro x; rfl
  | cons j l ih =>
    intro x
    simp only [List.map_cons, List.foldr_cons]
    rw [coordMaximalFunction, coordMaximalFunction]
    simp only [Fin.cons_succ, ← Fin.cons_update, ih]

/-- Recursion in the dimension: `M_q^S` in `d + 1` variables is `M_q` in coordinate `0` of the
`d`-dimensional operator applied to the slices (tex:385-387; used in (pointd), tex:487-491). -/
theorem eStrongMaximalFunction_succ (q : ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ≥0∞)
    (x : Fin (d + 1) → ℝ) :
    eStrongMaximalFunction q φ x =
      eMaximalFunction q
        (fun s => eStrongMaximalFunction q (fun t => φ (Fin.cons s t)) (Fin.tail x)) (x 0) := by
  rw [eStrongMaximalFunction, List.finRange_succ, List.foldr_cons,
    coordMaximalFunction_eq_eMaximalFunction]
  have hupd : ∀ s : ℝ, Function.update x 0 s = Fin.cons s (Fin.tail x) := fun s => by
    conv_lhs => rw [← Fin.cons_self_tail x]
    exact Fin.update_cons_zero _ _ _
  simp only [hupd, foldr_coordMaximalFunction_slice]
  rfl

/-- Splitting off coordinate `0` preserves Lebesgue measure. -/
theorem measurePreserving_finCons (d : ℕ) : MeasurePreserving
    (fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm _
  convert h using 1
  funext p
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

/-- The operator `M_q^S` only depends on the a.e.-class of `φ` (tex:385-387). -/
theorem eStrongMaximalFunction_congr_ae {q : ℝ} :
    ∀ {d : ℕ} {φ ψ : (Fin d → ℝ) → ℝ≥0∞}, φ =ᵐ[volume] ψ →
      ∀ x, eStrongMaximalFunction q φ x = eStrongMaximalFunction q ψ x := by
  intro d
  induction d with
  | zero =>
    intro φ ψ h x
    have hφψ : φ = ψ := by
      have h' : ∀ᵐ t ∂(volume : Measure (Fin 0 → ℝ)), φ t = ψ t := h
      rw [volume_pi, Measure.pi_of_empty _ x] at h'
      funext t
      rw [Subsingleton.elim t x]
      rwa [ae_dirac_eq, Filter.eventually_pure] at h'
    rw [hφψ]
  | succ d ih =>
    intro φ ψ h x
    rw [eStrongMaximalFunction_succ, eStrongMaximalFunction_succ]
    refine eMaximalFunction_congr_ae ?_ _
    have h1 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))),
        φ (Fin.cons p.1 p.2) = ψ (Fin.cons p.1 p.2) :=
      (measurePreserving_finCons d).quasiMeasurePreserving.ae h
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with s hs
    exact ih hs _

private theorem measurable_coordMaximalFunction {α : Type*} [MeasurableSpace α] {q : ℝ}
    (hq : 0 < q) (j : Fin d) {Φ : α × (Fin d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun p : α × (Fin d → ℝ) =>
      coordMaximalFunction q j (fun t => Φ (p.1, t)) p.2 := by
  simp only [coordMaximalFunction_eq_eMaximalFunction, eMaximalFunction_eq_iSup_rat hq]
  refine Measurable.iSup fun a => Measurable.iSup fun b =>
    Measurable.ite ?_ ?_ measurable_const
  · have hj : Measurable fun p : α × (Fin d → ℝ) => p.2 j :=
      (measurable_pi_apply (X := fun _ : Fin d => ℝ) j).comp measurable_snd
    change MeasurableSet ({p : α × (Fin d → ℝ) | (a : ℝ) < p.2 j} ∩ {p | p.2 j < (b : ℝ)})
    exact (measurableSet_lt measurable_const hj).inter (measurableSet_lt hj measurable_const)
  · refine Measurable.pow_const (Measurable.const_mul ?_ _) _
    refine Measurable.lintegral_prod_right'
      (f := fun z : (α × (Fin d → ℝ)) × ℝ => Φ (z.1.1, Function.update z.1.2 j z.2) ^ q) ?_
    refine (hΦ.comp ?_).pow_const q
    refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun i => ?_)
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne hij]
      exact (measurable_pi_apply (X := fun _ : Fin d => ℝ) i).comp
        (measurable_snd.comp measurable_fst)

/-- Joint measurability of `M_q^S` in a parameter and the point: if `Φ` is jointly measurable,
so is `(a, x) ↦ M_q^S (Φ (a, ·)) x` (tex:385-387; used in (pointd), tex:487-491). -/
theorem measurable_eStrongMaximalFunction {α : Type*} [MeasurableSpace α] {q : ℝ} (hq : 0 < q)
    {Φ : α × (Fin d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun p : α × (Fin d → ℝ) =>
      eStrongMaximalFunction q (fun t => Φ (p.1, t)) p.2 := by
  unfold eStrongMaximalFunction
  induction (List.finRange d) with
  | nil => exact hΦ
  | cons j l ih =>
    simp only [List.foldr_cons]
    exact measurable_coordMaximalFunction hq j
      (Φ := fun p : α × (Fin d → ℝ) =>
        l.foldr (coordMaximalFunction q) (fun t => Φ (p.1, t)) p.2) ih

end FourierHaarMultipliers
