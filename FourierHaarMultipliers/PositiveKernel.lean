-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Square functions of positive kernels

Groundwork for Phase 3 (blueprint `docs/BLUEPRINT-PHASE3-2026-12-12.md`, section 2, with the
repairs of `docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md`, section 2). There is no statement in
the paper for these results. They serve the vector bounds that replace the Fefferman-Stein
step (tex:387-394, used at tex:556-557); they are pure
measure theory for `ℝ≥0∞`-valued kernels on an s-finite measure space.

For a finite family of measurable kernels `k i`, set `P_i φ (x) = ∫⁻ t, k i x t * φ t`.

* `lintegral_sum_sq_kernel_le_of_two_lt` (blueprint 2a): the `L^p`-bound for `p > 2` from a
  dominating operator `N` bounded on `L^{(p/2)'}`;
* `lintegral_sum_sq_kernel_le_two` (blueprint 2b): the `p = 2` bound from rows and columns;
* `lintegral_sum_sq_kernel_le_of_transpose` (blueprint 2c): duality, from the bound for the
  transposed family at the conjugate exponent.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

section PositiveKernel

variable {α ι : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν] [Fintype ι]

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

private lemma measurable_lintegral_kernel_left {k : α → α → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) {ψ : α → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable fun t => ∫⁻ x, k x t * ψ x ∂ν := by
  have : Measurable fun z : α × α => k z.2 z.1 * ψ z.2 :=
    ((hk.comp measurable_swap).mul (hψ.comp measurable_snd))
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

private lemma rpow_sum_sq_le {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y : ι → ℝ≥0∞,
      (∑ i, y i ^ (2 : ℝ)) ^ r ≤ C * ∑ i, y i ^ (2 * r) := by
  rcases le_or_gt 1 r with h | h
  · refine ⟨(Fintype.card ι : ℝ≥0∞) ^ (r - 1), ?_, fun y => ?_⟩
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
    · have := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
        (fun i => y i ^ (2 : ℝ)) h
      simpa only [← ENNReal.rpow_mul, Finset.card_univ] using this
  · classical
    refine ⟨1, ENNReal.one_ne_top, fun y => ?_⟩
    rw [one_mul]
    have key : ∀ s : Finset ι, (∑ i ∈ s, y i ^ (2 : ℝ)) ^ r ≤ ∑ i ∈ s, y i ^ (2 * r) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hr, le_refl]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        refine (ENNReal.rpow_add_le_add_rpow _ _ hr.le h.le).trans ?_
        rw [← ENNReal.rpow_mul]
        exact add_le_add le_rfl ih
    exact key _

private lemma lintegral_sum_sq_ne_top {k : ι → α → α → ℝ≥0∞}
    (hk : ∀ i, Measurable (Function.uncurry (k i))) {a a' : ℝ≥0∞} (ha : a ≠ ⊤) (ha' : a' ≠ ⊤)
    (hrow : ∀ i x, ∫⁻ t, k i x t ∂ν ≤ a) (hcol : ∀ i t, ∫⁻ x, k i x t ∂ν ≤ a')
    {r : ℝ} (hr : 1 / 2 ≤ r) {φ : ι → α → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i))
    (hY : ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ r ∂ν ≠ ⊤) :
    ∫⁻ x, (∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ)) ^ r ∂ν ≠ ⊤ := by
  obtain ⟨C, hC, hCle⟩ := rpow_sum_sq_le (ι := ι) (by linarith : 0 < r)
  set Y := ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ r ∂ν with hYdef
  have h2r : 1 ≤ 2 * r := by linarith
  have hyi : ∀ i, ∫⁻ x, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 * r) ∂ν ≤ a ^ (2 * r - 1) * a' * Y := by
    intro i
    refine (lintegral_rpow_kernel_le (hk i) (hrow i) (hcol i) h2r (hφ i)).trans ?_
    refine mul_le_mul' le_rfl (lintegral_mono fun t => ?_)
    rw [ENNReal.rpow_mul]
    refine ENNReal.rpow_le_rpow ?_ (by linarith)
    exact Finset.single_le_sum (f := fun j => φ j t ^ (2 : ℝ)) (fun j _ => zero_le)
      (Finset.mem_univ i)
  have hc0 : a ^ (2 * r - 1) * a' * Y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ha) ha')
      hY
  have hmeas : ∀ i, Measurable fun x => (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 * r) := fun i =>
    (measurable_lintegral_kernel (hk i) (hφ i)).pow_const _
  have hle : ∫⁻ x, (∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ)) ^ r ∂ν ≤
      C * ∑ _i : ι, a ^ (2 * r - 1) * a' * Y := by
    calc ∫⁻ x, (∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ)) ^ r ∂ν
        ≤ ∫⁻ x, C * ∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 * r) ∂ν :=
          lintegral_mono fun x => hCle _
      _ = C * ∑ i, ∫⁻ x, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 * r) ∂ν := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmeas i),
            lintegral_finsetSum _ fun i _ => hmeas i]
      _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hyi i)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ?_) hle
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc0

omit [SFinite ν] [Fintype ι] in
private lemma le_mul_rpow_of_le {X Y A c : ℝ≥0∞} {r s : ℝ} (h : r.HolderConjugate s)
    (hA : A ≠ ⊤) (hc : c ≠ ⊤) (hX : Y ≠ ⊤ → X ≠ ⊤)
    (hle : X ≤ A * (Y ^ (1 / r) * (c * X) ^ (1 / s))) :
    X ≤ A ^ r * c ^ (r / s) * Y := by
  have hr := h.pos
  have hs := h.symm.pos
  have hrs : 1 / r + 1 / s = 1 := by simpa using h.one_div_add_one_div
  have hrs' : r / s = r - 1 := h.div_conj_eq_sub_one
  by_cases hY : Y = ⊤
  · by_cases hz : A ^ r * c ^ (r / s) = 0
    · have hX0 : X = 0 := by
        rcases mul_eq_zero.1 hz with h1 | h1
        · have hA0 : A = 0 := by
            rcases ENNReal.rpow_eq_zero_iff.1 h1 with ⟨h2, _⟩ | ⟨_, h3⟩
            · exact h2
            · exact absurd h3 (not_lt.2 hr.le)
          rw [hA0, zero_mul] at hle
          exact le_zero_iff.1 hle
        · have hc0 : c = 0 := by
            rcases ENNReal.rpow_eq_zero_iff.1 h1 with ⟨h2, _⟩ | ⟨_, h3⟩
            · exact h2
            · have : 0 < r / s := div_pos hr hs
              exact absurd h3 (not_lt.2 this.le)
          have h0 : (c * X) ^ (1 / s) = 0 := by
            rw [hc0, zero_mul, ENNReal.zero_rpow_of_pos (one_div_pos.2 hs)]
          rw [h0, mul_zero, mul_zero] at hle
          exact le_zero_iff.1 hle
      rw [hX0]; exact zero_le
    · rw [hY, ENNReal.mul_top hz]; exact le_top
  · have hXt := hX hY
    by_cases hX0 : X = 0
    · rw [hX0]; exact zero_le
    set Z := A * (Y ^ (1 / r) * c ^ (1 / s)) with hZ
    have hZt : Z ≠ ⊤ := ENNReal.mul_ne_top hA (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hr).le hY)
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hs).le hc))
    have h1 : X ≤ Z * X ^ (1 / s) := by
      refine hle.trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hs).le, hZ]
      ring
    have h2 : X = X ^ (1 / r) * X ^ (1 / s) := by
      rw [← ENNReal.rpow_add _ _ hX0 hXt, hrs, ENNReal.rpow_one]
    have hXs0 : X ^ (1 / s) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hX0) hXt).ne'
    have hXst : X ^ (1 / s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hs).le hXt
    have h3 : X ^ (1 / r) ≤ Z :=
      (ENNReal.mul_le_mul_iff_left hXs0 hXst).1 (h2.symm.le.trans h1)
    calc X = (X ^ (1 / r)) ^ r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      _ ≤ Z ^ r := ENNReal.rpow_le_rpow h3 hr.le
      _ = A ^ r * c ^ (r / s) * Y := by
            rw [hZ, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
              ENNReal.rpow_one, one_div_mul_eq_div]
            ring

private lemma ae_lintegral_kernel_eq_zero {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    (hcol : ∀ᵐ t ∂ν, ∫⁻ x, k x t ∂ν = 0) (φ : α → ℝ≥0∞) :
    ∀ᵐ x ∂ν, ∫⁻ t, k x t * φ t ∂ν = 0 := by
  have hkx : ∀ x, Measurable (k x) := fun x => hk.comp measurable_prodMk_left
  have h1 : ∫⁻ t, ∫⁻ x, k x t ∂ν ∂ν = 0 := by
    rw [lintegral_congr_ae hcol]
    simp only [lintegral_zero]
  have h2 : ∫⁻ x, ∫⁻ t, k x t ∂ν ∂ν = 0 := by
    rw [lintegral_lintegral_swap hk.aemeasurable]
    exact h1
  have hm : Measurable fun x => ∫⁻ t, k x t ∂ν := by
    have : Measurable fun z : α × α => k z.1 z.2 := hk
    exact this.lintegral_prod_right'
  have h3 := (lintegral_eq_zero_iff hm).1 h2
  filter_upwards [h3] with x hx
  have hx' : ∫⁻ t, k x t ∂ν = 0 := hx
  have h4 : ∀ᵐ t ∂ν, k x t = 0 := (lintegral_eq_zero_iff (hkx x)).1 hx'
  calc ∫⁻ t, k x t * φ t ∂ν = ∫⁻ _t, (0 : ℝ≥0∞) ∂ν :=
        lintegral_congr_ae (h4.mono fun t ht => by simp only [ht, zero_mul])
    _ = 0 := lintegral_zero

/-- Blueprint 2b (`p = 2`): rows `≤ a` and columns `≤ a'` give
`∫ Σ (P_i φ_i)² ≤ a a' ∫ Σ φ_i²`. -/
theorem lintegral_sum_sq_kernel_le_two {k : ι → α → α → ℝ≥0∞}
    (hk : ∀ i, Measurable (Function.uncurry (k i))) {a a' : ℝ≥0∞}
    (hrow : ∀ i x, ∫⁻ t, k i x t ∂ν ≤ a) (hcol : ∀ i t, ∫⁻ x, k i x t ∂ν ≤ a')
    {φ : ι → α → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ x, ∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ) ∂ν ≤
      a * a' * ∫⁻ t, ∑ i, φ i t ^ (2 : ℝ) ∂ν := by
  have e : (2 : ℝ) - 1 = 1 := by norm_num
  calc ∫⁻ x, ∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ) ∂ν
      = ∑ i, ∫⁻ x, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ) ∂ν :=
        lintegral_finsetSum _ fun i _ =>
          (measurable_lintegral_kernel (hk i) (hφ i)).pow_const _
    _ ≤ ∑ i, a * a' * ∫⁻ t, φ i t ^ (2 : ℝ) ∂ν := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := lintegral_rpow_kernel_le (hk i) (hrow i) (hcol i) (r := 2) (by norm_num)
          (hφ i)
        rwa [e, ENNReal.rpow_one] at h
    _ = a * a' * ∫⁻ t, ∑ i, φ i t ^ (2 : ℝ) ∂ν := by
        rw [lintegral_finsetSum _ fun i _ => (hφ i).pow_const _, Finset.mul_sum]

/-- Blueprint 2a (square function of positive kernels, `p > 2`): rows `≤ a`, columns `≤ a'`, a
dominating operator `N` with `∫ k i x t * w x ≤ b * N w t` and `∫ (N w)^s ≤ c ∫ w^s` for
`s = p / (p - 2)` give `∫ (Σ (P_i φ_i)²)^(p/2) ≤ (a b)^(p/2) c^(p/2-1) ∫ (Σ φ_i²)^(p/2)`. -/
theorem lintegral_sum_sq_kernel_le_of_two_lt {p : ℝ} (hp : 2 < p) {k : ι → α → α → ℝ≥0∞}
    (hk : ∀ i, Measurable (Function.uncurry (k i))) {a a' b c : ℝ≥0∞}
    (ha : a ≠ ⊤) (ha' : a' ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hrow : ∀ i x, ∫⁻ t, k i x t ∂ν ≤ a) (hcol : ∀ i t, ∫⁻ x, k i x t ∂ν ≤ a')
    {N : (α → ℝ≥0∞) → α → ℝ≥0∞} (hN : ∀ w, Measurable w → Measurable (N w))
    (hdom : ∀ i w, Measurable w → ∀ t, ∫⁻ x, k i x t * w x ∂ν ≤ b * N w t)
    (hNs : ∀ w, Measurable w → ∫⁻ t, N w t ^ (p / (p - 2)) ∂ν ≤ c * ∫⁻ t, w t ^ (p / (p - 2)) ∂ν)
    {φ : ι → α → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ x, (∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ)) ^ (p / 2) ∂ν ≤
      (a * b) ^ (p / 2) * c ^ (p / 2 - 1) * ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ (p / 2) ∂ν := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = p / 2 := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hr]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = r / (r - 1) := ⟨_, rfl⟩
  have hrs : r.HolderConjugate s := hs ▸ Real.HolderConjugate.conjExponent hr1
  have hps : p / (p - 2) = s := by
    rw [hs, hr]
    have : p - 2 ≠ 0 := by linarith
    field_simp
  rw [← hr]
  rw [hps] at hNs
  obtain ⟨y, hy⟩ : ∃ y : ι → α → ℝ≥0∞, y = fun i x => ∫⁻ t, k i x t * φ i t ∂ν := ⟨_, rfl⟩
  have hym : ∀ i, Measurable (y i) := fun i => hy ▸ measurable_lintegral_kernel (hk i) (hφ i)
  obtain ⟨F, hF⟩ : ∃ F : α → ℝ≥0∞, F = fun x => ∑ i, y i x ^ (2 : ℝ) := ⟨_, rfl⟩
  have hFm : Measurable F := hF ▸ Finset.measurable_sum _ fun i _ => (hym i).pow_const _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : α → ℝ≥0∞, Φ = fun t => ∑ i, φ i t ^ (2 : ℝ) := ⟨_, rfl⟩
  have hΦm : Measurable Φ := hΦ ▸ Finset.measurable_sum _ fun i _ => (hφ i).pow_const _
  have hgoal : ∫⁻ x, (∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ)) ^ r ∂ν = ∫⁻ x, F x ^ r ∂ν := by
    subst hF hy; rfl
  have hY : ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ r ∂ν = ∫⁻ t, Φ t ^ r ∂ν := by subst hΦ; rfl
  rw [hgoal, hY]
  have hX : ∫⁻ t, Φ t ^ r ∂ν ≠ ⊤ → ∫⁻ x, F x ^ r ∂ν ≠ ⊤ := by
    intro h
    rw [← hgoal]
    exact lintegral_sum_sq_ne_top hk ha ha' hrow hcol (by linarith) hφ (hY ▸ h)
  obtain ⟨w, hw⟩ : ∃ w : α → ℝ≥0∞, w = fun x => F x ^ (r - 1) := ⟨_, rfl⟩
  have hwm : Measurable w := hw ▸ hFm.pow_const _
  have hNm : Measurable (N w) := hN w hwm
  have hFw : ∀ x, F x ^ r = F x * w x := by
    intro x
    have h1 := ENNReal.rpow_add_of_nonneg (x := F x) 1 (r - 1) zero_le_one (by linarith)
    rw [ENNReal.rpow_one, show (1 : ℝ) + (r - 1) = r by ring] at h1
    rw [h1, hw]
  have hws : ∀ x, w x ^ s = F x ^ r := by
    intro x
    rw [hw, ← ENNReal.rpow_mul]
    congr 1
    have : (r - 1) * s = r := by
      rw [hs]; field_simp
    exact this
  have hstepC : ∀ i, ∫⁻ x, y i x ^ (2 : ℝ) * w x ∂ν ≤
      a * (b * ∫⁻ t, φ i t ^ (2 : ℝ) * N w t ∂ν) := by
    intro i
    have hkx : ∀ x, Measurable (k i x) := fun x => (hk i).comp measurable_prodMk_left
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    have hpt : ∀ x, y i x ^ (2 : ℝ) ≤ a * ∫⁻ t, k i x t * φ i t ^ (2 : ℝ) ∂ν := by
      intro x
      have h := rpow_lintegral_mul_le (ν := ν) (hkx x) (r := 2) (by norm_num) (hφ i)
      rw [e, ENNReal.rpow_one] at h
      rw [hy]
      exact h.trans (mul_le_mul_left (hrow i x) _)
    have hφ2 : Measurable fun t => φ i t ^ (2 : ℝ) := (hφ i).pow_const _
    calc ∫⁻ x, y i x ^ (2 : ℝ) * w x ∂ν
        ≤ ∫⁻ x, a * (w x * ∫⁻ t, k i x t * φ i t ^ (2 : ℝ) ∂ν) ∂ν := by
          refine lintegral_mono fun x => ?_
          calc y i x ^ (2 : ℝ) * w x ≤ (a * ∫⁻ t, k i x t * φ i t ^ (2 : ℝ) ∂ν) * w x :=
                mul_le_mul_left (hpt x) _
            _ = _ := by ring
      _ = a * ∫⁻ t, φ i t ^ (2 : ℝ) * ∫⁻ x, k i x t * w x ∂ν ∂ν := by
          rw [lintegral_const_mul, lintegral_duality (hk i) hφ2 hwm]
          exact hwm.mul (measurable_lintegral_kernel (hk i) hφ2)
      _ ≤ a * ∫⁻ t, φ i t ^ (2 : ℝ) * (b * N w t) ∂ν := by
          refine mul_le_mul' le_rfl (lintegral_mono fun t => ?_)
          exact mul_le_mul' le_rfl (hdom i w hwm t)
      _ = a * (b * ∫⁻ t, φ i t ^ (2 : ℝ) * N w t ∂ν) := by
          congr 1
          rw [← lintegral_const_mul b (f := fun t => φ i t ^ (2 : ℝ) * N w t) (hφ2.mul hNm)]
          exact lintegral_congr fun t => by ring
  have hchain : ∫⁻ x, F x ^ r ∂ν ≤ (a * b) * ∫⁻ t, Φ t * N w t ∂ν := by
    calc ∫⁻ x, F x ^ r ∂ν = ∫⁻ x, F x * w x ∂ν := lintegral_congr hFw
      _ = ∑ i, ∫⁻ x, y i x ^ (2 : ℝ) * w x ∂ν := by
          rw [← lintegral_finsetSum (f := fun i x => y i x ^ (2 : ℝ) * w x) _
            fun i _ => ((hym i).pow_const _).mul hwm]
          refine lintegral_congr fun x => ?_
          rw [hF, Finset.sum_mul]
      _ ≤ ∑ i, a * (b * ∫⁻ t, φ i t ^ (2 : ℝ) * N w t ∂ν) := Finset.sum_le_sum fun i _ => hstepC i
      _ = a * (b * ∫⁻ t, Φ t * N w t ∂ν) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum,
            ← lintegral_finsetSum (f := fun i t => φ i t ^ (2 : ℝ) * N w t) _
              fun i _ => ((hφ i).pow_const _).mul hNm]
          congr 3
          ext t
          rw [hΦ, Finset.sum_mul]
      _ = _ := by ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hrs hΦm.aemeasurable hNm.aemeasurable
  have hNs' : ∫⁻ t, N w t ^ s ∂ν ≤ c * ∫⁻ x, F x ^ r ∂ν := by
    refine (hNs w hwm).trans (mul_le_mul' le_rfl (le_of_eq ?_))
    exact lintegral_congr hws
  have hle : ∫⁻ x, F x ^ r ∂ν ≤
      (a * b) * ((∫⁻ t, Φ t ^ r ∂ν) ^ (1 / r) * (c * ∫⁻ x, F x ^ r ∂ν) ^ (1 / s)) := by
    refine hchain.trans (mul_le_mul' le_rfl (hholder.trans ?_))
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hNs' hrs.symm.one_div_nonneg)
  have := le_mul_rpow_of_le hrs (ENNReal.mul_ne_top ha hb) hc hX hle
  rwa [hrs.div_conj_eq_sub_one] at this

/-- Blueprint 2c (duality): if the transposed family satisfies the square-function bound at the
conjugate exponent `p'` with constant `D`, then `k` satisfies it at `p` with constant
`D^(p/p')`. Rows and columns of `k` are needed only for an a priori finiteness. -/
theorem lintegral_sum_sq_kernel_le_of_transpose {p p' : ℝ} (hp : p.HolderConjugate p')
    {k : ι → α → α → ℝ≥0∞} (hk : ∀ i, Measurable (Function.uncurry (k i))) {a a' D : ℝ≥0∞}
    (ha : a ≠ ⊤) (ha' : a' ≠ ⊤) (hDt : D ≠ ⊤)
    (hrow : ∀ i x, ∫⁻ t, k i x t ∂ν ≤ a) (hcol : ∀ i t, ∫⁻ x, k i x t ∂ν ≤ a')
    (hD : ∀ ψ : ι → α → ℝ≥0∞, (∀ i, Measurable (ψ i)) →
      ∫⁻ t, (∑ i, (∫⁻ x, k i x t * ψ i x ∂ν) ^ (2 : ℝ)) ^ (p' / 2) ∂ν ≤
        D * ∫⁻ x, (∑ i, ψ i x ^ (2 : ℝ)) ^ (p' / 2) ∂ν)
    {φ : ι → α → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) :
    ∫⁻ x, (∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ)) ^ (p / 2) ∂ν ≤
      D ^ (p / p') * ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ (p / 2) ∂ν := by
  classical
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < p' := hp.symm.pos
  have hp1 : 1 < p := by have := hp.sub_one_pos; linarith
  have hpp : (p - 1) * p' = p := by
    rw [hp.conjugate_eq]
    have := hp.sub_one_ne_zero
    field_simp
  obtain ⟨y, hy⟩ : ∃ y : ι → α → ℝ≥0∞, y = fun i x => ∫⁻ t, k i x t * φ i t ∂ν := ⟨_, rfl⟩
  have hym : ∀ i, Measurable (y i) := fun i => hy ▸ measurable_lintegral_kernel (hk i) (hφ i)
  obtain ⟨F, hF⟩ : ∃ F : α → ℝ≥0∞, F = fun x => ∑ i, y i x ^ (2 : ℝ) := ⟨_, rfl⟩
  have hFm : Measurable F := hF ▸ Finset.measurable_sum _ fun i _ => (hym i).pow_const _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : α → ℝ≥0∞, Φ = fun t => ∑ i, φ i t ^ (2 : ℝ) := ⟨_, rfl⟩
  have hΦm : Measurable Φ := hΦ ▸ Finset.measurable_sum _ fun i _ => (hφ i).pow_const _
  have hgoal : ∫⁻ x, (∑ i, (∫⁻ t, k i x t * φ i t ∂ν) ^ (2 : ℝ)) ^ (p / 2) ∂ν =
      ∫⁻ x, F x ^ (p / 2) ∂ν := by
    subst hF hy; rfl
  have hY : ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ (p / 2) ∂ν = ∫⁻ t, Φ t ^ (p / 2) ∂ν := by
    subst hΦ; rfl
  rw [hgoal, hY]
  have hX : ∫⁻ t, Φ t ^ (p / 2) ∂ν ≠ ⊤ → ∫⁻ x, F x ^ (p / 2) ∂ν ≠ ⊤ := by
    intro h
    rw [← hgoal]
    exact lintegral_sum_sq_ne_top hk ha ha' hrow hcol (by linarith) hφ (hY ▸ h)
  -- the case `D = 0`
  by_cases hD0 : D = 0
  · have hz : ∫⁻ x, F x ^ (p / 2) ∂ν = 0 := by
      have hcolz : ∀ i, ∀ᵐ t ∂ν, ∫⁻ x, k i x t ∂ν = 0 := by
        intro i0
        let ψ : ι → α → ℝ≥0∞ := fun j => if j = i0 then fun _ => 1 else fun _ => 0
        have hψ : ∀ j, Measurable (ψ j) := fun j => by
          by_cases h : j = i0 <;> simp only [ψ, h, ↓reduceIte] <;> exact measurable_const
        have h0 := hD ψ hψ
        rw [hD0, zero_mul, nonpos_iff_eq_zero] at h0
        have hm : Measurable fun t =>
            (∑ i, (∫⁻ x, k i x t * ψ i x ∂ν) ^ (2 : ℝ)) ^ (p' / 2) :=
          (Finset.measurable_sum _ fun i _ =>
            (measurable_lintegral_kernel_left (hk i) (hψ i)).pow_const _).pow_const _
        have h1 := (lintegral_eq_zero_iff hm).1 h0
        filter_upwards [h1] with t ht
        have ht' : (∑ i, (∫⁻ x, k i x t * ψ i x ∂ν) ^ (2 : ℝ)) ^ (p' / 2) = 0 := ht
        rcases ENNReal.rpow_eq_zero_iff.1 ht' with ⟨h2, _⟩ | ⟨_, h3⟩
        · have h4 := (Finset.sum_eq_zero_iff.1 h2) i0 (Finset.mem_univ i0)
          rcases ENNReal.rpow_eq_zero_iff.1 h4 with ⟨h5, _⟩ | ⟨_, h6⟩
          · simpa [ψ] using h5
          · exact absurd h6 (by norm_num)
        · exact absurd h3 (by linarith)
      have hyz : ∀ᵐ x ∂ν, ∀ i, y i x = 0 := by
        rw [ae_all_iff]
        intro i
        have := ae_lintegral_kernel_eq_zero (hk i) (hcolz i) (φ i)
        filter_upwards [this] with x hx
        rw [hy]
        exact hx
      have hFz : ∀ᵐ x ∂ν, F x ^ (p / 2) = 0 := by
        filter_upwards [hyz] with x hx
        rw [hF]
        simp only [hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), Finset.sum_const_zero]
        exact ENNReal.zero_rpow_of_pos (by linarith)
      rw [lintegral_congr_ae hFz]
      exact lintegral_zero
    rw [hz]
    exact zero_le
  -- the case `D ≠ 0`
  by_cases hXt : ∫⁻ x, F x ^ (p / 2) ∂ν = ⊤
  · have hYt : ∫⁻ t, Φ t ^ (p / 2) ∂ν = ⊤ := by
      by_contra h
      exact hX h hXt
    have hDp : D ^ (p / p') ≠ 0 := by
      intro h
      rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h1, _⟩ | ⟨_, h3⟩
      · exact hD0 h1
      · exact absurd h3 (not_lt.2 (div_pos hp0 hq0).le)
    rw [hXt, hYt, ENNReal.mul_top hDp]
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = p / 2 - 1 := ⟨_, rfl⟩
  have hFt : ∀ᵐ x ∂ν, F x ≠ ⊤ := by
    have := ae_lt_top (hFm.pow_const (p / 2)) hXt
    filter_upwards [this] with x hx
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by linarith)).1 hx).ne
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → α → ℝ≥0∞, ψ = fun i x => y i x * F x ^ e := ⟨_, rfl⟩
  have hψm : ∀ i, Measurable (ψ i) := fun i => hψ ▸ (hym i).mul (hFm.pow_const _)
  have hy0 : ∀ x, F x = 0 → ∀ i, y i x = 0 := by
    intro x hx i
    rw [hF] at hx
    have h1 := (Finset.sum_eq_zero_iff.1 hx) i (Finset.mem_univ i)
    rcases ENNReal.rpow_eq_zero_iff.1 h1 with ⟨h2, _⟩ | ⟨_, h3⟩
    · exact h2
    · exact absurd h3 (by norm_num)
  have hid1 : ∀ᵐ x ∂ν, ∑ i, ψ i x * y i x = F x ^ (p / 2) := by
    filter_upwards [hFt] with x hx
    by_cases h0 : F x = 0
    · simp only [hy0 x h0, mul_zero, Finset.sum_const_zero, h0]
      exact (ENNReal.zero_rpow_of_pos (by linarith)).symm
    · have hs : F x = ∑ i, y i x ^ (2 : ℝ) := by rw [hF]
      have h1 : ∑ i, ψ i x * y i x = F x * F x ^ e := by
        calc ∑ i, ψ i x * y i x = ∑ i, y i x ^ (2 : ℝ) * F x ^ e :=
              Finset.sum_congr rfl fun i _ => by
                simp only [hψ, ENNReal.rpow_two]
                ring
          _ = F x * F x ^ e := by rw [← Finset.sum_mul, ← hs]
      rw [h1]
      have h2 := ENNReal.rpow_add (x := F x) 1 e h0 hx
      rw [ENNReal.rpow_one] at h2
      rw [← h2]
      congr 1
      rw [he]; ring
  have hid2 : ∀ᵐ x ∂ν, (∑ i, ψ i x ^ (2 : ℝ)) ^ (p' / 2) = F x ^ (p / 2) := by
    filter_upwards [hFt] with x hx
    by_cases h0 : F x = 0
    · have : ∀ i, ψ i x = 0 := fun i => by simp only [hψ, hy0 x h0 i, zero_mul]
      simp only [this, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
        Finset.sum_const_zero, h0]
      rw [ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_rpow_of_pos (by linarith)]
    · have h1 : ∑ i, ψ i x ^ (2 : ℝ) = F x ^ (p - 1) := by
        have h2 : ∀ i, ψ i x ^ (2 : ℝ) = y i x ^ (2 : ℝ) * F x ^ (e * 2) := by
          intro i
          rw [hψ]
          simp only
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        have hs : F x = ∑ i, y i x ^ (2 : ℝ) := by rw [hF]
        simp only [h2, ← Finset.sum_mul]
        rw [← hs]
        have h3 := ENNReal.rpow_add (x := F x) 1 (e * 2) h0 hx
        rw [ENNReal.rpow_one] at h3
        rw [← h3]
        congr 1
        rw [he]; ring
      rw [h1, ← ENNReal.rpow_mul]
      congr 1
      nlinarith [hpp]
  -- the chain
  have hzm : ∀ i, Measurable fun t => ∫⁻ x, k i x t * ψ i x ∂ν := fun i =>
    measurable_lintegral_kernel_left (hk i) (hψm i)
  obtain ⟨Z, hZ⟩ : ∃ Z : α → ℝ≥0∞, Z = fun t => ∑ i, (∫⁻ x, k i x t * ψ i x ∂ν) ^ (2 : ℝ) :=
    ⟨_, rfl⟩
  have hZm : Measurable Z := hZ ▸ Finset.measurable_sum _ fun i _ => (hzm i).pow_const _
  have hpp' : p.HolderConjugate p' := hp
  have hchain : ∫⁻ x, F x ^ (p / 2) ∂ν ≤
      (∫⁻ t, Φ t ^ (p / 2) ∂ν) ^ (1 / p) * (D * ∫⁻ x, F x ^ (p / 2) ∂ν) ^ (1 / p') := by
    have hA : ∫⁻ x, F x ^ (p / 2) ∂ν = ∫⁻ t, ∑ i, φ i t * ∫⁻ x, k i x t * ψ i x ∂ν ∂ν := by
      calc ∫⁻ x, F x ^ (p / 2) ∂ν = ∫⁻ x, ∑ i, ψ i x * y i x ∂ν :=
            (lintegral_congr_ae (hid1.mono fun x hx => hx.symm))
        _ = ∑ i, ∫⁻ x, ψ i x * y i x ∂ν :=
            lintegral_finsetSum _ fun i _ => (hψm i).mul (hym i)
        _ = ∑ i, ∫⁻ t, φ i t * ∫⁻ x, k i x t * ψ i x ∂ν ∂ν := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hy]
            exact lintegral_duality (hk i) (hφ i) (hψm i)
        _ = _ := (lintegral_finsetSum _ fun i _ => (hφ i).mul (hzm i)).symm
    have hB : ∫⁻ t, ∑ i, φ i t * ∫⁻ x, k i x t * ψ i x ∂ν ∂ν ≤
        ∫⁻ t, Φ t ^ (1 / (2 : ℝ)) * Z t ^ (1 / (2 : ℝ)) ∂ν := by
      refine lintegral_mono fun t => ?_
      have := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun i => φ i t)
        (fun i => ∫⁻ x, k i x t * ψ i x ∂ν) Real.HolderConjugate.two_two
      rw [hΦ, hZ]
      exact this
    have hC := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp
      (f := fun t => Φ t ^ (1 / (2 : ℝ))) (g := fun t => Z t ^ (1 / (2 : ℝ)))
      (hΦm.pow_const _).aemeasurable (hZm.pow_const _).aemeasurable
    have hD1 : ∫⁻ t, (Z t ^ (1 / (2 : ℝ))) ^ p' ∂ν ≤ D * ∫⁻ x, F x ^ (p / 2) ∂ν := by
      have h1 : ∀ t, (Z t ^ (1 / (2 : ℝ))) ^ p' = Z t ^ (p' / 2) := fun t => by
        rw [← ENNReal.rpow_mul]; congr 1; ring
      simp only [h1]
      calc ∫⁻ t, Z t ^ (p' / 2) ∂ν
          = ∫⁻ t, (∑ i, (∫⁻ x, k i x t * ψ i x ∂ν) ^ (2 : ℝ)) ^ (p' / 2) ∂ν := by rw [hZ]
        _ ≤ D * ∫⁻ x, (∑ i, ψ i x ^ (2 : ℝ)) ^ (p' / 2) ∂ν := hD ψ hψm
        _ = D * ∫⁻ x, F x ^ (p / 2) ∂ν := by rw [lintegral_congr_ae hid2]
    have hD2 : ∫⁻ t, (Φ t ^ (1 / (2 : ℝ))) ^ p ∂ν = ∫⁻ t, Φ t ^ (p / 2) ∂ν := by
      refine lintegral_congr fun t => ?_
      rw [← ENNReal.rpow_mul]; congr 1; ring
    calc ∫⁻ x, F x ^ (p / 2) ∂ν ≤ ∫⁻ t, Φ t ^ (1 / (2 : ℝ)) * Z t ^ (1 / (2 : ℝ)) ∂ν :=
          hA.le.trans hB
      _ ≤ (∫⁻ t, (Φ t ^ (1 / (2 : ℝ))) ^ p ∂ν) ^ (1 / p) *
          (∫⁻ t, (Z t ^ (1 / (2 : ℝ))) ^ p' ∂ν) ^ (1 / p') := hC
      _ ≤ _ := by
          rw [hD2]
          exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hD1 hp.symm.one_div_nonneg)
  have h := le_mul_rpow_of_le hp (A := 1) ENNReal.one_ne_top hDt hX (by rwa [one_mul])
  rwa [ENNReal.one_rpow, one_mul] at h

end PositiveKernel

end FourierHaarMultipliers
