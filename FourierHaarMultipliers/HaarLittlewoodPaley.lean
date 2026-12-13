-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.DyadicAverage
import FourierHaarMultipliers.HaarSquareFunction
import FourierHaarMultipliers.MaximalTheorem
import FourierHaarMultipliers.PositiveKernel
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Haar Littlewood-Paley inequality for Hilbert-space valued functions

Source: tex:396-400, display (y21) (the Littlewood-Paley inequality for the Haar system);
blueprint `docs/BLUEPRINT-PHASE3-2026-12-12.md` §4a and §4d, with the repairs of
`docs/BLUEPRINT-REVIEW-PHASE3-2026-12-12.md`.

For a complex Hilbert space `H`, `G : ℝ → H` and a finite set `F` of generations,
`lintegral_haar_square_le` bounds `‖(∑ n ∈ F, |D_n G|²)^{1/2}‖_p` by `C_p ‖G‖_p` and
`lintegral_haar_sum_le` bounds `‖∑ n ∈ F, D_n G_n‖_p` by `C_p ‖(∑ n ∈ F, |G_n|²)^{1/2}‖_p`,
for every `1 < p < ∞`, with `C_p` independent of `H` and of `F`.

The proof follows blueprint §4: Stein's inequality for the dyadic averages comes from the
positive-kernel bounds of `PositiveKernel` and the maximal theorem of `MaximalTheorem`
(§4a); the range `1 < p ≤ 2` of both inequalities is `HaarSquareFunction` (§4b, §4c) combined
with Stein's inequality; the range `2 < p` follows by duality (§4d), for which the single
self-adjointness identity `∫⟪D_n G, Ψ⟫ = ∫⟪G, D_n Ψ⟫` and one private lemma for the closing
division step serve both inequalities.
-/

public section


namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal


private noncomputable def dyadicKernel (n : ℤ) (x t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ n) * (dyadicInterval n x).indicator 1 t

private theorem dyadicKernel_symm (n : ℤ) (x t : ℝ) : dyadicKernel n x t = dyadicKernel n t x := by
  unfold dyadicKernel
  congr 1
  by_cases h : t ∈ dyadicInterval n x
  · have h' : x ∈ dyadicInterval n t := by
      rw [mem_dyadicInterval_iff_floor_eq] at h ⊢; exact h.symm
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']; rfl
  · have h' : x ∉ dyadicInterval n t := by
      rw [mem_dyadicInterval_iff_floor_eq] at h ⊢; exact fun e => h e.symm
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

private theorem measurable_uncurry_dyadicKernel (n : ℤ) :
    Measurable (Function.uncurry (dyadicKernel n)) := by
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 ∈ dyadicInterval n q.1} := by
    simp only [mem_dyadicInterval_iff_floor_eq]
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have : Function.uncurry (dyadicKernel n) =
      fun q : ℝ × ℝ => ENNReal.ofReal ((2 : ℝ) ^ n) *
        {q : ℝ × ℝ | q.2 ∈ dyadicInterval n q.1}.indicator 1 q := by
    funext q
    rfl
  rw [this]
  exact (measurable_one.indicator hset).const_mul _

private theorem lintegral_dyadicKernel_mul (n : ℤ) (φ : ℝ → ℝ≥0∞) (x : ℝ) :
    ∫⁻ t, dyadicKernel n x t * φ t = eDyadicAverage n φ x := by
  unfold eDyadicAverage dyadicKernel
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [← lintegral_indicator (measurableSet_dyadicInterval n x)]
  congr 1
  funext t
  by_cases h : t ∈ dyadicInterval n x <;> simp [Set.indicator, h]

private theorem lintegral_dyadicKernel (n : ℤ) (x : ℝ) : ∫⁻ t, dyadicKernel n x t = 1 := by
  have := lintegral_dyadicKernel_mul n (fun _ => 1) x
  simp only [mul_one] at this
  rw [this]
  unfold eDyadicAverage
  rw [setLIntegral_const, volume_dyadicInterval, one_mul, ← ENNReal.ofReal_mul (by positivity),
    ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, ENNReal.ofReal_one]

private theorem stein_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ι : Type) [Fintype ι] (n : ι → ℤ) (φ : ι → ℝ → ℝ≥0∞),
      (∀ i, Measurable (φ i)) →
      ∫⁻ x, (∑ i, eDyadicAverage (n i) (φ i) x ^ (2 : ℝ)) ^ (p / 2) ≤
        C * ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ (p / 2) := by
  have hq : (0 : ℝ) < 1 := one_pos
  have hs : (1 : ℝ) < p / (p - 2) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨c, hc, hcK⟩ := lintegral_eMaximalFunction_rpow_le hq hs
  refine ⟨(1 * 2) ^ (p / 2) * c ^ (p / 2 - 1), ?_, ?_⟩
  · refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) hc
  intro ι _ n φ hφ
  have key := lintegral_sum_sq_kernel_le_of_two_lt (ν := (volume : Measure ℝ)) hp
    (k := fun i => dyadicKernel (n i)) (fun i => measurable_uncurry_dyadicKernel (n i))
    (a := 1) (a' := 1) (b := 2) (c := c) ENNReal.one_ne_top ENNReal.one_ne_top
    ENNReal.ofNat_ne_top hc (fun i x => (lintegral_dyadicKernel (n i) x).le)
    (fun i t => by
      simp only [dyadicKernel_symm]
      exact (lintegral_dyadicKernel (n i) t).le)
    (N := fun w => eMaximalFunction 1 w) (fun w hw => measurable_eMaximalFunction hq w)
    (fun i w hw t => by
      simp only [dyadicKernel_symm (n i) _ t]
      rw [lintegral_dyadicKernel_mul]
      simpa using eDyadicAverage_le_eMaximalFunction (n i) w t)
    (fun w hw => hcK w hw.aemeasurable) hφ
  simpa only [lintegral_dyadicKernel_mul] using key

private theorem stein_of_one_lt {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ι : Type) [Fintype ι] (n : ι → ℤ) (φ : ι → ℝ → ℝ≥0∞),
      (∀ i, Measurable (φ i)) →
      ∫⁻ x, (∑ i, eDyadicAverage (n i) (φ i) x ^ (2 : ℝ)) ^ (p / 2) ≤
        C * ∫⁻ t, (∑ i, φ i t ^ (2 : ℝ)) ^ (p / 2) := by
  rcases lt_trichotomy p 2 with h2 | h2 | h2
  · -- `1 < p < 2`: duality with the conjugate exponent
    have hconj : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
    have hp'2 : 2 < Real.conjExponent p := by
      unfold Real.conjExponent
      rw [lt_div_iff₀ (by linarith)]; linarith
    obtain ⟨D, hD, hDK⟩ := stein_of_two_lt hp'2
    refine ⟨D ^ (p / Real.conjExponent p), ENNReal.rpow_ne_top_of_nonneg
      (div_nonneg (by linarith) (by linarith)) hD, ?_⟩
    intro ι _ n φ hφ
    have key := lintegral_sum_sq_kernel_le_of_transpose (ν := (volume : Measure ℝ)) hconj
      (k := fun i => dyadicKernel (n i)) (fun i => measurable_uncurry_dyadicKernel (n i))
      (a := 1) (a' := 1) (D := D) ENNReal.one_ne_top ENNReal.one_ne_top hD
      (fun i x => (lintegral_dyadicKernel (n i) x).le)
      (fun i t => by
        simp only [dyadicKernel_symm]
        exact (lintegral_dyadicKernel (n i) t).le)
      (fun ψ hψ => by
        simp only [dyadicKernel_symm (_ : ℤ) _ _, lintegral_dyadicKernel_mul]
        exact hDK ι n ψ hψ) hφ
    simpa only [lintegral_dyadicKernel_mul] using key
  · subst h2
    refine ⟨1 * 1, by simp, ?_⟩
    intro ι _ n φ hφ
    have key := lintegral_sum_sq_kernel_le_two (ν := (volume : Measure ℝ))
      (k := fun i => dyadicKernel (n i)) (fun i => measurable_uncurry_dyadicKernel (n i))
      (a := 1) (a' := 1) (fun i x => (lintegral_dyadicKernel (n i) x).le)
      (fun i t => by
        simp only [dyadicKernel_symm]
        exact (lintegral_dyadicKernel (n i) t).le) hφ
    simp only [lintegral_dyadicKernel_mul] at key
    simpa only [div_self (two_ne_zero' ℝ), ENNReal.rpow_one] using key
  · exact stein_of_two_lt h2

section Hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem dyadicAverage_congr_ae {G G' : ℝ → H} (h : G =ᵐ[volume] G') (n : ℤ) (x : ℝ) :
    dyadicAverage n G x = dyadicAverage n G' x := by
  unfold dyadicAverage
  rw [integral_congr_ae (ae_restrict_of_ae h)]

omit [CompleteSpace H] in
private theorem dyadicDifference_congr_ae {G G' : ℝ → H} (h : G =ᵐ[volume] G') (n : ℤ) (x : ℝ) :
    dyadicDifference n G x = dyadicDifference n G' x := by
  unfold dyadicDifference
  rw [dyadicAverage_congr_ae h, dyadicAverage_congr_ae h]

omit [CompleteSpace H] in
private theorem enorm_dyadicDifference_le (n : ℤ) (G : ℝ → H) (x : ℝ) :
    ‖dyadicDifference n G x‖ₑ ≤ eDyadicAverage n (fun t => ‖G t‖ₑ) x +
      eDyadicAverage (n - 1) (fun t => ‖G t‖ₑ) x :=
  eNorm_sub_le.trans
    (add_le_add (enorm_dyadicAverage_le n G x) (enorm_dyadicAverage_le (n - 1) G x))

end Hilbert

/-- Stein's inequality for the differences `D_n G_n` (tex:396-400, blueprint §4a). -/
private theorem stein_diff {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : Finset ℤ) (G : ℤ → ℝ → H), (∀ n, AEStronglyMeasurable (G n)) →
      ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n (G n) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        C * ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨C, hC, hCK⟩ := stein_of_one_lt hp
  refine ⟨2 ^ (p / 2) * C * 2 ^ (p / 2), ?_, ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hC) ?_ <;>
      exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  intro H _ _ _ F G hG
  set Gm : ℤ → ℝ → H := fun n => (hG n).mk (G n) with hGm
  have hae : ∀ n, G n =ᵐ[volume] Gm n := fun n => (hG n).ae_eq_mk
  have hmeas : ∀ n, Measurable (fun x => ‖Gm n x‖ₑ) := fun n =>
    (hG n).stronglyMeasurable_mk.eNorm
  have hD : ∀ n x, dyadicDifference n (G n) x = dyadicDifference n (Gm n) x :=
    fun n x => dyadicDifference_congr_ae (hae n) n x
  have hR : ∀ᵐ x, ∀ n, G n x = Gm n x := ae_all_iff.2 hae
  have hRHS : ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) =
      ∫⁻ x, (∑ n ∈ F, ‖Gm n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
    refine lintegral_congr_ae (hR.mono fun x hx => ?_)
    simp only [hx]
  simp only [hD, hRHS]
  clear hD hRHS hR hae
  -- the family indexed by `F × Bool`
  let ι : Type := F × Bool
  let n' : ι → ℤ := fun q => if q.2 then (q.1 : ℤ) else (q.1 : ℤ) - 1
  let φ : ι → ℝ → ℝ≥0∞ := fun q x => ‖Gm q.1 x‖ₑ
  have hφ : ∀ q, Measurable (φ q) := fun q => hmeas q.1
  have step := hCK ι n' φ hφ
  have hq : ∀ x, ∑ q : ι, eDyadicAverage (n' q) (φ q) x ^ (2 : ℝ) =
      ∑ i ∈ F, (eDyadicAverage i (fun t => ‖Gm i t‖ₑ) x ^ (2 : ℝ) +
        eDyadicAverage (i - 1) (fun t => ‖Gm i t‖ₑ) x ^ (2 : ℝ)) := by
    intro x
    simp only [ι, Fintype.sum_prod_type, Fintype.sum_bool, n', φ, ite_true, Bool.false_eq_true,
      ite_false]
    exact Finset.sum_coe_sort F (fun i => eDyadicAverage i (fun t => ‖Gm i t‖ₑ) x ^ (2 : ℝ) +
        eDyadicAverage (i - 1) (fun t => ‖Gm i t‖ₑ) x ^ (2 : ℝ))
  have hp' : ∀ x, ∑ q : ι, φ q x ^ (2 : ℝ) = 2 * ∑ i ∈ F, ‖Gm i x‖ₑ ^ (2 : ℝ) := by
    intro x
    simp only [ι, Fintype.sum_prod_type, Fintype.sum_bool, φ]
    rw [Finset.mul_sum]
    rw [← Finset.sum_coe_sort F (fun i => 2 * ‖Gm i x‖ₑ ^ (2 : ℝ))]
    refine Finset.sum_congr rfl fun i _ => by rw [two_mul]
  have hpt : ∀ x, ∑ n ∈ F, ‖dyadicDifference n (Gm n) x‖ₑ ^ (2 : ℝ) ≤
      2 * ∑ q : ι, eDyadicAverage (n' q) (φ q) x ^ (2 : ℝ) := by
    intro x
    rw [hq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖dyadicDifference i (Gm i) x‖ₑ ^ (2 : ℝ)
        ≤ (eDyadicAverage i (fun t => ‖Gm i t‖ₑ) x +
          eDyadicAverage (i - 1) (fun t => ‖Gm i t‖ₑ) x) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (enorm_dyadicDifference_le i (Gm i) x) (by norm_num)
      _ ≤ 2 ^ ((2 : ℝ) - 1) * (eDyadicAverage i (fun t => ‖Gm i t‖ₑ) x ^ (2 : ℝ) +
          eDyadicAverage (i - 1) (fun t => ‖Gm i t‖ₑ) x ^ (2 : ℝ)) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
      _ = _ := by norm_num
  calc ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n (Gm n) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
      ≤ ∫⁻ x, 2 ^ (p / 2) * (∑ q : ι, eDyadicAverage (n' q) (φ q) x ^ (2 : ℝ)) ^ (p / 2) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        exact ENNReal.rpow_le_rpow (hpt x) (by linarith)
    _ = 2 ^ (p / 2) * ∫⁻ x, (∑ q : ι, eDyadicAverage (n' q) (φ q) x ^ (2 : ℝ)) ^ (p / 2) :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
    _ ≤ 2 ^ (p / 2) * (C * ∫⁻ x, (∑ q : ι, φ q x ^ (2 : ℝ)) ^ (p / 2)) := by
        gcongr
    _ = 2 ^ (p / 2) * C * 2 ^ (p / 2) * ∫⁻ x, (∑ n ∈ F, ‖Gm n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
        simp only [hp', ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p / 2)]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))]
        ring

section Hilbert2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem enorm_rpow_le_sum_sq {p : ℝ} (hp : 0 < p) {F : Finset ℤ} {n : ℤ} (hn : n ∈ F)
    (a : ℤ → ℝ≥0∞) : a n ^ p ≤ (∑ m ∈ F, a m ^ (2 : ℝ)) ^ (p / 2) := by
  have h1 : a n ^ (2 : ℝ) ≤ ∑ m ∈ F, a m ^ (2 : ℝ) :=
    Finset.single_le_sum (f := fun m => a m ^ (2 : ℝ)) (fun _ _ => zero_le) hn
  calc a n ^ p = (a n ^ (2 : ℝ)) ^ (p / 2) := by
        rw [← ENNReal.rpow_mul]; congr 1; ring
    _ ≤ _ := ENNReal.rpow_le_rpow h1 (by linarith)

end Hilbert2

/-- Lower bound for `1 < p ≤ 2`: `lintegral_haar_sum_le_square_of_le_two` plus Stein's
inequality. -/
private theorem haar_sum_le_of_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : Finset ℤ) (G : ℤ → ℝ → H), (∀ n, AEStronglyMeasurable (G n)) →
      ∫⁻ x, ‖∑ n ∈ F, dyadicDifference n (G n) x‖ₑ ^ p ≤
        C * ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := lintegral_haar_sum_le_square_of_le_two hp hp2
  obtain ⟨C₂, hC₂, h₂⟩ := stein_diff hp
  refine ⟨C₁ * C₂ + 1, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC₁ hC₂, ENNReal.one_ne_top⟩, ?_⟩
  intro H _ _ _ F G hG
  by_cases hR : ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) = ⊤
  · rw [hR, ENNReal.mul_top (by simp)]
    exact le_top
  set G' : ℤ → ℝ → H := fun n => if n ∈ F then G n else 0 with hG'
  have hG'm : ∀ n, AEStronglyMeasurable (G' n) := by
    intro n; by_cases h : n ∈ F <;> simp only [hG', h, ite_true, ite_false]
    · exact hG n
    · exact aestronglyMeasurable_const
  have hsumG : ∀ x, ∑ n ∈ F, ‖G' n x‖ₑ ^ (2 : ℝ) = ∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ) := by
    intro x
    exact Finset.sum_congr rfl fun n hn => by simp only [hG', hn, ite_true]
  have hsumD : ∀ x, ∑ n ∈ F, dyadicDifference n (G' n) x =
      ∑ n ∈ F, dyadicDifference n (G n) x := by
    intro x
    exact Finset.sum_congr rfl fun n hn => by simp only [hG', hn, ite_true]
  have hsumD2 : ∀ x, ∑ n ∈ F, ‖dyadicDifference n (G' n) x‖ₑ ^ (2 : ℝ) =
      ∑ n ∈ F, ‖dyadicDifference n (G n) x‖ₑ ^ (2 : ℝ) := by
    intro x
    exact Finset.sum_congr rfl fun n hn => by simp only [hG', hn, ite_true]
  have hfin : ∀ n, ∫⁻ x, ‖G' n x‖ₑ ^ p ≠ ⊤ := by
    intro n
    by_cases hn : n ∈ F
    · refine ne_top_of_le_ne_top hR (lintegral_mono fun x => ?_)
      simp only [hG', hn, ite_true]
      exact enorm_rpow_le_sum_sq (by linarith) hn (fun m => ‖G m x‖ₑ)
    · simp only [hG', hn, ite_false, Pi.zero_apply, eNorm_zero]
      rw [ENNReal.zero_rpow_of_pos (by linarith)]
      simp
  have e1 := h₁ H F G' hG'm hfin
  have e2 := h₂ H F G' hG'm
  simp only [hsumG, hsumD, hsumD2] at e1 e2
  calc ∫⁻ x, ‖∑ n ∈ F, dyadicDifference n (G n) x‖ₑ ^ p
      ≤ C₁ * ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n (G n) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := e1
    _ ≤ C₁ * (C₂ * ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := by gcongr
    _ = (C₁ * C₂) * ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by rw [mul_assoc]
    _ ≤ (C₁ * C₂ + 1) * ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
        gcongr; exact le_self_add

section Duality

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Hölder: the pairing of an `L^p` and an `L^{p'}` function is integrable. -/
private theorem integrable_inner_of_holder {p p' : ℝ} (hp : p.HolderConjugate p') {f g : ℝ → H}
    (hf : AEStronglyMeasurable f) (hg : AEStronglyMeasurable g)
    (hfp : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ⊤) (hgp : ∫⁻ x, ‖g x‖ₑ ^ p' ≠ ⊤) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  refine ⟨AEStronglyMeasurable.inner hf hg, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x, ‖inner ℂ (f x) (g x)‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ :=
        lintegral_mono fun x => eNorm_inner_le_eNorm _ _
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ p') ^ (1 / p') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp (AEStronglyMeasurable.eNorm hf)
          (AEStronglyMeasurable.eNorm hg)
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ ?_ <;>
          exact ENNReal.rpow_lt_top_of_nonneg (by positivity [hp.pos, hp.symm.pos]) (by assumption)


omit [CompleteSpace H] in
/-- Differences of an `L^p` function are `L^p`. -/
private theorem lintegral_enorm_dyadicDifference_rpow_ne_top {p : ℝ} (hp : 1 ≤ p) {G : ℝ → H}
    (hG : AEStronglyMeasurable G) (hGp : ∫⁻ x, ‖G x‖ₑ ^ p ≠ ⊤) (n : ℤ) :
    ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ p ≠ ⊤ := by
  have h0 : (0 : ℝ) ≤ p := by linarith
  refine ne_top_of_le_ne_top (b := 2 ^ (p - 1) * ((∫⁻ x, ‖G x‖ₑ ^ p) + ∫⁻ x, ‖G x‖ₑ ^ p)) ?_ ?_
  · refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
      (ENNReal.add_ne_top.2 ⟨hGp, hGp⟩)
  calc ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ p
      ≤ ∫⁻ x, 2 ^ (p - 1) * (‖dyadicAverage n G x‖ₑ ^ p + ‖dyadicAverage (n - 1) G x‖ₑ ^ p) := by
        refine lintegral_mono fun x => ?_
        exact (ENNReal.rpow_le_rpow eNorm_sub_le h0).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    _ = 2 ^ (p - 1) * ((∫⁻ x, ‖dyadicAverage n G x‖ₑ ^ p) +
          ∫⁻ x, ‖dyadicAverage (n - 1) G x‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)),
          lintegral_add_left]
        exact ((stronglyMeasurable_dyadicAverage n G).eNorm).pow_const p
    _ ≤ _ := by
        exact mul_le_mul_right (add_le_add (lintegral_enorm_dyadicAverage_rpow_le hp hG n)
          (lintegral_enorm_dyadicAverage_rpow_le hp hG (n - 1))) _


/-- `D_n` is self-adjoint for the pairing of `L^p` with `L^{p'}` (tex:396-400, blueprint §4d). -/
private theorem integral_inner_dyadicDifference {p p' : ℝ} (hp : p.HolderConjugate p') {G Ψ : ℝ → H}
    (hG : AEStronglyMeasurable G) (hΨ : AEStronglyMeasurable Ψ)
    (hGp : ∫⁻ x, ‖G x‖ₑ ^ p ≠ ⊤) (hΨp : ∫⁻ x, ‖Ψ x‖ₑ ^ p' ≠ ⊤) (n : ℤ) :
    ∫ x, inner ℂ (dyadicDifference n G x) (Ψ x) = ∫ x, inner ℂ (G x) (dyadicDifference n Ψ x) := by
  have hAG : ∀ m : ℤ, ∫⁻ x, ‖dyadicAverage m G x‖ₑ ^ p ≠ ⊤ := fun m =>
    ne_top_of_le_ne_top hGp (lintegral_enorm_dyadicAverage_rpow_le hp.lt.le hG m)
  have hAΨ : ∀ m : ℤ, ∫⁻ x, ‖dyadicAverage m Ψ x‖ₑ ^ p' ≠ ⊤ := fun m =>
    ne_top_of_le_ne_top hΨp (lintegral_enorm_dyadicAverage_rpow_le hp.symm.lt.le hΨ m)
  have hl : ∀ m : ℤ, Integrable (fun x => inner ℂ (dyadicAverage m G x) (Ψ x)) := fun m =>
    integrable_inner_of_holder hp (stronglyMeasurable_dyadicAverage m G).aestronglyMeasurable hΨ
      (hAG m) hΨp
  have hr : ∀ m : ℤ, Integrable (fun x => inner ℂ (G x) (dyadicAverage m Ψ x)) := fun m =>
    integrable_inner_of_holder hp hG (stronglyMeasurable_dyadicAverage m Ψ).aestronglyMeasurable
      hGp (hAΨ m)
  unfold dyadicDifference
  simp only [inner_sub_left, inner_sub_right]
  rw [integral_sub (hl n) (hl (n - 1)), integral_sub (hr n) (hr (n - 1)),
    integral_inner_dyadicAverage hp hG hΨ hGp hΨp n,
    integral_inner_dyadicAverage hp hG hΨ hGp hΨp (n - 1)]

end Duality

/-- The closing step of the duality argument: if `X ≤ ∫ A B` and `∫ B^{p'} ≤ C X`, with `X`
finite, then `X ≤ C^{p-1} ∫ A^p`. -/
private theorem duality_close {p p' : ℝ} (hp : p.HolderConjugate p') {A B : ℝ → ℝ≥0∞}
    (hA : AEMeasurable A) (hB : AEMeasurable B) {X C : ℝ≥0∞} (hX : X ≠ ⊤)
    (h1 : X ≤ ∫⁻ x, A x * B x) (h2 : ∫⁻ x, B x ^ p' ≤ C * X) :
    X ≤ C ^ (p - 1) * ∫⁻ x, A x ^ p := by
  by_cases hX0 : X = 0
  · rw [hX0]; exact zero_le
  have hpp : p⁻¹ + p'⁻¹ = 1 := hp.inv_add_inv_eq_one
  have hp0 : 0 < p := hp.pos
  have hp'0 : 0 < p' := hp.symm.pos
  set a := ∫⁻ x, A x ^ p with ha
  have h3 : X ≤ a ^ (1 / p) * (C * X) ^ (1 / p') :=
    h1.trans ((ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp hA hB).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow h2 (by positivity)) _))
  have h4 : X = X ^ (1 / p) * X ^ (1 / p') := by
    rw [← ENNReal.rpow_add _ _ hX0 hX, one_div, one_div, hpp, ENNReal.rpow_one]
  have hXp : X ^ (1 / p') ≠ 0 := by
    simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and, not_lt]
    exact ⟨fun h => absurd h hX0, fun _ => by positivity⟩
  have hXp' : X ^ (1 / p') ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hX
  have h5 : X ^ (1 / p) ≤ a ^ (1 / p) * C ^ (1 / p') := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at h3
    rw [← mul_assoc] at h3
    refine (ENNReal.mul_le_mul_iff_left hXp hXp').1 ?_
    calc X ^ (1 / p) * X ^ (1 / p') = X := h4.symm
      _ ≤ _ := h3
  have h6 := ENNReal.rpow_le_rpow h5 hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h6
  have h7 : p * (1 / p') = p - 1 := by
    have : p' ⁻¹ = 1 - p⁻¹ := by linarith
    rw [one_div, this]; field_simp
  rw [mul_comm (1 / p') p, h7] at h6
  rw [mul_comm]
  exact h6

section Duality2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem stronglyMeasurable_dyadicDifference (n : ℤ) (G : ℝ → H) :
    StronglyMeasurable (dyadicDifference n G) :=
  (stronglyMeasurable_dyadicAverage n G).sub (stronglyMeasurable_dyadicAverage (n - 1) G)

omit [CompleteSpace H] in
private theorem stronglyMeasurable_sum_dyadicDifference (F : Finset ℤ) (G : ℤ → ℝ → H) :
    StronglyMeasurable (fun x => ∑ n ∈ F, dyadicDifference n (G n) x) :=
  Finset.stronglyMeasurable_fun_sum F fun n _ => stronglyMeasurable_dyadicDifference n (G n)

/-- Pairing of `∑ D_n G_n` with `Ψ`, bounded via the self-adjointness of `D_n` and
Cauchy-Schwarz in `ℓ²` (blueprint §4d). -/
private theorem enorm_integral_inner_sum_le {p p' : ℝ} (hp : p.HolderConjugate p') (F : Finset ℤ)
    {G : ℤ → ℝ → H} (hG : ∀ n, AEStronglyMeasurable (G n))
    (hfin : ∀ n ∈ F, ∫⁻ x, ‖G n x‖ₑ ^ p ≠ ⊤) {Ψ : ℝ → H} (hΨ : AEStronglyMeasurable Ψ)
    (hΨp : ∫⁻ x, ‖Ψ x‖ₑ ^ p' ≠ ⊤) :
    ‖∫ x, inner ℂ (∑ n ∈ F, dyadicDifference n (G n) x) (Ψ x)‖ₑ ≤
      ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∑ n ∈ F, ‖dyadicDifference n Ψ x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have hDfin : ∀ n ∈ F, ∫⁻ x, ‖dyadicDifference n (G n) x‖ₑ ^ p ≠ ⊤ := fun n hn =>
    lintegral_enorm_dyadicDifference_rpow_ne_top hp.lt.le (hG n) (hfin n hn) n
  have hDΨfin : ∀ n, ∫⁻ x, ‖dyadicDifference n Ψ x‖ₑ ^ p' ≠ ⊤ := fun n =>
    lintegral_enorm_dyadicDifference_rpow_ne_top hp.symm.lt.le hΨ hΨp n
  have hint1 : ∀ n ∈ F, Integrable (fun x => inner ℂ (dyadicDifference n (G n) x) (Ψ x)) :=
    fun n hn => integrable_inner_of_holder hp
      (stronglyMeasurable_dyadicDifference n (G n)).aestronglyMeasurable hΨ (hDfin n hn) hΨp
  have hint2 : ∀ n ∈ F, Integrable (fun x => inner ℂ (G n x) (dyadicDifference n Ψ x)) :=
    fun n hn => integrable_inner_of_holder hp (hG n)
      (stronglyMeasurable_dyadicDifference n Ψ).aestronglyMeasurable (hfin n hn) (hDΨfin n)
  have e1 : ∫ x, inner ℂ (∑ n ∈ F, dyadicDifference n (G n) x) (Ψ x) =
      ∑ n ∈ F, ∫ x, inner ℂ (G n x) (dyadicDifference n Ψ x) := by
    simp only [sum_inner]
    rw [integral_finsetSum F hint1]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact integral_inner_dyadicDifference hp (hG n) hΨ (hfin n hn) hΨp n
  rw [e1]
  calc ‖∑ n ∈ F, ∫ x, inner ℂ (G n x) (dyadicDifference n Ψ x)‖ₑ
      ≤ ∑ n ∈ F, ‖∫ x, inner ℂ (G n x) (dyadicDifference n Ψ x)‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ n ∈ F, ∫⁻ x, ‖G n x‖ₑ * ‖dyadicDifference n Ψ x‖ₑ := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun x => eNorm_inner_le_eNorm _ _)
    _ = ∫⁻ x, ∑ n ∈ F, ‖G n x‖ₑ * ‖dyadicDifference n Ψ x‖ₑ := by
        rw [lintegral_finsetSum']
        intro n _
        exact ((AEStronglyMeasurable.eNorm (hG n)).mul
          (AEStronglyMeasurable.eNorm
            (stronglyMeasurable_dyadicDifference n Ψ).aestronglyMeasurable))
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        exact ENNReal.inner_le_Lp_mul_Lq F (fun n => ‖G n x‖ₑ)
          (fun n => ‖dyadicDifference n Ψ x‖ₑ) Real.HolderConjugate.two_two

end Duality2

section Duality3

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem enorm_rpow_smul {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (v : H) :
    ‖(u ^ r) • v‖ₑ = ENNReal.ofReal u ^ r * ‖v‖ₑ := by
  rw [eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hu r),
    ENNReal.ofReal_rpow_of_nonneg hu hr]

omit [CompleteSpace H] in
private theorem inner_real_smul_self (u : ℝ) (v : H) :
    inner ℂ v (u • v) = ((u * ‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Finite sums of `L^p` functions have finite `L^p` integral. -/
private theorem lintegral_enorm_sum_rpow_ne_top {p : ℝ} (hp : 1 ≤ p) (F : Finset ℤ) {f : ℤ → ℝ → H}
    (hf : ∀ n, AEStronglyMeasurable (f n)) (hfin : ∀ n ∈ F, ∫⁻ x, ‖f n x‖ₑ ^ p ≠ ⊤) :
    ∫⁻ x, ‖∑ n ∈ F, f n x‖ₑ ^ p ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (b := (F.card : ℝ≥0∞) ^ (p - 1) * ∑ n ∈ F, ∫⁻ x, ‖f n x‖ₑ ^ p) ?_ ?_
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.natCast_ne_top _)) (ENNReal.sum_ne_top.2 hfin)
  calc ∫⁻ x, ‖∑ n ∈ F, f n x‖ₑ ^ p
      ≤ ∫⁻ x, (F.card : ℝ≥0∞) ^ (p - 1) * ∑ n ∈ F, ‖f n x‖ₑ ^ p := by
        refine lintegral_mono fun x => ?_
        exact (ENNReal.rpow_le_rpow (eNorm_sum_le _ _) (by linarith)).trans
          (ENNReal.rpow_sum_le_const_mul_sum_rpow F _ hp)
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          (ENNReal.natCast_ne_top _)), lintegral_finsetSum']
        intro n _
        exact (AEStronglyMeasurable.eNorm (hf n)).pow_const p

end Duality3

/-- Lower bound for `2 < p`, by duality from the upper bound at the conjugate exponent
(blueprint §4d). -/
private theorem haar_sum_le_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : Finset ℤ) (G : ℤ → ℝ → H), (∀ n, AEStronglyMeasurable (G n)) →
      ∫⁻ x, ‖∑ n ∈ F, dyadicDifference n (G n) x‖ₑ ^ p ≤
        C * ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  have hp1 : 1 < p := by linarith
  have hconj : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set p' := Real.conjExponent p with hp'
  have hp'1 : 1 < p' := hconj.symm.lt
  have hp'2 : p' ≤ 2 := by
    rw [hp']; unfold Real.conjExponent
    rw [div_le_iff₀ (by linarith)]; linarith
  have hpp' : (p - 1) * p' = p := by
    rw [hp']; unfold Real.conjExponent
    field_simp [(by linarith : p - 1 ≠ 0)]
  obtain ⟨C, hC, hP1⟩ := lintegral_haar_square_le_of_le_two hp'1 hp'2
  refine ⟨C ^ (p - 1) + 1, ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by linarith) hC, ENNReal.one_ne_top⟩, ?_⟩
  intro H _ _ _ F G hG
  by_cases hR : ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) = ⊤
  · rw [hR, ENNReal.mul_top (by simp)]
    exact le_top
  have hfin : ∀ n ∈ F, ∫⁻ x, ‖G n x‖ₑ ^ p ≠ ⊤ := fun n hn =>
    ne_top_of_le_ne_top hR (lintegral_mono fun x =>
      enorm_rpow_le_sum_sq (by linarith) hn (fun m => ‖G m x‖ₑ))
  set V : ℝ → H := fun x => ∑ n ∈ F, dyadicDifference n (G n) x with hV
  have hVm : StronglyMeasurable V := stronglyMeasurable_sum_dyadicDifference F G
  have hDfin : ∀ n ∈ F, ∫⁻ x, ‖dyadicDifference n (G n) x‖ₑ ^ p ≠ ⊤ := fun n hn =>
    lintegral_enorm_dyadicDifference_rpow_ne_top hp1.le (hG n) (hfin n hn) n
  have hX : ∫⁻ x, ‖V x‖ₑ ^ p ≠ ⊤ :=
    lintegral_enorm_sum_rpow_ne_top hp1.le F
      (fun n => (stronglyMeasurable_dyadicDifference n (G n)).aestronglyMeasurable) hDfin
  set Ψ : ℝ → H := fun x => (‖V x‖ ^ (p - 2)) • V x with hΨ
  have hΨm : AEStronglyMeasurable Ψ :=
    (((hVm.norm).measurable.pow_const (p - 2)).stronglyMeasurable.smul hVm).aestronglyMeasurable
  have hΨnorm : ∀ x, ‖Ψ x‖ₑ ^ p' = ‖V x‖ₑ ^ p := by
    intro x
    have h1 : ‖Ψ x‖ₑ = ‖V x‖ₑ ^ (p - 1) := by
      rw [hΨ, enorm_rpow_smul (by linarith) (norm_nonneg _), ofReal_norm,
        show p - 1 = (p - 2) + 1 by ring, ENNReal.rpow_add_of_nonneg _ _ (by linarith)
          (by norm_num), ENNReal.rpow_one]
    rw [h1, ← ENNReal.rpow_mul, hpp']
  have hΨp : ∫⁻ x, ‖Ψ x‖ₑ ^ p' = ∫⁻ x, ‖V x‖ₑ ^ p := lintegral_congr hΨnorm
  -- `X = ‖∫ ⟪V, Ψ⟫‖ₑ`
  have hXeq : ‖∫ x, inner ℂ (V x) (Ψ x)‖ₑ = ∫⁻ x, ‖V x‖ₑ ^ p := by
    have hpt : ∀ x, inner ℂ (V x) (Ψ x) = ((‖V x‖ ^ p : ℝ) : ℂ) := by
      intro x
      rw [hΨ, inner_real_smul_self]
      congr 1
      by_cases h0 : ‖V x‖ = 0
      · rw [h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
      · rw [← Real.rpow_natCast, ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
        norm_num
    have hint : Integrable (fun x => ‖V x‖ ^ p) := by
      refine ⟨(hVm.norm.measurable.pow_const p).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.2 hX)
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
    simp only [hpt]
    have hc : ∀ c : ℝ, ‖(c : ℂ)‖ₑ = ‖c‖ₑ := fun c => by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    rw [integral_complex_ofReal, hc,
      Real.eNorm_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p),
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) p)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
  have hΨfin : ∫⁻ x, ‖Ψ x‖ₑ ^ p' ≠ ⊤ := by rw [hΨp]; exact hX
  have h1 := enorm_integral_inner_sum_le hconj F hG hfin hΨm hΨfin
  rw [hXeq] at h1
  have hAm : AEMeasurable (fun x => (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
    refine AEMeasurable.pow_const (Finset.aemeasurable_fun_sum F fun n _ => ?_) _
    exact (AEStronglyMeasurable.eNorm (hG n)).pow_const _
  have hBm : AEMeasurable (fun x => (∑ n ∈ F, ‖dyadicDifference n Ψ x‖ₑ ^ (2 : ℝ)) ^
      (1 / (2 : ℝ))) := by
    refine AEMeasurable.pow_const (Finset.aemeasurable_fun_sum F fun n _ => ?_) _
    exact ((stronglyMeasurable_dyadicDifference n Ψ).eNorm).pow_const _ |>.aemeasurable
  have h2 : ∫⁻ x, ((∑ n ∈ F, ‖dyadicDifference n Ψ x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ p' ≤
      C * ∫⁻ x, ‖V x‖ₑ ^ p := by
    rw [← hΨp]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hP1 H F Ψ hΨm)
    rw [← ENNReal.rpow_mul]; congr 1; ring
  have h3 := duality_close hconj hAm hBm hX h1 h2
  refine h3.trans ?_
  have hA : ∀ x, ((∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ p =
      (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
    intro x; rw [← ENNReal.rpow_mul]; congr 1; ring
  simp only [hA]
  exact mul_le_mul_left (le_self_add) _

section Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem sum_enorm_sq_eq_ofReal (F : Finset ℤ) (v : ℤ → H) :
    ∑ n ∈ F, ‖v n‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ n ∈ F, ‖v n‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    Real.rpow_two]

omit [CompleteSpace H] in
private theorem sum_inner_rpow_smul {p : ℝ} (hp : 2 < p) (F : Finset ℤ) (v : ℤ → H) :
    ∑ n ∈ F, inner ℂ (v n) (((∑ m ∈ F, ‖v m‖ ^ 2) ^ ((p - 2) / 2)) • v n) =
      (((∑ m ∈ F, ‖v m‖ ^ 2) ^ (p / 2) : ℝ) : ℂ) := by
  set S : ℝ := ∑ m ∈ F, ‖v m‖ ^ 2 with hS
  simp only [inner_real_smul_self]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← hS]
  congr 1
  by_cases h0 : S = 0
  · rw [h0, mul_zero, Real.zero_rpow (by linarith)]
  · have hS0 : 0 ≤ S := Finset.sum_nonneg fun m _ => by positivity
    rw [show p / 2 = (p - 2) / 2 + 1 by ring, Real.rpow_add (lt_of_le_of_ne hS0 (Ne.symm h0)),
      Real.rpow_one]

omit [CompleteSpace H] in
private theorem sum_enorm_rpow_smul_sq {p : ℝ} (hp : 2 < p) (F : Finset ℤ) (v : ℤ → H) :
    ∑ n ∈ F, ‖((∑ m ∈ F, ‖v m‖ ^ 2) ^ ((p - 2) / 2)) • v n‖ₑ ^ (2 : ℝ) =
      (∑ n ∈ F, ‖v n‖ₑ ^ (2 : ℝ)) ^ (p - 1) := by
  have hS0 : 0 ≤ ∑ m ∈ F, ‖v m‖ ^ 2 := Finset.sum_nonneg fun m _ => by positivity
  have hT := sum_enorm_sq_eq_ofReal F v
  simp only [enorm_rpow_smul (by linarith : 0 ≤ (p - 2) / 2) hS0]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Finset.mul_sum, ← ENNReal.rpow_mul, hT, show p - 1 = (p - 2) + 1 by ring,
    ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), ENNReal.rpow_one]
  congr 2
  ring

end Pointwise

/-- `‖∫ f‖ₑ = ∫⁻ ofReal f` for a nonnegative real function with finite lintegral (as a complex
integral). -/
private theorem enorm_integral_ofReal_eq {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfm : AEStronglyMeasurable f) (hfin : ∫⁻ x, ENNReal.ofReal (f x) ≠ ⊤) :
    ‖∫ x, ((f x : ℝ) : ℂ)‖ₑ = ∫⁻ x, ENNReal.ofReal (f x) := by
  have hint : Integrable f := by
    refine ⟨hfm, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.2 hfin)
    exact lintegral_congr fun x => Real.eNorm_of_nonneg (hf0 x)
  have hc : ∀ c : ℝ, ‖(c : ℂ)‖ₑ = ‖c‖ₑ := fun c => by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [integral_complex_ofReal, hc, Real.eNorm_of_nonneg (integral_nonneg hf0),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf0)]

/-- Upper bound for `2 < p`, by duality from the lower bound at the conjugate exponent
(blueprint §4d). -/
private theorem haar_square_le_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : Finset ℤ) (G : ℝ → H), AEStronglyMeasurable G →
        ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
          C * ∫⁻ x, ‖G x‖ₑ ^ p := by
  have hp1 : 1 < p := by linarith
  have hconj : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set p' := Real.conjExponent p with hp'
  have hp'1 : 1 < p' := hconj.symm.lt
  have hp'2 : p' ≤ 2 := by
    rw [hp']; unfold Real.conjExponent
    rw [div_le_iff₀ (by linarith)]; linarith
  have hpp' : (p - 1) * p' = p := by
    rw [hp']; unfold Real.conjExponent
    field_simp [(by linarith : p - 1 ≠ 0)]
  obtain ⟨C, hC, hlow⟩ := haar_sum_le_of_le_two hp'1 hp'2
  refine ⟨C ^ (p - 1) + 1, ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by linarith) hC, ENNReal.one_ne_top⟩, ?_⟩
  intro H _ _ _ F G hG
  by_cases hGt : ∫⁻ x, ‖G x‖ₑ ^ p = ⊤
  · rw [hGt, ENNReal.mul_top (by simp)]
    exact le_top
  set T : ℝ → ℝ≥0∞ := fun x => ∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ) with hT
  set X : ℝ≥0∞ := ∫⁻ x, T x ^ (p / 2) with hXdef
  have hDm : ∀ n, StronglyMeasurable (dyadicDifference n G) := fun n =>
    stronglyMeasurable_dyadicDifference n G
  have hDfin : ∀ n, ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ p ≠ ⊤ := fun n =>
    lintegral_enorm_dyadicDifference_rpow_ne_top hp1.le hG hGt n
  have hX : X ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (b := (F.card : ℝ≥0∞) ^ (p / 2 - 1) * ∑ n ∈ F, ∫⁻ x, ‖dyadicDifference n G x‖ₑ ^ p) ?_ ?_
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        (ENNReal.natCast_ne_top _)) (ENNReal.sum_ne_top.2 fun n _ => hDfin n)
    calc X ≤ ∫⁻ x, (F.card : ℝ≥0∞) ^ (p / 2 - 1) * ∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ p := by
          refine lintegral_mono fun x => ?_
          refine (ENNReal.rpow_sum_le_const_mul_sum_rpow F
            (fun n => ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ)) (by linarith)).trans ?_
          refine mul_le_mul_right (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) _
          rw [← ENNReal.rpow_mul]; congr 1; ring
      _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            (ENNReal.natCast_ne_top _)), lintegral_finsetSum']
          intro n _
          exact ((hDm n).eNorm).pow_const p |>.aemeasurable
  -- the dual functions
  set S : ℝ → ℝ := fun x => ∑ m ∈ F, ‖dyadicDifference m G x‖ ^ 2 with hS
  have hSm : Measurable S :=
    Finset.measurable_fun_sum F fun m _ => ((hDm m).norm.measurable.pow_const 2)
  set g : ℤ → ℝ → H := fun n x => (S x ^ ((p - 2) / 2)) • dyadicDifference n G x with hg
  have hgm : ∀ n, StronglyMeasurable (g n) := fun n =>
    ((hSm.pow_const _).stronglyMeasurable).smul (hDm n)
  have hgsq : ∀ x, (∑ n ∈ F, ‖g n x‖ₑ ^ (2 : ℝ)) ^ (p' / 2) = T x ^ (p / 2) := by
    intro x
    rw [hg, sum_enorm_rpow_smul_sq hp F (fun n => dyadicDifference n G x), ← ENNReal.rpow_mul]
    congr 1
    calc (p - 1) * (p' / 2) = ((p - 1) * p') / 2 := by ring
      _ = p / 2 := by rw [hpp']
  have hgfin : ∀ n ∈ F, ∫⁻ x, ‖g n x‖ₑ ^ p' ≠ ⊤ := fun n hn =>
    ne_top_of_le_ne_top hX (lintegral_mono fun x => by
      refine (enorm_rpow_le_sum_sq (by linarith) hn (fun m => ‖g m x‖ₑ)).trans ?_
      rw [hgsq x])
  -- the pairing
  set W : ℝ → H := fun x => ∑ n ∈ F, dyadicDifference n (g n) x with hW
  have hDgfin : ∀ n ∈ F, ∫⁻ x, ‖dyadicDifference n (g n) x‖ₑ ^ p' ≠ ⊤ := fun n hn =>
    lintegral_enorm_dyadicDifference_rpow_ne_top hp'1.le (hgm n).aestronglyMeasurable
      (hgfin n hn) n
  have hint1 : ∀ n ∈ F, Integrable (fun x => inner ℂ (dyadicDifference n G x) (g n x)) :=
    fun n hn => integrable_inner_of_holder hconj (hDm n).aestronglyMeasurable
      (hgm n).aestronglyMeasurable (hDfin n) (hgfin n hn)
  have hint2 : ∀ n ∈ F, Integrable (fun x => inner ℂ (G x) (dyadicDifference n (g n) x)) :=
    fun n hn => integrable_inner_of_holder hconj hG
      (stronglyMeasurable_dyadicDifference n (g n)).aestronglyMeasurable hGt (hDgfin n hn)
  have hA : ∫ x, ∑ n ∈ F, inner ℂ (dyadicDifference n G x) (g n x) =
      ∫ x, inner ℂ (G x) (W x) := by
    rw [integral_finsetSum F hint1]
    simp only [hW, inner_sum]
    rw [integral_finsetSum F hint2]
    exact Finset.sum_congr rfl fun n hn =>
      integral_inner_dyadicDifference hconj hG (hgm n).aestronglyMeasurable hGt (hgfin n hn) n
  have hTS : ∀ x, T x = ENNReal.ofReal (S x) := fun x =>
    sum_enorm_sq_eq_ofReal F (fun n => dyadicDifference n G x)
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun m _ => by positivity
  have hTp : ∀ x, ENNReal.ofReal (S x ^ (p / 2)) = T x ^ (p / 2) := fun x => by
    rw [hTS x, ENNReal.ofReal_rpow_of_nonneg (hS0 x) (by linarith)]
  have hB : ‖∫ x, ∑ n ∈ F, inner ℂ (dyadicDifference n G x) (g n x)‖ₑ = X := by
    have hpt : ∀ x, ∑ n ∈ F, inner ℂ (dyadicDifference n G x) (g n x) =
        ((S x ^ (p / 2) : ℝ) : ℂ) := fun x =>
      sum_inner_rpow_smul hp F (fun n => dyadicDifference n G x)
    simp only [hpt]
    have hlint : ∫⁻ x, ENNReal.ofReal (S x ^ (p / 2)) = X := lintegral_congr hTp
    rw [enorm_integral_ofReal_eq (fun x => Real.rpow_nonneg (hS0 x) _)
      (hSm.pow_const _).aestronglyMeasurable (by rw [hlint]; exact hX), hlint]
  have h1 : X ≤ ∫⁻ x, ‖G x‖ₑ * ‖W x‖ₑ := by
    rw [← hB, hA]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun x => eNorm_inner_le_eNorm _ _)
  have h2 : ∫⁻ x, ‖W x‖ₑ ^ p' ≤ C * X := by
    refine (hlow H F g fun n => (hgm n).aestronglyMeasurable).trans (le_of_eq ?_)
    rw [hXdef, lintegral_congr hgsq]
  have h3 := duality_close hconj (A := fun x => ‖G x‖ₑ) (B := fun x => ‖W x‖ₑ)
    (AEStronglyMeasurable.eNorm hG)
    ((stronglyMeasurable_sum_dyadicDifference F g).eNorm.aemeasurable) hX h1 h2
  exact h3.trans (mul_le_mul_left le_self_add _)

/-- The Haar Littlewood-Paley square function bound `‖(∑ₙ |D_n G|²)^{1/2}‖_p ≤ C_p ‖G‖_p` for
`H`-valued `G`, a finite set of generations and every `1 < p < ∞`, with `C_p` independent of
`H` and of the number of generations (tex:396-400). -/
theorem lintegral_haar_square_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : Finset ℤ) (G : ℝ → H), AEStronglyMeasurable G →
        ∫⁻ x, (∑ n ∈ F, ‖dyadicDifference n G x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
          C * ∫⁻ x, ‖G x‖ₑ ^ p := by
  rcases le_or_gt p 2 with hp2 | hp2
  · exact lintegral_haar_square_le_of_le_two hp hp2
  · exact haar_square_le_of_two_lt hp2

/-- The Haar Littlewood-Paley lower bound `‖∑ₙ D_n G_n‖_p ≤ C_p ‖(∑ₙ |G_n|²)^{1/2}‖_p` for
`H`-valued `G_n`, a finite set of generations and every `1 < p < ∞`, with `C_p` independent of
`H` and of the number of generations (tex:396-400). -/
theorem lintegral_haar_sum_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (F : Finset ℤ) (G : ℤ → ℝ → H), (∀ n, AEStronglyMeasurable (G n)) →
        ∫⁻ x, ‖∑ n ∈ F, dyadicDifference n (G n) x‖ₑ ^ p ≤
          C * ∫⁻ x, (∑ n ∈ F, ‖G n x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
  rcases le_or_gt p 2 with hp2 | hp2
  · exact haar_sum_le_of_le_two hp hp2
  · exact haar_sum_le_of_two_lt hp2

end FourierHaarMultipliers
