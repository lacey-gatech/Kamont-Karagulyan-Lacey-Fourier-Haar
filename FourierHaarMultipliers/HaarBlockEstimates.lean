-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.TensorHaarKernel
public import FourierHaarMultipliers.Frozen.SquareFunction
public import FourierHaarMultipliers.Frozen.LpSpace

import FourierHaarMultipliers.TensorOperator
import FourierHaarMultipliers.TensorVectorBound
import FourierHaarMultipliers.TensorLittlewoodPaley
import FourierHaarMultipliers.LpSquareFunction

/-!
# Haar blocks on `L^p(ℝ^d)`: Littlewood-Paley and the decay estimate

The `L^p(ℝ^d)` form of the Haar Littlewood-Paley inequality (tex:396-400, used at tex:543),
its converse direction (summability of `∑ ΔH_𝐧 u_𝐧` in terms of the square function), the
resulting boundedness of Haar multipliers with coefficients bounded by `1`, and the decay
estimate behind Proposition P1 (tex:523-563), for sequences reproduced by the band operators.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private lemma one_lt_toReal {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤) : 1 < p.toReal := by
  have := ENNReal.toReal_strict_mono hp'.ne hp
  simpa using this

private lemma lintegral_eq_eLpNorm_rpow {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤)
    {f : (Fin d → ℝ) → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal = eLpNorm f p volume ^ p.toReal := by
  have h0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos h0 hp'.ne
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 hp'.ne hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

private lemma mul_rpow_inv_rpow {q : ℝ} (hq : 0 < q) (C X : ℝ≥0∞) :
    (C ^ (1 / q) * X) ^ q = C * X ^ q := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne',
    ENNReal.rpow_one]

private lemma le_of_rpow_le {q : ℝ} (hq : 0 < q) {a b : ℝ≥0∞} (h : a ^ q ≤ b ^ q) : a ≤ b :=
  (ENNReal.rpow_le_rpow_iff hq).1 h

private lemma coeFn_finset_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} (s : Finset ι)
    (f : ι → LpSpace d p) : ⇑(∑ i ∈ s, f i) =ᵐ[volume] ∑ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℂ p (volume : Measure (Fin d → ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add Filter.EventuallyEq.rfl ih)

/-- Littlewood-Paley inequality for the Haar blocks on `L^p(ℝ^d)` (tex:396-400, tex:543). -/
theorem eLpNorm_squareFunction_haarL_le (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p < ⊤) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => haarL p n f) p volume ≤ C * eLpNorm f p volume := by
  have hq := (zero_lt_one.trans (one_lt_toReal hp hp'))
  obtain ⟨C₀, hC₀, h₀⟩ := lintegral_tensorHaar_square_le (one_lt_toReal hp hp') d
  refine ⟨C₀ ^ (1 / p.toReal), ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₀, fun f => ?_⟩
  refine eLpNorm_squareFunction_le_of_finset Fact.out hp'
    (fun n => Lp.aestronglyMeasurable _) fun E => ?_
  have hae : ∀ᵐ x, ∀ n, haarL p n f x = tensorHaarDifference n f x :=
    ae_all_iff.2 fun n => coeFn_haarL hp hp' n f
  calc ∫⁻ x, (∑ n ∈ E, ‖haarL p n f x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2)
      = ∫⁻ x, (∑ n ∈ E, ‖tensorHaarDifference n f x‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) := by
        refine lintegral_congr_ae (hae.mono fun x hx => ?_)
        simp only [hx]
    _ ≤ C₀ * ∫⁻ x, ‖f x‖ₑ ^ p.toReal := h₀ E f (Lp.stronglyMeasurable f)
    _ = (C₀ ^ (1 / p.toReal) * eLpNorm f p volume) ^ p.toReal := by
        rw [mul_rpow_inv_rpow hq, lintegral_eq_eLpNorm_rpow hp hp' (Lp.aestronglyMeasurable f)]


private lemma enorm_sum_haarL_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) (d : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : (Fin d → ℤ) → LpSpace d p, (∀ n, haarL p n (v n) = v n) →
      ∀ E : Finset (Fin d → ℤ), ‖∑ n ∈ E, v n‖ₑ ≤
        C * eLpNorm (squareFunction fun n => if n ∈ E then (v n : (Fin d → ℝ) → ℂ) else 0) p
          volume := by
  have hq := (zero_lt_one.trans (one_lt_toReal hp hp'))
  obtain ⟨C₁, hC₁, h₁⟩ := lintegral_tensorHaar_sum_le (one_lt_toReal hp hp') d
  refine ⟨C₁ ^ (1 / p.toReal), ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₁,
    fun v hv E => ?_⟩
  refine le_of_rpow_le hq ?_
  rw [mul_rpow_inv_rpow hq, ← lintegral_finset_sq_eq Fact.out hp'
    (fun n => Lp.aestronglyMeasurable (v n)) E, Lp.eNorm_def,
    ← lintegral_eq_eLpNorm_rpow hp hp' (Lp.aestronglyMeasurable _)]
  have hae : ∀ᵐ x, ∀ n, v n x = tensorHaarDifference n (v n) x :=
    ae_all_iff.2 fun n => by
      have := coeFn_haarL hp hp' n (v n)
      rwa [hv n] at this
  have hs := coeFn_finset_sum E v
  calc ∫⁻ x, ‖(∑ n ∈ E, v n : LpSpace d p) x‖ₑ ^ p.toReal
      = ∫⁻ x, ‖∑ n ∈ E, tensorHaarDifference n (v n) x‖ₑ ^ p.toReal := by
        refine lintegral_congr_ae ((hs.and hae).mono fun x hx => ?_)
        obtain ⟨h1, h2⟩ := hx
        dsimp only
        rw [h1]
        simp only [Finset.sum_apply]
        exact congrArg (fun z => ‖z‖ₑ ^ p.toReal)
          (Finset.sum_congr rfl fun n _ => h2 n)
    _ ≤ _ := h₁ E (fun n => (v n : (Fin d → ℝ) → ℂ)) fun n => Lp.stronglyMeasurable _

/-- The converse Littlewood-Paley inequality: `∑ ΔH_𝐧 u_𝐧` converges when the square function
is finite (tex:396-400). -/
theorem summable_haarL (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : (Fin d → ℤ) → LpSpace d p,
      eLpNorm (squareFunction fun n => haarL p n (u n)) p volume ≠ ⊤ →
      Summable (fun n => haarL p n (u n)) ∧
        ‖∑' n, haarL p n (u n)‖ₑ ≤
          C * eLpNorm (squareFunction fun n => haarL p n (u n)) p volume := by
  obtain ⟨C, hC, hE⟩ := enorm_sum_haarL_le hp hp' d
  refine ⟨C, hC, fun u hu => ?_⟩
  set v : (Fin d → ℤ) → LpSpace d p := fun n => haarL p n (u n) with hv
  have hvv : ∀ n, haarL p n (v n) = v n := fun n => by
    simp only [hv, haarL_haarL hp hp', ite_true]
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => (v n : (Fin d → ℝ) → ℂ) x) volume :=
    fun n => Lp.aestronglyMeasurable _
  have hbound : ∀ E : Finset (Fin d → ℤ), ‖∑ n ∈ E, v n‖ₑ ≤
      C * eLpNorm (squareFunction fun n => (v n : (Fin d → ℝ) → ℂ)) p volume := by
    intro E
    refine (hE v hvv E).trans (mul_le_mul_right (eLpNorm_squareFunction_mono p ?_ ?_) C)
    · intro n
      by_cases h : n ∈ E
      · simpa only [h, ite_true] using hmeas n
      · simpa only [h, ite_false] using aestronglyMeasurable_zero
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases h : n ∈ E <;> simp [h]
  have hsum : Summable v := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have ht := tendsto_eLpNorm_squareFunction_tail Fact.out hp'
      (F := fun n => (v n : (Fin d → ℝ) → ℂ)) hmeas hu
    have ht2 := ENNReal.Tendsto.const_mul ht (Or.inr hC)
    rw [mul_zero] at ht2
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.1
      (ht2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
    refine ⟨s, fun t hdt => ?_⟩
    have h1 := hs s le_rfl
    have h2 : ‖∑ n ∈ t, v n‖ₑ < ENNReal.ofReal ε := by
      refine lt_of_le_of_lt ((hE v hvv t).trans ?_) h1
      refine mul_le_mul_right (eLpNorm_squareFunction_mono p ?_ ?_) C
      · intro n
        by_cases h : n ∈ t
        · simpa only [h, ite_true] using hmeas n
        · simpa only [h, ite_false] using aestronglyMeasurable_zero
      · intro n
        refine Filter.Eventually.of_forall fun x => ?_
        by_cases h : n ∈ t
        · have hns : n ∉ s := fun hs' => Finset.disjoint_left.1 hdt h hs'
          simp [h, hns]
        · simp [h]
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h2
  refine ⟨hsum, ?_⟩
  have hT : Filter.Tendsto (fun E : Finset (Fin d → ℤ) => ‖∑ n ∈ E, v n‖ₑ) Filter.atTop
      (nhds ‖∑' n, v n‖ₑ) :=
    (continuous_eNorm.tendsto _).comp hsum.hasSum
  exact le_of_tendsto' hT hbound


/-- Haar multipliers with coefficients bounded by `1` are bounded on `L^p` (tex:396-400). -/
theorem norm_tsum_smul_haarL_le (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : (Fin d → ℤ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) → ∀ f : LpSpace d p,
      Summable (fun n => lam n • haarL p n f) ∧ ‖∑' n, lam n • haarL p n f‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := eLpNorm_squareFunction_haarL_le d hp hp'
  obtain ⟨C₂, hC₂, h₂⟩ := summable_haarL d hp hp'
  refine ⟨(C₂ * C₁).toReal, ENNReal.toReal_nonneg, fun lam hlam f => ?_⟩
  have hlin : ∀ n, haarL p n (lam n • f) = lam n • haarL p n f := fun n => map_smul _ _ _
  have hfin : eLpNorm (squareFunction fun n => haarL p n (lam n • f)) p volume ≤
      C₁ * eLpNorm f p volume := by
    refine le_trans (eLpNorm_squareFunction_mono p (fun n => Lp.aestronglyMeasurable _)
      fun n => ?_) (h₁ f)
    rw [hlin n]
    filter_upwards [Lp.coeFn_smul (lam n) (haarL p n f)] with x hx
    rw [hx]
    calc ‖(lam n • (haarL p n f : (Fin d → ℝ) → ℂ)) x‖ₑ = ‖lam n‖ₑ * ‖haarL p n f x‖ₑ := by
          simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul]
      _ ≤ 1 * ‖haarL p n f x‖ₑ := by
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hlam n)
      _ = ‖haarL p n f x‖ₑ := one_mul _
  have hne : eLpNorm (squareFunction fun n => haarL p n (lam n • f)) p volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC₁ (Lp.eLpNorm_ne_top f)) hfin
  obtain ⟨hs, hb⟩ := h₂ (fun n => lam n • f) hne
  simp only [hlin] at hs hb hfin
  refine ⟨hs, ?_⟩
  have hb2 : ‖∑' n, lam n • haarL p n f‖ₑ ≤ ENNReal.ofReal ((C₂ * C₁).toReal * ‖f‖) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top hC₂ hC₁), ofReal_norm]
    refine hb.trans ?_
    rw [mul_assoc, Lp.eNorm_def]
    gcongr
  rw [← ofReal_norm] at hb2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).1 hb2


private lemma enorm_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]

private lemma enorm_tensorL_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    {k : Fin d → ℝ → ℝ → ℂ} (hk : ∀ j, IsSchurKernel (k j)) (w : LpSpace d p) :
    ∀ᵐ x : Fin d → ℝ, ‖tensorL p k w x‖ₑ ≤
      ∫⁻ t, (∏ j, ‖k j (x j) (t j)‖ₑ) * ‖w t‖ₑ := by
  filter_upwards [coeFn_tensorL hp hp' hk w] with x hx
  rw [hx]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
  rw [eNorm_mul, enorm_prod_complex]

private lemma eLpNorm_squareFunction_tensorL_transition_le {δ μ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hδ : 0 < δ) (hp : 1 < p) (hp' : p < ⊤) {K : ℤ → ℝ → ℝ → ℂ}
    (hK : IsAdaptedKernelFamily μ δ K) {c : ℝ} {C : ℝ≥0∞}
    (hT : ∀ (E : Finset (Fin d → ℤ)) (h : Fin d → ℤ) (φ : (Fin d → ℤ) → (Fin d → ℝ) → ℝ≥0∞),
      (∀ n, Measurable (φ n)) →
      ∫⁻ x : Fin d → ℝ, (∑ n ∈ E,
          (∫⁻ t, (∏ j, ‖transitionKernel K (h j) (n j) (x j) (t j)‖ₑ) * φ n t)
          ^ (2 : ℝ)) ^ (p.toReal / 2) ≤
        C * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) *
          ∫⁻ t, (∑ n ∈ E, φ n t ^ (2 : ℝ)) ^ (p.toReal / 2))
    (g : Fin d → ℤ) (w : (Fin d → ℤ) → LpSpace d p) :
    eLpNorm (squareFunction fun n : Fin d → ℤ =>
          tensorL p (fun j => transitionKernel K (g j) (n j)) (w n))
        p volume ≤
      C ^ (1 / p.toReal) * (2 : ℝ≥0∞) ^ (-(c / p.toReal) * ∑ j, |((g j : ℤ) : ℝ)|) *
        eLpNorm (squareFunction fun n => (w n : (Fin d → ℝ) → ℂ)) p volume := by
  have hq := (zero_lt_one.trans (one_lt_toReal hp hp'))
  have hk : ∀ (n : Fin d → ℤ) j, IsSchurKernel (transitionKernel K (g j) (n j)) := fun n j =>
    isSchurKernel_transitionKernel hδ hK _ _
  refine eLpNorm_squareFunction_le_of_finset Fact.out hp'
    (fun n => Lp.aestronglyMeasurable _) fun E => ?_
  have key : ∀ᵐ x : Fin d → ℝ, ∀ n, ‖tensorL p (fun j => transitionKernel K (g j) (n j))
      (w n) x‖ₑ ≤ ∫⁻ t, (∏ j, ‖transitionKernel K (g j) (n j) (x j) (t j)‖ₑ) * ‖w n t‖ₑ :=
    ae_all_iff.2 fun n => enorm_tensorL_le hp hp' (hk n) (w n)
  have hmeas : ∀ n, Measurable fun t => ‖(w n : (Fin d → ℝ) → ℂ) t‖ₑ := fun n =>
    (Lp.stronglyMeasurable (w n)).measurable.eNorm
  have hX : ∫⁻ t, (∑ n ∈ E, ‖(w n : (Fin d → ℝ) → ℂ) t‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) ≤
      eLpNorm (squareFunction fun n => (w n : (Fin d → ℝ) → ℂ)) p volume ^ p.toReal := by
    rw [lintegral_finset_sq_eq Fact.out hp' (fun n => Lp.aestronglyMeasurable (w n)) E]
    refine ENNReal.rpow_le_rpow (eLpNorm_squareFunction_mono p ?_ ?_) hq.le
    · intro n
      by_cases h : n ∈ E
      · simpa only [h, ite_true] using Lp.aestronglyMeasurable (w n)
      · simpa only [h, ite_false] using aestronglyMeasurable_zero
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases h : n ∈ E <;> simp [h]
  calc ∫⁻ x, (∑ n ∈ E, ‖tensorL p (fun j => transitionKernel K (g j) (n j)) (w n) x‖ₑ ^
          (2 : ℝ)) ^ (p.toReal / 2)
      ≤ ∫⁻ x : Fin d → ℝ, (∑ n ∈ E,
          (∫⁻ t, (∏ j, ‖transitionKernel K (g j) (n j) (x j) (t j)‖ₑ) * ‖w n t‖ₑ)
          ^ (2 : ℝ)) ^ (p.toReal / 2) := by
        refine lintegral_mono_ae (key.mono fun x hx => ?_)
        gcongr with n hn
        exact hx n
    _ ≤ C * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((g j : ℤ) : ℝ)|) *
          ∫⁻ t, (∑ n ∈ E, ‖w n t‖ₑ ^ (2 : ℝ)) ^ (p.toReal / 2) := hT E g _ hmeas
    _ ≤ C * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((g j : ℤ) : ℝ)|) *
          eLpNorm (squareFunction fun n => (w n : (Fin d → ℝ) → ℂ)) p volume ^ p.toReal := by
        gcongr
    _ = _ := by
        have hexp : (-(c / p.toReal) * ∑ j, |((g j : ℤ) : ℝ)|) * p.toReal =
            -c * ∑ j, |((g j : ℤ) : ℝ)| := by
          generalize ∑ j, |((g j : ℤ) : ℝ)| = S
          field_simp
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne',
          ENNReal.rpow_one, hexp, mul_assoc]


/-- The decay estimate behind P1, for sequences reproduced by the band operators
(tex:523-563). -/
theorem eLpNorm_squareFunction_haarL_band_le {δ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hδ : 0 < δ)
    (hp : 1 < p) (hp' : p < ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (μ : ℝ) (ν : ℕ), 0 < μ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ u : (Fin d → ℤ) → LpSpace d p, (∀ n, bandL p K ν n (u n) = u n) → ∀ h : Fin d → ℤ,
          eLpNorm (squareFunction fun n => haarL p n (u (n + h))) p volume ≤
            C * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) *
              eLpNorm (squareFunction fun n => u n) p volume := by
  have hq := (zero_lt_one.trans (one_lt_toReal hp hp'))
  obtain ⟨c, hc, hT⟩ := lintegral_sum_sq_tensorTransition_le hδ (one_lt_toReal hp hp')
  refine ⟨c / p.toReal, div_pos hc hq, fun d μ ν hμ => ?_⟩
  obtain ⟨C, hC, hTC⟩ := hT d μ hμ
  set P : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(ν : ℤ)) ν with hP
  have hcard : (P.card : ℝ≥0∞) = ((2 * ν + 1 : ℕ) : ℝ≥0∞) ^ d := by
    have h1 : P.card = (2 * ν + 1) ^ d := by
      simp only [hP, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      omega
    rw [h1]
    push_cast
    rfl
  refine ⟨C ^ (1 / p.toReal) * ((2 * ν + 1 : ℕ) : ℝ≥0∞) ^ d *
    (2 : ℝ≥0∞) ^ (c / p.toReal * ((d : ℝ) * ν)), ?_, fun K hK u hu h => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
  · have hF : ∀ n, haarL p n (u (n + h)) = ∑ i ∈ P,
        tensorL p (fun j => transitionKernel K ((h + i) j) (n j)) (u (n + h)) := by
      intro n
      refine (congrArg (haarL p n) (hu (n + h)).symm).trans ?_
      simp only [bandL, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_assoc]
      exact haarL_kernelL hp hp' hδ hK (h + i) n _
    set f₀ : (Fin d → ℤ) → ℝ≥0∞ := fun i => eLpNorm (squareFunction fun n : Fin d → ℤ =>
      (tensorL p (fun j => transitionKernel K ((h + i) j) (n j)) (u (n + h)) :
        (Fin d → ℝ) → ℂ)) p volume with hf₀
    have hmain : eLpNorm (squareFunction fun n => haarL p n (u (n + h))) p volume ≤
        ∑' i : ↥P, f₀ ↑i := by
      refine eLpNorm_squareFunction_le_tsum (p := p) (ι := ↥P) Fact.out
        (G := fun (i : ↥P) (n : Fin d → ℤ) => (tensorL p
          (fun j => transitionKernel K ((h + (i : Fin d → ℤ)) j) (n j)) (u (n + h)) :
            (Fin d → ℝ) → ℂ))
        (fun n => Lp.aestronglyMeasurable _) (fun i n => Lp.aestronglyMeasurable _) ?_
      intro n
      rw [hF n]
      filter_upwards [coeFn_finset_sum P (fun i : Fin d → ℤ =>
        tensorL p (fun j => transitionKernel K ((h + i) j) (n j)) (u (n + h)))] with x hx
      rw [hx, Finset.sum_apply]
      refine (eNorm_sum_le _ _).trans (le_of_eq ?_)
      exact (Finset.tsum_subtype P (fun i : Fin d → ℤ => ‖(tensorL p
        (fun j => transitionKernel K ((h + i) j) (n j)) (u (n + h)) : (Fin d → ℝ) → ℂ) x‖ₑ)).symm
    rw [Finset.tsum_subtype P f₀] at hmain
    have hsh : squareFunction (fun n : Fin d → ℤ => (u (n + h) : (Fin d → ℝ) → ℂ)) =
        squareFunction (fun n : Fin d → ℤ => (u n : (Fin d → ℝ) → ℂ)) :=
      squareFunction_comp_add (fun n : Fin d → ℤ => (u n : (Fin d → ℝ) → ℂ)) h
    have hcq : 0 ≤ c / p.toReal := (div_pos hc hq).le
    calc eLpNorm (squareFunction fun n => haarL p n (u (n + h))) p volume
        ≤ ∑ i ∈ P, f₀ i := hmain
      _ ≤ ∑ i ∈ P, (C ^ (1 / p.toReal) * ((2 : ℝ≥0∞) ^ (c / p.toReal * ((d : ℝ) * ν)) *
            (2 : ℝ≥0∞) ^ (-(c / p.toReal) * ∑ j, |((h j : ℤ) : ℝ)|)) *
          eLpNorm (squareFunction fun n => (u n : (Fin d → ℝ) → ℂ)) p volume) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := eLpNorm_squareFunction_tensorL_transition_le hδ hp hp' hK (hTC K hK)
          (h + i) (fun n => u (n + h))
        rw [hsh] at h1
        refine h1.trans ?_
        gcongr
        rw [← ENNReal.rpow_add _ _ (by norm_num) (by simp)]
        refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hs : ∑ j, |((h j : ℤ) : ℝ)| ≤
            ∑ j, |(((h + i) j : ℤ) : ℝ)| + (d : ℝ) * ν := by
          have : (d : ℝ) * ν = ∑ _j : Fin d, (ν : ℝ) := by simp
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          have hij : |((i j : ℤ) : ℝ)| ≤ ν := by
            have hmem := Fintype.mem_piFinset.1 hi j
            rw [Finset.mem_Icc] at hmem
            rw [abs_le]
            constructor
            · exact_mod_cast hmem.1
            · exact_mod_cast hmem.2
          have := abs_sub (((h + i) j : ℤ) : ℝ) ((i j : ℤ) : ℝ)
          simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_right] at this ⊢
          linarith
        have := mul_le_mul_of_nonneg_left hs hcq
        nlinarith
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring


end FourierHaarMultipliers
