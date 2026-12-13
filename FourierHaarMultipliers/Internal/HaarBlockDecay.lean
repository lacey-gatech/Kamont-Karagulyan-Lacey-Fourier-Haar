-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsSubordinate
public import FourierHaarMultipliers.KernelFamily
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import FourierHaarMultipliers.HaarBlockEstimates
import FourierHaarMultipliers.LpSquareFunction
import FourierHaarMultipliers.TensorHaarKernel

/-!
# Provider for Proposition P1

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/HaarBlockDecay.lean`
(tex:523-535), following blueprint section 5. For `u n = S n f` the band relation (S1) and the
square function bound (S2) feed the decay estimate of `HaarBlockEstimates`; this gives the
operator `A`. For `A'` the band relation is dualized: `S' n g` is reproduced by the band operator
of the transposed kernel, so the same estimate holds for `(Kᵀ, p')`, and the converse of Hölder's
inequality bounds the partial sums of the series defining `A'` by square functions.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal

private lemma two_rpow_ne_top (r : ℝ) : (2 : ℝ≥0∞) ^ r ≠ ⊤ := by
  rw [Ne, ENNReal.rpow_eq_top_iff]; simp

/-- Norm bound from an extended-norm bound. -/
private lemma norm_le_of_enorm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) (f : F) {C : ℝ≥0∞} (hC : C ≠ ⊤) (r : ℝ) (B : ℝ≥0)
    (h : ‖x‖ₑ ≤ C * (2 : ℝ≥0∞) ^ r * B * ‖f‖ₑ) :
    ‖x‖ ≤ C.toReal * (2 : ℝ) ^ r * B * ‖f‖ := by
  have hne : C * (2 : ℝ≥0∞) ^ r * B * ‖f‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (two_rpow_ne_top r))
      ENNReal.coe_ne_top) eNorm_ne_top
  have := ENNReal.toReal_mono hne h
  rw [toReal_eNorm] at this
  have h2 : ((2 : ℝ≥0∞) ^ r).toReal = (2 : ℝ) ^ r := by
    rw [← ENNReal.toReal_rpow]; norm_num
  simpa only [ENNReal.toReal_mul, h2, ENNReal.coe_toReal, toReal_eNorm] using this

/-- A pointwise summable family of operators with a uniform bound sums to a bounded operator. -/
private lemma exists_clm_of_hasSum {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : (Fin d → ℤ) → LpSpace d p →L[ℂ] LpSpace d p) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ f, Summable fun n => L n f) (hb : ∀ f, ‖∑' n, L n f‖ ≤ M * ‖f‖) :
    ∃ A : LpSpace d p →L[ℂ] LpSpace d p, (∀ f, HasSum (fun n => L n f) (A f)) ∧ ‖A‖ ≤ M := by
  let A₀ : LpSpace d p →ₗ[ℂ] LpSpace d p :=
    { toFun := fun f => ∑' n, L n f
      map_add' := fun f g => by
        simp only [map_add]
        exact (hs f).tsum_add (hs g)
      map_smul' := fun c f => by
        simp only [map_smul, RingHom.id_apply]
        exact (hs f).tsum_const_smul c }
  refine ⟨A₀.mkContinuous M hb, fun f => (hs f).hasSum, ?_⟩
  exact LinearMap.mkContinuous_norm_le A₀ hM hb


/-- The forward operator `A` of Proposition P1, with its decay bound. -/
private lemma exists_left {δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [ENNReal.HolderConjugate p p'] (hδ : 0 < δ) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) {μ : ℝ} (ν : ℕ), 0 < μ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (B : ℝ≥0) (S : LpFamily d p) (S' : LpFamily d p'), IsSubordinate K ν B S S' →
          ∀ h : Fin d → ℤ, ∃ A : LpSpace d p →L[ℂ] LpSpace d p,
            (∀ f, HasSum (fun n => haarBlock n (S (n + h) f)) (A f)) ∧
            ‖A‖ ≤ C * B * (2 : ℝ) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) := by
  obtain ⟨c, hc, hY⟩ := eLpNorm_squareFunction_haarL_band_le hδ hp hp'
  refine ⟨c, hc, fun d μ ν hμ => ?_⟩
  obtain ⟨C1, hC1, hY1⟩ := hY d μ ν hμ
  obtain ⟨C0, hC0, hS0⟩ := summable_haarL d hp hp'
  refine ⟨(C0 * C1).toReal, ENNReal.toReal_nonneg, fun K hK B S S' hS h => ?_⟩
  have hbound : ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => haarL p n (S (n + h) f)) p volume ≤
        C1 * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) * (B * eLpNorm f p volume) := by
    intro f
    have hband : ∀ n, bandL p K ν n (S n f) = S n f := fun n =>
      Lp.ext ((coeFn_bandL hp hp' hδ hK ν n (S n f)).trans (hS.band_left n f).symm)
    refine (hY1 K hK (fun n => S n f) hband h).trans ?_
    gcongr
    exact hS.square_le f
  have hne : ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => haarL p n (S (n + h) f)) p volume ≠ ⊤ := fun f =>
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC1 (two_rpow_ne_top _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))) (hbound f)
  have hs : ∀ f : LpSpace d p, Summable fun n => haarL p n (S (n + h) f) := fun f =>
    (hS0 (fun n => S (n + h) f) (hne f)).1
  have hb : ∀ f : LpSpace d p, ‖∑' n, haarL p n (S (n + h) f)‖ ≤
      (C0 * C1).toReal * B * (2 : ℝ) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) * ‖f‖ := by
    intro f
    have h1 := (hS0 (fun n => S (n + h) f) (hne f)).2
    have h2 : ‖∑' n, haarL p n (S (n + h) f)‖ₑ ≤
        C0 * C1 * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) * B * ‖f‖ₑ := by
      refine h1.trans ((mul_le_mul_right (hbound f) _).trans_eq ?_)
      rw [Lp.eNorm_def]; ring
    exact (norm_le_of_enorm_le _ f (ENNReal.mul_ne_top hC0 hC1) _ B h2).trans_eq (by ring)
  obtain ⟨A, hA, hn⟩ := exists_clm_of_hasSum (fun n => (haarL p n).comp (S (n + h)))
    (M := (C0 * C1).toReal * B * (2 : ℝ) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|))
    (by positivity) hs (fun f => (hb f).trans_eq (by ring))
  refine ⟨A, fun f => ?_, hn⟩
  simpa only [haarBlock_eq_haarL hp hp', ContinuousLinearMap.comp_apply] using hA f


private lemma coeFn_finset_sum {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*}
    (F : ι → LpSpace d p) (E : Finset ι) :
    ((∑ n ∈ E, F n : LpSpace d p) : (Fin d → ℝ) → ℂ) =ᵐ[volume] fun x => ∑ n ∈ E, F n x := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ p (volume : Measure (Fin d → ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ n ∈ s, F n), ih] with x h1 h2
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2]

private lemma sq_mono_aux {d : ℕ} {p : ℝ≥0∞} (u v : (Fin d → ℤ) → (Fin d → ℝ) → ℂ)
    (hu : ∀ n, AEStronglyMeasurable (u n) volume) (h : ∀ n, u n = 0 ∨ u n = v n) :
    eLpNorm (squareFunction u) p volume ≤ eLpNorm (squareFunction v) p volume := by
  refine eLpNorm_squareFunction_mono p hu fun n => Filter.Eventually.of_forall fun x => ?_
  rcases h n with h | h
  · simp only [h, Pi.zero_apply, eNorm_zero, zero_le]
  · simp only [h, le_refl]

/-- The backward operator `A'` of Proposition P1, with its decay bound. -/
private lemma exists_right {δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [ENNReal.HolderConjugate p p'] (hδ : 0 < δ) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) {μ : ℝ} (ν : ℕ), 0 < μ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (B : ℝ≥0) (S : LpFamily d p) (S' : LpFamily d p'), IsSubordinate K ν B S S' →
          ∀ h : Fin d → ℤ, ∃ A : LpSpace d p →L[ℂ] LpSpace d p,
            (∀ f, HasSum (fun n => S (n + h) (haarBlock n f)) (A f)) ∧
            ‖A‖ ≤ C * B * (2 : ℝ) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) := by
  classical
  have hq1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp'
  have hq2 : p' < ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).2 hp
  obtain ⟨c, hc, hY⟩ := eLpNorm_squareFunction_haarL_band_le hδ hq1 hq2
  refine ⟨c, hc, fun d μ ν hμ => ?_⟩
  obtain ⟨C2, hC2, hY2⟩ := hY d μ ν hμ
  obtain ⟨C3, hC3, hS3⟩ := eLpNorm_squareFunction_haarL_le d hp hp'
  refine ⟨(C3 * C2).toReal, ENNReal.toReal_nonneg, fun K hK B S S' hS h => ?_⟩
  -- `S' n g` is reproduced by the transposed band operator
  have hdual : ∀ (g : LpSpace d p') n,
      bandL p' (fun n x y => K n y x) ν n (S' n g) = S' n g := by
    intro g n
    have hint : ∀ f : LpSpace d p, ∫ x, f x * S' n g x =
        ∫ x, f x * bandL p' (fun n x y => K n y x) ν n (S' n g) x := by
      intro f
      calc ∫ x, f x * S' n g x = ∫ x, S n f x * g x := (hS.integral_mul_eq n f g).symm
        _ = ∫ x, S n (bandL p K ν n f) x * g x := by
          rw [hS.band_right n f _ (coeFn_bandL hp hp' hδ hK ν n f)]
        _ = ∫ x, bandL p K ν n f x * S' n g x := hS.integral_mul_eq n _ g
        _ = _ := integral_bandL_mul hp hp' hδ hK ν n f (S' n g)
    have hF : ‖S' n g - bandL p' (fun n x y => K n y x) ν n (S' n g)‖ₑ ≤ 0 := by
      have := enorm_le_of_forall_integral_mul_le (p := p') (p' := p) hq1 hq2
        (S' n g - bandL p' (fun n x y => K n y x) ν n (S' n g)) (A := 0) (fun f => ?_)
      · exact this
      · have h1 : Integrable (fun x => f x * S' n g x) volume :=
          (Lp.memLp f).integrable_mul (Lp.memLp (S' n g))
        have h2 : Integrable (fun x => f x * bandL p' (fun n x y => K n y x) ν n (S' n g) x)
            volume := (Lp.memLp f).integrable_mul (Lp.memLp _)
        have h3 : ∫ x, (S' n g - bandL p' (fun n x y => K n y x) ν n (S' n g)) x * f x = 0 := by
          calc _ = ∫ x, (f x * S' n g x - f x *
                bandL p' (fun n x y => K n y x) ν n (S' n g) x) := by
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_sub (S' n g)
                  (bandL p' (fun n x y => K n y x) ν n (S' n g))] with x hx
                rw [hx, Pi.sub_apply]; ring
            _ = 0 := by rw [integral_sub h1 h2, hint f, sub_self]
        rw [h3]; simp
    exact (sub_eq_zero.1 (eNorm_eq_zero.1 (le_antisymm hF bot_le))).symm
  have hvb : ∀ g : LpSpace d p',
      eLpNorm (squareFunction fun n => haarL p' n (S' (n + h) g)) p' volume ≤
        C2 * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) * (B * eLpNorm g p' volume) := by
    intro g
    refine (hY2 _ hK.transpose (fun n => S' n g) (hdual g) h).trans ?_
    gcongr
    exact hS.adjoint_square_le_conj g
  set Z : ℝ≥0∞ := C2 * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) * B with hZ
  have hZne : Z ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC2 (two_rpow_ne_top _)) ENNReal.coe_ne_top
  have hmeas : ∀ (f : LpSpace d p) (E : Finset (Fin d → ℤ)) n,
      AEStronglyMeasurable (if n ∈ E then (haarL p n f : (Fin d → ℝ) → ℂ) else 0) volume := by
    intro f E n
    split_ifs
    · exact Lp.aestronglyMeasurable _
    · exact aestronglyMeasurable_zero
  have hkey : ∀ (f : LpSpace d p) (g : LpSpace d p') (E : Finset (Fin d → ℤ)),
      ‖∫ x, (∑ n ∈ E, S (n + h) (haarL p n f)) x * g x‖ₑ ≤
        eLpNorm (squareFunction fun n => if n ∈ E then (haarL p n f : (Fin d → ℝ) → ℂ) else 0)
          p volume * (Z * ‖g‖ₑ) := by
    intro f g E
    have hsum : ∫ x, (∑ n ∈ E, S (n + h) (haarL p n f)) x * g x =
        ∑ n ∈ E, ∫ x, haarL p n f x * haarL p' n (S' (n + h) g) x := by
      calc ∫ x, (∑ n ∈ E, S (n + h) (haarL p n f)) x * g x
          = ∫ x, ∑ n ∈ E, S (n + h) (haarL p n f) x * g x := by
            refine integral_congr_ae ?_
            filter_upwards [coeFn_finset_sum (fun n => S (n + h) (haarL p n f)) E] with x hx
            rw [hx, Finset.sum_mul]
        _ = ∑ n ∈ E, ∫ x, S (n + h) (haarL p n f) x * g x := by
            have hI : ∀ n ∈ E, Integrable (fun x => S (n + h) (haarL p n f) x * g x) volume :=
              fun n _ => (Lp.memLp (S (n + h) (haarL p n f))).integrable_mul (Lp.memLp g)
            exact integral_finsetSum E hI
        _ = _ := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [hS.integral_mul_eq (n + h) (haarL p n f) g]
            have hidem : haarL p n (haarL p n f) = haarL p n f := by
              simpa only [↓reduceIte] using haarL_haarL hp hp' n n f
            have := integral_haarL_mul hp hp' n (haarL p n f) (S' (n + h) g)
            rwa [hidem] at this
    rw [hsum]
    refine (enorm_sum_integral_mul_le hp hp' E (F := fun n => (haarL p n f : (Fin d → ℝ) → ℂ))
      (G := fun n => (haarL p' n (S' (n + h) g) : (Fin d → ℝ) → ℂ))
      (fun n => Lp.memLp _) (fun n => Lp.memLp _)).trans ?_
    gcongr
    refine (hvb g).trans_eq ?_
    rw [hZ, Lp.eNorm_def]; ring
  have hP : ∀ (f : LpSpace d p) (E : Finset (Fin d → ℤ)),
      ‖∑ n ∈ E, S (n + h) (haarL p n f)‖ₑ ≤
        eLpNorm (squareFunction fun n => if n ∈ E then (haarL p n f : (Fin d → ℝ) → ℂ) else 0)
          p volume * Z := fun f E =>
    enorm_le_of_forall_integral_mul_le hp hp' _ fun g => (hkey f g E).trans_eq (by ring)
  have hFne : ∀ f : LpSpace d p,
      eLpNorm (squareFunction fun n => (haarL p n f : (Fin d → ℝ) → ℂ)) p volume ≠ ⊤ := fun f =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC3 (Lp.eLpNorm_ne_top f)) (hS3 f)
  have hsub : ∀ (f : LpSpace d p) (E : Finset (Fin d → ℤ)),
      eLpNorm (squareFunction fun n => if n ∈ E then (haarL p n f : (Fin d → ℝ) → ℂ) else 0)
          p volume ≤
        eLpNorm (squareFunction fun n => (haarL p n f : (Fin d → ℝ) → ℂ)) p volume :=
    fun f E => sq_mono_aux _ _ (hmeas f E) fun n => by
      by_cases hn : n ∈ E
      · exact Or.inr (by simp only [hn, ↓reduceIte])
      · exact Or.inl (by simp only [hn, ↓reduceIte])
  have hs : ∀ f : LpSpace d p, Summable fun n => S (n + h) (haarL p n f) := by
    intro f
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have ht := tendsto_eLpNorm_squareFunction_tail hp.le hp'
      (F := fun n => (haarL p n f : (Fin d → ℝ) → ℂ)) (fun n => Lp.aestronglyMeasurable _)
      (hFne f)
    have ht' := ENNReal.Tendsto.mul_const ht (Or.inr hZne)
    rw [zero_mul] at ht'
    obtain ⟨E0, hE0⟩ := (ht'.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    refine ⟨E0, fun t htd => ?_⟩
    have h1 : ‖∑ n ∈ t, S (n + h) (haarL p n f)‖ₑ < ENNReal.ofReal ε := by
      refine (hP f t).trans_lt (lt_of_le_of_lt ?_ hE0)
      gcongr
      refine sq_mono_aux _ _ (hmeas f t) fun n => ?_
      by_cases hn : n ∈ t
      · exact Or.inr (by simp only [hn, Finset.disjoint_left.1 htd hn, ↓reduceIte])
      · exact Or.inl (by simp only [hn, ↓reduceIte])
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at h1
  have hb : ∀ f : LpSpace d p, ‖∑' n, S (n + h) (haarL p n f)‖ ≤
      (C3 * C2).toReal * B * (2 : ℝ) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) * ‖f‖ := by
    intro f
    have hT : Filter.Tendsto (fun E : Finset (Fin d → ℤ) => ∑ n ∈ E, S (n + h) (haarL p n f))
        Filter.atTop (nhds (∑' n, S (n + h) (haarL p n f))) := (hs f).hasSum
    have h1 : ‖∑' n, S (n + h) (haarL p n f)‖ₑ ≤
        eLpNorm (squareFunction fun n => (haarL p n f : (Fin d → ℝ) → ℂ)) p volume * Z :=
      le_of_tendsto' hT.eNorm fun E => (hP f E).trans (by gcongr; exact hsub f E)
    have h2 : ‖∑' n, S (n + h) (haarL p n f)‖ₑ ≤
        C3 * C2 * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) * B * ‖f‖ₑ := by
      refine h1.trans ((mul_le_mul_left (hS3 f) _).trans_eq ?_)
      rw [hZ, Lp.eNorm_def]; ring
    exact (norm_le_of_enorm_le _ f (ENNReal.mul_ne_top hC3 hC2) _ B h2).trans_eq (by ring)
  obtain ⟨A, hA, hn⟩ := exists_clm_of_hasSum (fun n => (S (n + h)).comp (haarL p n))
    (M := (C3 * C2).toReal * B * (2 : ℝ) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|))
    (by positivity) hs (fun f => (hb f).trans_eq (by ring))
  refine ⟨A, fun f => ?_, hn⟩
  simpa only [haarBlock_eq_haarL hp hp', ContinuousLinearMap.comp_apply] using hA f


/-- Proposition P1 (tex:523-535), provider of the frozen
`FourierHaarMultipliers.exists_haarBlock_sum_decay`: the forward and backward operators come from
the square function estimate `eLpNorm_squareFunction_haarL_band_le`, the backward one after
dualizing the band relation. -/
theorem exists_haarBlock_sum_decay :
    ∀ {δ : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [ENNReal.HolderConjugate p p'],
      0 < δ → 1 < p → p < ⊤ →
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (d : ℕ) {μ : ℝ} (ν : ℕ), 0 < μ → ∃ C : ℝ,
      ∀ K : ℤ → ℝ → ℝ → ℂ, IsAdaptedKernelFamily μ δ K →
        ∀ (B : ℝ≥0) (S : LpFamily d p) (S' : LpFamily d p'), IsSubordinate K ν B S S' →
          ∀ h : Fin d → ℤ, ∃ A A' : LpSpace d p →L[ℂ] LpSpace d p,
            (∀ f, HasSum (fun n => haarBlock n (S (n + h) f)) (A f)) ∧
            (∀ f, HasSum (fun n => S (n + h) (haarBlock n f)) (A' f)) ∧
            ‖A‖ + ‖A'‖ ≤ C * B * γ ^ ∑ j, |h j| :=
  by
  intro δ p p' _ _ _ hδ hp hp'
  obtain ⟨c1, hc1, h1⟩ := exists_left (p' := p') hδ hp hp'
  obtain ⟨c2, hc2, h2⟩ := exists_right (p' := p') hδ hp hp'
  have hm : 0 < min c1 c2 := lt_min hc1 hc2
  refine ⟨(2 : ℝ) ^ (-(min c1 c2)), by positivity, ?_, fun d μ ν hμ => ?_⟩
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨C1, hC1, h1'⟩ := h1 d ν hμ
  obtain ⟨C2, hC2, h2'⟩ := h2 d ν hμ
  refine ⟨C1 + C2, fun K hK B S S' hS h => ?_⟩
  obtain ⟨A, hA, hAn⟩ := h1' K hK B S S' hS h
  obtain ⟨A', hA', hAn'⟩ := h2' K hK B S S' hS h
  refine ⟨A, A', hA, hA', ?_⟩
  have hs0 : 0 ≤ ∑ j, |((h j : ℤ) : ℝ)| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hγ : ((2 : ℝ) ^ (-(min c1 c2))) ^ (∑ j, |h j|) =
      (2 : ℝ) ^ (-(min c1 c2) * ∑ j, |((h j : ℤ) : ℝ)|) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rfl
  have key : ∀ c : ℝ, min c1 c2 ≤ c →
      (2 : ℝ) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) ≤
        ((2 : ℝ) ^ (-(min c1 c2))) ^ (∑ j, |h j|) := by
    intro c hc
    rw [hγ]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  have e1 := hAn.trans (mul_le_mul_of_nonneg_left (key c1 (min_le_left _ _))
    (mul_nonneg hC1 B.coe_nonneg))
  have e2 := hAn'.trans (mul_le_mul_of_nonneg_left (key c2 (min_le_right _ _))
    (mul_nonneg hC2 B.coe_nonneg))
  calc ‖A‖ + ‖A'‖ ≤ _ := add_le_add e1 e2
    _ = _ := by ring

end FourierHaarMultipliers.Internal
