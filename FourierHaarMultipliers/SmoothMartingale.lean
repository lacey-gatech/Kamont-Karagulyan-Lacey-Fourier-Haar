-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsMartingaleDifference
public import FourierHaarMultipliers.Frozen.IsSmoothSpace
import FourierHaarMultipliers.MartingaleDifference
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Theorem A for `1 ≤ p ≤ 2` (replacement of `(bdg)`, tex:1053-1059)

In a `D`-smooth space, `∫ ‖∑ g_n‖^p ≤ 4 D^p ∫ (∑ ‖g_n‖²)^{p/2}` for martingale difference sequences
and `1 ≤ p ≤ 2` (Blueprint Section 3, case `p ≤ 2`; the constant is `4`). The proof applies
the weighted conditional Jensen inequality in `X ⊕₂ ℝ` and concavity of `t ↦ t^{p/2}`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace FourierHaarMultipliers


private lemma rpow_mid_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ r + b ^ r ≤ 2 * ((a + b) / 2) ^ r := by
  have := (Real.concaveOn_rpow hr0 hr1).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  have h2 : (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [h2] at this
  linarith

private lemma rpow_incr_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {v N h : ℝ} (hv : 0 ≤ v)
    (hvN : v ≤ N) (hh : 0 ≤ h) : (N + h) ^ r - N ^ r ≤ (v + h) ^ r - v ^ r := by
  rcases hh.eq_or_lt with rfl | hh'
  · simp
  have hd : 0 < N + h - v := by linarith
  set t := h / (N + h - v) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith
  have hC := Real.concaveOn_rpow hr0 hr1
  have e1 : (1 - t) * v + t * (N + h) = v + h := by
    rw [ht]; field_simp; ring
  have e2 : t * v + (1 - t) * (N + h) = N := by
    rw [ht]; field_simp; ring
  have c1 := hC.2 (Set.mem_Ici.2 hv) (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ N + h))
    (sub_nonneg.2 ht1) ht0 (by ring)
  have c2 := hC.2 (Set.mem_Ici.2 hv) (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ N + h))
    ht0 (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul] at c1 c2
  rw [e1] at c1
  rw [e2] at c2
  linarith

/-- Pointwise inequality for the case `p ≤ 2` of Theorem A. -/
private lemma pw_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {Ap Am N v h : ℝ} (hAp : 0 ≤ Ap)
    (hAm : 0 ≤ Am) (hv : 0 ≤ v) (hh : 0 ≤ h) (hsum : (Ap + Am) / 2 ≤ N + 2 * h) (hvN : v ≤ N) :
    Ap ^ r + Am ^ r + 4 * v ^ r ≤ 2 * N ^ r + 4 * (v + h) ^ r := by
  have h1 := rpow_mid_le hr0 hr1 hAp hAm
  have h2 : ((Ap + Am) / 2) ^ r ≤ (N + 2 * h) ^ r :=
    Real.rpow_le_rpow (by positivity) hsum hr0
  have h3 := rpow_incr_le hr0 hr1 hv hvN (by positivity : 0 ≤ 2 * h)
  have h4 := rpow_mid_le hr0 hr1 hv (by linarith : 0 ≤ v + 2 * h)
  have h5 : (v + (v + 2 * h)) / 2 = v + h := by ring
  rw [h5] at h4
  linarith


section helpers
variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

omit [NormedSpace ℝ X] in
/-- A `0`-smooth space is trivial. -/
theorem isSmoothSpace_zero_eq {X : Type*} [NormedAddCommGroup X] (h : IsSmoothSpace 0 X) (y : X) :
    y = 0 := by
  have := h 0 y
  simp only [zero_add, zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at this
  have h0 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-- Each `g_n` is a.e. strongly measurable for the ambient σ-algebra. -/
theorem IsMartingaleDifference.aestronglyMeasurable_top (hg : IsMartingaleDifference ℱ μ g)
    (n : ℤ) : AEStronglyMeasurable (g n) μ :=
  (hg.aestronglyMeasurable le_rfl).mono (ℱ.le n)

/-- Finite sums of `m`-a.e. strongly measurable functions are `m`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_fun_sum' {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    {ι : Type*} {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {f : ι → Ω → M} (s : Finset ι) (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ) :
    AEStronglyMeasurable[m] (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using aestronglyMeasurable_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Partial sums over indices `< a` are `ℱ_{a-1}`-measurable. -/
theorem IsMartingaleDifference.aestronglyMeasurable_sum_lt (hg : IsMartingaleDifference ℱ μ g)
    {s : Finset ℤ} {a : ℤ} (hs : ∀ n ∈ s, n < a) :
    AEStronglyMeasurable[ℱ (a - 1)] (fun x => ∑ n ∈ s, g n x) μ := by
  refine aestronglyMeasurable_fun_sum' s fun n hn => ?_
  have := hs n hn
  exact hg.aestronglyMeasurable (by omega)

end helpers

section smallp

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

/-- `(x²)^{p/2} = x^p` for `x ≥ 0`. -/
theorem real_sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- `‖y‖ₑ ^ q = ofReal (‖y‖ ^ q)`. -/
theorem enorm_rpow_eq_ofReal' {Y : Type*} [NormedAddCommGroup Y] (y : Y) {q : ℝ} (hq : 0 ≤ q) :
    ‖y‖ₑ ^ q = ENNReal.ofReal (‖y‖ ^ q) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hq, ofReal_norm]

omit [NormedSpace ℝ X] in
/-- `∑ ‖g_n x‖ₑ² = ofReal (∑ ‖g_n x‖²)`. -/
theorem sum_enorm_sq_eq (g : ℤ → Ω → X) (s : Finset ℤ) (x : Ω) :
    ∑ n ∈ s, ‖g n x‖ₑ ^ 2 = ENNReal.ofReal (∑ n ∈ s, ‖g n x‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Cancellation in `ℝ≥0∞`. -/
theorem ennreal_cancel {A B C E : ℝ≥0∞} (hB : B ≠ ⊤) (h : A + B + C ≤ 2 * B + E) :
    A + C ≤ B + E := by
  have : (A + C) + B ≤ (B + E) + B := by
    calc (A + C) + B = A + B + C := by ring
      _ ≤ 2 * B + E := h
      _ = (B + E) + B := by ring
  exact (ENNReal.add_le_add_iff_right hB).1 this

/-- The partial square sums over indices `< a` are `ℱ_{a-1}`-measurable. -/
theorem IsMartingaleDifference.aestronglyMeasurable_sumsq_lt (hg : IsMartingaleDifference ℱ μ g)
    {s : Finset ℤ} {a : ℤ} (hs : ∀ n ∈ s, n < a) :
    AEStronglyMeasurable[ℱ (a - 1)] (fun x => ∑ n ∈ s, ‖g n x‖ ^ 2) μ := by
  refine aestronglyMeasurable_fun_sum' s fun n hn => ?_
  have := hs n hn
  exact (continuous_norm.comp_aestronglyMeasurable
    (hg.aestronglyMeasurable (by omega : n ≤ a - 1))).pow 2

end smallp

section smallp2

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

/-- `∑_{n ∈ t} ‖g_n x‖²`. -/
private def sqSum (g : ℤ → Ω → X) (t : Finset ℤ) (x : Ω) : ℝ := ∑ n ∈ t, ‖g n x‖ ^ 2

/-- `‖∑_{n ∈ t} g_n x‖² + D² ∑_{n ∈ t} ‖g_n x‖²`. -/
private def nsq (D : ℝ) (g : ℤ → Ω → X) (t : Finset ℤ) (x : Ω) : ℝ :=
  ‖∑ n ∈ t, g n x‖ ^ 2 + D ^ 2 * sqSum g t x

private lemma sqSum_nonneg (g : ℤ → Ω → X) (t : Finset ℤ) (x : Ω) : 0 ≤ sqSum g t x :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sqSum_insert (g : ℤ → Ω → X) {t : Finset ℤ} {a : ℤ} (ha : a ∉ t) (x : Ω) :
    sqSum g (insert a t) x = ‖g a x‖ ^ 2 + sqSum g t x := by
  unfold sqSum; rw [Finset.sum_insert ha]

private lemma nsq_nonneg (D : ℝ) (g : ℤ → Ω → X) (t : Finset ℤ) (x : Ω) : 0 ≤ nsq D g t x := by
  unfold nsq; have := sqSum_nonneg g t x; positivity

private lemma enorm_toLp_rpow {p : ℝ} (hp : 0 ≤ p) (y : X) (t : ℝ) :
    ‖(WithLp.toLp 2 (y, t) : WithLp 2 (X × ℝ))‖ₑ ^ p =
      ENNReal.ofReal ((‖y‖ ^ 2 + t ^ 2) ^ (p / 2)) := by
  rw [enorm_rpow_eq_ofReal' _ hp, ← real_sq_rpow_half (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

end smallp2

section smallp3

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → X}

private lemma ofReal_comb {A B C E F : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (h : A + B + 4 * C ≤ 2 * E + 4 * F) :
    ENNReal.ofReal A + ENNReal.ofReal B + 4 * ENNReal.ofReal C ≤
      2 * ENNReal.ofReal E + 4 * ENNReal.ofReal F := by
  have e1 : ENNReal.ofReal (A + B + 4 * C) =
      ENNReal.ofReal A + ENNReal.ofReal B + 4 * ENNReal.ofReal C := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hA hB,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have e2 : ENNReal.ofReal (2 * E + 4 * F) = 2 * ENNReal.ofReal E + 4 * ENNReal.ofReal F := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [← e1, ← e2]
  exact ENNReal.ofReal_le_ofReal h

private lemma final_ennreal {Ip Im J Y Y' c : ℝ≥0∞}
    (hmain : Ip + Im + 4 * (c * Y) ≤ 2 * J + 4 * (c * Y')) (hJ : J ≤ Im)
    (ih : J ≤ 4 * (c * Y)) (hY : 4 * (c * Y) ≠ ⊤) : Ip ≤ 4 * (c * Y') := by
  have hJtop : J ≠ ⊤ := ne_top_of_le_ne_top hY ih
  have h1 : Ip + J + 4 * (c * Y) ≤ 2 * J + 4 * (c * Y') :=
    le_trans (add_le_add (add_le_add le_rfl hJ) le_rfl) hmain
  have h2 := ennreal_cancel hJtop h1
  have h3 : Ip + 4 * (c * Y) ≤ 4 * (c * Y') + 4 * (c * Y) := by
    rw [add_comm (4 * (c * Y')) (4 * (c * Y))]
    exact h2.trans (add_le_add ih le_rfl)
  exact (ENNReal.add_le_add_iff_right hY).1 h3

/-- The inductive step for `p ≤ 2`. -/
private lemma step_le_two {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) {D : ℝ≥0} (hD : IsSmoothSpace D X)
    (hg : IsMartingaleDifference ℱ μ g) (hint : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤)
    {a : ℤ} {s : Finset ℤ}
    (hlt : ∀ n ∈ s, n < a)
    (ih : ∫⁻ x, ENNReal.ofReal (nsq D g s x ^ (p / 2)) ∂μ ≤
      4 * ENNReal.ofReal ((D : ℝ) ^ p) * ∫⁻ x, ENNReal.ofReal (sqSum g s x ^ (p / 2)) ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (sqSum g (insert a s) x ^ (p / 2)) ∂μ ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (nsq D g (insert a s) x ^ (p / 2)) ∂μ ≤
      4 * ENNReal.ofReal ((D : ℝ) ^ p) *
        ∫⁻ x, ENNReal.ofReal (sqSum g (insert a s) x ^ (p / 2)) ∂μ := by
  have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
  set r : ℝ := p / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  set c : ℝ≥0∞ := ENNReal.ofReal ((D : ℝ) ^ p) with hc
  have hD0 : (0 : ℝ) ≤ D := D.2
  have hDp : ((D : ℝ) ^ 2) ^ r = (D : ℝ) ^ p := by rw [hr, real_sq_rpow_half hD0]
  -- measurability
  have hMs : AEStronglyMeasurable[ℱ (a - 1)] (fun x => ∑ n ∈ s, g n x) μ :=
    hg.aestronglyMeasurable_sum_lt hlt
  have hSs : AEStronglyMeasurable[ℱ (a - 1)] (fun x => sqSum g s x) μ :=
    hg.aestronglyMeasurable_sumsq_lt hlt
  have hMs' : AEStronglyMeasurable (fun x => ∑ n ∈ s, g n x) μ := hMs.mono (ℱ.le _)
  have hSs' : AEStronglyMeasurable (fun x => sqSum g s x) μ := hSs.mono (ℱ.le _)
  have hga : AEStronglyMeasurable (g a) μ := hg.aestronglyMeasurable_top a
  have hNs : AEMeasurable (fun x => ENNReal.ofReal (nsq D g s x ^ r)) μ := by
    have : AEStronglyMeasurable (fun x => nsq D g s x) μ :=
      ((continuous_norm.comp_aestronglyMeasurable hMs').pow 2).add (hSs'.const_mul _)
    exact ENNReal.measurable_ofReal.comp_aemeasurable (this.aemeasurable.pow_const r)
  have hSi : AEMeasurable (fun x => ENNReal.ofReal ((D ^ 2 * sqSum g (insert a s) x) ^ r)) μ := by
    have : AEStronglyMeasurable (fun x => sqSum g (insert a s) x) μ := by
      simp only [sqSum_insert g ha]
      exact ((continuous_norm.comp_aestronglyMeasurable hga).pow 2).add hSs'
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((this.const_mul _).aemeasurable.pow_const r)
  -- the integrals
  have hY : ∫⁻ x, ENNReal.ofReal (sqSum g s x ^ r) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (sqSum g (insert a s) x ^ r) ∂μ := by
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    refine Real.rpow_le_rpow (sqSum_nonneg g s x) ?_ hr0
    rw [sqSum_insert g ha]; nlinarith [sq_nonneg ‖g a x‖]
  have hc_ne : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV : ∀ (t : Finset ℤ) (x : Ω), ENNReal.ofReal (((D : ℝ) ^ 2 * sqSum g t x) ^ r) =
      c * ENNReal.ofReal (sqSum g t x ^ r) := by
    intro t x
    rw [Real.mul_rpow (by positivity) (sqSum_nonneg g t x), hDp,
      ENNReal.ofReal_mul (by positivity)]
  have hVint : ∀ t : Finset ℤ, ∫⁻ x, ENNReal.ofReal (((D : ℝ) ^ 2 * sqSum g t x) ^ r) ∂μ =
      c * ∫⁻ x, ENNReal.ofReal (sqSum g t x ^ r) ∂μ := by
    intro t
    simp only [hV]
    exact lintegral_const_mul' c _ hc_ne
  -- Lemma J
  let L : X →L[ℝ] WithLp 2 (X × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.toContinuousLinearMap ∘L
      ((ContinuousLinearMap.inl ℝ X ℝ) ∘L (-(ContinuousLinearMap.id ℝ X)))
  have hL : ∀ y, L y = WithLp.toLp 2 (-y, 0) := fun y => rfl
  have hgL := hg.clm_comp L
  have h0 := fun t ht ht' => (hgL a).2 t ht ht'
  have hgL' : AEStronglyMeasurable (fun x => L (g a x)) μ :=
    L.continuous.comp_aestronglyMeasurable hga
  have hu : AEStronglyMeasurable[ℱ (a - 1)] (fun x => (WithLp.toLp 2
      (∑ n ∈ s, g n x, (D : ℝ) * Real.sqrt (sqSum g s x)) : WithLp 2 (X × ℝ))) μ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.continuous.comp_aestronglyMeasurable
      (hMs.prodMk ((Real.continuous_sqrt.comp_aestronglyMeasurable hSs).const_mul _))
  have hσ : HasSigmaFiniteSupport (ℱ (a - 1)) μ (fun x => (WithLp.toLp 2
      (∑ n ∈ s, g n x, (D : ℝ) * Real.sqrt (sqSum g s x)) : WithLp 2 (X × ℝ))) := by
    refine hg.hasSigmaFiniteSupport (by linarith : 0 < p) hint (s := s)
      (fun n hn => by have := hlt n hn; omega) fun x hx => ?_
    have h1 : sqSum g s x = 0 := Finset.sum_eq_zero fun n hn => by rw [hx n hn]; simp
    rw [Finset.sum_eq_zero hx, h1, Real.sqrt_zero, mul_zero]
    rfl
  have hJ := lintegral_mul_enorm_rpow_le_add (ℱ.le (a - 1)) hu hσ hgL' h0
    (w := fun _ => 1) aemeasurable_const (by linarith : 1 ≤ p)
  simp only [one_mul] at hJ
  have hsq : ∀ x, ((D : ℝ) * Real.sqrt (sqSum g s x)) ^ 2 = (D : ℝ) ^ 2 * sqSum g s x := by
    intro x; rw [mul_pow, Real.sq_sqrt (sqSum_nonneg g s x)]
  have hJ1 : ∀ x, ‖(WithLp.toLp 2 (∑ n ∈ s, g n x, (D : ℝ) * Real.sqrt (sqSum g s x)) :
      WithLp 2 (X × ℝ))‖ₑ ^ p = ENNReal.ofReal (nsq D g s x ^ r) := by
    intro x
    rw [enorm_toLp_rpow (by linarith), hsq]; rfl
  have hJ2 : ∀ x, ‖(WithLp.toLp 2 (∑ n ∈ s, g n x, (D : ℝ) * Real.sqrt (sqSum g s x)) :
      WithLp 2 (X × ℝ)) + L (g a x)‖ₑ ^ p ≤
      ENNReal.ofReal ((‖∑ n ∈ s, g n x - g a x‖ ^ 2 +
        (D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r) := by
    intro x
    rw [hL, ← WithLp.toLp_add, Prod.mk_add_mk, ← sub_eq_add_neg, add_zero,
      enorm_toLp_rpow (by linarith), hsq]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sqSum_nonneg g s x))) ?_ hr0)
    have : sqSum g s x ≤ sqSum g (insert a s) x := by
      rw [sqSum_insert g ha]; nlinarith [sq_nonneg ‖g a x‖]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg (D : ℝ))
    linarith
  have hJ3 : ∫⁻ x, ENNReal.ofReal (nsq D g s x ^ r) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal ((‖∑ n ∈ s, g n x - g a x‖ ^ 2 +
        (D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r) ∂μ := by
    simp only [hJ1] at hJ
    exact hJ.trans (lintegral_mono hJ2)
  -- the pointwise inequality
  have hpt : ∀ x, ENNReal.ofReal (nsq D g (insert a s) x ^ r) +
      ENNReal.ofReal ((‖∑ n ∈ s, g n x - g a x‖ ^ 2 +
        (D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r) +
      4 * ENNReal.ofReal (((D : ℝ) ^ 2 * sqSum g s x) ^ r) ≤
      2 * ENNReal.ofReal (nsq D g s x ^ r) +
      4 * ENNReal.ofReal (((D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r) := by
    intro x
    have hS := sqSum_insert g ha x
    have hS0 := sqSum_nonneg g s x
    have hsum : ∑ n ∈ insert a s, g n x = g a x + ∑ n ∈ s, g n x := Finset.sum_insert ha
    have hsm := hD (∑ n ∈ s, g n x) (g a x)
    have hSi0 := sqSum_nonneg g (insert a s) x
    have e : (D : ℝ) ^ 2 * sqSum g (insert a s) x =
        (D : ℝ) ^ 2 * sqSum g s x + (D : ℝ) ^ 2 * ‖g a x‖ ^ 2 := by rw [hS]; ring
    have hAp : nsq D g (insert a s) x =
        ‖∑ n ∈ s, g n x + g a x‖ ^ 2 + (D : ℝ) ^ 2 * sqSum g (insert a s) x := by
      unfold nsq; rw [hsum, add_comm (g a x)]
    have key := pw_le_two hr0 hr1 (Ap := nsq D g (insert a s) x)
      (Am := ‖∑ n ∈ s, g n x - g a x‖ ^ 2 + (D : ℝ) ^ 2 * sqSum g (insert a s) x)
      (N := nsq D g s x) (v := (D : ℝ) ^ 2 * sqSum g s x) (h := (D : ℝ) ^ 2 * ‖g a x‖ ^ 2)
      (nsq_nonneg _ _ _ _) (by positivity) (by positivity) (by positivity)
      (by rw [hAp, e]; unfold nsq; nlinarith [hsm])
      (by unfold nsq; nlinarith [sq_nonneg ‖∑ n ∈ s, g n x‖])
    rw [← e] at key
    exact ofReal_comb (Real.rpow_nonneg (nsq_nonneg _ _ _ _) _)
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (nsq_nonneg _ _ _ _) _) (Real.rpow_nonneg (by positivity) _) key
  have hmain : ∫⁻ x, ENNReal.ofReal (nsq D g (insert a s) x ^ r) ∂μ +
      ∫⁻ x, ENNReal.ofReal ((‖∑ n ∈ s, g n x - g a x‖ ^ 2 +
        (D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r) ∂μ +
      4 * (c * ∫⁻ x, ENNReal.ofReal (sqSum g s x ^ r) ∂μ) ≤
      2 * ∫⁻ x, ENNReal.ofReal (nsq D g s x ^ r) ∂μ +
      4 * (c * ∫⁻ x, ENNReal.ofReal (sqSum g (insert a s) x ^ r) ∂μ) := by
    calc _ = ∫⁻ x, ENNReal.ofReal (nsq D g (insert a s) x ^ r) ∂μ +
          ∫⁻ x, ENNReal.ofReal ((‖∑ n ∈ s, g n x - g a x‖ ^ 2 +
            (D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r) ∂μ +
          ∫⁻ x, 4 * ENNReal.ofReal (((D : ℝ) ^ 2 * sqSum g s x) ^ r) ∂μ := by
          rw [lintegral_const_mul' _ _ (by simp), hVint]
      _ ≤ (∫⁻ x, (ENNReal.ofReal (nsq D g (insert a s) x ^ r) +
          ENNReal.ofReal ((‖∑ n ∈ s, g n x - g a x‖ ^ 2 +
            (D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r)) ∂μ) +
          ∫⁻ x, 4 * ENNReal.ofReal (((D : ℝ) ^ 2 * sqSum g s x) ^ r) ∂μ :=
          add_le_add (le_lintegral_add _ _) le_rfl
      _ ≤ ∫⁻ x, (ENNReal.ofReal (nsq D g (insert a s) x ^ r) +
          ENNReal.ofReal ((‖∑ n ∈ s, g n x - g a x‖ ^ 2 +
            (D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r) +
          4 * ENNReal.ofReal (((D : ℝ) ^ 2 * sqSum g s x) ^ r)) ∂μ := le_lintegral_add _ _
      _ ≤ ∫⁻ x, (2 * ENNReal.ofReal (nsq D g s x ^ r) +
          4 * ENNReal.ofReal (((D : ℝ) ^ 2 * sqSum g (insert a s) x) ^ r)) ∂μ :=
          lintegral_mono hpt
      _ = _ := by
          rw [lintegral_add_left' (hNs.const_mul 2), lintegral_const_mul'' _ hNs,
            lintegral_const_mul'' _ hSi, hVint]
  have hY4 : 4 * c * ∫⁻ x, ENNReal.ofReal (sqSum g s x ^ r) ∂μ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hc_ne) (ne_top_of_le_ne_top hfin hY)
  rw [mul_assoc] at hY4 ⊢
  exact final_ennreal hmain hJ3 (by rwa [mul_assoc] at ih) hY4

end smallp3

/-- Theorem A (the `(bdg)` replacement, tex:1053-1059) for `1 ≤ p ≤ 2`. -/
theorem exists_lintegral_smooth_sum_le_of_le_two {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
      [NormedSpace ℝ X] [CompleteSpace X] {D : ℝ≥0}, IsSmoothSpace D X →
      ∀ {ℱ : Filtration ℤ m} {g : ℤ → Ω → X},
        IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
          ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ ≤
            C * (D : ℝ≥0∞) ^ p * ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ := by
  refine ⟨4, ?_⟩
  intro Ω X m μ _ _ _ D hD ℱ g hg hint s
  have hp0 : 0 < p := by linarith
  by_cases hD0 : D = 0
  · subst hD0
    have hz : ∀ n x, g n x = 0 := fun n x =>
      isSmoothSpace_zero_eq (by simpa using hD) _
    simp only [hz, Finset.sum_const_zero, eNorm_zero]
    rw [ENNReal.zero_rpow_of_pos hp0]
    simp
  have hDpos : (0 : ℝ) < D := by
    exact_mod_cast pos_iff_ne_zero.2 hD0
  set r : ℝ := p / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hc0 : ENNReal.ofReal ((D : ℝ) ^ p) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hDpos p)).ne'
  have key : ∀ t : Finset ℤ, ∫⁻ x, ENNReal.ofReal (nsq D g t x ^ r) ∂μ ≤
      4 * ENNReal.ofReal ((D : ℝ) ^ p) * ∫⁻ x, ENNReal.ofReal (sqSum g t x ^ r) ∂μ := by
    intro t
    refine Finset.induction_on_max t ?_ ?_
    · have : r ≠ 0 := by rw [hr]; linarith
      simp [nsq, sqSum, Real.zero_rpow this]
    · intro a t hlt ih
      by_cases htop : ∫⁻ x, ENNReal.ofReal (sqSum g (insert a t) x ^ r) ∂μ = ⊤
      · rw [htop, ENNReal.mul_top (mul_ne_zero (by norm_num) hc0)]
        exact le_top
      · exact step_le_two hp hp2 hD hg hint hlt ih htop
  have hpt : ∀ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ≤ ENNReal.ofReal (nsq D g s x ^ r) := by
    intro x
    rw [enorm_rpow_eq_ofReal' _ hp0.le, hr, ← real_sq_rpow_half (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
    unfold nsq
    have := sqSum_nonneg g s x
    nlinarith [sq_nonneg (D : ℝ)]
  have hDe : (D : ℝ≥0∞) ^ p = ENNReal.ofReal ((D : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg D) hp0.le, ENNReal.ofReal_coe_nnreal]
  have hS : ∀ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ r = ENNReal.ofReal (sqSum g s x ^ r) := by
    intro x
    rw [sum_enorm_sq_eq, ← ENNReal.ofReal_rpow_of_nonneg (sqSum_nonneg g s x) hr0]
    rfl
  simp only [hS, hDe, ENNReal.coe_ofNat]
  exact (lintegral_mono hpt).trans (key s)

end FourierHaarMultipliers
