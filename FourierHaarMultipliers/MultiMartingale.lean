-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.MartingaleDifference
public import FourierHaarMultipliers.Frozen.BoundedArrays
public import FourierHaarMultipliers.Frozen.IsMartingaleDifference
public import FourierHaarMultipliers.Frozen.IsSmoothSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import FourierHaarMultipliers.MartingaleSquareFunction
import FourierHaarMultipliers.SmoothMartingale
import FourierHaarMultipliers.SmoothMartingaleLarge
import FourierHaarMultipliers.SmoothSpace

/-!
# Multi-parameter martingale differences without product structure

Theorems T5 (tex:1072-1077) and T8 (tex:1028-1033) for finite boxes of indices, proved by the
induction of the blueprint (Section 5; this replaces tex:1078-1146): `(A_d)` and `(B_d)` are
proved for vector-valued multi-parameter martingale differences by splitting `Fin (d + 1) → ℤ`
with `Fin.cons`, applying the one-parameter smooth bound (Theorem A) and the square function
bound (Theorem B) in the first index, and the induction hypothesis to the `ℓ²`-valued family
`H_{𝐧'} = (G_{(i, 𝐧')})_i`. No relation between the filtrations is assumed.

* `exists_multiMartingale_smooth_le` : T5 for finite boxes and `D`-smooth coefficient spaces.
* `exists_multiMartingale_maximal_le` : T8 for finite boxes, with the factor
  `(1 + log N)^{d p / 2}`, from `X = ℓ^{2m}_N`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace FourierHaarMultipliers
private theorem sum_piFinset_succ {d : ℕ} {M : Type*} [AddCommMonoid M]
    (I : Fin (d + 1) → Finset ℤ) (f : (Fin (d + 1) → ℤ) → M) :
    ∑ n ∈ Fintype.piFinset I, f n =
      ∑ i ∈ I 0, ∑ n' ∈ Fintype.piFinset (fun j : Fin d => I j.succ),
        f (Fin.cons i n' : Fin (d + 1) → ℤ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun n _ => (n 0, Fin.tail n))
    (fun p _ => (Fin.cons p.1 p.2 : Fin (d + 1) → ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Fintype.mem_piFinset] at hn
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hn 0, fun j => hn j.succ⟩
  · rintro ⟨i, n'⟩ hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    simp only [Fintype.mem_piFinset]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hp.1
    · simpa using hp.2 j
  · intro n _
    simp
  · rintro ⟨i, n'⟩ _
    simp
  · intro n _
    simp

private theorem lintegral_rpow_lt_top_of_le_sum {Ω ι : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℝ} (hp : 1 ≤ p) (s : Finset ι) (a : ι → Ω → ℝ≥0∞)
    (hm : ∀ i ∈ s, AEMeasurable (a i) μ) (F : Ω → ℝ≥0∞) (hF : ∀ x, F x ≤ ∑ i ∈ s, a i x)
    (h : ∀ i ∈ s, ∫⁻ x, a i x ^ p ∂μ < ⊤) : ∫⁻ x, F x ^ p ∂μ < ⊤ := by
  have h1 : ∀ x, F x ^ p ≤ (s.card : ℝ≥0∞) ^ (p - 1) * ∑ i ∈ s, a i x ^ p := fun x =>
    (ENNReal.rpow_le_rpow (hF x) (by linarith)).trans
      (ENNReal.rpow_sum_le_const_mul_sum_rpow s _ hp)
  have hmi : ∀ i ∈ s, AEMeasurable (fun x => a i x ^ p) μ := fun i hi => (hm i hi).pow_const _
  have h2 : ∫⁻ x, ∑ i ∈ s, a i x ^ p ∂μ = ∑ i ∈ s, ∫⁻ x, a i x ^ p ∂μ :=
    lintegral_finsetSum' s hmi
  refine lt_of_le_of_lt (lintegral_mono h1) ?_
  have hmeas : AEMeasurable (fun x => ∑ i ∈ s, a i x ^ p) μ :=
    Finset.aemeasurable_fun_sum s hmi
  rw [lintegral_const_mul'' _ hmeas, h2]
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)) ?_
  exact ENNReal.sum_lt_top.2 h

private theorem lintegral_rpow_sum_lt_top {Ω ι X : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup X] {p : ℝ} (hp : 1 ≤ p) (s : Finset ι)
    (f : ι → Ω → X) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (h : ∀ i ∈ s, ∫⁻ x, ‖f i x‖ₑ ^ p ∂μ < ⊤) :
    ∫⁻ x, ‖∑ i ∈ s, f i x‖ₑ ^ p ∂μ < ⊤ :=
  lintegral_rpow_lt_top_of_le_sum hp s (fun i x => ‖f i x‖ₑ)
    (fun i hi => (hf i hi).eNorm) (fun x => ‖∑ i ∈ s, f i x‖ₑ)
    (fun _ => eNorm_sum_le s _) h

private theorem enorm_toLp_rpow {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] (v : ι → X)
    {p : ℝ} (hp : 0 ≤ p) :
    ‖(WithLp.toLp 2 v : PiLp 2 fun _ : ι => X)‖ₑ ^ p = (∑ i, ‖v i‖ₑ ^ 2) ^ (p / 2) := by
  have h1 : ∑ i, ‖v i‖ₑ ^ 2 =
      ENNReal.ofReal (‖(WithLp.toLp 2 v : PiLp 2 fun _ : ι => X)‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h1, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num
  ring_nf

private theorem enorm_toLp_le_sum {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] (v : ι → X) :
    ‖(WithLp.toLp 2 v : PiLp 2 fun _ : ι => X)‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  classical
  have h : (WithLp.toLp 2 v : PiLp 2 fun _ : ι => X) = ∑ i, PiLp.single 2 i (v i) := by
    ext j
    simp
  rw [h]
  refine (eNorm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm, PiLp.norm_single, ofReal_norm]

/-- The one-variable sums `g_i = ∑_{𝐧'} G_{(i, 𝐧')}`. -/
private def splitG {Ω X : Type*} [AddCommMonoid X] {d : ℕ} (I : Fin (d + 1) → Finset ℤ)
    (G : (Fin (d + 1) → ℤ) → Ω → X) (i : ℤ) (x : Ω) : X :=
  ∑ n' ∈ Fintype.piFinset (fun j : Fin d => I j.succ), G (Fin.cons i n' : Fin (d + 1) → ℤ) x

/-- The `ℓ²`-valued family `H_{𝐧'} = (G_{(i, 𝐧')})_{i ∈ I 0}`. -/
private def splitH {Ω X : Type*} [NormedAddCommGroup X] {d : ℕ} (I : Fin (d + 1) → Finset ℤ)
    (G : (Fin (d + 1) → ℤ) → Ω → X) (n' : Fin d → ℤ) (x : Ω) :
    PiLp 2 (fun _ : ↥(I 0) => X) :=
  WithLp.toLp 2 (fun i : ↥(I 0) => G (Fin.cons (i : ℤ) n' : Fin (d + 1) → ℤ) x)

section Split

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {d : ℕ} {𝒢 : Fin (d + 1) → Filtration ℤ m} {G : (Fin (d + 1) → ℤ) → Ω → X}

private theorem splitG_md [CompleteSpace X] (hG : IsMultiMartingaleDifference 𝒢 μ G)
    (I : Fin (d + 1) → Finset ℤ) : IsMartingaleDifference (𝒢 0) μ (splitG I G) := by
  have h : ∀ n' : Fin d → ℤ,
      IsMartingaleDifference (𝒢 0) μ fun i x => G (Fin.cons i n' : Fin (d + 1) → ℤ) x := by
    intro n'
    have := hG 0 (Fin.cons 0 n')
    simpa only [Fin.update_cons_zero] using this
  exact IsMartingaleDifference.finset_sum _ fun n' _ => h n'

private theorem aestronglyMeasurable_of_multi (hG : IsMultiMartingaleDifference 𝒢 μ G)
    (n : Fin (d + 1) → ℤ) : AEStronglyMeasurable (G n) μ := by
  have := (hG 0 n (n 0)).1
  simp only [Function.update_eq_self] at this
  exact this.mono ((𝒢 0).le _)

private theorem splitH_md [CompleteSpace X] (hG : IsMultiMartingaleDifference 𝒢 μ G)
    (I : Fin (d + 1) → Finset ℤ) :
    IsMultiMartingaleDifference (fun j : Fin d => 𝒢 j.succ) μ (splitH I G) := by
  intro j n'
  have h : ∀ i : ↥(I 0), IsMartingaleDifference (𝒢 j.succ) μ
      fun k x => G (Fin.cons (i : ℤ) (Function.update n' j k) : Fin (d + 1) → ℤ) x := by
    intro i
    have := hG j.succ (Fin.cons (i : ℤ) n')
    simpa only [← Fin.cons_update] using this
  exact IsMartingaleDifference.piLp h

private theorem splitG_fin (hG : IsMultiMartingaleDifference 𝒢 μ G) {p : ℝ} (hp : 1 ≤ p)
    (hfin : ∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ < ⊤) (I : Fin (d + 1) → Finset ℤ) (i : ℤ) :
    ∫⁻ x, ‖splitG I G i x‖ₑ ^ p ∂μ < ⊤ :=
  lintegral_rpow_sum_lt_top hp _ (fun n' x => G (Fin.cons i n' : Fin (d + 1) → ℤ) x)
    (fun _ _ => aestronglyMeasurable_of_multi hG _) fun _ _ => hfin _

private theorem splitH_fin (hG : IsMultiMartingaleDifference 𝒢 μ G) {p : ℝ} (hp : 1 ≤ p)
    (hfin : ∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ < ⊤) (I : Fin (d + 1) → Finset ℤ) (n' : Fin d → ℤ) :
    ∫⁻ x, ‖splitH I G n' x‖ₑ ^ p ∂μ < ⊤ :=
  lintegral_rpow_lt_top_of_le_sum hp Finset.univ
    (fun (i : ↥(I 0)) x => ‖G (Fin.cons (i : ℤ) n' : Fin (d + 1) → ℤ) x‖ₑ)
    (fun _ _ => (aestronglyMeasurable_of_multi hG _).eNorm) _
    (fun _ => enorm_toLp_le_sum _) fun _ _ => hfin _

omit [NormedSpace ℝ X] in
private theorem sum_splitH (I : Fin (d + 1) → Finset ℤ) (x : Ω) :
    ∑ n' ∈ Fintype.piFinset (fun j : Fin d => I j.succ), splitH I G n' x =
      WithLp.toLp 2 (fun i : ↥(I 0) => splitG I G i x) := by
  ext i
  simp [splitH, splitG]

omit [NormedSpace ℝ X] in
private theorem enorm_split_rpow (I : Fin (d + 1) → Finset ℤ) {p : ℝ} (hp : 0 ≤ p) (x : Ω) :
    (∑ i ∈ I 0, ‖splitG I G i x‖ₑ ^ 2) ^ (p / 2) =
      ‖∑ n' ∈ Fintype.piFinset (fun j : Fin d => I j.succ), splitH I G n' x‖ₑ ^ p := by
  rw [sum_splitH, enorm_toLp_rpow _ hp,
    Finset.sum_coe_sort (I 0) (fun i => ‖splitG I G i x‖ₑ ^ 2)]

omit [NormedSpace ℝ X] in
private theorem sum_enorm_sq_split (I : Fin (d + 1) → Finset ℤ) (x : Ω) :
    ∑ n' ∈ Fintype.piFinset (fun j : Fin d => I j.succ), ‖splitH I G n' x‖ₑ ^ 2 =
      ∑ n ∈ Fintype.piFinset I, ‖G n x‖ₑ ^ 2 := by
  rw [sum_piFinset_succ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n' _ => ?_
  have h := enorm_toLp_rpow (fun i : ↥(I 0) => G (Fin.cons (i : ℤ) n' : Fin (d + 1) → ℤ) x)
    (p := 2) (by norm_num)
  rw [div_self (by norm_num), ENNReal.rpow_one] at h
  rw [← Finset.sum_coe_sort (I 0) (fun i => ‖G (Fin.cons i n' : Fin (d + 1) → ℤ) x‖ₑ ^ 2), ← h]
  simp only [splitH]
  rw [← ENNReal.rpow_natCast]
  norm_num

end Split

universe u v

/-- One-parameter smooth bound `(A_1)` with constant `C`. -/
private def OneA (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ {Ω : Type u} {X : Type v} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {D : ℝ≥0}, IsSmoothSpace D X →
    ∀ {ℱ : Filtration ℤ m} {g : ℤ → Ω → X},
      IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
        ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ ≤
          C * (D : ℝ≥0∞) ^ p * ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ

/-- One-parameter square function bound `(B_1)` with constant `C`. -/
private def OneB (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H], IsSmoothSpace 1 H →
    ∀ {ℱ : Filtration ℤ m} {g : ℤ → Ω → H},
      IsMartingaleDifference ℱ μ g → (∀ n, ∫⁻ x, ‖g n x‖ₑ ^ p ∂μ < ⊤) → ∀ s : Finset ℤ,
        ∫⁻ x, (∑ n ∈ s, ‖g n x‖ₑ ^ 2) ^ (p / 2) ∂μ ≤ C * ∫⁻ x, ‖∑ n ∈ s, g n x‖ₑ ^ p ∂μ

/-- Multi-parameter smooth bound `(A_d)` with constant `C`. -/
private def MultiA (d : ℕ) (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ {Ω : Type u} {X : Type v} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {D : ℝ≥0}, IsSmoothSpace D X →
    ∀ {𝒢 : Fin d → Filtration ℤ m} {G : (Fin d → ℤ) → Ω → X}, IsMultiMartingaleDifference 𝒢 μ G →
      (∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ < ⊤) → ∀ I : Fin d → Finset ℤ,
        ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x‖ₑ ^ p ∂μ ≤
          C * (D : ℝ≥0∞) ^ ((d : ℝ) * p) *
            ∫⁻ x, (∑ n ∈ Fintype.piFinset I, ‖G n x‖ₑ ^ 2) ^ (p / 2) ∂μ

/-- Multi-parameter square function bound `(B_d)` with constant `C`. -/
private def MultiB (d : ℕ) (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H], IsSmoothSpace 1 H →
    ∀ {𝒢 : Fin d → Filtration ℤ m} {G : (Fin d → ℤ) → Ω → H}, IsMultiMartingaleDifference 𝒢 μ G →
      (∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ < ⊤) → ∀ I : Fin d → Finset ℤ,
        ∫⁻ x, (∑ n ∈ Fintype.piFinset I, ‖G n x‖ₑ ^ 2) ^ (p / 2) ∂μ ≤
          C * ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x‖ₑ ^ p ∂μ

private theorem exists_oneA {p : ℝ} (hp : 1 < p) : ∃ C, OneA.{u, v} p C := by
  rcases le_total p 2 with h2 | h2
  · obtain ⟨C, hC⟩ := exists_lintegral_smooth_sum_le_of_le_two hp.le h2
    refine ⟨C, ?_⟩
    intro Ω X m μ _ _ _ D hD ℱ g hg hfin s
    exact hC hD hg hfin s
  · obtain ⟨C, hC⟩ := exists_lintegral_smooth_sum_le_of_two_le h2
    refine ⟨C, ?_⟩
    intro Ω X m μ _ _ _ D hD ℱ g hg hfin s
    exact hC hD hg hfin s

private theorem exists_oneB {p : ℝ} (hp : 1 < p) : ∃ C, OneB.{u, v} p C := by
  rcases le_total p 2 with h2 | h2
  · obtain ⟨C, hC⟩ := exists_lintegral_square_le_of_le_two hp h2
    refine ⟨C, ?_⟩
    intro Ω X m μ _ _ _ hD ℱ g hg hfin s
    exact hC hD hg hfin s
  · obtain ⟨C, hC⟩ := exists_lintegral_square_le_of_two_le h2
    refine ⟨C, ?_⟩
    intro Ω X m μ _ _ _ hD ℱ g hg hfin s
    exact hC hD hg hfin s

private theorem piFinset_zero (I : Fin 0 → Finset ℤ) :
    Fintype.piFinset I = {fun j => j.elim0} := by
  ext n
  simp only [Fintype.mem_piFinset, Finset.mem_singleton]
  constructor
  · intro _
    funext j
    exact j.elim0
  · intro _ j
    exact j.elim0

private theorem rpow_enorm_eq_sq {Y : Type*} [NormedAddCommGroup Y] {p : ℝ} (y : Y) :
    ‖y‖ₑ ^ p = (‖y‖ₑ ^ 2) ^ (p / 2) := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  congr 1
  ring

private theorem multiA_zero {p : ℝ} : MultiA.{u, v} 0 p 1 := by
  intro Ω X m μ _ _ _ D hD 𝒢 G hG hfin I
  rw [piFinset_zero]
  simp only [Finset.sum_singleton, Nat.cast_zero, zero_mul, ENNReal.rpow_zero, mul_one, one_mul,
    ENNReal.coe_one]
  refine le_of_eq (lintegral_congr fun x => ?_)
  exact rpow_enorm_eq_sq _

private theorem multiB_zero {p : ℝ} : MultiB.{u, v} 0 p 1 := by
  intro Ω X m μ _ _ _ hD 𝒢 G hG hfin I
  rw [piFinset_zero]
  simp only [Finset.sum_singleton, ENNReal.coe_one, one_mul]
  refine le_of_eq (lintegral_congr fun x => ?_)
  exact (rpow_enorm_eq_sq _).symm

private theorem multiA_succ {d : ℕ} {p : ℝ} (hp : 1 < p) {C₁ Cd : ℝ≥0} (h₁ : OneA.{u, v} p C₁)
    (hd : MultiA.{u, v} d p Cd) : MultiA.{u, v} (d + 1) p (C₁ * Cd) := by
  intro Ω X m μ _ _ _ D hD 𝒢 G hG hfin I
  have hmd := splitG_md hG I
  have hfinG := splitG_fin hG hp.le hfin I
  have h₁' := h₁ hD hmd hfinG (I 0)
  have hH := hd (IsSmoothSpace.piLp_two (ι := ↥(I 0)) hD)
    (splitH_md hG I) (splitH_fin hG hp.le hfin I)
    (fun j : Fin d => I j.succ)
  have e1 : ∀ x, ∑ n ∈ Fintype.piFinset I, G n x = ∑ i ∈ I 0, splitG I G i x := fun x => by
    rw [sum_piFinset_succ]
    rfl
  simp only [e1]
  have e2 : ∫⁻ x, (∑ i ∈ I 0, ‖splitG I G i x‖ₑ ^ 2) ^ (p / 2) ∂μ =
      ∫⁻ x, ‖∑ n' ∈ Fintype.piFinset (fun j : Fin d => I j.succ), splitH I G n' x‖ₑ ^ p ∂μ :=
    lintegral_congr fun x => enorm_split_rpow I (by linarith) x
  rw [e2] at h₁'
  simp only [sum_enorm_sq_split] at hH
  refine h₁'.trans ?_
  have hpow : (D : ℝ≥0∞) ^ (((d + 1 : ℕ) : ℝ) * p) =
      (D : ℝ≥0∞) ^ p * (D : ℝ≥0∞) ^ ((d : ℝ) * p) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by positivity)]
    congr 1
    push_cast
    ring
  rw [hpow]
  calc (C₁ : ℝ≥0∞) * (D : ℝ≥0∞) ^ p *
        ∫⁻ x, ‖∑ n' ∈ Fintype.piFinset (fun j : Fin d => I j.succ), splitH I G n' x‖ₑ ^ p ∂μ
      ≤ (C₁ : ℝ≥0∞) * (D : ℝ≥0∞) ^ p * (Cd * (D : ℝ≥0∞) ^ ((d : ℝ) * p) *
          ∫⁻ x, (∑ n ∈ Fintype.piFinset I, ‖G n x‖ₑ ^ 2) ^ (p / 2) ∂μ) := by gcongr
    _ = _ := by push_cast; ring

private theorem multiB_succ {d : ℕ} {p : ℝ} (hp : 1 < p) {C₁ Cd : ℝ≥0} (h₁ : OneB.{u, v} p C₁)
    (hd : MultiB.{u, v} d p Cd) : MultiB.{u, v} (d + 1) p (Cd * C₁) := by
  intro Ω X m μ _ _ _ hD 𝒢 G hG hfin I
  have hmd := splitG_md hG I
  have hfinG := splitG_fin hG hp.le hfin I
  have h₁' := h₁ hD hmd hfinG (I 0)
  have hH := hd (IsSmoothSpace.piLp_two (ι := ↥(I 0)) hD)
    (splitH_md hG I) (splitH_fin hG hp.le hfin I)
    (fun j : Fin d => I j.succ)
  have e1 : ∀ x, ∑ n ∈ Fintype.piFinset I, G n x = ∑ i ∈ I 0, splitG I G i x := fun x => by
    rw [sum_piFinset_succ]
    rfl
  simp only [e1]
  have e2 : ∫⁻ x, (∑ i ∈ I 0, ‖splitG I G i x‖ₑ ^ 2) ^ (p / 2) ∂μ =
      ∫⁻ x, ‖∑ n' ∈ Fintype.piFinset (fun j : Fin d => I j.succ), splitH I G n' x‖ₑ ^ p ∂μ :=
    lintegral_congr fun x => enorm_split_rpow I (by linarith) x
  simp only [sum_enorm_sq_split] at hH
  refine hH.trans ?_
  rw [← e2]
  calc (Cd : ℝ≥0∞) * ∫⁻ x, (∑ i ∈ I 0, ‖splitG I G i x‖ₑ ^ 2) ^ (p / 2) ∂μ
      ≤ (Cd : ℝ≥0∞) * (C₁ * ∫⁻ x, ‖∑ i ∈ I 0, splitG I G i x‖ₑ ^ p ∂μ) := by gcongr
    _ = _ := by push_cast; ring

private theorem exists_multiA (d : ℕ) {p : ℝ} (hp : 1 < p) : ∃ C, MultiA.{u, v} d p C := by
  obtain ⟨C₁, h₁⟩ := exists_oneA.{u, v} hp
  induction d with
  | zero => exact ⟨1, multiA_zero⟩
  | succ d ih =>
    obtain ⟨Cd, hd⟩ := ih
    exact ⟨_, multiA_succ hp h₁ hd⟩

private theorem exists_multiB (d : ℕ) {p : ℝ} (hp : 1 < p) : ∃ C, MultiB.{u, v} d p C := by
  obtain ⟨C₁, h₁⟩ := exists_oneB.{u, v} hp
  induction d with
  | zero => exact ⟨1, multiB_zero⟩
  | succ d ih =>
    obtain ⟨Cd, hd⟩ := ih
    exact ⟨_, multiB_succ hp h₁ hd⟩

private theorem isMartingaleDifference_smul_const {Ω 𝕜 X : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedSpace ℝ X] {ℱ : Filtration ℤ m} {g : ℤ → Ω → 𝕜}
    (hg : IsMartingaleDifference ℱ μ g) (c : ℤ → X) :
    IsMartingaleDifference ℱ μ fun n x => g n x • c n := by
  intro n
  refine ⟨(hg n).1.smul_const _, fun s hs hμ => ⟨?_, ?_⟩⟩
  · exact ((hg n).2 s hs hμ).1.smul_const _
  · rw [integral_smul_const, (hg n).2 s hs hμ |>.2, zero_smul]

/-- Theorem T5 for finite boxes, without product structure: a multi-parameter martingale
difference family `G` with scalar values, `D`-smooth coefficients `c` of norm at most `1`
(tex:1072-1077, 1078-1129; Blueprint Section 5). -/
theorem exists_multiMartingale_smooth_le (d : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {Ω 𝕜 X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [RCLike 𝕜]
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {D : ℝ≥0}, IsSmoothSpace D X →
      ∀ {𝒢 : Fin d → Filtration ℤ m} {G : (Fin d → ℤ) → Ω → 𝕜}, IsMultiMartingaleDifference 𝒢 μ G →
        (∀ n, AEStronglyMeasurable (G n) μ) → (∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ < ⊤) →
      ∀ (I : Fin d → Finset ℤ) (c : (Fin d → ℤ) → X), (∀ n, ‖c n‖ ≤ 1) →
        ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x • c n‖ₑ ^ p ∂μ ≤
          C * (D : ℝ≥0∞) ^ (d * p) * ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x‖ₑ ^ p ∂μ := by
  obtain ⟨CA, hA⟩ := exists_multiA.{u_1, u_3} d hp
  obtain ⟨CB, hB⟩ := exists_multiB.{u_1, u_2} d hp
  refine ⟨CA * CB, ?_⟩
  intro Ω 𝕜 X m μ _ _ _ _ D hD 𝒢 G hG _ hfin I c hc
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hG' : IsMultiMartingaleDifference 𝒢 μ fun n x => G n x • c n := by
    intro j n
    exact isMartingaleDifference_smul_const (hG j n) _
  have hle : ∀ n x, ‖G n x • c n‖ₑ ≤ ‖G n x‖ₑ := by
    intro n x
    rw [← ofReal_norm, ← ofReal_norm, norm_smul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (hc n))
  have hfin' : ∀ n, ∫⁻ x, ‖G n x • c n‖ₑ ^ p ∂μ < ⊤ := fun n =>
    lt_of_le_of_lt (lintegral_mono fun x => ENNReal.rpow_le_rpow (hle n x) (by linarith)) (hfin n)
  have h1 := hA hD hG' hfin' I
  have h2 := hB (isSmoothSpace_one_rclike 𝕜) hG hfin I
  refine h1.trans ?_
  have h3 : ∫⁻ x, (∑ n ∈ Fintype.piFinset I, ‖G n x • c n‖ₑ ^ 2) ^ (p / 2) ∂μ ≤
      ∫⁻ x, (∑ n ∈ Fintype.piFinset I, ‖G n x‖ₑ ^ 2) ^ (p / 2) ∂μ := by
    refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by linarith)
    exact Finset.sum_le_sum fun n _ => by gcongr; exact hle n x
  calc (CA : ℝ≥0∞) * (D : ℝ≥0∞) ^ ((d : ℝ) * p) *
        ∫⁻ x, (∑ n ∈ Fintype.piFinset I, ‖G n x • c n‖ₑ ^ 2) ^ (p / 2) ∂μ
      ≤ (CA : ℝ≥0∞) * (D : ℝ≥0∞) ^ ((d : ℝ) * p) *
        (CB * ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x‖ₑ ^ p ∂μ) := by gcongr; exact h3.trans h2
    _ = _ := by push_cast; ring

private theorem sqrt_two_mul_sub_one_le {m N : ℕ} (hN : 1 ≤ N) (hm : m = max 1 ⌈Real.log N / 2⌉₊) :
    (2 * (m : ℝ) - 1) ≤ 1 + Real.log N := by
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rcases le_total 1 ⌈Real.log N / 2⌉₊ with h | h
  · rw [hm, max_eq_right h]
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log N / 2)
    linarith
  · rw [hm, max_eq_left h]
    norm_num
    linarith

private theorem log_le_two_mul {m N : ℕ} (hm : m = max 1 ⌈Real.log N / 2⌉₊) :
    Real.log N ≤ 2 * (m : ℝ) := by
  have h1 : Real.log N / 2 ≤ ⌈Real.log N / 2⌉₊ := Nat.le_ceil _
  have h2 : ((⌈Real.log N / 2⌉₊ : ℕ) : ℝ) ≤ m := by
    rw [hm]; exact_mod_cast le_max_right _ _
  linarith

private theorem norm_piLp_le {N q : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) (hlog : Real.log N ≤ q)
    (v : Fin N → ℂ) (hv : ∀ k, ‖v k‖ ≤ 1) [Fact (1 ≤ ((q : ℕ) : ℝ≥0∞))] :
    ‖(WithLp.toLp (q : ℝ≥0∞) v : PiLp (q : ℝ≥0∞) fun _ : Fin N => ℂ)‖ ≤ Real.exp 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [PiLp.norm_eq_sum (by simpa using hq0)]
  simp only [ENNReal.toReal_natCast]
  have h1 : ∑ k : Fin N, ‖v k‖ ^ (q : ℝ) ≤ N := by
    calc ∑ k : Fin N, ‖v k‖ ^ (q : ℝ) ≤ ∑ _k : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => Real.rpow_le_one (norm_nonneg _) (hv k) hq0.le
      _ = N := by simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc (∑ k : Fin N, ‖v k‖ ^ (q : ℝ)) ^ (1 / (q : ℝ)) ≤ (N : ℝ) ^ (1 / (q : ℝ)) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => by positivity) h1 (by positivity)
    _ = Real.exp (Real.log N * (1 / (q : ℝ))) := Real.rpow_def_of_pos hNpos _
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.2
        rw [mul_one_div, div_le_one hq0]
        exact hlog

private theorem coord_sum_smul {N q : ℕ} {d : ℕ} (I : Fin d → Finset ℤ) {Ω : Type*}
    (G : (Fin d → ℤ) → Ω → ℂ) (Λ : ℕ → (Fin d → ℤ) → ℂ) (r : ℝ) (x : Ω) (k : Fin N) :
    (∑ n ∈ Fintype.piFinset I, G n x •
        (((r : ℝ) : ℂ) • WithLp.toLp (q : ℝ≥0∞) (fun k : Fin N => Λ k n) :
          PiLp (q : ℝ≥0∞) fun _ : Fin N => ℂ)).ofLp k =
      (r : ℂ) * ∑ n ∈ Fintype.piFinset I, Λ k n * G n x := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Theorem T8 for finite boxes, without product structure: maximal bound with the factor
`(1 + log N)^{d p / 2}` for a multi-parameter martingale difference family `G`, rows of
bounded arrays (tex:1028-1033, 1130-1146; Blueprint Section 5). -/
theorem exists_multiMartingale_maximal_le (d : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
      {𝒢 : Fin d → Filtration ℤ m} {G : (Fin d → ℤ) → Ω → ℂ}, IsMultiMartingaleDifference 𝒢 μ G →
        (∀ n, AEStronglyMeasurable (G n) μ) → (∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ < ⊤) →
      ∀ (I : Fin d → Finset ℤ) (N : ℕ), 1 ≤ N → ∀ Λ ∈ boundedArrays N d,
        ∫⁻ x, (⨆ k, ‖∑ n ∈ Fintype.piFinset I, Λ k n * G n x‖ₑ) ^ p ∂μ ≤
          C * ENNReal.ofReal ((1 + Real.log N) ^ (d * p / 2)) *
            ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x‖ₑ ^ p ∂μ := by
  obtain ⟨C, hC⟩ := exists_multiMartingale_smooth_le.{u_1, 0, 0} d hp
  refine ⟨Real.toNNReal (Real.exp 1 ^ p) * C, ?_⟩
  intro Ω m μ 𝒢 G hG hmeas hfin I N hN Λ hΛ
  obtain ⟨hΛ1, hΛ0⟩ := hΛ
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = max 1 ⌈Real.log N / 2⌉₊ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact le_max_left _ _
  have : Fact (1 ≤ ((2 * M : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2 * M)⟩
  have hpow : (2 * M : ℕ) = 2 * M := rfl
  obtain ⟨D, hDe⟩ : ∃ D : ℝ≥0, (D : ℝ) = Real.sqrt (2 * M - 1) :=
    ⟨Real.toNNReal (Real.sqrt (2 * M - 1)), Real.coe_toNNReal _ (Real.sqrt_nonneg _)⟩
  have hD : IsSmoothSpace (D : ℝ) (PiLp ((2 * M : ℕ) : ℝ≥0∞) fun _ : Fin N => ℂ) := by
    rw [hDe]
    exact isSmoothSpace_piLp_even hM1
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]; simp
  set c : (Fin d → ℤ) → PiLp ((2 * M : ℕ) : ℝ≥0∞) fun _ : Fin N => ℂ := fun n =>
    ((Real.exp (-1) : ℝ) : ℂ) • WithLp.toLp ((2 * M : ℕ) : ℝ≥0∞) (fun k : Fin N => Λ k n)
    with hc_def
  have hc : ∀ n, ‖c n‖ ≤ 1 := by
    intro n
    have h1 := norm_piLp_le (q := 2 * M) (by omega) hN (by push_cast; exact log_le_two_mul hM)
      (fun k : Fin N => Λ k n) (fun k => hΛ1 k n)
    rw [hc_def]
    simp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-1) * ‖(WithLp.toLp ((2 * M : ℕ) : ℝ≥0∞) fun k : Fin N => Λ k n :
          PiLp ((2 * M : ℕ) : ℝ≥0∞) fun _ : Fin N => ℂ)‖ ≤ Real.exp (-1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := hexp
  have h := hC hD hG hmeas hfin I c hc
  have hpt : ∀ x, (⨆ k, ‖∑ n ∈ Fintype.piFinset I, Λ k n * G n x‖ₑ) ≤
      ENNReal.ofReal (Real.exp 1) * ‖∑ n ∈ Fintype.piFinset I, G n x • c n‖ₑ := by
    intro x
    refine iSup_le fun k => ?_
    by_cases hk : k < N
    · have hco : (∑ n ∈ Fintype.piFinset I, G n x • c n).ofLp ⟨k, hk⟩ =
          ((Real.exp (-1) : ℝ) : ℂ) * ∑ n ∈ Fintype.piFinset I, Λ k n * G n x :=
        coord_sum_smul (q := 2 * M) I G Λ (Real.exp (-1)) x ⟨k, hk⟩
      have hle := PiLp.norm_apply_le (∑ n ∈ Fintype.piFinset I, G n x • c n) ⟨k, hk⟩
      rw [hco, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hle
      have hS : ‖∑ n ∈ Fintype.piFinset I, Λ k n * G n x‖ ≤
          Real.exp 1 * ‖∑ n ∈ Fintype.piFinset I, G n x • c n‖ := by
        have := mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le
        rwa [← mul_assoc, mul_comm (Real.exp 1), hexp, one_mul] at this
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
      exact ENNReal.ofReal_le_ofReal hS
    · have : ∀ n, Λ k n = 0 := fun n => by rw [hΛ0 k (by omega)]; rfl
      simp [this]
  have hDpow : (D : ℝ≥0∞) ^ ((d : ℝ) * p) ≤ ENNReal.ofReal ((1 + Real.log N) ^ (d * p / 2)) := by
    have ha : (0 : ℝ) ≤ 2 * M - 1 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      linarith
    have hab := sqrt_two_mul_sub_one_le hN hM
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hDe, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
    calc (2 * (M : ℝ) - 1) ^ (1 / 2 * ((d : ℝ) * p))
        ≤ (1 + Real.log N) ^ (1 / 2 * ((d : ℝ) * p)) :=
          Real.rpow_le_rpow ha hab (by positivity)
      _ = _ := by congr 1; ring
  have hep : ENNReal.ofReal (Real.exp 1) ^ p = ((Real.toNNReal (Real.exp 1 ^ p) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos 1)]
    rfl
  calc ∫⁻ x, (⨆ k, ‖∑ n ∈ Fintype.piFinset I, Λ k n * G n x‖ₑ) ^ p ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp 1) *
          ‖∑ n ∈ Fintype.piFinset I, G n x • c n‖ₑ) ^ p ∂μ :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) (by linarith)
    _ = ENNReal.ofReal (Real.exp 1) ^ p *
          ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x • c n‖ₑ ^ p ∂μ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ p)]
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    _ ≤ ENNReal.ofReal (Real.exp 1) ^ p * (C * (D : ℝ≥0∞) ^ ((d : ℝ) * p) *
          ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x‖ₑ ^ p ∂μ) := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp 1) ^ p * (C * ENNReal.ofReal ((1 + Real.log N) ^ (d * p / 2)) *
          ∫⁻ x, ‖∑ n ∈ Fintype.piFinset I, G n x‖ₑ ^ p ∂μ) := by gcongr
    _ = _ := by rw [hep]; push_cast; ring


end FourierHaarMultipliers
