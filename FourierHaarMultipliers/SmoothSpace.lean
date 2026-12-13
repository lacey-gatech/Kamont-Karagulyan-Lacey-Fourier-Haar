-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsSmoothSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Norm

/-!
# Smooth spaces

`ℓ²` sums, Hilbert spaces and `ℓ^{2m}` are smooth (tex:1047-1053, 1064-1070): `ℓ²(ι; X)` and
`PiLp 2` inherit the smoothness constant of `X`, Hilbert spaces are `1`-smooth (and conversely a
`1`-smooth space satisfies the parallelogram law), and `ℓ^{2m}` is `√(2m-1)`-smooth.
-/

public section

namespace FourierHaarMultipliers

open scoped ENNReal NNReal


/-- Lemma `ell2smooth`: `ℓ²(ι; X)` is `D`-smooth when `X` is (tex:1064-1070). -/
theorem IsSmoothSpace.lp_two {ι X : Type*} [NormedAddCommGroup X] {D : ℝ} (h : IsSmoothSpace D X) :
    IsSmoothSpace D (lp (fun _ : ι => X) 2) := by
  intro x y
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have e : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hx := lp.hasSum_norm h2 x
  have hy := lp.hasSum_norm h2 y
  have hxy := lp.hasSum_norm h2 (x + y)
  have hxy' := lp.hasSum_norm h2 (x - y)
  simp only [e, Real.rpow_two] at hx hy hxy hxy'
  have h1 := hxy.add hxy'
  have h3 := (hx.mul_left 2).add (hy.mul_left (2 * D ^ 2))
  refine hasSum_le (fun i => ?_) h1 h3
  simpa using h (x i) (y i)

/-- `ℓ²` over a finite index set of `D`-smooth spaces is `D`-smooth (tex:1064-1070). -/
theorem IsSmoothSpace.piLp_two {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] {D : ℝ}
    (h : IsSmoothSpace D X) : IsSmoothSpace D (PiLp 2 fun _ : ι => X) := by
  intro x y
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using h (x i) (y i)

/-- A Hilbert space is `1`-smooth (tex:1051, parallelogram law). -/
theorem isSmoothSpace_one_of_innerProductSpace (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] : IsSmoothSpace 1 H := by
  intro x y
  have := parallelogram_law_with_norm 𝕜 x y
  rw [this]; ring_nf; exact le_refl _

/-- `ℝ` and `ℂ` are `1`-smooth (tex:1051). -/
theorem isSmoothSpace_one_rclike (𝕜 : Type*) [RCLike 𝕜] : IsSmoothSpace 1 𝕜 :=
  isSmoothSpace_one_of_innerProductSpace 𝕜 𝕜

/-- In a `1`-smooth space the parallelogram law holds (converse of tex:1051; not in
the source). -/
theorem IsSmoothSpace.parallelogram {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : IsSmoothSpace 1 H) (x y : H) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := h x y
  have h2 := h (x + y) (x - y)
  have a : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
  have b : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [a, b, norm_smul, norm_smul] at h2
  simp only [Real.norm_ofNat, mul_pow] at h2
  nlinarith

/-- A nonzero `D`-smooth space has `D ≥ 1` (take `x = 0` in (Dsmooth), tex:1047-1050; not
stated in the source). -/
theorem IsSmoothSpace.one_le {X : Type*} [NormedAddCommGroup X] {D : ℝ} (h : IsSmoothSpace D X)
    (hD : 0 ≤ D) {y : X} (hy : y ≠ 0) : 1 ≤ D := by
  have h0 := h 0 y
  simp only [zero_add, zero_sub, norm_neg, norm_zero] at h0
  have hp : 0 < ‖y‖ ^ 2 := by positivity
  have : 1 ≤ D ^ 2 := by nlinarith
  nlinarith


private theorem choose_two_mul_le (m : ℕ) (hm : 1 ≤ m) :
    ∀ j, j ≤ m → (2 * m).choose (2 * j) ≤ m.choose j * (2 * m - 1) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    obtain ⟨r, rfl⟩ : ∃ r, m = j + 1 + r := ⟨m - (j + 1), by omega⟩
    have ih := ih (by omega)
    have hK : 2 * (j + 1 + r) - 1 = 2 * j + 2 * r + 1 := by omega
    rw [hK] at ih ⊢
    have e1 := Nat.choose_succ_right_eq (2 * (j + 1 + r)) (2 * j)
    have e2 := Nat.choose_succ_right_eq (2 * (j + 1 + r)) (2 * j + 1)
    have e3 := Nat.choose_succ_right_eq (j + 1 + r) j
    rw [show 2 * (j + 1 + r) - 2 * j = 2 * r + 2 by omega] at e1
    rw [show 2 * (j + 1 + r) - (2 * j + 1) = 2 * r + 1 by omega] at e2
    rw [show j + 1 + r - j = r + 1 by omega] at e3
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    generalize (2 * (j + 1 + r)).choose (2 * j + 1 + 1) = c at *
    generalize (2 * (j + 1 + r)).choose (2 * j + 1) = c1 at *
    generalize (2 * (j + 1 + r)).choose (2 * j) = a at *
    generalize (j + 1 + r).choose (j + 1) = c' at *
    generalize (j + 1 + r).choose j = b at *
    generalize hT : (2 * j + 2 * r + 1) ^ j = T at *
    have key : 2 * r + 1 ≤ (2 * j + 1) * (2 * j + 2 * r + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_right (c := (2 * j + 1) * (2 * j + 2)) ?_ (by positivity)
    have hpow : (2 * j + 2 * r + 1) ^ (j + 1) = T * (2 * j + 2 * r + 1) := by
      rw [pow_succ, hT]
    rw [hpow]
    calc c * ((2 * j + 1) * (2 * j + 2)) = (c * (2 * j + 1 + 1)) * (2 * j + 1) := by ring
      _ = (c1 * (2 * j + 1)) * (2 * r + 1) := by rw [e2]; ring
      _ = a * (2 * r + 2) * (2 * r + 1) := by rw [e1]
      _ ≤ b * T * (2 * r + 2) * (2 * r + 1) := by gcongr
      _ = b * T * (2 * (r + 1)) * (2 * r + 1) := by ring
      _ ≤ b * T * (2 * (r + 1)) * ((2 * j + 1) * (2 * j + 2 * r + 1)) := by gcongr
      _ = (c' * (j + 1)) * (2 * (2 * j + 1)) * (T * (2 * j + 2 * r + 1)) := by rw [e3]; ring
      _ = c' * (T * (2 * j + 2 * r + 1)) * ((2 * j + 1) * (2 * j + 2)) := by ring

private theorem sum_even_aux (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), (1 + (-1 : ℝ) ^ k) * g k
      = 2 * ∑ j ∈ Finset.range (n + 1), g (2 * j) := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
    have h1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    have h2 : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by rw [pow_succ, h1]; simp
    rw [h1, h2, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    ring

private theorem real_two_mul_pow_le (m : ℕ) (hm : 1 ≤ m) (u v : ℝ) :
    (u + v) ^ (2 * m) + (u - v) ^ (2 * m) ≤ 2 * (u ^ 2 + (2 * m - 1) * v ^ 2) ^ m := by
  have hL : (u + v) ^ (2 * m) + (u - v) ^ (2 * m) = 2 * ∑ j ∈ Finset.range (m + 1),
      v ^ (2 * j) * u ^ (2 * m - 2 * j) * ((2 * m).choose (2 * j) : ℝ) := by
    rw [← sum_even_aux (fun k => v ^ k * u ^ (2 * m - k) * ((2 * m).choose k : ℝ)) m,
      show u + v = v + u by ring, show u - v = -v + u by ring, add_pow, add_pow,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow]; ring
  have hR : (u ^ 2 + (2 * m - 1) * v ^ 2) ^ m = ∑ j ∈ Finset.range (m + 1),
      ((2 * m - 1) * v ^ 2) ^ j * (u ^ 2) ^ (m - j) * (m.choose j : ℝ) := by
    rw [add_comm, add_pow]
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num)
  have hj : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
  have hc := choose_two_mul_le m hm j hj
  have hc' : ((2 * m).choose (2 * j) : ℝ) ≤ (m.choose j : ℝ) * (2 * m - 1) ^ j := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    simpa [Nat.cast_sub (by omega : 1 ≤ 2 * m)] using this
  have e1 : v ^ (2 * j) = (v ^ 2) ^ j := by rw [pow_mul]
  have e2 : u ^ (2 * m - 2 * j) = (u ^ 2) ^ (m - j) := by
    rw [← pow_mul, Nat.mul_sub]
  rw [e1, e2, mul_pow]
  have : 0 ≤ (v ^ 2) ^ j * (u ^ 2) ^ (m - j) := by positivity
  calc (v ^ 2) ^ j * (u ^ 2) ^ (m - j) * ((2 * m).choose (2 * j) : ℝ)
      ≤ (v ^ 2) ^ j * (u ^ 2) ^ (m - j) * ((m.choose j : ℝ) * (2 * m - 1) ^ j) :=
        mul_le_mul_of_nonneg_left hc' this
    _ = _ := by ring

private theorem convex_pair_le (m : ℕ) {s τ w : ℝ} (hτ : τ ≤ s) (hw : |w| ≤ τ) :
    (s + w) ^ m + (s - w) ^ m ≤ (s + τ) ^ m + (s - τ) ^ m := by
  have hτ0 : 0 ≤ τ := (abs_nonneg w).trans hw
  rcases hτ0.eq_or_lt with h0 | hpos
  · have : w = 0 := by rw [← h0] at hw; exact abs_nonpos_iff.1 hw
    subst this; rw [← h0]
  · have hw1 := (abs_le.1 hw)
    have hc : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ m) := convexOn_pow m
    have ha : 0 ≤ (τ + w) / (2 * τ) := by apply div_nonneg <;> linarith
    have hb : 0 ≤ (τ - w) / (2 * τ) := by apply div_nonneg <;> linarith
    have hab : (τ + w) / (2 * τ) + (τ - w) / (2 * τ) = 1 := by field_simp; ring
    have hx : s + τ ∈ Set.Ici (0 : ℝ) := by
      simp only [Set.mem_Ici]; linarith
    have hy : s - τ ∈ Set.Ici (0 : ℝ) := by
      simp only [Set.mem_Ici]; linarith
    have i1 := hc.2 hx hy ha hb hab
    have i2 := hc.2 hx hy hb ha (by linarith)
    simp only [smul_eq_mul] at i1 i2
    have p1 : (τ + w) / (2 * τ) * (s + τ) + (τ - w) / (2 * τ) * (s - τ) = s + w := by
      field_simp; ring
    have p2 : (τ - w) / (2 * τ) * (s + τ) + (τ + w) / (2 * τ) * (s - τ) = s - w := by
      field_simp; ring
    rw [p1] at i1; rw [p2] at i2
    have := add_le_add i1 i2
    refine this.trans (le_of_eq ?_)
    linear_combination ((s + τ) ^ m + (s - τ) ^ m) * hab
private theorem complex_two_mul_pow_le (m : ℕ) (hm : 1 ≤ m) (x y : ℂ) :
    ‖x + y‖ ^ (2 * m) + ‖x - y‖ ^ (2 * m)
      ≤ 2 * (‖x‖ ^ 2 + (2 * m - 1) * ‖y‖ ^ 2) ^ m := by
  have hpar := parallelogram_law_with_norm ℂ x y
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have h2' : (‖x‖ - ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← sq_abs (‖x‖ - ‖y‖)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h3 : |‖x‖ - ‖y‖| ≤ ‖x + y‖ := by
    simpa only [sub_neg_eq_add, norm_neg] using abs_norm_sub_norm_le x (-y)
  have h3' : (‖x‖ - ‖y‖) ^ 2 ≤ ‖x + y‖ ^ 2 := by
    rw [← sq_abs (‖x‖ - ‖y‖)]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h1' : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  set u := ‖x‖ with hu
  set v := ‖y‖ with hv
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  have hw : |‖x + y‖ ^ 2 - (u ^ 2 + v ^ 2)| ≤ 2 * u * v := by
    rw [abs_le]; constructor <;> nlinarith
  have hτ : 2 * u * v ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have key := convex_pair_le m hτ hw
  have ea : ‖x - y‖ ^ 2 = (u ^ 2 + v ^ 2) - (‖x + y‖ ^ 2 - (u ^ 2 + v ^ 2)) := by linarith
  rw [pow_mul, pow_mul]
  rw [ea]
  have e3 : u ^ 2 + v ^ 2 + 2 * u * v = (u + v) ^ 2 := by ring
  have e4 : u ^ 2 + v ^ 2 - 2 * u * v = (u - v) ^ 2 := by ring
  rw [e3, e4, ← pow_mul, ← pow_mul] at key
  have := real_two_mul_pow_le m hm u v
  have e5 : ‖x + y‖ ^ 2 = (u ^ 2 + v ^ 2) + (‖x + y‖ ^ 2 - (u ^ 2 + v ^ 2)) := by ring
  calc (‖x + y‖ ^ 2) ^ m + ((u ^ 2 + v ^ 2) - (‖x + y‖ ^ 2 - (u ^ 2 + v ^ 2))) ^ m
      = (u ^ 2 + v ^ 2 + (‖x + y‖ ^ 2 - (u ^ 2 + v ^ 2))) ^ m
        + ((u ^ 2 + v ^ 2) - (‖x + y‖ ^ 2 - (u ^ 2 + v ^ 2))) ^ m := by rw [← e5]
    _ ≤ _ := key
    _ ≤ _ := this

private theorem pi_norm_pow_even {m : ℕ} (hm : 1 ≤ m) {ι : Type*} [Fintype ι]
    [Fact (1 ≤ ((2 * m : ℕ) : ℝ≥0∞))] (z : PiLp ((2 * m : ℕ) : ℝ≥0∞) fun _ : ι => ℂ) :
    ‖z‖ ^ (2 * m) = ∑ i, ‖z i‖ ^ (2 * m) := by
  rw [PiLp.norm_eq_of_nat (2 * m) rfl z, one_div]
  exact Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun i _ => by positivity) (by omega)

/-- `ℓ^{2m}` over a finite index set is `√(2m-1)`-smooth (Ball, Carlen and Lieb, for even
exponents; replaces the citation at tex:1051-1053). -/
theorem isSmoothSpace_piLp_even {m : ℕ} (hm : 1 ≤ m) {ι : Type*} [Fintype ι]
    [Fact (1 ≤ ((2 * m : ℕ) : ℝ≥0∞))] :
    IsSmoothSpace (Real.sqrt (2 * m - 1)) (PiLp ((2 * m : ℕ) : ℝ≥0∞) fun _ : ι => ℂ) := by
  intro x y
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : Real.sqrt (2 * m - 1) ^ 2 = 2 * m - 1 := Real.sq_sqrt (by linarith)
  rw [hD]
  set c : ℝ := 2 * m - 1 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  set P := ‖x‖ ^ 2 with hP
  set Q := c * ‖y‖ ^ 2 with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  set N1 := ‖x + y‖ ^ 2 with hN1
  set N2 := ‖x - y‖ ^ 2 with hN2
  set S : ℝ := ∑ i, (‖x i‖ ^ 2 + c * ‖y i‖ ^ 2) ^ m with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  -- step 1: pointwise inequality
  have h1 : N1 ^ m + N2 ^ m ≤ 2 * S := by
    rw [hN1, hN2, ← pow_mul, ← pow_mul, pi_norm_pow_even hm, pi_norm_pow_even hm, hS,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [PiLp.add_apply, PiLp.sub_apply] using
        complex_two_mul_pow_le m hm (x i) (y i)
  -- step 2: Minkowski
  have h2 : S ≤ (P + Q) ^ m := by
    have hmk := Real.Lp_add_le_of_nonneg (s := Finset.univ) (p := (m : ℝ))
      (f := fun i => ‖x i‖ ^ 2) (g := fun i => c * ‖y i‖ ^ 2) hm1
      (fun i _ => by positivity) (fun i _ => by positivity)
    have ef : ∑ i, (‖x i‖ ^ 2) ^ (m : ℝ) = P ^ m := by
      simp only [Real.rpow_natCast, ← pow_mul, hP]
      rw [← pi_norm_pow_even hm]
    have eg : ∑ i, (c * ‖y i‖ ^ 2) ^ (m : ℝ) = Q ^ m := by
      simp only [Real.rpow_natCast, mul_pow, ← pow_mul, hQ]
      rw [← Finset.mul_sum, ← pi_norm_pow_even hm]
    have eS : ∑ i, (‖x i‖ ^ 2 + c * ‖y i‖ ^ 2) ^ (m : ℝ) = S := by
      simp only [Real.rpow_natCast, hS]
    simp only [eS, ef, eg, one_div] at hmk
    have hinv : ∀ t : ℝ, 0 ≤ t → (t ^ m) ^ ((m : ℝ)⁻¹) = t := fun t ht => by
      simpa using Real.pow_rpow_inv_natCast ht (by omega : m ≠ 0)
    rw [hinv _ hP0, hinv _ hQ0] at hmk
    calc S = (S ^ ((m : ℝ)⁻¹)) ^ m := (Real.rpow_inv_natCast_pow hS0 (by omega)).symm
      _ ≤ (P + Q) ^ m := pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) hmk m
  -- step 3: convexity
  have h3 : ((N1 + N2) / 2) ^ m ≤ (N1 ^ m + N2 ^ m) / 2 := by
    have hc' : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ m) := convexOn_pow m
    have := hc'.2 (show N1 ∈ Set.Ici (0 : ℝ) from by simp only [Set.mem_Ici]; positivity)
      (show N2 ∈ Set.Ici (0 : ℝ) from by simp only [Set.mem_Ici]; positivity)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    calc ((N1 + N2) / 2) ^ m = (1 / 2 * N1 + 1 / 2 * N2) ^ m := by ring_nf
      _ ≤ _ := this
      _ = _ := by ring
  have h4 : ((N1 + N2) / 2) ^ m ≤ (P + Q) ^ m := by linarith
  have h5 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0)).1 h4
  have : N1 + N2 ≤ 2 * (P + Q) := by linarith
  calc N1 + N2 ≤ 2 * (P + Q) := this
    _ = 2 * ‖x‖ ^ 2 + 2 * c * ‖y‖ ^ 2 := by rw [hP, hQ]; ring

end FourierHaarMultipliers
