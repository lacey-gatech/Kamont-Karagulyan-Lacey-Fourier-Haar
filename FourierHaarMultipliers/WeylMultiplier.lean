-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsPCMultiplier
public import FourierHaarMultipliers.Frozen.IsRCMultiplier
public import FourierHaarMultipliers.Frozen.IsWeylMultiplier
public import FourierHaarMultipliers.LogMaximalBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Nth

/-!
# From the maximal inequality (t8) to Weyl multipliers

The maximal bound `HasLogMaximalBound` for partial sums over a finite set of indices, the Weyl
multiplier `log (n + 1)`, and the implications PC ⟹ RC ⟹ Weyl (tex:1208-1224, 1256-1263,
1310-1314).
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- `dblStart k + 1 = 2 ^ 2 ^ k`: the first index of the `k`-th doubly exponential block. -/
@[expose] def dblStart (k : ℕ) : ℕ := 2 ^ 2 ^ k - 1

/-- The `k`-th doubly exponential block `{n : 2 ^ 2 ^ k ≤ n + 1 < 2 ^ 2 ^ (k + 1)}`. -/
@[expose] def dblBlock (k : ℕ) : Finset ℕ := Finset.Ico (dblStart k) (dblStart (k + 1))

/-- The first block starts at the index `1`. -/
theorem dblStart_zero : dblStart 0 = 1 := rfl

/-- The block starts are strictly increasing. -/
theorem dblStart_strictMono : StrictMono dblStart := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 : 1 ≤ 2 ^ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ 2 ^ k < 2 ^ 2 ^ (k + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
  unfold dblStart
  omega

/-- Membership in the `k`-th block: `2 ^ 2 ^ k ≤ n + 1 < 2 ^ 2 ^ (k + 1)`. -/
theorem mem_dblBlock {k n : ℕ} : n ∈ dblBlock k ↔ 2 ^ 2 ^ k ≤ n + 1 ∧ n + 1 < 2 ^ 2 ^ (k + 1) := by
  have h1 : 1 ≤ 2 ^ 2 ^ k := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ 2 ^ (k + 1) := Nat.one_le_two_pow
  simp only [dblBlock, Finset.mem_Ico, dblStart]
  omega

/-- Every block is nonempty. -/
theorem dblBlock_nonempty (k : ℕ) : (dblBlock k).Nonempty :=
  ⟨dblStart k, Finset.mem_Ico.2 ⟨le_rfl, dblStart_strictMono (Nat.lt_succ_self k)⟩⟩

/-- The blocks are pairwise disjoint. -/
theorem pairwise_disjoint_dblBlock : Pairwise (Function.onFun Disjoint dblBlock) := by
  have key : ∀ k l : ℕ, k < l → Disjoint (dblBlock k) (dblBlock l) := by
    intro k l hkl
    rw [Finset.disjoint_left]
    intro n hk hl
    simp only [dblBlock, Finset.mem_Ico] at hk hl
    have h : k + 1 ≤ l := hkl
    have := dblStart_strictMono.monotone h
    omega
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact key k l h
  · exact (key l k h).symm

/-- Every index `n ≥ 1` lies in a block. -/
theorem exists_mem_dblBlock {n : ℕ} (hn : 1 ≤ n) : ∃ k, n ∈ dblBlock k := by
  have hex : ∃ k, n < dblStart (k + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (dblStart_strictMono.id_le (n + 1))⟩
  classical
  refine ⟨Nat.find hex, ?_⟩
  refine Finset.mem_Ico.2 ⟨?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, dblStart_zero]; exact hn
  · have := Nat.find_min hex (Nat.sub_lt h Nat.one_pos)
    rw [Nat.sub_add_cancel h] at this
    exact not_lt.1 this

/-- A block has at most `2 ^ 2 ^ (k + 1)` elements. -/
theorem card_dblBlock_le (k : ℕ) : (dblBlock k).card ≤ 2 ^ 2 ^ (k + 1) := by
  have h1 : 1 ≤ 2 ^ 2 ^ (k + 1) := Nat.one_le_two_pow
  simp only [dblBlock, Nat.card_Ico, dblStart]
  omega

/-- On the `k`-th block, `2 ^ k ≤ 2 log (n + 1)`. -/
theorem two_pow_le_two_mul_log {k n : ℕ} (hn : n ∈ dblBlock k) :
    (2 : ℝ) ^ k ≤ 2 * Real.log (n + 1) := by
  have h1 : ((2 : ℝ) ^ 2 ^ k) ≤ n + 1 := by exact_mod_cast (mem_dblBlock.1 hn).1
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  push_cast at h2
  nlinarith

/-- On the `k`-th block, `1 + log #block ≤ 4 log (n + 1)`. -/
theorem one_add_log_card_le {k n : ℕ} (hn : n ∈ dblBlock k) :
    1 + Real.log (dblBlock k).card ≤ 4 * Real.log (n + 1) := by
  have h1 : ((2 : ℝ) ^ 2 ^ k) ≤ n + 1 := by exact_mod_cast (mem_dblBlock.1 hn).1
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h5 : ((dblBlock k).card : ℝ) ≤ 2 ^ 2 ^ (k + 1) := by exact_mod_cast card_dblBlock_le k
  have h6 : (0 : ℝ) < (dblBlock k).card := by exact_mod_cast (dblBlock_nonempty k).card_pos
  have h7 := Real.log_le_log h6 h5
  rw [Real.log_pow] at h7
  have h3 := Real.log_two_gt_d9
  have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  push_cast at h2 h7
  rw [pow_succ] at h7
  nlinarith

/-- The deterministic part of the passage from the maximal bound to a.e. convergence: the series
converges when the block sums are absolutely summable and the oscillations inside the blocks tend
to `0`. -/
theorem exists_tendsto_of_dblBlock {u : ℕ → ℂ}
    (hM : Tendsto (fun k => ⨆ N : ℕ, ‖∑ n ∈ Finset.range N with n ∈ dblBlock k, u n‖ₑ) atTop
      (𝓝 0))
    (hE : Summable fun k => ‖∑ n ∈ dblBlock k, u n‖) :
    ∃ s : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, u n) atTop (𝓝 s) := by
  set S : ℕ → ℂ := fun k => ∑ n ∈ Finset.range (dblStart k), u n with hS
  have hSsucc : ∀ k, S (k + 1) - S k = ∑ n ∈ dblBlock k, u n := by
    intro k
    have := Finset.sum_range_add_sum_Ico u (dblStart_strictMono (Nat.lt_succ_self k)).le
    simp only [hS, dblBlock]
    rw [← this]
    ring
  have hcs : CauchySeq S := by
    refine cauchySeq_of_summable_dist ?_
    refine hE.congr fun k => ?_
    rw [dist_comm, dist_eq_norm, Nat.succ_eq_add_one, hSsucc]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.1 hL (ε / 2) (half_pos hε)
  have hMe := ENNReal.tendsto_nhds_zero.1 hM (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨K2, hK2⟩ := eventually_atTop.1 hMe
  refine ⟨dblStart (max K1 K2), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by
    have := dblStart_strictMono.monotone (Nat.zero_le (max K1 K2))
    rw [dblStart_zero] at this
    omega
  obtain ⟨k, hk⟩ := exists_mem_dblBlock hN1
  rw [dblBlock, Finset.mem_Ico] at hk
  have hkK : max K1 K2 ≤ k := by
    by_contra hcon
    have h1 : k + 1 ≤ max K1 K2 := by omega
    have := dblStart_strictMono.monotone h1
    omega
  have hsub : ∑ n ∈ Finset.range N, u n - S k =
      ∑ n ∈ Finset.range N with n ∈ dblBlock k, u n := by
    have h1 := Finset.sum_range_add_sum_Ico u hk.1
    have h2 : Finset.Ico (dblStart k) N = (Finset.range N).filter (· ∈ dblBlock k) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, dblBlock]
      omega
    rw [← h1, h2]
    simp only [hS]
    ring
  have hle : ‖∑ n ∈ Finset.range N, u n - S k‖ ≤ ε / 4 := by
    rw [hsub]
    have h3 : ‖∑ n ∈ Finset.range N with n ∈ dblBlock k, u n‖ₑ ≤ ENNReal.ofReal (ε / 4) :=
      (le_iSup (fun N : ℕ => ‖∑ n ∈ Finset.range N with n ∈ dblBlock k, u n‖ₑ) N).trans
        (hK2 k ((le_max_right _ _).trans hkK))
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h4 := hK1 k ((le_max_left _ _).trans hkK)
  rw [dist_eq_norm] at h4 ⊢
  calc ‖∑ n ∈ Finset.range N, u n - L‖
      = ‖(∑ n ∈ Finset.range N, u n - S k) + (S k - L)‖ := by ring_nf
    _ ≤ ‖∑ n ∈ Finset.range N, u n - S k‖ + ‖S k - L‖ := norm_add_le _ _
    _ < ε := by linarith


variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {φ : ℕ → Lp ℂ 2 μ}
  {C : ℝ≥0}

private lemma count_le_card (s : Finset ℕ) (N : ℕ) : Nat.count (· ∈ s) N ≤ s.card := by
  rw [Nat.count_eq_card_filter_range]
  exact Finset.card_le_card (by intro x hx; simp only [Finset.mem_filter] at hx; exact hx.2)

/-- The sum over `{n < N, n ∈ s}` is a sum over the first `count` terms of the increasing
enumeration of `s`. -/
private lemma sum_filter_eq_sum_nth (s : Finset ℕ) (N : ℕ) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ n ∈ Finset.range N with n ∈ s, f n =
      ∑ i ∈ Finset.range (Nat.count (· ∈ s) N), f (Nat.nth (· ∈ s) i) := by
  have hf : (Set.ofPred (· ∈ s)).Finite := s.finite_toSet
  have hc : hf.toFinset = s := Finset.ext fun n => by
    rw [Set.Finite.mem_toFinset]
    rfl
  symm
  refine Finset.sum_bij (fun i _ => Nat.nth (· ∈ s) i) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.1 hi
    have h2 := Nat.nth_lt_of_lt_count this
    have h3 := count_le_card s N
    have h4 : Nat.nth (· ∈ s) i ∈ s := by
      refine Nat.nth_mem_of_lt_card hf ?_
      rw [hc]
      exact this.trans_le h3
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, h4⟩
  · intro i hi j hj hij
    have h3 := count_le_card s N
    refine Nat.nth_injOn hf ?_ ?_ hij
    · rw [Set.mem_Iio, hc]
      exact (Finset.mem_range.1 hi).trans_le h3
    · rw [Set.mem_Iio, hc]
      exact (Finset.mem_range.1 hj).trans_le h3
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨Nat.count (· ∈ s) n, ?_, Nat.nth_count hn.2⟩
    simp only [Finset.mem_range]
    exact Nat.count_strict_mono hn.2 hn.1
  · intro i hi; rfl

private lemma sum_nth_eq_sum (s : Finset ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.range s.card, f (Nat.nth (· ∈ s) i) = ∑ n ∈ s, f n := by
  have h := sum_filter_eq_sum_nth s (s.sup id + 1) f
  have h1 : (Finset.range (s.sup id + 1)).filter (· ∈ s) = s := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hn
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  have h2 : Nat.count (· ∈ s) (s.sup id + 1) = s.card := by
    rw [Nat.count_eq_card_filter_range, h1]
  rw [h2, h1] at h
  exact h.symm

/-- (t8) for the partial sums over a finite set of indices. -/
theorem HasLogMaximalBound.lintegral_iSup_filter_le (h : HasLogMaximalBound φ C) {s : Finset ℕ}
    (hs : s.Nonempty) (a : ℕ → ℂ) :
    ∫⁻ x, (⨆ N : ℕ, ‖∑ n ∈ Finset.range N with n ∈ s, a n * φ n x‖ₑ) ^ 2 ∂μ ≤
      C * ENNReal.ofReal (1 + Real.log s.card) * ∑ n ∈ s, ‖a n‖ₑ ^ 2 := by
  have hf : (Set.ofPred (· ∈ s)).Finite := s.finite_toSet
  have hcard : s.card = hf.toFinset.card := by
    congr 1
    refine Finset.ext fun n => ?_
    rw [Set.Finite.mem_toFinset]
    rfl
  have hinj : Set.InjOn (Nat.nth (· ∈ s)) (Set.Iio s.card) := by
    rw [hcard]; exact Nat.nth_injOn hf
  have key := h s.card (Nat.nth (· ∈ s)) (fun i => a (Nat.nth (· ∈ s) i))
    (Nat.one_le_iff_ne_zero.2 hs.card_pos.ne') hinj
  rw [sum_nth_eq_sum s (fun n => ‖a n‖ₑ ^ 2)] at key
  refine le_trans (lintegral_mono fun x => ?_) key
  refine pow_le_pow_left₀ (zero_le) ?_ 2
  refine iSup_le fun N => ?_
  rw [sum_filter_eq_sum_nth s N (fun n => a n * φ n x)]
  exact le_iSup₂ (α := ℝ≥0∞) (f := fun M (_ : M ∈ Set.Iic s.card) =>
    ‖∑ i ∈ Finset.range M, a (Nat.nth (· ∈ s) i) * φ (Nat.nth (· ∈ s) i) x‖ₑ)
    (Nat.count (· ∈ s) N) (Set.mem_Iic.2 (count_le_card s N))

private lemma lintegral_enorm_sq_lp (g : Lp ℂ 2 μ) : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ‖g‖ₑ ^ 2 := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable g) (μ := μ)
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at this
  rw [← this, Lp.eNorm_def]

private lemma enorm_sq_sum_smul (hφ : Orthonormal ℂ φ) (s : Finset ℕ) (a : ℕ → ℂ) :
    ‖∑ n ∈ s, a n • φ n‖ₑ ^ 2 = ∑ n ∈ s, ‖a n‖ₑ ^ 2 := by
  have h1 := hφ.inner_sum a a s
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖∑ n ∈ s, a n • φ n‖ ^ 2 : ℝ) : ℂ) = ((∑ n ∈ s, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine h1.trans (Finset.sum_congr rfl fun n _ => ?_)
    rw [Complex.conj_mul']
  have h3 := Complex.ofReal_injective h2
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h3,
    ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma coeFn_sum_smul_ae (s : Finset ℕ) (a : ℕ → ℂ) :
    ∀ᵐ x ∂μ, (∑ n ∈ s, a n • φ n : Lp ℂ 2 μ) x = ∑ n ∈ s, a n * φ n x := by
  have h1 := Lp.coeFn_finsetSum s (fun n => a n • φ n) (μ := μ)
  have h2 : ∀ n ∈ s, ∀ᵐ x ∂μ, (a n • φ n : Lp ℂ 2 μ) x = a n * φ n x := fun n _ =>
    (Lp.coeFn_smul (a n) (φ n)).mono fun x hx => by simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have h3 := (ae_ball_iff (Finset.countable_toSet s)).2 h2
  filter_upwards [h1, h3] with x hx hx3
  rw [hx]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun n hn => hx3 n hn


private lemma enorm_le_inv_add (k : ℕ) (e : ℂ) :
    ‖e‖ₑ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ + 2 ^ k * ‖e‖ₑ ^ 2 := by
  by_cases hle : ‖e‖ₑ * 2 ^ k ≤ 1
  · exact le_add_right (ENNReal.le_inv_iff_mul_le.2 hle)
  · have h1 : 1 ≤ ‖e‖ₑ * 2 ^ k := (not_le.1 hle).le
    refine le_add_left ?_
    calc ‖e‖ₑ = ‖e‖ₑ * 1 := (mul_one _).symm
      _ ≤ ‖e‖ₑ * (‖e‖ₑ * 2 ^ k) := mul_le_mul' le_rfl h1
      _ = 2 ^ k * ‖e‖ₑ ^ 2 := by ring

private lemma two_pow_le_ofReal {k n : ℕ} (hn : n ∈ dblBlock k) :
    (2 : ℝ≥0∞) ^ k ≤ 2 * ENNReal.ofReal (Real.log (n + 1)) := by
  have h := ENNReal.ofReal_le_ofReal (two_pow_le_two_mul_log hn)
  rwa [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat] at h

/-- From (t8) to the Weyl multiplier `log n` (tex:1310, blueprint 1a). -/
theorem HasLogMaximalBound.isWeylMultiplier_log (h : HasLogMaximalBound φ C)
    (hφ : Orthonormal ℂ φ) : IsWeylMultiplier φ fun n => Real.log (n + 1) := by
  intro a ha
  set f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.log (n + 1)) * ‖a n‖ₑ ^ 2 with hf
  have hftsum : ∑' n, f n ≠ ∞ := by
    have hfe : ∀ n, f n = ENNReal.ofReal (‖a n‖ ^ 2 * Real.log (n + 1)) := by
      intro n
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        mul_comm]
    have hnn : ∀ n : ℕ, 0 ≤ ‖a n‖ ^ 2 * Real.log (n + 1) := fun n =>
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    rw [tsum_congr hfe, ← ENNReal.ofReal_tsum_of_nonneg hnn ha]
    exact ENNReal.ofReal_ne_top
  have hterm : ∀ n, AEStronglyMeasurable (fun x => a n * φ n x) μ := fun n =>
    (Lp.aestronglyMeasurable (φ n)).const_mul (a n)
  have hsum_meas : ∀ s : Finset ℕ, AEStronglyMeasurable (fun x => ∑ n ∈ s, a n * φ n x) μ :=
    fun s => Finset.aestronglyMeasurable_fun_sum s fun n _ => hterm n
  set Mk : ℕ → Ω → ℝ≥0∞ := fun k x =>
    ⨆ N : ℕ, ‖∑ n ∈ Finset.range N with n ∈ dblBlock k, a n * φ n x‖ₑ with hMk_def
  have hMmeas : ∀ k, AEMeasurable (Mk k) μ := fun k =>
    AEMeasurable.iSup fun N => (hsum_meas _).eNorm
  have hMk : ∀ k, ∫⁻ x, Mk k x ^ 2 ∂μ ≤ C * (4 * ∑ n ∈ dblBlock k, f n) := by
    intro k
    refine (h.lintegral_iSup_filter_le (dblBlock_nonempty k) a).trans ?_
    have h4 : ENNReal.ofReal (1 + Real.log (dblBlock k).card) * ∑ n ∈ dblBlock k, ‖a n‖ₑ ^ 2 ≤
        4 * ∑ n ∈ dblBlock k, f n := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      calc ENNReal.ofReal (1 + Real.log (dblBlock k).card) * ‖a n‖ₑ ^ 2
          ≤ ENNReal.ofReal (4 * Real.log (n + 1)) * ‖a n‖ₑ ^ 2 := by
            gcongr
            exact one_add_log_card_le hn
        _ = 4 * f n := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
    calc (C : ℝ≥0∞) * ENNReal.ofReal (1 + Real.log (dblBlock k).card) *
          ∑ n ∈ dblBlock k, ‖a n‖ₑ ^ 2
        = C * (ENNReal.ofReal (1 + Real.log (dblBlock k).card) *
          ∑ n ∈ dblBlock k, ‖a n‖ₑ ^ 2) := mul_assoc _ _ _
      _ ≤ C * (4 * ∑ n ∈ dblBlock k, f n) := by gcongr
  have hblk : ∀ K, ∑ k ∈ Finset.range K, ∑ n ∈ dblBlock k, f n ≤ ∑' n, f n := by
    intro K
    rw [← Finset.sum_biUnion (fun i _ j _ hij => pairwise_disjoint_dblBlock hij)]
    exact sum_le_tsum _
  have hblk' : ∑' k, ∑ n ∈ dblBlock k, f n ≤ ∑' n, f n := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hblk
  have hsqint : ∑' k, ∫⁻ x, Mk k x ^ 2 ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := C * (4 * ∑' n, f n)) ?_ ?_
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top (by norm_num) hftsum)
    · calc ∑' k, ∫⁻ x, Mk k x ^ 2 ∂μ ≤ ∑' k, C * (4 * ∑ n ∈ dblBlock k, f n) :=
            tsum_le_tsum hMk
        _ = C * (4 * ∑' k, ∑ n ∈ dblBlock k, f n) := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        _ ≤ C * (4 * ∑' n, f n) := by gcongr
  have hae1 : ∀ᵐ x ∂μ, Tendsto (fun k => Mk k x) atTop (𝓝 0) := by
    have hint : ∫⁻ x, ∑' k, Mk k x ^ 2 ∂μ ≠ ∞ := by
      rw [lintegral_tsum fun k => (hMmeas k).pow_const 2]
      exact hsqint
    have hlt := ae_lt_top' (AEMeasurable.tsum fun k => (hMmeas k).pow_const 2) hint
    filter_upwards [hlt] with x hx
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    rw [ENNReal.tendsto_nhds_zero] at h0 ⊢
    intro ε hε
    have hε2 : 0 < ε ^ 2 := ENNReal.pow_pos hε 2
    filter_upwards [h0 _ hε2] with k hk
    by_contra hcon
    exact absurd hk (not_le.2 ((ENNReal.pow_lt_pow_left_iff two_ne_zero).2 (not_le.1 hcon)))
  have hE : ∀ k, ∫⁻ x, ‖∑ n ∈ dblBlock k, a n * φ n x‖ₑ ^ 2 ∂μ = ∑ n ∈ dblBlock k, ‖a n‖ₑ ^ 2 := by
    intro k
    rw [← enorm_sq_sum_smul hφ (dblBlock k) a,
      ← lintegral_enorm_sq_lp (∑ n ∈ dblBlock k, a n • φ n)]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_sum_smul_ae (φ := φ) (dblBlock k) a] with x hx
    rw [hx]
  have hEmeas : ∀ k, AEMeasurable (fun x => (2 : ℝ≥0∞) ^ k * ‖∑ n ∈ dblBlock k, a n * φ n x‖ₑ ^ 2)
      μ := fun k => ((hsum_meas _).eNorm.pow_const 2).const_mul _
  have hint2 : ∫⁻ x, ∑' k, (2 : ℝ≥0∞) ^ k * ‖∑ n ∈ dblBlock k, a n * φ n x‖ₑ ^ 2 ∂μ ≠ ∞ := by
    rw [lintegral_tsum hEmeas]
    have hk : ∀ k, ∫⁻ x, (2 : ℝ≥0∞) ^ k * ‖∑ n ∈ dblBlock k, a n * φ n x‖ₑ ^ 2 ∂μ ≤
        2 * ∑ n ∈ dblBlock k, f n := by
      intro k
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), hE k,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      calc (2 : ℝ≥0∞) ^ k * ‖a n‖ₑ ^ 2 ≤ 2 * ENNReal.ofReal (Real.log (n + 1)) * ‖a n‖ₑ ^ 2 := by
            gcongr
            exact two_pow_le_ofReal hn
        _ = 2 * f n := by rw [mul_assoc]
    refine ne_top_of_le_ne_top (b := 2 * ∑' n, f n) ?_ ?_
    · exact ENNReal.mul_ne_top (by norm_num) hftsum
    · calc _ ≤ ∑' k, 2 * ∑ n ∈ dblBlock k, f n := tsum_le_tsum hk
        _ = 2 * ∑' k, ∑ n ∈ dblBlock k, f n := ENNReal.tsum_mul_left
        _ ≤ 2 * ∑' n, f n := by gcongr
  have hae2 : ∀ᵐ x ∂μ, Summable fun k => ‖∑ n ∈ dblBlock k, a n * φ n x‖ := by
    have hlt := ae_lt_top' (AEMeasurable.tsum hEmeas) hint2
    filter_upwards [hlt] with x hx
    have hgeom : ∑' k : ℕ, ((2 : ℝ≥0∞) ^ k)⁻¹ ≠ ∞ := by
      simp only [ENNReal.inv_pow]
      rw [ENNReal.tsum_geometric]
      refine ENNReal.inv_ne_top.2 ?_
      exact fun h0 => absurd (tsub_eq_zero_iff_le.1 h0)
        (not_le.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))
    have h1 : ∑' k, ‖∑ n ∈ dblBlock k, a n * φ n x‖ₑ ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_
        (tsum_le_tsum fun k => enorm_le_inv_add k (∑ n ∈ dblBlock k, a n * φ n x))
      rw [tsum_add]
      exact ENNReal.add_ne_top.2 ⟨hgeom, hx.ne⟩
    have h2 := ENNReal.summable_toReal h1
    simpa only [toReal_eNorm] using h2
  filter_upwards [hae1, hae2] with x hx1 hx2
  exact exists_tendsto_of_dblBlock (u := fun n => a n * φ n x) hx1 hx2

/-- A PC-multiplier is an RC-multiplier (tex:1262-1263). -/
theorem IsPCMultiplier.isRCMultiplier {w : ℕ → ℝ} (h : IsPCMultiplier φ w)
    (hφ : Orthonormal ℂ φ) : IsRCMultiplier φ w := by
  intro σ hσ
  have h1 := h (fun m => {σ m}) (fun _ => 1)
    (fun i j hij => Finset.disjoint_singleton.2 (fun hh => hij (hσ hh)))
    (by
      have hc : Orthonormal ℂ (fun m => φ (σ m)) := hφ.comp σ hσ
      simpa only [Finset.sum_singleton, one_smul] using hc)
  simpa only [Finset.sum_singleton, one_smul] using h1

/-- An RC-multiplier is a Weyl multiplier. -/
theorem IsRCMultiplier.isWeylMultiplier {w : ℕ → ℝ} (h : IsRCMultiplier φ w) :
    IsWeylMultiplier φ w :=
  h id Function.injective_id

end FourierHaarMultipliers
