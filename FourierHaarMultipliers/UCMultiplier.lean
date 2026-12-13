-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsUCMultiplier
public import FourierHaarMultipliers.LogMaximalBound
public import FourierHaarMultipliers.WeylMultiplier

/-!
# From the maximal inequality (t8) to UC-multipliers

If `φ` has the maximal bound `HasLogMaximalBound φ C` and `w` is positive, non-decreasing and
satisfies (a4) `∑ 1 / ((n + 1) w_n) < ∞`, then `w` is a UC-multiplier for `φ` (tex:1222-1224,
1244-1246, 1310-1314; blueprint Section 1, (1b)). The proof splits the indices into `{0}` and
the blocks `2^(2^k) ≤ n + 1 < 2^(2^(k+1))`, applies the maximal bound to each block and sums
the maxima by the inequality `2 m ≤ 1 / d + d m²`.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {φ : ℕ → Lp ℂ 2 μ} {C : ℝ≥0}

private lemma sum_le_tail (M : ℕ → ℝ≥0∞) (t : Finset ℕ) (K : ℕ) (ht : ∀ k ∈ t, K ≤ k) :
    ∑ k ∈ t, M k ≤ ∑' j, M (j + K) := by
  have h1 : ∑ k ∈ t, M k = ∑ k ∈ t, M ((k - K) + K) :=
    Finset.sum_congr rfl fun k hk => by rw [Nat.sub_add_cancel (ht k hk)]
  rw [h1, ← Finset.sum_image (f := fun j => M (j + K))]
  · exact sum_le_tsum _
  · intro x hx y hy hxy
    have := ht x hx
    have := ht y hy
    simp only at hxy
    omega

private lemma cauchy_of_blocks (f : ℕ → ℂ) (b : ℕ → ℕ) (s : ℕ → Finset ℕ)
    (hs : ∀ n k, n ∈ s k ↔ b n = k)
    (h : ∑' k, (⨆ N : ℕ, ‖∑ n ∈ Finset.range N with n ∈ s k, f n‖ₑ) ≠ ⊤) :
    ∃ l : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 l) := by
  set M : ℕ → ℝ≥0∞ := fun k => ⨆ N : ℕ, ‖∑ n ∈ Finset.range N with n ∈ s k, f n‖ₑ with hM
  have hMle : ∀ k N, ‖∑ n ∈ Finset.range N with n ∈ s k, f n‖ₑ ≤ M k :=
    fun k N => le_iSup (fun N : ℕ => ‖∑ n ∈ Finset.range N with n ∈ s k, f n‖ₑ) N
  refine cauchySeq_tendsto_of_complete ?_
  rw [EMetric.cauchySeq_iff]
  intro ε hε
  have htail := ENNReal.tendsto_sum_nat_add M h
  obtain ⟨K, hK⟩ : ∃ K, ∑' k, M (k + K) < ε / 2 :=
    (htail.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists
  have hfin : ∃ N0, ∀ n, b n < K → n < N0 := by
    have : ({n | b n < K} : Set ℕ).Finite := by
      have : ({n | b n < K} : Set ℕ) = ⋃ k ∈ Finset.range K, ((s k : Finset ℕ) : Set ℕ) := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, hs,
          exists_prop, exists_eq_right']
      rw [this]
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => Finset.finite_toSet _
    obtain ⟨N0, hN0⟩ := this.bddAbove
    exact ⟨N0 + 1, fun n hn => Nat.lt_succ_of_le (hN0 hn)⟩
  obtain ⟨N0, hN0⟩ := hfin
  have key : ∀ m n, N0 ≤ m → m ≤ n →
      edist (∑ i ∈ Finset.range m, f i) (∑ i ∈ Finset.range n, f i) < ε := by
    intro m n hm hmn
    rw [edist_comm, eDist_eq_eNorm_sub, ← Finset.sum_Ico_eq_sub _ hmn]
    set I := Finset.Ico m n with hI
    have hmaps : ∀ x ∈ I, b x ∈ I.image b := fun x hx => Finset.mem_image_of_mem b hx
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hkK : ∀ k ∈ I.image b, K ≤ k := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
      by_contra hlt
      have := hN0 x (not_le.1 hlt)
      have := (Finset.mem_Ico.1 hx).1
      omega
    have hblock : ∀ k, ∑ x ∈ I with b x = k, f x =
        ∑ i ∈ Finset.range n with i ∈ s k, f i - ∑ i ∈ Finset.range m with i ∈ s k, f i := by
      intro k
      simp only [Finset.sum_filter, hs]
      rw [← Finset.sum_Ico_eq_sub (fun i => if b i = k then f i else 0) hmn]
    calc ‖∑ k ∈ I.image b, ∑ x ∈ I with b x = k, f x‖ₑ
        ≤ ∑ k ∈ I.image b, ‖∑ x ∈ I with b x = k, f x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ k ∈ I.image b, (M k + M k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [hblock k]
          exact eNorm_sub_le.trans (add_le_add (hMle k n) (hMle k m))
      _ = ∑ k ∈ I.image b, M k + ∑ k ∈ I.image b, M k := Finset.sum_add_distrib
      _ ≤ ∑' j, M (j + K) + ∑' j, M (j + K) :=
          add_le_add (sum_le_tail M _ K hkK) (sum_le_tail M _ K hkK)
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hK hK
      _ = ε := ENNReal.add_halves ε
  refine ⟨N0, fun m hm n hn => ?_⟩
  rcases le_total m n with hmn | hmn
  · exact key m n hm hmn
  · rw [edist_comm]; exact key n m hn hmn


/-- left endpoints of the blocks -/
private def lo : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ 2 ^ k - 1

private lemma lo_lt_succ (k : ℕ) : lo k < lo (k + 1) := by
  cases k with
  | zero => simp [lo]
  | succ k =>
    have h1 : 1 ≤ 2 ^ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ 2 ^ k < 2 ^ 2 ^ (k + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    simp only [lo]
    omega

private lemma lo_strictMono : StrictMono lo := strictMono_nat_of_lt_succ lo_lt_succ

private lemma lt_lo_succ_self (n : ℕ) : n < lo (n + 1) := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n < 2 ^ 2 ^ n := Nat.lt_two_pow_self
  simp only [lo]
  omega

private lemma exists_blk (n : ℕ) : ∃ k, n < lo (k + 1) := ⟨n, lt_lo_succ_self n⟩

/-- the block index -/
private noncomputable def blk (n : ℕ) : ℕ := Nat.find (exists_blk n)

private lemma mem_Ico_lo_iff (n k : ℕ) : n ∈ Finset.Ico (lo k) (lo (k + 1)) ↔ blk n = k := by
  have hlt : n < lo (blk n + 1) := Nat.find_spec (exists_blk n)
  have hge : lo (blk n) ≤ n := by
    rcases Nat.eq_zero_or_pos (blk n) with h | h
    · rw [h]; simp [lo]
    · obtain ⟨j, hj⟩ : ∃ j, blk n = j + 1 := ⟨blk n - 1, by omega⟩
      have := Nat.find_min (exists_blk n) (m := j) (show j < blk n by omega)
      rw [hj]
      omega
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : lo (blk n + 1) ≤ lo k := lo_strictMono.monotone (by omega)
      omega
    · have : lo (k + 1) ≤ lo (blk n) := lo_strictMono.monotone (by omega)
      omega
  · rintro rfl
    exact ⟨hge, hlt⟩

private lemma harm (i : ℕ) : ∀ j, i ≤ j →
    ((j : ℝ) - i) / 2 ≤ ∑ n ∈ Finset.Ico (2 ^ i - 1 : ℕ) (2 ^ j - 1), 1 / ((n : ℝ) + 1) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hp1 : 2 ^ i - 1 ≤ 2 ^ j - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hij) 1
    have hp2 : 2 ^ j - 1 ≤ 2 ^ (j + 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1
    rw [← Finset.sum_Ico_consecutive _ hp1 hp2]
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hcard : (Finset.Ico (2 ^ j - 1) (2 ^ (j + 1) - 1)).card = 2 ^ j := by
      rw [Nat.card_Ico, pow_succ]; omega
    have hlow : (Finset.Ico (2 ^ j - 1) (2 ^ (j + 1) - 1)).card • (1 / ((2 : ℝ) ^ (j + 1))) ≤
        ∑ n ∈ Finset.Ico (2 ^ j - 1 : ℕ) (2 ^ (j + 1) - 1), 1 / ((n : ℝ) + 1) := by
      apply Finset.card_nsmul_le_sum
      intro x hx
      have hx2 := (Finset.mem_Ico.1 hx).2
      have hx3 : x + 1 ≤ 2 ^ (j + 1) := by
        have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
        omega
      have : ((x : ℝ) + 1) ≤ 2 ^ (j + 1) := by exact_mod_cast hx3
      exact one_div_le_one_div_of_le (by positivity) this
    rw [hcard, nsmul_eq_mul] at hlow
    have : ((2 ^ j : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (j + 1)) = 1 / 2 := by
      push_cast
      rw [pow_succ]
      field_simp
    push_cast at ih ⊢
    linarith

private lemma summable_blockWeights {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hmono : Monotone w)
    (hsum : Summable fun n : ℕ => 1 / (((n : ℝ) + 1) * w n)) :
    Summable fun k : ℕ => (1 + 2 ^ k : ℝ) / w (lo k) := by
  set f : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) * w n) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by have := hw n; positivity
  set F : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ico (lo k) (lo (k + 1)), f n with hF
  have hpart : ∀ K, ∑ k ∈ Finset.range K, F k = ∑ n ∈ Finset.range (lo K), f n := by
    intro K
    induction K with
    | zero => simp [lo]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, hF]
      simp only
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _)
        (lo_lt_succ K).le]
  have hFs : Summable F := by
    refine summable_of_sum_range_le (c := ∑' n, f n)
      (fun k => Finset.sum_nonneg fun n _ => hf0 n) fun K => ?_
    rw [hpart]
    exact hsum.sum_le_tsum _ fun n _ => hf0 n
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) ((hFs.comp_injective
    (add_left_injective 1)).mul_left 16)
  · have := hw (lo (j + 2)); positivity
  · -- bound for k = j + 2
    have hwpos := hw (lo (j + 2))
    have hH := harm (2 ^ j) (2 ^ (j + 1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hF1 : (2 : ℝ) ^ j / 2 / w (lo (j + 2)) ≤ F (j + 1) := by
      have h1 : ∑ n ∈ Finset.Ico (lo (j + 1)) (lo (j + 2)), 1 / ((n : ℝ) + 1) / w (lo (j + 2)) ≤
          F (j + 1) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn2 := (Finset.mem_Ico.1 hn).2
        have hwn : w n ≤ w (lo (j + 2)) := hmono (by omega)
        have hwn0 := hw n
        rw [hf, div_div]
        simp only
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hwn (by positivity)
      rw [← Finset.sum_div] at h1
      refine le_trans (div_le_div_of_nonneg_right ?_ hwpos.le) h1
      have hH' : (((2 ^ (j + 1) : ℕ) : ℝ) - ((2 ^ j : ℕ) : ℝ)) / 2 ≤
          ∑ n ∈ Finset.Ico (lo (j + 1)) (lo (j + 2)), 1 / ((n : ℝ) + 1) := hH
      push_cast at hH'
      rw [pow_succ] at hH'
      linarith
    have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hq : (1 + 2 ^ (j + 2) : ℝ) ≤ 8 * 2 ^ j := by
      rw [pow_add]; nlinarith
    calc (1 + 2 ^ (j + 2) : ℝ) / w (lo (j + 2)) ≤ 8 * 2 ^ j / w (lo (j + 2)) :=
          div_le_div_of_nonneg_right hq hwpos.le
      _ = 16 * ((2 : ℝ) ^ j / 2 / w (lo (j + 2))) := by ring
      _ ≤ 16 * F (j + 1) := by linarith
      _ = _ := rfl


private lemma amgm_enn (d : ℝ) (hd : 0 < d) (m : ℝ≥0∞) :
    2 * m ≤ ENNReal.ofReal (1 / d) + ENNReal.ofReal d * m ^ 2 := by
  by_cases hm : m = ⊤
  · subst hm
    have hd' : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.2 hd).ne'
    rw [ENNReal.top_pow (by norm_num), ENNReal.mul_top hd']
    simp
  · obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ m = ENNReal.ofReal r :=
      ⟨m.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hm).symm⟩
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_add
        (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := div_nonneg (sq_nonneg (d * r - 1)) hd.le
    have h2 : (d * r - 1) ^ 2 / d = 1 / d + d * r ^ 2 - 2 * r := by field_simp; ring
    linarith

/-- From (t8) to UC-multipliers (blueprint 1b; replaces the theorem quoted at tex:1244-1246). -/
theorem HasLogMaximalBound.isUCMultiplier (h : HasLogMaximalBound φ C) {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) (hmono : Monotone w)
    (hsum : Summable fun n : ℕ => 1 / (((n : ℝ) + 1) * w n)) : IsUCMultiplier φ w := by
  intro a ha σ
  set b : ℕ → ℕ := fun n => blk (σ n) with hb
  set s : ℕ → Finset ℕ := fun k => (Finset.Ico (lo k) (lo (k + 1))).map σ.symm.toEmbedding
    with hsdef
  have hs : ∀ n k, n ∈ s k ↔ b n = k := by
    intro n k
    simp only [hsdef, Finset.mem_map_equiv, Equiv.symm_symm, mem_Ico_lo_iff, hb]
  set Mk : Ω → ℕ → ℝ≥0∞ := fun x k =>
    ⨆ N : ℕ, ‖∑ n ∈ Finset.range N with n ∈ s k, a (σ n) * φ (σ n) x‖ₑ with hMk
  set dd : ℕ → ℝ := fun k => w (lo k) / (1 + 2 ^ k) with hdd
  have hdd0 : ∀ k, 0 < dd k := fun k => div_pos (hw _) (by positivity)
  have hdd_sum : Summable fun k => 1 / dd k := by
    refine (summable_blockWeights hw hmono hsum).congr fun k => ?_
    simp only [hdd, one_div_div]
  set g : ℕ → ℝ≥0∞ := fun n => ‖a (σ n)‖ₑ ^ 2 * ENNReal.ofReal (w (σ n)) with hg
  -- step A
  have hA : ∀ k, ∫⁻ x, (Mk x k) ^ 2 ∂μ ≤
      C * ENNReal.ofReal (1 + 2 ^ k) * ∑ n ∈ s k, ‖a (σ n)‖ₑ ^ 2 := by
    intro k
    rcases (s k).eq_empty_or_nonempty with hempty | hne
    · have : ∀ x, Mk x k = 0 := fun x => by
        simp only [hMk, hempty, Finset.notMem_empty, Finset.filter_false, Finset.sum_empty,
          eNorm_zero, ciSup_const]
      simp [this]
    · refine (h.comp σ.injective |>.lintegral_iSup_filter_le hne (fun n => a (σ n))).trans ?_
      gcongr
      have hcard_pos : (0 : ℝ) < (s k).card := by exact_mod_cast hne.card_pos
      have hcard_le : ((s k).card : ℝ) ≤ 2 ^ 2 ^ k := by
        have : (s k).card ≤ 2 ^ 2 ^ k := by
          simp only [hsdef, Finset.card_map, Nat.card_Ico]
          have : lo (k + 1) ≤ 2 ^ 2 ^ k := Nat.sub_le _ _
          omega
        exact_mod_cast this
      have hlog : Real.log ((s k).card) ≤ 2 ^ k := by
        calc Real.log ((s k).card) ≤ Real.log (2 ^ 2 ^ k) := Real.log_le_log hcard_pos hcard_le
          _ = 2 ^ k * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 2 ^ k * 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
            gcongr
            linarith
          _ = 2 ^ k := mul_one _
      linarith
  -- step B
  have hB : ∀ k, ENNReal.ofReal (dd k) * ∫⁻ x, (Mk x k) ^ 2 ∂μ ≤ C * ∑ n ∈ s k, g n := by
    intro k
    have hmul : ENNReal.ofReal (dd k) * ENNReal.ofReal (1 + 2 ^ k) =
        ENNReal.ofReal (w (lo k)) := by
      rw [← ENNReal.ofReal_mul (hdd0 k).le]
      congr 1
      simp only [hdd]
      field_simp
    calc ENNReal.ofReal (dd k) * ∫⁻ x, (Mk x k) ^ 2 ∂μ
        ≤ ENNReal.ofReal (dd k) *
          (C * ENNReal.ofReal (1 + 2 ^ k) * ∑ n ∈ s k, ‖a (σ n)‖ₑ ^ 2) := by
          gcongr; exact hA k
      _ = C * (ENNReal.ofReal (dd k) * ENNReal.ofReal (1 + 2 ^ k)) *
          ∑ n ∈ s k, ‖a (σ n)‖ₑ ^ 2 := by ring
      _ = C * ∑ n ∈ s k, ENNReal.ofReal (w (lo k)) * ‖a (σ n)‖ₑ ^ 2 := by
          rw [hmul, mul_assoc, Finset.mul_sum]
      _ ≤ C * ∑ n ∈ s k, g n := by
          gcongr with n hn
          have hbn : σ n ∈ Finset.Ico (lo k) (lo (k + 1)) := by
            rw [mem_Ico_lo_iff]; exact (hs n k).1 hn
          refine (mul_comm _ _).le.trans ?_
          change _ ≤ ‖a (σ n)‖ₑ ^ 2 * ENNReal.ofReal (w (σ n))
          gcongr
          exact hmono (Finset.mem_Ico.1 hbn).1
  -- step C
  have hg_tsum : ∑' n, g n ≠ ⊤ := by
    have h1 : ∑' n, g n = ∑' n, ‖a n‖ₑ ^ 2 * ENNReal.ofReal (w n) :=
      σ.tsum_eq (fun n => ‖a n‖ₑ ^ 2 * ENNReal.ofReal (w n))
    rw [h1]
    have h2 : ∀ n, ‖a n‖ₑ ^ 2 * ENNReal.ofReal (w n) = ENNReal.ofReal (‖a n‖ ^ 2 * w n) := by
      intro n
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hw n; positivity) ha]
    exact ENNReal.ofReal_ne_top
  have hfib : ∑' k, ∑ n ∈ s k, g n = ∑' n, g n := by
    rw [← tsum_fiberwise g b]
    refine tsum_congr fun k => ?_
    rw [← Finset.tsum_subtype' (s k) g]
    exact tsum_congr_set_coe g (by ext n; simp [hs])
  have hC : ∑' k, ENNReal.ofReal (dd k) * ∫⁻ x, (Mk x k) ^ 2 ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hB)
    rw [ENNReal.tsum_mul_left, hfib]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hg_tsum
  have hmeas : ∀ k, AEMeasurable (fun x => Mk x k) μ := by
    intro k
    refine AEMeasurable.iSup fun N => ?_
    refine AEStronglyMeasurable.eNorm ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
      (Lp.aestronglyMeasurable (φ (σ n))).const_mul _
  set T : Ω → ℝ≥0∞ := fun x => ∑' k, ENNReal.ofReal (dd k) * (Mk x k) ^ 2 with hT
  have hterm : ∀ k, AEMeasurable (fun x => ENNReal.ofReal (dd k) * (Mk x k) ^ 2) μ :=
    fun k => ((hmeas k).pow_const 2).const_mul _
  have hTmeas : AEMeasurable T μ := AEMeasurable.tsum hterm
  have hTint : ∫⁻ x, T x ∂μ ≠ ⊤ := by
    simp only [hT]
    rw [lintegral_tsum hterm]
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact hC
  have hae : ∀ᵐ x ∂μ, T x < ⊤ := ae_lt_top' hTmeas hTint
  filter_upwards [hae] with x hx
  refine cauchy_of_blocks (fun n => a (σ n) * φ (σ n) x) b s hs ?_
  have h2 : 2 * ∑' k, Mk x k ≤ ∑' k, ENNReal.ofReal (1 / dd k) + T x := by
    rw [← ENNReal.tsum_mul_left, hT]
    simp only
    rw [← tsum_add]
    exact tsum_le_tsum fun k => amgm_enn (dd k) (hdd0 k) _
  have h3 : ∑' k, ENNReal.ofReal (1 / dd k) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := hdd0 k; positivity) hdd_sum]
    exact ENNReal.ofReal_ne_top
  have hle : ∑' k, Mk x k ≤ 2 * ∑' k, Mk x k :=
    le_mul_of_one_le_left zero_le one_le_two
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h3, hx.ne⟩) (hle.trans h2)

end FourierHaarMultipliers
