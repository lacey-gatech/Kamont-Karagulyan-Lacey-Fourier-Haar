-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsShellPolynomialSystem
public import FourierHaarMultipliers.Frozen.RectangleShell
public import FourierHaarMultipliers.LogMaximalBound
import FourierHaarMultipliers.TorusSeries
import FourierHaarMultipliers.TorusHaar
import FourierHaarMultipliers.ShellMaximal
import FourierHaarMultipliers.Frozen.TorusHaarBlock
import FourierHaarMultipliers.Frozen.TorusMaximalEquivalence

/-!
# The inequality (t8) for the shell polynomials of Corollary C1

Source: tex:1298-1357 (blueprint `docs/BLUEPRINT-PHASE7-2026-12-12.md`, Sections 3 and 4). The
frequency sets of the polynomials are unions of shells of blocks, so `∑_𝐧 λ_m(𝐧) 𝒯_𝐧` applied to
a combination of the polynomials is a partial sum, and `∑_𝐧 λ_m(𝐧) ΔH_𝐧` is a sum over finitely
many shells; Theorem T3 at `p = 2` transfers the maximal inequality for shells
(`exists_shell_maximal_le`).
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem exists_freqIndex_eq (m : ℕ) : ∃ z : ℤ, freqIndex z = m := by
  cases m with
  | zero => exact ⟨0, by simp [freqIndex]⟩
  | succ m => exact ⟨2 ^ m, by simp [freqIndex, Nat.size_pow]⟩

private theorem exists_freqVec_eq (n : Fin d → ℕ) : ∃ j : Fin d → ℤ, freqVec j = n := by
  choose z hz using fun i => exists_freqIndex_eq (n i)
  exact ⟨z, funext hz⟩

private theorem rectangleShell_subset_Iic (r : ℕ → Fin d → ℕ) (l : ℕ) :
    rectangleShell r l ⊆ Finset.Iic (r l) := by
  cases l with
  | zero => exact Finset.Subset.refl _
  | succ m => exact Finset.sdiff_subset

private theorem rectangleShell_disjoint {r : ℕ → Fin d → ℕ} (hr : ∀ i, Monotone fun m => r m i)
    {l l' : ℕ} (h : l < l') : Disjoint (rectangleShell r l) (rectangleShell r l') := by
  obtain ⟨m, rfl⟩ : ∃ m, l' = m + 1 := ⟨l' - 1, by omega⟩
  have h1 : rectangleShell r l ⊆ Finset.Iic (r m) :=
    (rectangleShell_subset_Iic r l).trans
      (Finset.Iic_subset_Iic.2 fun i => hr i (by omega))
  exact Finset.disjoint_sdiff.mono_left h1

private theorem mem_blockUnion_iff {n : Fin d → ℕ} {j : Fin d → ℤ} :
    (j ∈ {j : Fin d → ℤ | ∀ i, j i ∈ frequencyBlock (n i)}) ↔ freqVec j = n := by
  change (∀ i, j i ∈ frequencyBlock (n i)) ↔ _
  simp only [mem_frequencyBlock_iff, funext_iff]

/-- The combinatorics of (t8): the sets of shells `J k` and their effect on the frequencies. -/
private theorem exists_shell_sets {r : ℕ → Fin d → ℕ} (hr : ∀ i, Monotone fun m => r m i)
    {G : ℕ → Finset (Fin d → ℤ)} (hG : Pairwise (Function.onFun Disjoint G))
    (hL : ∀ m, ∃ L : Set ℕ, (G m : Set (Fin d → ℤ)) =
        ⋃ l ∈ L, ⋃ n ∈ rectangleShell r l, {j | ∀ i, j i ∈ frequencyBlock (n i)})
    (N : ℕ) (τ : ℕ → ℕ) (hτ : Set.InjOn τ (Set.Iio N)) :
    ∃ (J : ℕ → Finset ℕ) (L : ℕ), (∀ k, J k ⊆ Finset.range L) ∧ (∀ k, N ≤ k → J k = ∅) ∧
      ∀ k < N, ∀ i < N, ∀ j ∈ G (τ i),
        freqVec j ∈ (J k).biUnion (rectangleShell r) ↔ i ≤ k := by
  classical
  choose Ls hLs using hL
  -- `j ∈ G κ` iff `ν j` lies in a shell of `Ls κ`
  have key : ∀ κ j, j ∈ G κ ↔ ∃ l ∈ Ls κ, freqVec j ∈ rectangleShell r l := by
    intro κ j
    rw [← Finset.mem_coe, hLs κ]
    simp only [Set.mem_iUnion, mem_blockUnion_iff, exists_prop]
    constructor
    · rintro ⟨l, hl, n, hn, rfl⟩
      exact ⟨l, hl, hn⟩
    · rintro ⟨l, hl, hn⟩
      exact ⟨l, hl, _, hn, rfl⟩
  have hshell : ∀ {l l' : ℕ} {n : Fin d → ℕ}, n ∈ rectangleShell r l → n ∈ rectangleShell r l' →
      l = l' := by
    intro l l' n h1 h2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Finset.disjoint_left.1 (rectangleShell_disjoint hr h) h1 h2
    · exact Finset.disjoint_left.1 (rectangleShell_disjoint hr h) h2 h1
  have hfin : ∀ κ, {l | l ∈ Ls κ ∧ (rectangleShell r l).Nonempty}.Finite := by
    intro κ
    have hne : ∀ l : ℕ, ∃ j : Fin d → ℤ, l ∈ Ls κ ∧ (rectangleShell r l).Nonempty →
        freqVec j ∈ rectangleShell r l := by
      intro l
      by_cases hl : l ∈ Ls κ ∧ (rectangleShell r l).Nonempty
      · obtain ⟨j, hj⟩ := exists_freqVec_eq hl.2.choose
        exact ⟨j, fun _ => by rw [hj]; exact hl.2.choose_spec⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose f hf using hne
    refine Set.Finite.of_injOn (f := f) (t := (G κ : Set (Fin d → ℤ))) ?_ ?_ (G κ).finite_toSet
    · intro l hl
      exact (key κ (f l)).2 ⟨l, hl.1, hf l hl⟩
    · intro l hl l' hl' h
      exact hshell (hf l hl) (h ▸ hf l' hl')
  set A : ℕ → Finset ℕ := fun κ => (hfin κ).toFinset with hA
  have hmemA : ∀ κ l, l ∈ A κ ↔ l ∈ Ls κ ∧ (rectangleShell r l).Nonempty := by
    intro κ l
    simp only [hA, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  let J : ℕ → Finset ℕ := fun k => if k < N then (Finset.range (k + 1)).biUnion fun i => A (τ i)
    else ∅
  have hJ : ∀ k, k < N → ∀ l, l ∈ J k ↔ ∃ i ≤ k, l ∈ A (τ i) := by
    intro k hk l
    simp only [J, hk, ite_true, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩, fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩⟩
  refine ⟨J, ((Finset.range N).biUnion J).sup id + 1, ?_, ?_, ?_⟩
  · intro k l hl
    rw [Finset.mem_range]
    by_cases hk : k < N
    · have : l ≤ ((Finset.range N).biUnion J).sup id :=
        Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, hl⟩)
      omega
    · simp only [J, hk, ite_false] at hl
      exact absurd hl (Finset.notMem_empty _)
  · intro k hk
    simp only [J, show ¬ k < N by omega, ite_false]
  · intro k hk i hi j hj
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨l, hl, hn⟩
      obtain ⟨i', hi', hl'⟩ := (hJ k hk l).1 hl
      have h1 := (hmemA _ _).1 hl'
      have hj' : j ∈ G (τ i') := (key _ _).2 ⟨l, h1.1, hn⟩
      by_contra hlt
      have hne : τ i ≠ τ i' := fun h => hlt (by
        have := hτ (Set.mem_Iio.2 hi) (Set.mem_Iio.2 (by omega : i' < N)) h
        omega)
      exact Finset.disjoint_left.1 (hG hne) hj hj'
    · intro hik
      obtain ⟨l, hl, hn⟩ := (key _ _).1 hj
      exact ⟨l, (hJ k hk l).2 ⟨i, hik, (hmemA _ _).2 ⟨hl, _, hn⟩⟩, hn⟩

variable {Ω : Type*} {m : MeasurableSpace Ω}

private theorem eLpNorm_two_sq {μ : Measure Ω} {F : Ω → ℝ≥0∞} (hF : Measurable F) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ x, F x ^ 2 ∂μ := by
  have := eLpNorm_ennreal_rpow (μ := μ) (p := 2) hF (by norm_num) (by simp)
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using this

private theorem eLpNorm_two_sq_lp {μ : Measure Ω} (g : Lp ℂ 2 μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_rpow_eq_lintegral (μ := μ) (p := 2) (Lp.aestronglyMeasurable g)
    (by norm_num) (by simp)
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using this

/-- The window `Λ` of a set of shells. -/
private noncomputable def shellWindow (r : ℕ → Fin d → ℕ) (J : Finset ℕ) (n : Fin d → ℕ) : ℂ :=
  open scoped Classical in
  if n ∈ J.biUnion (rectangleShell r) then 1 else 0

private theorem norm_shellWindow_le (r : ℕ → Fin d → ℕ) (J : Finset ℕ) (n : Fin d → ℕ) :
    ‖shellWindow r J n‖ ≤ 1 := by
  unfold shellWindow
  split_ifs <;> simp

private theorem tsum_shellWindow_haar {r : ℕ → Fin d → ℕ} (hr : ∀ i, Monotone fun m => r m i)
    (J : Finset ℕ) (g : TorusLp d 2) :
    ∑' n, shellWindow r J n • torusHaarBlock n g =
      ∑ l ∈ J, ∑ n ∈ rectangleShell r l, torusHaarBlock n g := by
  classical
  rw [tsum_eq_sum (s := J.biUnion (rectangleShell r))
    (fun n hn => by simp only [shellWindow, hn, ite_false, zero_smul])]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun n hn => ?_
    have hmem : n ∈ J.biUnion (rectangleShell r) := Finset.mem_biUnion.2 ⟨l, hl, hn⟩
    simp only [shellWindow, hmem, ite_true, one_smul]
  · intro l _ l' _ hll
    rcases Nat.lt_or_gt_of_ne hll with h | h
    · exact rectangleShell_disjoint hr h
    · exact (rectangleShell_disjoint hr h).symm

private theorem sum_exchange {G : ℕ → Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → ℂ}
    {P : ℕ → TorusLp d 2} (hPc : ∀ m, P m = ∑ j ∈ G m, c j • torusChar 2 j) (N : ℕ)
    (τ : ℕ → ℕ) (w : ℕ → ℂ) :
    ∑ j ∈ (Finset.range N).biUnion (fun i => G (τ i)),
      (∑ i ∈ Finset.range N, if j ∈ G (τ i) then w i * c j else 0) • torusChar 2 j =
      ∑ i ∈ Finset.range N, w i • P (τ i) := by
  classical
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2
    (Finset.subset_biUnion_of_mem (fun i => G (τ i)) hi), hPc, Finset.smul_sum]
  simp only [mul_smul]

private theorem tsum_block_window {G : ℕ → Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → ℂ}
    {P : ℕ → TorusLp d 2} (hPc : ∀ m, P m = ∑ j ∈ G m, c j • torusChar 2 j) (N : ℕ)
    (τ : ℕ → ℕ) (a : ℕ → ℂ) (r : ℕ → Fin d → ℕ) (J : Finset ℕ) (k : ℕ) (hk : k < N)
    (hJ : ∀ i < N, ∀ j ∈ G (τ i), freqVec j ∈ J.biUnion (rectangleShell r) ↔ i ≤ k) :
    ∑' n, shellWindow r J n • torusBlock n (∑ i ∈ Finset.range N, a i • P (τ i) : TorusLp d 2) =
      ∑ i ∈ Finset.range (k + 1), a i • P (τ i) := by
  classical
  set s := (Finset.range N).biUnion (fun i => G (τ i)) with hs
  set c' : (Fin d → ℤ) → ℂ := fun j => ∑ i ∈ Finset.range N, if j ∈ G (τ i) then a i * c j else 0
    with hc'
  rw [← sum_exchange hPc N τ a]
  change ∑' n, shellWindow r J n • torusBlock n (∑ j ∈ s, c' j • torusChar 2 j) = _
  rw [(hasSum_torusBlock_trig (p := 2) (shellWindow r J) s c').tsum_eq]
  have hcoef : ∀ j, shellWindow r J (freqVec j) * c' j =
      ∑ i ∈ Finset.range N, if j ∈ G (τ i) then (if i ≤ k then a i else 0) * c j else 0 := by
    intro j
    simp only [hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hj : j ∈ G (τ i)
    · have := hJ i (Finset.mem_range.1 hi) j hj
      simp only [hj, ite_true, shellWindow, this]
      split_ifs <;> simp
    · simp only [hj, ite_false, mul_zero]
  simp only [hcoef]
  rw [sum_exchange hPc N τ (fun i => if i ≤ k then a i else 0)]
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem eNorm_sq_sum {P : ℕ → TorusLp d 2} (hP : Orthonormal ℂ P) {N : ℕ} {τ : ℕ → ℕ}
    (hτ : Set.InjOn τ (Set.Iio N)) (a : ℕ → ℂ) :
    ‖(∑ i ∈ Finset.range N, a i • P (τ i) : TorusLp d 2)‖ₑ ^ 2 =
      ∑ i ∈ Finset.range N, ‖a i‖ₑ ^ 2 := by
  have hv : Orthonormal ℂ fun i : Fin N => P (τ i) :=
    hP.comp (fun i : Fin N => τ i) fun i j h =>
      Fin.ext (hτ (Set.mem_Iio.2 i.2) (Set.mem_Iio.2 j.2) h)
  have h1 := hv.inner_sum (fun i : Fin N => a i) (fun i : Fin N => a i) Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖(∑ i ∈ Finset.range N, a i • P (τ i) : TorusLp d 2)‖ ^ 2 =
      ∑ i ∈ Finset.range N, ‖a i‖ ^ 2 := by
    have e : (∑ i ∈ Finset.range N, a i • P (τ i) : TorusLp d 2) =
        ∑ i : Fin N, a i • P (τ i) :=
      (Fin.sum_univ_eq_sum_range (fun i => a i • P (τ i)) N).symm
    rw [e, ← Fin.sum_univ_eq_sum_range (fun i => ‖a i‖ ^ 2) N]
    simp only [Complex.conj_mul'] at h1
    apply Complex.ofReal_injective
    push_cast
    exact h1
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h2,
    ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private theorem le_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos]
  simpa only [ENNReal.rpow_two] using h

/-- (t8), tex:1310-1350, for every system (r33) with the hypothesis of Corollary C1; the constant
depends on `d` only. -/
theorem exists_hasLogMaximalBound_shellPolynomials (d : ℕ) : ∃ C : ℝ≥0,
    ∀ (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      HasLogMaximalBound P C := by
  obtain ⟨CH, hCH⟩ := exists_shell_maximal_le
  obtain ⟨CT, hCT⟩ := FourierHaarMultipliers.torusMaximalSum_torusBlock_equiv_haar d (p := 2)
    (by norm_num) (by simp)
  refine ⟨CT ^ 2 * CH, ?_⟩
  rintro r P ⟨hr, -, hP, G, c, hG, hL, hPc⟩ N τ a hN hτ
  obtain ⟨J, L, hJL, hJN, hJ⟩ := exists_shell_sets hr hG hL N τ hτ
  obtain ⟨-, -, hmain⟩ := hCT (fun k => shellWindow r (J k))
    (fun k n => norm_shellWindow_le r (J k) n)
  set X : ℝ≥0∞ := CH * ENNReal.ofReal (1 + Real.log N) with hX
  set A : ℝ≥0∞ := X ^ ((1 : ℝ) / 2) with hAdef
  have hA : A ^ 2 = X := by
    rw [hAdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  set Λ : ℕ → (Fin d → ℕ) → ℂ := fun k => shellWindow r (J k) with hΛ
  have haar : ∀ g : TorusLp d 2,
      eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n g) 2 (torusMeasure d) ≤
        A * eLpNorm g 2 (torusMeasure d) := by
    intro g
    have h := hCH r hr N L hN J hJL hJN g
    have hM : torusMaximalSum Λ (fun n => torusHaarBlock n g) = fun t =>
        ⨆ k, ‖(∑ l ∈ J k, ∑ n ∈ rectangleShell r l, torusHaarBlock n g : TorusLp d 2) t‖ₑ := by
      funext t
      simp only [torusMaximalSum, hΛ, tsum_shellWindow_haar hr]
    refine le_of_sq_le ?_
    rw [eLpNorm_two_sq (measurable_torusMaximalSum _ _), mul_pow, hA, eLpNorm_two_sq_lp, hM]
    exact h
  set f : TorusLp d 2 := ∑ i ∈ Finset.range N, a i • P (τ i) with hf
  have trig := (hmain A).1 haar f
  have hMm := measurable_torusMaximalSum Λ fun n => torusBlock n f
  have hsq : ∫⁻ t, (torusMaximalSum Λ (fun n => torusBlock n f) t) ^ 2 ∂torusMeasure d ≤
      ((CT ^ 2 * CH : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + Real.log N) *
        ∑ i ∈ Finset.range N, ‖a i‖ₑ ^ 2 := by
    rw [← eLpNorm_two_sq hMm]
    calc eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) 2 (torusMeasure d) ^ 2
        ≤ (CT * A * eLpNorm f 2 (torusMeasure d)) ^ 2 := by gcongr
      _ = (CT : ℝ≥0∞) ^ 2 * A ^ 2 * eLpNorm f 2 (torusMeasure d) ^ 2 := by ring
      _ = _ := by
        rw [hA, ← Lp.eNorm_def f, hf, eNorm_sq_sum hP hτ a, hX]
        push_cast
        ring
  have hPc' : ∀ m, P m = ∑ j ∈ G m, c j • torusChar 2 j := hPc
  have hae : ∀ᵐ t ∂torusMeasure d, ∀ k < N,
      (∑' n, Λ k n • torusBlock n f : TorusLp d 2) t =
        ∑ i ∈ Finset.range (k + 1), a i * P (τ i) t := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k < N
    · have e : (∑' n, Λ k n • torusBlock n f : TorusLp d 2) =
          ∑ i ∈ Finset.range (k + 1), a i • P (τ i) :=
        tsum_block_window hPc' N τ a r (J k) k hk (hJ k hk)
      have h1 : ∀ᵐ t ∂torusMeasure d, ∀ i, (a i • P (τ i) : TorusLp d 2) t = a i * P (τ i) t :=
        ae_all_iff.2 fun i => by
          filter_upwards [Lp.coeFn_smul (a i) (P (τ i))] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul]
      filter_upwards [Lp.coeFn_finsetSum (Finset.range (k + 1)) fun i => a i • P (τ i), h1]
        with t ht1 ht2
      intro _
      rw [e, ht1]
      simp only [Finset.sum_apply, ht2]
    · exact Filter.Eventually.of_forall fun t h => absurd h hk
  refine le_trans (lintegral_mono_ae ?_) hsq
  filter_upwards [hae] with t ht
  gcongr
  refine iSup₂_le fun M hM => ?_
  cases M with
  | zero => simp
  | succ m =>
    have hm : m < N := by
      have := Set.mem_Iic.1 hM
      omega
    have := ht m hm
    calc ‖∑ i ∈ Finset.range (m + 1), a i * P (τ i) t‖ₑ
        = ‖(∑' n, Λ m n • torusBlock n f : TorusLp d 2) t‖ₑ := by rw [this]
      _ ≤ torusMaximalSum Λ (fun n => torusBlock n f) t :=
        le_iSup (fun k => ‖(∑' n, Λ k n • torusBlock n f : TorusLp d 2) t‖ₑ) m

/-- The hypotheses of Corollary C1 are stable under passing to non-overlapping polynomials
(tex:1352-1357). -/
theorem IsShellPolynomialSystem.sum_smul {r : ℕ → Fin d → ℕ} {P : ℕ → TorusLp d 2}
    (h : IsShellPolynomialSystem r P) {Γ : ℕ → Finset ℕ} {a : ℕ → ℂ}
    (hΓ : Pairwise (Function.onFun Disjoint Γ))
    (ho : Orthonormal ℂ fun m => ∑ j ∈ Γ m, a j • P j) :
    IsShellPolynomialSystem r fun m => ∑ j ∈ Γ m, a j • P j := by
  classical
  obtain ⟨hr, hrt, -, G, c, hG, hL, hPc⟩ := h
  choose Ls hLs using hL
  have hcoef : ∀ m, ∀ j ∈ G m, (if hj : ∃ m, j ∈ G m then a hj.choose * c j else 0) =
      a m * c j := by
    intro m j hj
    have hj' : ∃ m, j ∈ G m := ⟨m, hj⟩
    simp only [hj', ↓reduceDIte]
    have : hj'.choose = m := by
      by_contra hne
      exact Finset.disjoint_left.1 (hG hne) hj'.choose_spec hj
    rw [this]
  refine ⟨hr, hrt, ho, fun i => (Γ i).biUnion G,
    fun j => if hj : ∃ m, j ∈ G m then a hj.choose * c j else 0, ?_, ?_, ?_⟩
  · intro i i' hii'
    simp only [Function.onFun]
    rw [Finset.disjoint_biUnion_left]
    intro m hm
    rw [Finset.disjoint_biUnion_right]
    intro m' hm'
    refine hG fun hmm => ?_
    subst hmm
    exact Finset.disjoint_left.1 (hΓ hii') hm hm'
  · intro i
    refine ⟨⋃ m ∈ (Γ i : Set ℕ), Ls m, ?_⟩
    ext j
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, hLs, exists_prop]
    constructor
    · rintro ⟨m, hm, l, hl, hj⟩
      exact ⟨l, ⟨m, hm, hl⟩, hj⟩
    · rintro ⟨l, ⟨m, hm, hl⟩, hj⟩
      exact ⟨m, hm, l, hl, hj⟩
  · intro i
    rw [Finset.sum_biUnion fun m _ m' _ hne => hG hne]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hPc m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    beta_reduce
    rw [hcoef m j hj, mul_smul]

end FourierHaarMultipliers
