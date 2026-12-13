-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.ShellFiltration
public import FourierHaarMultipliers.Frozen.RectangleShell
public import FourierHaarMultipliers.Frozen.TorusHaarBlock
import FourierHaarMultipliers.Frozen.TorusHaarBlockResolution
import FourierHaarMultipliers.MultiMartingale

/-!
# The Haar bound for shell sums

The `L²` bound for the maximal function of sums of the Haar blocks `ΔH_𝐧` over sets of shells
(tex:1331-1350; blueprint Phase 7, Section 2, "Haar bound"): a finite sum of the `ΔH_𝐧` is a
contraction of `L²(𝕋^d)`, and the maximal function of `N` sums over sets of shells has `L²` norm
at most a constant times `(1 + log N)^{1/2} ‖g‖_2`, by the multi-parameter maximal inequality
for the shell martingale.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

variable {d : ℕ}

private theorem inner_torusHaarBlock (g : TorusLp d 2) (m n : Fin d → ℕ) :
    inner ℂ (torusHaarBlock m g) (torusHaarBlock n g) =
      if m = n then inner ℂ g (torusHaarBlock n g) else 0 := by
  obtain ⟨-, h2, h3, -⟩ := FourierHaarMultipliers.torusHaarBlock_resolution d
    (p := 2) (by norm_num) (by norm_num)
  have key : ∫ t, torusHaarBlock m g t * conj (torusHaarBlock n g t) ∂torusMeasure d =
      ∫ t, g t * conj (torusHaarBlock m (torusHaarBlock n g) t) ∂torusMeasure d :=
    h3 m g (torusHaarBlock n g)
  rw [h2 m n g] at key
  have e1 : inner ℂ (torusHaarBlock m g) (torusHaarBlock n g) =
      conj (∫ t, torusHaarBlock m g t * conj (torusHaarBlock n g t) ∂torusMeasure d) := by
    rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
    ring
  rw [e1, key]
  split_ifs with h
  · rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
    ring
  · have : ∀ᵐ t ∂torusMeasure d, g t * conj ((0 : TorusLp d 2) t) = 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasure d)] with t ht
      rw [ht]
      simp
    rw [integral_congr_ae this]
    simp

/-- Finite sums of the `ΔH_𝐧` are contractions of `L²(𝕋^d)`. -/
theorem norm_sum_torusHaarBlock_le (F : Finset (Fin d → ℕ)) (g : TorusLp d 2) :
    ‖∑ n ∈ F, torusHaarBlock n g‖ ≤ ‖g‖ := by
  set Q : TorusLp d 2 := ∑ n ∈ F, torusHaarBlock n g with hQ
  have h1 : inner ℂ Q Q = inner ℂ g Q := by
    rw [hQ, sum_inner, inner_sum]
    simp only [inner_sum, inner_torusHaarBlock]
    simp
  have h2 : ‖Q‖ ^ 2 ≤ ‖Q‖ * ‖g‖ := by
    have h3 : (‖Q‖ ^ 2 : ℝ) = RCLike.re (inner ℂ Q Q) := by
      rw [inner_self_eq_norm_sq]
    have := h1
    have h4 : RCLike.re (inner ℂ g Q) ≤ ‖g‖ * ‖Q‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [h3, this]
    linarith
  rcases eq_or_lt_of_le (norm_nonneg Q) with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

private theorem lintegral_enorm_sq_eq {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    (f : Lp ℂ 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ‖f‖ₑ ^ 2 := by
  rw [Lp.eNorm_def]
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞)) (f := f) two_ne_zero
    ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2] at h
  rw [h]
  simp only [ENNReal.rpow_two, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem lintegral_enorm_sq_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    (f : Lp ℂ 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
  simp only [ENNReal.rpow_two]
  rw [lintegral_enorm_sq_eq]
  exact ENNReal.pow_lt_top (by rw [Lp.eNorm_def]; exact Lp.eLpNorm_lt_top f)

private theorem add_sq_le (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) (by norm_num)
  simpa only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using this

private theorem sum_piFinset_one {M : Type*} [AddCommMonoid M] (L : ℕ)
    (f : (Fin 1 → ℤ) → M) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (1 : ℤ) L), f n =
      ∑ l ∈ Finset.Icc 1 L, f (fun _ => (l : ℤ)) := by
  refine Finset.sum_nbij' (fun n => (n 0).toNat) (fun l => fun _ => (l : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hn
    have := hn 0
    simp only [Finset.mem_Icc]
    omega
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    omega
  · intro n hn
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hn
    have := hn 0
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    omega
  · intro l hl
    exact Int.toNat_natCast l
  · intro n hn
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hn
    have := hn 0
    congr 1
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    omega

private theorem rectangleShell_disjoint (r : ℕ → Fin d → ℕ)
    (hr : ∀ i, Monotone fun m => r m i)
    {a b : ℕ} (hab : a < b) : Disjoint (rectangleShell r a) (rectangleShell r b) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hmono : Monotone r := fun x y hxy i => hr i hxy
  have h1 : rectangleShell r a ⊆ Finset.Iic (r c) := by
    intro n hn
    have : n ∈ Finset.Iic (r a) := by
      cases a with
      | zero => exact hn
      | succ a => exact (Finset.mem_sdiff.1 hn).1
    exact Finset.mem_Iic.2 ((Finset.mem_Iic.1 this).trans (hmono (by omega)))
  refine Finset.disjoint_left.2 fun n hn1 hn2 => ?_
  have := h1 hn1
  exact (Finset.mem_sdiff.1 hn2).2 this

/-- The bound on the Haar side (tex:1331-1350): the maximal function of `N` sums over sets of shells
has `L²` norm `≲ (1 + log N)^{1/2} ‖g‖_2`. The sets need not be nested. -/
theorem exists_shell_maximal_le : ∃ C : ℝ≥0, ∀ {d : ℕ} (r : ℕ → Fin d → ℕ),
    (∀ i, Monotone fun m => r m i) → ∀ N L : ℕ, 1 ≤ N → ∀ J : ℕ → Finset ℕ,
      (∀ k, J k ⊆ Finset.range L) → (∀ k, N ≤ k → J k = ∅) → ∀ g : TorusLp d 2,
        ∫⁻ t, (⨆ k, ‖(∑ l ∈ J k, ∑ n ∈ rectangleShell r l,
              torusHaarBlock n g : TorusLp d 2) t‖ₑ) ^ 2 ∂torusMeasure d ≤
          C * ENNReal.ofReal (1 + Real.log N) * ∫⁻ t, ‖g t‖ₑ ^ 2 ∂torusMeasure d := by
  obtain ⟨C₁, hC₁⟩ :=
    FourierHaarMultipliers.exists_multiMartingale_maximal_le.{0} 1 (p := 2) (by norm_num)
  refine ⟨2 + 2 * C₁, ?_⟩
  intro d r hr N L hN J hJL hJN g
  set μ := torusMeasure d with hμ
  set D : ℕ → TorusLp d 2 := fun l => ∑ n ∈ rectangleShell r l, torusHaarBlock n g with hD
  set A : ℝ≥0∞ := ∫⁻ t, ‖g t‖ₑ ^ 2 ∂μ with hA
  set B : ℝ≥0∞ := ENNReal.ofReal (1 + Real.log N) with hB
  have hB1 : 1 ≤ B := by
    rw [hB, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have hAg : ∫⁻ t, ‖g t‖ₑ ^ 2 ∂μ = ‖g‖ₑ ^ 2 := lintegral_enorm_sq_eq g
  let 𝒢 : Fin 1 → Filtration ℤ (inferInstance : MeasurableSpace (UnitAddTorus (Fin d))) :=
    fun _ => shellFiltration r hr
  let G : (Fin 1 → ℤ) → UnitAddTorus (Fin d) → ℂ := fun n t =>
    if 1 ≤ n 0 then D (n 0).toNat t else 0
  have hMD : IsMultiMartingaleDifference 𝒢 μ G := by
    intro j n
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h := isMartingaleDifference_shell r hr g
    have e : (fun i => G (Function.update n 0 i)) =
        fun (l : ℤ) (t : UnitAddTorus (Fin d)) =>
          if 1 ≤ l then (∑ n ∈ rectangleShell r l.toNat, torusHaarBlock n g : TorusLp d 2) t
          else 0 := by
      funext i t
      simp only [G, Function.update_self]
      rfl
    rw [e]
    exact h
  have hmeas : ∀ n, AEStronglyMeasurable (G n) μ := by
    intro n
    by_cases h : 1 ≤ n 0
    · simp only [G, h, ite_true]
      exact Lp.aestronglyMeasurable _
    · simp only [G, h, ite_false]
      exact aestronglyMeasurable_const
  have hfin : ∀ n, ∫⁻ x, ‖G n x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    intro n
    by_cases h : 1 ≤ n 0
    · simp only [G, h, ite_true]
      exact lintegral_enorm_sq_lt_top _
    · simp only [G, h, ite_false, eNorm_zero]
      simp
  let Λ : ℕ → (Fin 1 → ℤ) → ℂ := fun k n =>
    if 1 ≤ n 0 ∧ (n 0).toNat ∈ J k then 1 else 0
  have hΛ : Λ ∈ boundedArrays N 1 := by
    refine ⟨fun k n => ?_, fun k hk => ?_⟩
    · simp only [Λ]
      split_ifs <;> simp
    · funext n
      simp only [Λ, hJN k hk]
      simp
  have hmax := hC₁ hMD hmeas hfin (fun _ => Finset.Icc (1 : ℤ) L) N hN Λ hΛ
  have hexp : ((1 : ℕ) : ℝ) * 2 / 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one] at hmax
  simp only [ENNReal.rpow_two] at hmax
  rw [← hB] at hmax
  have hsumG : ∀ x, ∑ n ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (1 : ℤ) L), G n x =
      ∑ l ∈ Finset.Icc 1 L, D l x := by
    intro x
    rw [sum_piFinset_one]
    refine Finset.sum_congr rfl fun l hl => ?_
    have : 1 ≤ (l : ℤ) := by have := (Finset.mem_Icc.1 hl).1; exact_mod_cast this
    simp only [G, this, ite_true, Int.toNat_natCast]
  have hsumΛ : ∀ k x, ∑ n ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (1 : ℤ) L),
      Λ k n * G n x = ∑ l ∈ Finset.Icc 1 L, if l ∈ J k then D l x else 0 := by
    intro k x
    rw [sum_piFinset_one]
    refine Finset.sum_congr rfl fun l hl => ?_
    have : 1 ≤ (l : ℤ) := by have := (Finset.mem_Icc.1 hl).1; exact_mod_cast this
    simp only [Λ, G, this, true_and, ite_true, Int.toNat_natCast]
    split_ifs <;> simp
  have hsplit : ∀ k x, ∑ l ∈ J k, D l x = (if 0 ∈ J k then D 0 x else 0) +
      ∑ n ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (1 : ℤ) L), Λ k n * G n x := by
    intro k x
    rw [hsumΛ]
    have hsub : J k ⊆ insert 0 (Finset.Icc 1 L) := by
      intro l hl
      have := Finset.mem_range.1 (hJL k hl)
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 L := by simp
    rw [← Finset.inter_eq_right.2 hsub, ← Finset.sum_ite_mem, Finset.sum_insert h0]
    simp only [Finset.inter_eq_right.2 hsub]
  have hae : ∀ᵐ x ∂μ, ∀ s : Finset ℕ,
      (∑ l ∈ s, D l : TorusLp d 2) x = ∑ l ∈ s, D l x := by
    rw [ae_all_iff]
    intro s
    filter_upwards [Lp.coeFn_finsetSum s D] with x hx
    rw [hx, Finset.sum_apply]
  set M : UnitAddTorus (Fin d) → ℝ≥0∞ := fun x =>
    ⨆ k, ‖∑ n ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (1 : ℤ) L),
      Λ k n * G n x‖ₑ
    with hM
  have hpt : ∀ᵐ x ∂μ,
      (⨆ k, ‖(∑ l ∈ J k, D l : TorusLp d 2) x‖ₑ) ≤ ‖D 0 x‖ₑ + M x := by
    filter_upwards [hae] with x hx
    refine iSup_le fun k => ?_
    rw [hx, hsplit k x]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs <;> simp
    · exact le_iSup (fun k => ‖∑ n ∈ Fintype.piFinset
        (fun _ : Fin 1 => Finset.Icc (1 : ℤ) L), Λ k n * G n x‖ₑ) k
  have hD0m : Measurable fun x => ‖D 0 x‖ₑ ^ 2 :=
    ((Lp.stronglyMeasurable (D 0)).measurable.eNorm).pow_const _
  have h1 : ∫⁻ x, (⨆ k, ‖(∑ l ∈ J k, D l : TorusLp d 2) x‖ₑ) ^ 2 ∂μ ≤
      2 * (∫⁻ x, ‖D 0 x‖ₑ ^ 2 ∂μ + ∫⁻ x, M x ^ 2 ∂μ) := by
    rw [← lintegral_add_left hD0m, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae (hpt.mono fun x hx => ?_)
    calc (⨆ k, ‖(∑ l ∈ J k, D l : TorusLp d 2) x‖ₑ) ^ 2 ≤ (‖D 0 x‖ₑ + M x) ^ 2 := by gcongr
      _ ≤ _ := add_sq_le _ _
  have hD0 : ∫⁻ x, ‖D 0 x‖ₑ ^ 2 ∂μ ≤ A := by
    rw [lintegral_enorm_sq_eq, hA, hAg]
    have := norm_sum_torusHaarBlock_le (rectangleShell r 0) g
    gcongr
    exact eNorm_le_iff_norm_le.2 this
  have hdisj : (↑(Finset.Icc 1 L) : Set ℕ).PairwiseDisjoint (rectangleShell r) := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact rectangleShell_disjoint r hr h
    · exact (rectangleShell_disjoint r hr h).symm
  have hQ : (∑ l ∈ Finset.Icc 1 L, D l : TorusLp d 2) =
      ∑ n ∈ (Finset.Icc 1 L).biUnion (rectangleShell r), torusHaarBlock n g :=
    (Finset.sum_biUnion hdisj).symm
  have hG2 : ∫⁻ x, ‖∑ n ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (1 : ℤ) L), G n x‖ₑ ^ 2
      ∂μ ≤ A := by
    have : ∫⁻ x, ‖∑ n ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (1 : ℤ) L), G n x‖ₑ ^ 2
        ∂μ = ∫⁻ x, ‖(∑ l ∈ Finset.Icc 1 L, D l : TorusLp d 2) x‖ₑ ^ 2 ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hsumG, hx]
    rw [this, lintegral_enorm_sq_eq, hA, hAg, hQ]
    have := norm_sum_torusHaarBlock_le ((Finset.Icc 1 L).biUnion (rectangleShell r)) g
    gcongr
    exact eNorm_le_iff_norm_le.2 this
  have h2 : ∫⁻ x, M x ^ 2 ∂μ ≤ C₁ * B * A := hmax.trans (by gcongr)
  have hAB : A ≤ B * A := by
    calc A = 1 * A := (one_mul _).symm
      _ ≤ B * A := by gcongr
  calc _ ≤ 2 * (A + C₁ * B * A) := h1.trans (by gcongr)
    _ ≤ 2 * (B * A + C₁ * B * A) := by gcongr
    _ = _ := by push_cast; ring

end FourierHaarMultipliers
