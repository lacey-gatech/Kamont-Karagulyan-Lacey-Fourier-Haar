-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.NearField
public import FourierHaarMultipliers.MaximalFunctionAPI
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The concentric dilates `J_k = 2^k J_0` and the annulus decomposition (tex:416-421)

The proof of Lemma 2.3 opens (tex:416-421) by dilating the near field
`J_0 = J_0(n, x)` concentrically: `J_k := 2^k J_0` for `k ≥ 1`, so that
`|J_k| ∼ 2^{k-n}` and `|t - x| ≳ 2^{k-n}` for `t ∈ J_k ∖ J_{k-1}`, and then
splits `∫_ℝ = ∫_{J_0} + ∑_{k ≥ 1} ∫_{J_k ∖ J_{k-1}}`.

* `nearFieldDilate k n x` is the dilate `J_k = 2^k J_0(n, x)`: the half-open
  interval of length `18 · 2^k · 2^{-n}` concentric with the near field,
  whose center is `dyadicLeft (n-1) x + 2^{-n}`. `nearFieldDilate_zero`
  identifies `J_0` with `nearField n x`.

* **Annulus indexing convention.** Annuli are indexed as
  `nearFieldDilate (k + 1) n x \ nearFieldDilate k n x` for `k : ℕ`, i.e. the
  source's `J_k ∖ J_{k-1}` for `k ≥ 1` is here `J_{k+1} ∖ J_k` for `k ≥ 0`.
  This avoids `ℕ`-subtraction. Consumers should follow this indexing.

* Distance floor: `abs_sub_ge_of_notMem_nearFieldDilate` and
  `abs_sub_ge_of_mem_annulus` give `8 · 2^k · 2^{-n} ≤ |x - t|` for
  `t ∉ J_k` (in particular on the annulus `J_{k+1} ∖ J_k`), the quantified
  form of `|t - x| ≳ 2^{k-n}`.

* Diameter control: `exists_Ioo_nearFieldDilate_subset` packages `J_k` inside
  an open interval containing `x` of length at most `19 · 2^k · 2^{-n}`, and
  `setLIntegral_nearFieldDilate_le_maximalFunction` is the resulting `q = 1`
  maximal-function bound `∫_{J_k} ‖g‖ ≤ 19 · 2^k · 2^{-n} · M g(x)`.

* `iUnion_nearFieldDilate`: the dilates exhaust `ℝ`, and
  `lintegral_eq_nearField_add_tsum_annuli` is the decomposition
  `∫_ℝ f = ∫_{J_0} f + ∑_{k ≥ 0} ∫_{J_{k+1} ∖ J_k} f` for every
  `f : ℝ → ℝ≥0∞`, with no hypotheses on `f`.

The frozen files under `FourierHaarMultipliers/Frozen/` are not modified.
-/

public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal

/-- The concentric dilate `J_k = 2^k J_0(n, x)` of the near field
(tex:416-418): the half-open interval of half-width `9 · 2^k · 2^{-n}` around
the center `dyadicLeft (n-1) x + 2^{-n}` of `J_0(n, x)`. For `k = 0` this is
the near field itself (`nearFieldDilate_zero`). -/
@[expose] noncomputable def nearFieldDilate (k : ℕ) (n : ℤ) (x : ℝ) : Set ℝ :=
  Set.Ico (dyadicLeft (n - 1) x + (2 : ℝ) ^ (-n) - 9 * 2 ^ k * (2 : ℝ) ^ (-n))
    (dyadicLeft (n - 1) x + (2 : ℝ) ^ (-n) + 9 * 2 ^ k * (2 : ℝ) ^ (-n))

/-- Unfolding lemma for `nearFieldDilate`. -/
theorem nearFieldDilate_def (k : ℕ) (n : ℤ) (x : ℝ) :
    nearFieldDilate k n x =
      Set.Ico
        (dyadicLeft (n - 1) x + (2 : ℝ) ^ (-n) - 9 * 2 ^ k * (2 : ℝ) ^ (-n))
        (dyadicLeft (n - 1) x + (2 : ℝ) ^ (-n) + 9 * 2 ^ k * (2 : ℝ) ^ (-n)) :=
  rfl

/-- The zeroth dilate is the near field itself: `J_0 = 1 · J_0`. -/
theorem nearFieldDilate_zero (n : ℤ) (x : ℝ) :
    nearFieldDilate 0 n x = nearField n x := by
  rw [nearFieldDilate_def, nearField_eq]
  congr 1 <;> · rw [pow_zero]; ring

/-- The dilates are nested: `J_k ⊆ J_{k'}` for `k ≤ k'` (tex:416-418). -/
theorem nearFieldDilate_mono {k k' : ℕ} (h : k ≤ k') (n : ℤ) (x : ℝ) :
    nearFieldDilate k n x ⊆ nearFieldDilate k' n x := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hmul : (2 : ℝ) ^ k * (2 : ℝ) ^ (-n) ≤ (2 : ℝ) ^ k' * (2 : ℝ) ^ (-n) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hc.le
  rw [nearFieldDilate_def, nearFieldDilate_def]
  exact Set.Ico_subset_Ico (by linarith) (by linarith)

/-- The dilates are measurable. -/
theorem measurableSet_nearFieldDilate (k : ℕ) (n : ℤ) (x : ℝ) :
    MeasurableSet (nearFieldDilate k n x) := by
  rw [nearFieldDilate_def]
  exact measurableSet_Ico

/-- The dilate `J_k` has Lebesgue measure `18 · 2^k · 2^{-n}`, the quantified
form of `|J_k| ∼ 2^{k-n}` (tex:417). -/
theorem volume_nearFieldDilate (k : ℕ) (n : ℤ) (x : ℝ) :
    volume (nearFieldDilate k n x) =
      ENNReal.ofReal (18 * 2 ^ k * (2 : ℝ) ^ (-n)) := by
  rw [nearFieldDilate_def, Real.volume_Ico]
  congr 1
  ring

/-- `x` belongs to every dilate `J_k(n, x)` of its own near field. -/
theorem mem_nearFieldDilate_self (k : ℕ) (n : ℤ) (x : ℝ) :
    x ∈ nearFieldDilate k n x := by
  have h0 : x ∈ nearFieldDilate 0 n x := by
    rw [nearFieldDilate_zero]
    exact mem_nearField_self n x
  exact nearFieldDilate_mono (Nat.zero_le k) n x h0

/-- Distance floor outside a dilate: if `t ∉ J_k(n, x)` then
`8 · 2^k · 2^{-n} ≤ |x - t|`. Indeed `|t - center| ≥ 9 · 2^k · 2^{-n}` while
`|x - center| ≤ 2^{-n} ≤ 2^k · 2^{-n}`. -/
theorem abs_sub_ge_of_notMem_nearFieldDilate {k : ℕ} {n : ℤ} {x t : ℝ}
    (ht : t ∉ nearFieldDilate k n x) :
    8 * 2 ^ k * (2 : ℝ) ^ (-n) ≤ |x - t| := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hck : (2 : ℝ) ^ (-n) ≤ 2 ^ k * (2 : ℝ) ^ (-n) :=
    le_mul_of_one_le_left hc.le h2k
  have h2 : (2 : ℝ) ^ (-(n - 1)) = 2 * (2 : ℝ) ^ (-n) := by
    rw [neg_sub]; exact two_zpow_one_sub n
  have hx1 := dyadicLeft_le (n - 1) x
  have hx2 := lt_dyadicLeft_add (n - 1) x
  rw [h2] at hx2
  rw [nearFieldDilate_def, Set.mem_Ico, not_and_or, not_le, not_lt] at ht
  rcases ht with h | h
  · -- `t` lies strictly to the left of `J_k`.
    have e : |x - t| = x - t := abs_of_pos (by linarith)
    rw [e]
    linarith
  · -- `t` lies at or beyond the right edge of `J_k`.
    have e : |x - t| = t - x := by
      rw [abs_sub_comm]
      exact abs_of_pos (by linarith)
    rw [e]
    linarith

/-- Distance floor on the annulus `J_{k+1} ∖ J_k` (tex:417-418): for
`t ∈ J_{k+1}(n, x) ∖ J_k(n, x)` one has `8 · 2^k · 2^{-n} ≤ |x - t|`, the
quantified form of `|t - x| ≳ 2^{k-n}`.

Annulus indexing convention: the source's `J_k ∖ J_{k-1}`, `k ≥ 1`, is here
`nearFieldDilate (k+1) n x \ nearFieldDilate k n x`, `k ≥ 0`. -/
theorem abs_sub_ge_of_mem_annulus {k : ℕ} {n : ℤ} {x t : ℝ}
    (ht : t ∈ nearFieldDilate (k + 1) n x \ nearFieldDilate k n x) :
    8 * 2 ^ k * (2 : ℝ) ^ (-n) ≤ |x - t| :=
  abs_sub_ge_of_notMem_nearFieldDilate ht.2

/-- Packaging for the maximal-function bound over the dilates: `J_k(n, x)`
lies inside an open interval containing `x` of length at most
`19 · 2^k · 2^{-n}` (pad the closed left edge of the `Ico` by `2^k · 2^{-n}`). -/
theorem exists_Ioo_nearFieldDilate_subset (k : ℕ) (n : ℤ) (x : ℝ) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ nearFieldDilate k n x ⊆ Set.Ioo a b ∧
      b - a ≤ 19 * 2 ^ k * (2 : ℝ) ^ (-n) := by
  have hkc : (0 : ℝ) < 2 ^ k * (2 : ℝ) ^ (-n) := by positivity
  have hx := mem_nearFieldDilate_self k n x
  rw [nearFieldDilate_def, Set.mem_Ico] at hx
  refine ⟨dyadicLeft (n - 1) x + (2 : ℝ) ^ (-n) - 9 * 2 ^ k * (2 : ℝ) ^ (-n)
      - 2 ^ k * (2 : ℝ) ^ (-n),
    dyadicLeft (n - 1) x + (2 : ℝ) ^ (-n) + 9 * 2 ^ k * (2 : ℝ) ^ (-n),
    by linarith [hx.1], hx.2, ?_, le_of_eq (by ring)⟩
  intro y hy
  rw [nearFieldDilate_def, Set.mem_Ico] at hy
  exact Set.mem_Ioo.mpr ⟨by linarith [hy.1], hy.2⟩

/-- The `q = 1` maximal-function bound over a dilate: the integral of `‖g‖ₑ`
over `J_k(n, x)` is at most `19 · 2^k · 2^{-n}` times the Hardy–Littlewood
maximal function `M g(x) = maximalFunction 1 g x`. Combined with
`volume_nearFieldDilate` this is `avg_{J_k} ‖g‖ ≲ M g(x)`. -/
theorem setLIntegral_nearFieldDilate_le_maximalFunction (k : ℕ) (n : ℤ)
    (x : ℝ) (g : ℝ → ℂ) :
    ∫⁻ t in nearFieldDilate k n x, ‖g t‖ₑ ≤
      ENNReal.ofReal (19 * 2 ^ k * (2 : ℝ) ^ (-n)) * maximalFunction 1 g x := by
  obtain ⟨a, b, hax, hxb, hsub, hba⟩ := exists_Ioo_nearFieldDilate_subset k n x
  calc ∫⁻ t in nearFieldDilate k n x, ‖g t‖ₑ
      ≤ ENNReal.ofReal (b - a) * maximalFunction 1 g x :=
        setLIntegral_le_maximalFunction_of_subset g hsub hax hxb
    _ ≤ ENNReal.ofReal (19 * 2 ^ k * (2 : ℝ) ^ (-n)) * maximalFunction 1 g x :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hba) _

/-- The dilates `J_k(n, x)` exhaust the line as `k → ∞`. -/
theorem iUnion_nearFieldDilate (n : ℤ) (x : ℝ) :
    (⋃ k : ℕ, nearFieldDilate k n x) = Set.univ := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  rw [Set.eq_univ_iff_forall]
  intro t
  rw [Set.mem_iUnion]
  obtain ⟨m, hm⟩ :=
    exists_nat_gt (|t - (dyadicLeft (n - 1) x + (2 : ℝ) ^ (-n))| / (2 : ℝ) ^ (-n))
  refine ⟨m, ?_⟩
  have habs : |t - (dyadicLeft (n - 1) x + (2 : ℝ) ^ (-n))| <
      (m : ℝ) * (2 : ℝ) ^ (-n) := by
    rwa [div_lt_iff₀ hc] at hm
  have hm2 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hmono : (m : ℝ) * (2 : ℝ) ^ (-n) ≤ 2 ^ m * (2 : ℝ) ^ (-n) :=
    mul_le_mul_of_nonneg_right hm2.le hc.le
  have hpos : (0 : ℝ) ≤ 2 ^ m * (2 : ℝ) ^ (-n) := by positivity
  rw [abs_lt] at habs
  rw [nearFieldDilate_def, Set.mem_Ico]
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- The annuli `J_{k+1}(n, x) ∖ J_k(n, x)`, `k : ℕ`, are pairwise disjoint:
for `i < j` the inner annulus lies in `J_{i+1} ⊆ J_j`, which the outer annulus
avoids. -/
theorem pairwise_disjoint_nearFieldDilate_diff (n : ℤ) (x : ℝ) :
    Pairwise (Function.onFun Disjoint fun k : ℕ =>
      nearFieldDilate (k + 1) n x \ nearFieldDilate k n x) := by
  have key : ∀ i j : ℕ, i < j →
      Disjoint (nearFieldDilate (i + 1) n x \ nearFieldDilate i n x)
        (nearFieldDilate (j + 1) n x \ nearFieldDilate j n x) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun t hti htj => htj.2 ?_
    exact nearFieldDilate_mono hij n x hti.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- The annuli `J_{k+1}(n, x) ∖ J_k(n, x)`, `k : ℕ`, cover exactly the
complement of the near field `J_0(n, x)`: the dilates exhaust `ℝ`
(`iUnion_nearFieldDilate`), and every point outside `J_0` lies in a first
dilate. -/
theorem iUnion_annulus_eq_compl_nearField (n : ℤ) (x : ℝ) :
    (⋃ k : ℕ, nearFieldDilate (k + 1) n x \ nearFieldDilate k n x) =
      (nearField n x)ᶜ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_compl_iff]
  constructor
  · rintro ⟨k, -, htk⟩ ht0
    have h0 : t ∈ nearFieldDilate 0 n x := by
      rw [nearFieldDilate_zero]
      exact ht0
    exact htk (nearFieldDilate_mono (Nat.zero_le k) n x h0)
  · intro ht0
    have ht0' : t ∉ nearFieldDilate 0 n x := by
      rw [nearFieldDilate_zero]
      exact ht0
    have hex : t ∈ ⋃ k : ℕ, nearFieldDilate k n x := by
      rw [iUnion_nearFieldDilate]
      exact Set.mem_univ t
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hex
    clear hex
    induction m with
    | zero => exact absurd hm ht0'
    | succ m ih =>
      by_cases h : t ∈ nearFieldDilate m n x
      · exact ih h
      · exact ⟨m, hm, h⟩

/-- The decomposition `∫_ℝ = ∫_{J_0} + ∑_{k ≥ 1} ∫_{J_k ∖ J_{k-1}}` opening
the proof of Lemma 2.3 (tex:418-421), for every `f : ℝ → ℝ≥0∞` with no
hypotheses on `f`: split `ℝ` into `J_0` and its complement, and write the
complement as the pairwise disjoint union of the annuli
`J_{k+1}(n, x) ∖ J_k(n, x)`, `k : ℕ` (the source's `J_k ∖ J_{k-1}`, `k ≥ 1`). -/
theorem lintegral_eq_nearField_add_tsum_annuli (n : ℤ) (x : ℝ)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t =
      (∫⁻ t in nearField n x, f t) +
        ∑' k : ℕ, ∫⁻ t in nearFieldDilate (k + 1) n x \ nearFieldDilate k n x,
          f t := by
  have h1 : ∫⁻ t in (nearField n x)ᶜ, f t =
      ∑' k : ℕ, ∫⁻ t in nearFieldDilate (k + 1) n x \ nearFieldDilate k n x,
        f t := by
    rw [← iUnion_annulus_eq_compl_nearField n x]
    exact lintegral_iUnion
      (fun k => (measurableSet_nearFieldDilate (k + 1) n x).diff
        (measurableSet_nearFieldDilate k n x))
      (pairwise_disjoint_nearFieldDilate_diff n x) f
  rw [← lintegral_add_compl f (measurableSet_nearField n x), h1]

end FourierHaarMultipliers
