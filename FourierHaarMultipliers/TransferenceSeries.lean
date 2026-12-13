-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.HaarBlock
public import FourierHaarMultipliers.Frozen.IsDilationCovariant
public import FourierHaarMultipliers.Frozen.LpFamily
public import FourierHaarMultipliers.Frozen.MaximalSum
public import FourierHaarMultipliers.Frozen.WeakLpNorm
public import FourierHaarMultipliers.TensorHaarKernel
import FourierHaarMultipliers.HaarBlockEstimates
import FourierHaarMultipliers.HaarPartialSums
import FourierHaarMultipliers.LpSums
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Series estimates for Theorem T2

Abstract inputs of the transference of maximal estimates between a resolution `{S_𝐧}` and the
Haar blocks `{ΔH_𝐧}` (tex:571-585, blueprint section 6): the unconditional resolution
`∑_𝐧 ΔH_𝐧 = I` in `L^p` (tex:211-214), dominated convergence for double series, and the two
cores of the forward and reverse arguments, which use only the operators `A_𝐡`, `A'_𝐡` of
Proposition P1 (tex:523-535) through their defining series and norm bounds.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- Abstract form of the two halves of Theorem T2 (tex:571-585, blueprint section 6). `v k` is
the function to be bounded, `T` is the family whose maximal operator is known to be bounded
(for the shifted coefficients `Λ_𝐡`), and `g 𝐡` are functions with geometric decay. -/
theorem maximal_le_of_hasSum_shift (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p < ⊤) {c : ℝ}
    (hc : 0 < c) :
    ∃ C : ℝ≥0, ∀ (T : LpFamily d p) (Λ : ℕ → (Fin d → ℤ) → ℂ) (e : (Fin d → ℤ) ≃ (Fin d → ℤ))
      (g : (Fin d → ℤ) → LpSpace d p) (v : ℕ → LpSpace d p) (A M : ℝ≥0∞),
      (∀ h, ‖g h‖ₑ ≤ M * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|)) →
      (∀ k, HasSum (fun h => ∑' n, Λ k (n + e h) • T n (g h)) (v k)) →
      ((∀ h (f : LpSpace d p), eLpNorm (maximalSum (fun k n => Λ k (n + h)) fun n => T n f) p volume
          ≤ A * eLpNorm f p volume) →
        eLpNorm (fun x => ⨆ k, ‖v k x‖ₑ) p volume ≤ C * A * M) ∧
      ((∀ h (f : LpSpace d p), weakLpNorm (maximalSum (fun k n => Λ k (n + h)) fun n => T n f) p
          ≤ A * eLpNorm f p volume) →
        weakLpNorm (fun x => ⨆ k, ‖v k x‖ₑ) p ≤ C * A * M) := by
  have hp1 : 1 ≤ p := Fact.out
  obtain ⟨C₀, hC₀, hweak⟩ := weakLpNorm_tsum_le d hp1 hp' hc
  have hΓt := tsum_two_rpow_neg_abs_ne_top d hc
  set Γ : ℝ≥0∞ := ∑' h : Fin d → ℤ, (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) with hΓ
  refine ⟨max Γ.toNNReal C₀.toNNReal, fun T Λ e g v A M hg hv => ?_⟩
  have hpt : ∀ᵐ x, (⨆ k, ‖v k x‖ₑ) ≤
      ∑' h, maximalSum (fun k n => Λ k (n + e h)) (fun n => T n (g h)) x := by
    have : ∀ᵐ x, ∀ k, ‖v k x‖ₑ ≤
        ∑' h, maximalSum (fun k n => Λ k (n + e h)) (fun n => T n (g h)) x := by
      rw [ae_all_iff]
      intro k
      filter_upwards [enorm_le_tsum_of_hasSum (hv k)] with x hx
      refine hx.trans (tsum_le_tsum fun h => ?_)
      exact le_iSup (fun k => ‖(∑' n, Λ k (n + e h) • T n (g h) : LpSpace d p) x‖ₑ) k
    filter_upwards [this] with x hx using iSup_le hx
  have hgn : ∀ h, eLpNorm (g h) p volume ≤ M * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) := by
    intro h
    rw [← Lp.eNorm_def]
    exact hg h
  have hmeas : AEStronglyMeasurable (fun x => ⨆ k, ‖v k x‖ₑ) volume :=
    (AEMeasurable.iSup fun k => (Lp.aestronglyMeasurable (v k)).eNorm).aestronglyMeasurable
  refine ⟨fun hA => ?_, fun hA => ?_⟩
  · calc eLpNorm (fun x => ⨆ k, ‖v k x‖ₑ) p volume
        ≤ eLpNorm (fun x => ∑' h, maximalSum (fun k n => Λ k (n + e h)) (fun n => T n (g h)) x)
            p volume := by
          refine eLpNorm_mono_eNorm_ae hmeas ?_
          filter_upwards [hpt] with x hx
          simpa using hx
      _ ≤ ∑' h, eLpNorm (maximalSum (fun k n => Λ k (n + e h)) (fun n => T n (g h))) p volume :=
          eLpNorm_tsum_le hp1 fun h => aemeasurable_maximalSum _ _
      _ ≤ ∑' h : Fin d → ℤ, A * (M * (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|)) := by
          refine tsum_le_tsum fun h => (hA (e h) (g h)).trans ?_
          gcongr
          exact hgn h
      _ = Γ * A * M := by
          simp only [ENNReal.tsum_mul_left, hΓ]
          ring
      _ ≤ (↑(max Γ.toNNReal C₀.toNNReal) : ℝ≥0∞) * A * M := by
          gcongr
          rw [← ENNReal.coe_toNNReal hΓt]
          exact ENNReal.coe_le_coe.2 (le_max_left _ _)
  · have hsup' := weakLpNorm_mono_ae (d := d) p hpt
    refine hsup'.trans ((hweak _ (A * M) fun h => ?_).trans ?_)
    · refine (hA (e h) (g h)).trans ?_
      rw [mul_assoc]
      gcongr
      exact hgn h
    · calc C₀ * (A * M) = C₀ * A * M := by ring
        _ ≤ (↑(max Γ.toNNReal C₀.toNNReal) : ℝ≥0∞) * A * M := by
          gcongr
          rw [← ENNReal.coe_toNNReal hC₀]
          exact ENNReal.coe_le_coe.2 (le_max_right _ _)

/-! ### Resolution of the identity and abstract series lemmas -/

/-- The cubes `[-N, N]^d` of `ℤ^d`. -/
private def box (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N

private lemma monotone_box (d : ℕ) : Monotone (box d) := by
  intro M N hMN n hn
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hn ⊢
  intro j
  have := hn j
  omega

private lemma exists_mem_box {d : ℕ} (n : Fin d → ℤ) : ∃ N, n ∈ box d N := by
  refine ⟨∑ j, (n j).natAbs, ?_⟩
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have h : (n j).natAbs ≤ ∑ j, (n j).natAbs :=
    Finset.single_le_sum (f := fun j => (n j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  omega

/-- For `1 < p < ∞`, `∑_𝐧 ΔH_𝐧 f` converges unconditionally to `f` in `L^p` (tex:211-214). -/
theorem hasSum_haarL {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) (f : LpSpace d p) :
    HasSum (fun n => haarL p n f) f := by
  obtain ⟨C, hC, hsq⟩ := eLpNorm_squareFunction_haarL_le d hp hp'
  obtain ⟨C', hC', hsum⟩ := summable_haarL d hp hp'
  have hfin : eLpNorm (squareFunction fun n => haarL p n ((fun _ => f) n)) p volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top f)) (hsq f)
  have h1 := (hsum (fun _ => f) hfin).1.hasSum
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ box d N, haarL p n f) atTop
      (𝓝 (∑' n, haarL p n f)) :=
    h1.comp (tendsto_atTop_finset_of_monotone (monotone_box d) exists_mem_box)
  have h3 : Tendsto (fun N : ℕ => ∑ n ∈ box d N, haarL p n f) atTop (𝓝 f) :=
    tendsto_sum_box_haarL hp hp' f
  rw [tendsto_nhds_unique h2 h3] at h1
  exact h1

/-- Dominated convergence for a double series: if the rows `a i` are summable with finite
partial sums bounded by a summable `w i`, and the columns `i ↦ a i k` sum to `b k`, then `b` is
summable with sum `∑ᵢ ∑ₖ a i k`. -/
theorem hasSum_tsum_of_dominated {G ι κ : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    (a : ι → κ → G) (b : κ → G) (w : ι → ℝ) (hw : Summable w) (ha : ∀ i, Summable (a i))
    (hb : ∀ k, HasSum (fun i => a i k) (b k))
    (hbound : ∀ i (E : Finset κ), ‖∑ k ∈ E, a i k‖ ≤ w i) :
    HasSum b (∑' i, ∑' k, a i k) ∧ Summable (fun i => ∑' k, a i k) ∧
      ∀ i, ‖∑' k, a i k‖ ≤ w i := by
  have hnorm : ∀ i, ‖∑' k, a i k‖ ≤ w i := fun i =>
    le_of_tendsto' (tendsto_norm.comp (ha i).hasSum) fun E => hbound i E
  refine ⟨?_, Summable.of_norm_bounded hw hnorm, hnorm⟩
  have h1 : ∀ E : Finset κ, ∑ k ∈ E, b k = ∑' i, ∑ k ∈ E, a i k := fun E =>
    ((hasSum_sum fun k _ => hb k).tsum_eq).symm
  have h2 : Tendsto (fun E : Finset κ => ∑' i, ∑ k ∈ E, a i k) atTop
      (𝓝 (∑' i, ∑' k, a i k)) :=
    tendsto_tsum_of_dominated_convergence hw (fun i => (ha i).hasSum)
      (Eventually.of_forall fun E i => hbound i E)
  have h3 : Tendsto (fun E : Finset κ => ∑ k ∈ E, b k) atTop (𝓝 (∑' i, ∑' k, a i k)) := by
    simpa only [h1] using h2
  exact h3

/-- Shifting a family of vectors with the uniform multiplier bound keeps the bound, also for
finite partial sums. -/
theorem summable_and_norm_sum_le_shift {G ι : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [AddCommGroup ι] (y : ι → G) {K : ℝ}
    (hy : ∀ lam : ι → ℂ, (∀ n, ‖lam n‖ ≤ 1) →
      Summable (fun n => lam n • y n) ∧ ‖∑' n, lam n • y n‖ ≤ K)
    (σ : ι) (lam : ι → ℂ) (hlam : ∀ n, ‖lam n‖ ≤ 1) :
    Summable (fun n => lam n • y (n + σ)) ∧
      ∀ E : Finset ι, ‖∑ n ∈ E, lam n • y (n + σ)‖ ≤ K := by
  classical
  refine ⟨?_, fun E => ?_⟩
  · have hs := (hy (fun m => lam (m - σ)) fun m => hlam _).1
    refine ((Equiv.summable_iff (Equiv.addRight σ)).2 hs).congr fun n => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
  · set lamE : ι → ℂ := fun n => if n ∈ E then lam n else 0 with hlamE
    have hE : ∀ n, ‖lamE n‖ ≤ 1 := fun n => by
      by_cases h : n ∈ E <;> simp [lamE, h, hlam]
    have h1 : ∑ n ∈ E, lam n • y (n + σ) = ∑' m, lamE (m - σ) • y m := by
      rw [← (Equiv.addRight σ).tsum_eq]
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [tsum_eq_sum (s := E)]
      · exact Finset.sum_congr rfl fun n hn => by simp [lamE, hn]
      · intro n hn
        simp [lamE, hn]
    rw [h1]
    exact (hy _ fun m => hE _).2

private lemma map_eq_of_hasSum {G H κ : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (Φ : G →L[ℂ] H) {ψ : κ → G} {x : G}
    (hx : HasSum ψ x) (k : κ) (hk : ∀ n, n ≠ k → Φ (ψ n) = 0) : Φ x = Φ (ψ k) :=
  (Φ.hasSum hx).unique (hasSum_single k hk)

/-- The forward half of the transference argument (tex:571-579, blueprint section 6): if
`A h f = ∑_𝐧 ΔH_𝐧 S_{𝐧+𝐡} f` has norm `≤ w h` with `w` summable, then `∑_𝐧 λ_𝐧 S_𝐧 f` converges
unconditionally and equals `∑_𝐡 ∑_𝐦 λ_{𝐦+𝐡} ΔH_𝐦 (A_𝐡 f)`. -/
theorem forward_core {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) {Cm : ℝ}
    (hCm0 : 0 ≤ Cm)
    (hCm : ∀ lam : (Fin d → ℤ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) → ∀ f : LpSpace d p,
      Summable (fun n => lam n • haarL p n f) ∧ ‖∑' n, lam n • haarL p n f‖ ≤ Cm * ‖f‖)
    (S : LpFamily d p) (A : (Fin d → ℤ) → LpSpace d p →L[ℂ] LpSpace d p)
    (hA : ∀ h f, HasSum (fun n => haarL p n (S (n + h) f)) (A h f))
    {w : (Fin d → ℤ) → ℝ} (hw : Summable w) (hAw : ∀ h, ‖A h‖ ≤ w h)
    (lam : (Fin d → ℤ) → ℂ) (hlam : ∀ n, ‖lam n‖ ≤ 1) (f : LpSpace d p) :
    Summable (fun n => lam n • S n f) ∧
    HasSum (fun h => ∑' m, lam (m + h) • haarL p m (A h f)) (∑' n, lam n • S n f) ∧
    ‖∑' n, lam n • S n f‖ ≤ Cm * (∑' h, w h) * ‖f‖ := by
  have hF1 : ∀ h m, haarL p m (A h f) = haarL p m (S (m + h) f) := by
    intro h m
    rw [map_eq_of_hasSum (haarL p m) (hA h f) m (fun n hn => by
      simp only [haarL_haarL hp hp', Ne.symm hn, ↓reduceIte]), haarL_haarL hp hp']
    simp only [↓reduceIte]
  set a : (Fin d → ℤ) → (Fin d → ℤ) → LpSpace d p :=
    fun h n => lam n • haarL p (n + -h) (A h f) with ha
  have hb : ∀ n, HasSum (fun h => a h n) (lam n • S n f) := by
    intro n
    have h1 : HasSum (fun h => haarL p (n + -h) (S n f)) (S n f) := by
      have := (Equiv.hasSum_iff (Equiv.subLeft n)).2 (hasSum_haarL hp hp' (S n f))
      simpa only [Function.comp_def, Equiv.subLeft_apply, sub_eq_add_neg] using this
    have h2 : (fun h => a h n) = fun h => lam n • haarL p (n + -h) (S n f) := by
      funext h
      simp only [ha, hF1, neg_add_cancel_right]
    rw [h2]
    exact h1.const_smul (lam n)
  have hyS : ∀ h, Summable (fun n => lam n • haarL p (n + -h) (A h f)) ∧
      ∀ E : Finset (Fin d → ℤ), ‖∑ n ∈ E, lam n • haarL p (n + -h) (A h f)‖ ≤ Cm * ‖A h f‖ :=
    fun h => summable_and_norm_sum_le_shift (fun m => haarL p m (A h f))
      (fun lam'' hl'' => hCm lam'' hl'' (A h f)) (-h) lam hlam
  have hbd : ∀ h, Cm * ‖A h f‖ ≤ Cm * w h * ‖f‖ := fun h => by
    calc Cm * ‖A h f‖ ≤ Cm * (‖A h‖ * ‖f‖) := by
          gcongr
          exact (A h).le_opNorm f
      _ ≤ Cm * (w h * ‖f‖) := by
          gcongr
          exact hAw h
      _ = Cm * w h * ‖f‖ := by ring
  have hw' : Summable (fun h => Cm * w h * ‖f‖) := (hw.mul_left Cm).mul_right ‖f‖
  obtain ⟨hHS, hSum, hnorm⟩ := hasSum_tsum_of_dominated a (fun n => lam n • S n f) _ hw'
    (fun h => (hyS h).1) hb (fun h E => ((hyS h).2 E).trans (hbd h))
  have hr : ∀ h, ∑' m, lam (m + h) • haarL p m (A h f) = ∑' n, a h n := fun h => by
    rw [← (Equiv.addRight h).tsum_eq (fun n => a h n)]
    simp only [ha, Equiv.coe_addRight, add_neg_cancel_right]
  refine ⟨hHS.summable, ?_, ?_⟩
  · simp only [hr]
    rw [hHS.tsum_eq]
    exact hSum.hasSum
  · rw [hHS.tsum_eq]
    exact tsum_of_norm_bounded ((hw.hasSum.mul_left Cm).mul_right ‖f‖) hnorm

/-- The reverse half of the transference argument (tex:580-585, blueprint section 6): the same
for `A' h f = ∑_𝐧 S_{𝐧+𝐡} ΔH_𝐧 f` and the resolution `∑ S_𝐧 = I`. -/
theorem reverse_core {p : ℝ≥0∞} [Fact (1 ≤ p)] {CS : ℝ}
    (hCS0 : 0 ≤ CS) (S : LpFamily d p)
    (hCS : ∀ lam : (Fin d → ℤ) → ℂ, (∀ n, ‖lam n‖ ≤ 1) → ∀ f : LpSpace d p,
      Summable (fun n => lam n • S n f) ∧ ‖∑' n, lam n • S n f‖ ≤ CS * ‖f‖)
    (hSS : ∀ m n (f : LpSpace d p), S m (S n f) = if m = n then S n f else 0)
    (hres : ∀ f, HasSum (fun n => S n f) f)
    (A : (Fin d → ℤ) → LpSpace d p →L[ℂ] LpSpace d p)
    (hA : ∀ h f, HasSum (fun n => S (n + h) (haarL p n f)) (A h f))
    {w : (Fin d → ℤ) → ℝ} (hw : Summable w) (hAw : ∀ h, ‖A h‖ ≤ w h)
    (lam : (Fin d → ℤ) → ℂ) (hlam : ∀ n, ‖lam n‖ ≤ 1) (f : LpSpace d p) :
    HasSum (fun n => lam n • haarL p n f)
        (∑' h, ∑' n, lam (n + -h) • S n (A h f)) ∧
    HasSum (fun h => ∑' n, lam (n + -h) • S n (A h f)) (∑' n, lam n • haarL p n f) := by
  have hF1 : ∀ h m, S m (A h f) = S m (haarL p (m + -h) f) := by
    intro h m
    rw [map_eq_of_hasSum (S m) (hA h f) (m + -h) (fun n hn => by
      have hne : m ≠ n + h := fun heq => hn (by rw [heq]; simp only [add_neg_cancel_right])
      simp only [hSS, hne, ↓reduceIte])]
    simp only [neg_add_cancel_right, hSS, ↓reduceIte]
  have hF2 : ∀ h n, S (n + h) (A h f) = S (n + h) (haarL p n f) := fun h n => by
    rw [hF1, add_neg_cancel_right]
  set a : (Fin d → ℤ) → (Fin d → ℤ) → LpSpace d p :=
    fun h n => lam n • S (n + h) (A h f) with ha
  have hb : ∀ n, HasSum (fun h => a h n) (lam n • haarL p n f) := by
    intro n
    have h1 : HasSum (fun h => S (n + h) (haarL p n f)) (haarL p n f) := by
      have := (Equiv.hasSum_iff (Equiv.addLeft n)).2 (hres (haarL p n f))
      simpa only [Function.comp_def, Equiv.coe_addLeft] using this
    have h2 : (fun h => a h n) = fun h => lam n • S (n + h) (haarL p n f) := by
      funext h
      simp only [ha, hF2]
    rw [h2]
    exact h1.const_smul (lam n)
  have hyS : ∀ h, Summable (fun n => lam n • S (n + h) (A h f)) ∧
      ∀ E : Finset (Fin d → ℤ), ‖∑ n ∈ E, lam n • S (n + h) (A h f)‖ ≤ CS * ‖A h f‖ :=
    fun h => summable_and_norm_sum_le_shift (fun m => S m (A h f))
      (fun lam'' hl'' => hCS lam'' hl'' (A h f)) h lam hlam
  have hbd : ∀ h, CS * ‖A h f‖ ≤ CS * w h * ‖f‖ := fun h => by
    calc CS * ‖A h f‖ ≤ CS * (‖A h‖ * ‖f‖) := by
          gcongr
          exact (A h).le_opNorm f
      _ ≤ CS * (w h * ‖f‖) := by
          gcongr
          exact hAw h
      _ = CS * w h * ‖f‖ := by ring
  have hw' : Summable (fun h => CS * w h * ‖f‖) := (hw.mul_left CS).mul_right ‖f‖
  obtain ⟨hHS, hSum, -⟩ := hasSum_tsum_of_dominated a (fun n => lam n • haarL p n f) _ hw'
    (fun h => (hyS h).1) hb (fun h E => ((hyS h).2 E).trans (hbd h))
  have hr : ∀ h, ∑' n, lam (n + -h) • S n (A h f) = ∑' n, a h n := fun h => by
    rw [← (Equiv.addRight h).tsum_eq (fun n => lam (n + -h) • S n (A h f))]
    simp only [ha, Equiv.coe_addRight, add_neg_cancel_right]
  simp only [hr]
  exact ⟨hHS, by rw [hHS.tsum_eq]; exact hSum.hasSum⟩

/-- The decay factors `2^{-c|𝐡|}` of the transference estimates are the powers `γ^{|𝐡|}` of the
rate `γ ∈ (0, 1)` of Proposition P1. -/
theorem exists_two_rpow_eq_zpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : Fin d → ℤ,
      (2 : ℝ≥0∞) ^ (-c * ∑ j, |((h j : ℤ) : ℝ)|) = ENNReal.ofReal (γ ^ ∑ j, |h j|) := by
  refine ⟨-Real.logb 2 γ, ?_, fun h => ?_⟩
  · have := Real.logb_neg (b := 2) one_lt_two hγ0 hγ1
    linarith
  · have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp only [ENNReal.ofReal_ofNat]
    rw [h2, ENNReal.ofReal_rpow_of_pos two_pos]
    congr 1
    have : (-(-Real.logb 2 γ) * ∑ j, |((h j : ℤ) : ℝ)|) =
        Real.logb 2 γ * ((∑ j, |h j| : ℤ) : ℝ) := by
      push_cast
      ring
    rw [this, Real.rpow_mul (by norm_num), Real.rpow_logb two_pos (by norm_num) hγ0,
      Real.rpow_intCast]

/-- The geometric series `∑_𝐡 γ^{|𝐡|}` converges. -/
theorem summable_zpow_sum_abs {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Summable (fun h : Fin d → ℤ => γ ^ ∑ j, |h j|) := by
  obtain ⟨c, hc, hcg⟩ := exists_two_rpow_eq_zpow (d := d) hγ0 hγ1
  refine (ENNReal.summable_toReal (tsum_two_rpow_neg_abs_ne_top d hc)).congr fun h => ?_
  rw [hcg, ENNReal.toReal_ofReal (zpow_nonneg hγ0.le _)]

/-- Proposition P1 in terms of `haarL`: the operators `A_𝐡`, `A'_𝐡` and their bounds. -/
theorem exists_haarL_decay_operators {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤)
    {γ C1 : ℝ} {B : ℝ≥0} (c1 : ℝ≥0) (hc1 : C1 ≤ c1) (hγ0 : 0 < γ) (S : LpFamily d p)
    (hdec : ∀ h : Fin d → ℤ, ∃ A A' : LpSpace d p →L[ℂ] LpSpace d p,
      (∀ f, HasSum (fun n => haarBlock n (S (n + h) f)) (A f)) ∧
      (∀ f, HasSum (fun n => S (n + h) (haarBlock n f)) (A' f)) ∧
      ‖A‖ + ‖A'‖ ≤ C1 * B * γ ^ ∑ j, |h j|) :
    ∃ A A' : (Fin d → ℤ) → LpSpace d p →L[ℂ] LpSpace d p,
      (∀ h f, HasSum (fun n => haarL p n (S (n + h) f)) (A h f)) ∧
      (∀ h f, HasSum (fun n => S (n + h) (haarL p n f)) (A' h f)) ∧
      ∀ h, ‖A h‖ ≤ c1 * B * γ ^ ∑ j, |h j| ∧ ‖A' h‖ ≤ c1 * B * γ ^ ∑ j, |h j| := by
  choose A A' hA hA' hn using hdec
  refine ⟨A, A', fun h f => ?_, fun h f => ?_, fun h => ?_⟩
  · simpa only [haarBlock_eq_haarL hp hp'] using hA h f
  · simpa only [haarBlock_eq_haarL hp hp'] using hA' h f
  · have h1 : C1 * B * γ ^ ∑ j, |h j| ≤ c1 * B * γ ^ ∑ j, |h j| := by
      have : (0 : ℝ) ≤ γ ^ ∑ j, |h j| := zpow_nonneg hγ0.le _
      gcongr
    have h2 := (hn h).trans h1
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h2,
      (le_add_of_nonneg_left (norm_nonneg _)).trans h2⟩

end FourierHaarMultipliers
