-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.TorusBlock
public import FourierHaarMultipliers.Frozen.TorusHaarBlock
public import FourierHaarMultipliers.Frozen.TorusMaximalSum
public import FourierHaarMultipliers.Frozen.TorusWeakLpNorm
public import FourierHaarMultipliers.TorusSeries
public import FourierHaarMultipliers.TransferenceToLine
public import FourierHaarMultipliers.TorusHaar
public import FourierHaarMultipliers.SharpTransference
public import FourierHaarMultipliers.LpDilation
public import FourierHaarMultipliers.Frozen.MaximalEquivalence
import FourierHaarMultipliers.BlockMultiplier

/-!
# Theorem T3: Fourier and Haar maximal operators on `𝕋^d`

Source: tex:734-741. The proof is not the one of the source (tex:743-1006); see blueprint
Sections 1, 3, 5, 6 (`docs/BLUEPRINT-PHASE5-2026-12-12.md`). The torus maximal operators for the
blocks `𝒯_𝐧` and `ΔH_𝐧` are compared through the line operators of `exists_lineOp` and Theorem T1
on `ℝ^d` (`maximalSum_blockMultiplier_equiv_haar`), with the transference theorems
`exists_torus_le_line` and `exists_line_le_torus`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ} {p : ℝ≥0∞}

/-- From `ν(𝐣)` to `c(𝐣)`, one sign pattern: modulation and the orthant projection
(blueprint Section 3). -/
theorem hasSymbol_freq_to_cell {p : ℝ≥0∞} [Fact (1 ≤ p)] {W P : LpSpace d p →L[ℂ] LpSpace d p}
    (b : (Fin d → ℕ) → ℂ) (σ : Fin d → Bool)
    (hW : HasSymbol W (stepSymbol fun j => b fun i => freqIndex (j i)))
    (hP : HasSymbol P (stepSymbol (signIndicator σ))) :
    HasSymbol (((modulate p fun i => (signShift σ i : ℝ)).comp
        (W.comp (modulate p (-fun i => (signShift σ i : ℝ))))).comp P)
      (stepSymbol fun j => (b fun i => cellIndex (j i)) * signIndicator σ j) := by
  have h := (hW.modulate_stepSymbol (signShift σ)).comp hP
  convert h using 1
  funext ξ
  simp only [stepSymbol]
  generalize floorVec ξ = j
  unfold signIndicator
  split_ifs with hj
  · congr 2
    funext i
    by_cases hi : σ i = true
    · have h0 := (hj i).2 hi
      simp [signShift, hi, cellIndex_of_nonneg h0]
    · have h0 : j i < 0 := by by_contra hh; exact hi ((hj i).1 (not_lt.1 hh))
      have := cellIndex_of_neg h0
      simp only [signShift, hi, Pi.sub_apply]
      simpa [sub_eq_add_neg] using this
  · simp

/-- The `2^d` pieces add up to the line operator (uniqueness of the symbol). -/
theorem eq_sum_of_hasSymbol_signIndicator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p < ⊤)
    {R : LpSpace d p →L[ℂ] LpSpace d p}
    {V : (Fin d → Bool) → LpSpace d p →L[ℂ] LpSpace d p} (b : (Fin d → ℤ) → ℂ)
    (hV : ∀ σ, HasSymbol (V σ) (stepSymbol fun j => b j * signIndicator σ j))
    (hR : HasSymbol R (stepSymbol b)) : R = ∑ σ, V σ := by
  have h := HasSymbol.sum Finset.univ fun σ _ => hV σ
  refine hR.ext hp' ?_
  convert h using 1
  funext ξ
  simp only [stepSymbol, ← Finset.mul_sum, sum_signIndicator, mul_one]

/-- Truncations of an unconditionally summable family converge to its sum. -/
theorem tendsto_tsum_indicator {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {u : ι → E}
    (hu : Summable u) (S : ℕ → Set ι) (hS : Monotone S) (hS' : ∀ i, ∃ N, i ∈ S N) :
    Tendsto (fun N => ∑' i, (S N).indicator u i) atTop (𝓝 (∑' i, u i)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_iff_forall_eventually_mem]
  intro e he
  have he' : (fun x : E => -x) ⁻¹' e ∈ 𝓝 (0 : E) := (continuous_neg.tendsto' 0 0 neg_zero) he
  obtain ⟨s, hs⟩ := hu.tsum_vanishing he'
  choose N hN using hS'
  filter_upwards [eventually_ge_atTop (s.sup N)] with M hM
  have h1 := hs (S M)ᶜ (Set.disjoint_left.2 fun i hi his =>
    hi (hS ((Finset.le_sup his).trans hM) (hN i)))
  rw [tsum_subtype] at h1
  have h2 := (hu.indicator (S M)).tsum_add (hu.indicator (S M)ᶜ)
  have h3 : (fun i => (S M).indicator u i + (S M)ᶜ.indicator u i) = u := by
    funext i; exact congrFun (Set.indicator_self_add_compl (S M) u) i
  rw [h3] at h2
  rw [h2]
  have h4 : (∑' i, (S M).indicator u i) - (∑' i, (S M).indicator u i + ∑' i, (S M)ᶜ.indicator u i) =
      -∑' i, (S M)ᶜ.indicator u i := by abel
  rw [h4]
  exact h1


section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {NL : ((Fin d → ℝ) → ℝ≥0∞) → ℝ≥0∞}
    {NT : (UnitAddTorus (Fin d) → ℝ≥0∞) → ℝ≥0∞}

/-- `NormPair` together with the transference from `𝕋^d` to `ℝ^d`. -/
structure NormPairL (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (NL : ((Fin d → ℝ) → ℝ≥0∞) → ℝ≥0∞)
    (NT : (UnitAddTorus (Fin d) → ℝ≥0∞) → ℝ≥0∞) : Prop extends NormPair d p NL NT where
  toL : ∃ C : ℝ≥0, ∀ (s : Finset (Fin d → ℤ)) (a : ℕ → (Fin d → ℤ) → ℂ),
      (∀ k, ∀ j ∉ s, a k j = 0) → ∀ W : ℕ → LpSpace d p →L[ℂ] LpSpace d p,
      (∀ k, HasSymbol (W k) (stepSymbol (a k))) → ∀ A : ℝ≥0∞,
        (∀ g : TorusLp d p, NT (fun t => ⨆ k, ‖torusMultiplier p s (a k) g t‖ₑ) ≤
              A * eLpNorm g p (torusMeasure d)) →
          ∀ f : LpSpace d p, NL (fun x => ⨆ k, ‖W k f x‖ₑ) ≤ C * A * eLpNorm f p volume

/-- The strong norms satisfy `NormPairL`. -/
theorem normPairL_strong (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    NormPairL d p (fun F => eLpNorm F p volume) (fun F => eLpNorm F p (torusMeasure d)) :=
  { normPair_strong d hp hp' with
    toL := by
      obtain ⟨C, hC⟩ := exists_line_le_torus (p := p) d hp hp'
      exact ⟨C, fun s a hs W h A => (hC s a hs W h A).1⟩
  }

/-- The weak norms satisfy `NormPairL`. -/
theorem normPairL_weak (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    NormPairL d p (fun F => weakNorm F p volume) (fun F => weakNorm F p (torusMeasure d)) :=
  { normPair_weak d hp hp' with
    toL := by
      obtain ⟨C, hC⟩ := exists_line_le_torus (p := p) d hp hp'
      exact ⟨C, fun s a hs W h A => (hC s a hs W h A).2⟩
  }

/-- From a maximal bound for `b(ν(𝐣))` on the torus to one for `b(c(𝐣))` on `ℝ^d`
(blueprint Sections 3 and 5). -/
theorem exists_line_le_torus_cell (hP : NormPairL d p NL NT) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ (b : ℕ → (Fin d → ℕ) → ℂ) (s : Finset (Fin d → ℤ)),
      (∀ k, ∀ j ∉ s, b k (freqVec j) = 0) → ∀ R : ℕ → LpSpace d p →L[ℂ] LpSpace d p,
      (∀ k, HasSymbol (R k) (stepSymbol fun j => b k (cellVec j))) → ∀ A : ℝ≥0∞,
        (∀ g : TorusLp d p,
          NT (fun t => ⨆ k, ‖torusMultiplier p s (fun j => b k (freqVec j)) g t‖ₑ) ≤
              A * eLpNorm g p (torusMeasure d)) →
          ∀ f : LpSpace d p, NL (fun x => ⨆ k, ‖R k f x‖ₑ) ≤ C * A * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := hP.toL
  obtain ⟨K, hK⟩ := hP.sumL
  choose P hPs using fun σ : Fin d → Bool => exists_signProjection (d := d) (p := p) hp hp' σ
  refine ⟨K * (C * ∑ σ, ‖P σ‖₊), fun b s hs R hR A hA f => ?_⟩
  have hW : ∀ k, ∃ W : LpSpace d p →L[ℂ] LpSpace d p,
      HasSymbol W (stepSymbol fun j => b k (freqVec j)) := fun k =>
    exists_hasSymbol_stepSymbol hp hp' (s.finite_toSet.subset fun j hj => by
      by_contra h; exact hj (hs k j h))
  choose W hWs using hW
  set V : ℕ → (Fin d → Bool) → LpSpace d p →L[ℂ] LpSpace d p := fun k σ =>
    ((modulate p fun i => (signShift σ i : ℝ)).comp
        ((W k).comp (modulate p (-fun i => (signShift σ i : ℝ))))).comp (P σ) with hV
  have hRV : ∀ k, R k = ∑ σ, V k σ := fun k =>
    eq_sum_of_hasSymbol_signIndicator hp' (fun j => b k (cellVec j))
      (fun σ => hasSymbol_freq_to_cell (b k) σ (hWs k) (hPs σ)) (hR k)
  have h1 : ∀ σ, NL (fun x => ⨆ k, ‖V k σ f x‖ₑ) ≤ C * A * ‖P σ‖ₑ * eLpNorm f p volume := fun σ =>
    iSup_modulate_comp_le hP.monoL W (P σ) _ (hC s _ hs W hWs A hA) f
  have h2 : ∀ᵐ x, ∀ k, R k f x = ∑ σ, V k σ f x := ae_all_iff.2 fun k => by
    rw [hRV k, _root_.sum_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun σ => V k σ f] with x hx
    rw [hx]; simp
  refine (hP.monoL _ (fun x => ∑ σ, ⨆ k, ‖V k σ f x‖ₑ) ?_ ?_).trans ((hK _).trans ?_)
  · exact AEMeasurable.iSup fun k => (Lp.aestronglyMeasurable _).eNorm
  · filter_upwards [h2] with x hx
    refine iSup_le fun k => ?_
    rw [hx k]
    exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => le_iSup (fun k => ‖V k σ f x‖ₑ) k)
  · refine (mul_le_mul_right (Finset.sum_le_sum fun σ _ => h1 σ) _).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    simp only [eNorm_eq_nnNorm]
    ring

end


section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The array `λ((𝐧+𝟏)^+)` on `ℤ^d`, that is `extendArray Λ k (n + 𝟏)`. -/
abbrev lineArray (Λ : ℕ → (Fin d → ℕ) → ℂ) (k : ℕ) (n : Fin d → ℤ) : ℂ :=
  Λ k fun i => (n i + 1).toNat

/-- Maximal bound for `ℝ^d` implies maximal bound for `𝒯_𝐧` on `𝕋^d` (blueprint Sections 3-6,
strong and weak). -/
theorem exists_torusMaximalSum_block_le {NL : ((Fin d → ℝ) → ℝ≥0∞) → ℝ≥0∞}
    {NT : (UnitAddTorus (Fin d) → ℝ≥0∞) → ℝ≥0∞}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hP : NormPair d p NL NT) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, HasSymbol (T n) (blockSymbol n)) →
      ∀ Λ : ℕ → (Fin d → ℕ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
        (∀ f : LpSpace d p, NL (maximalSum (lineArray Λ) fun n => T n f) ≤ A * eLpNorm f p volume) →
        ∀ f : TorusLp d p, NT (torusMaximalSum Λ fun n => torusBlock n f) ≤
          C * A * eLpNorm f p (torusMeasure d) := by
  obtain ⟨C0, hC0⟩ := exists_lineOp d hp hp'
  obtain ⟨C, hC⟩ := exists_torus_le_line_cell hP hp hp'
  refine ⟨C, fun T hT Λ hΛ A hA => ?_⟩
  choose R hR hRs _ using fun k => hC0 T hT (Λ k) (hΛ k)
  have h := hC Λ R hR A (fun f => by
    have : (fun x => ⨆ k, ‖R k f x‖ₑ) = maximalSum (lineArray Λ) fun n => T n f := by
      funext x; unfold maximalSum; simp only [(hRs _ f).tsum_eq]
    rw [this]; exact hA f)
  choose L hL using fun k => exists_torusSeriesCLM d hp hp' (Λ k) (hΛ k)
  have hgoal := hP.denseT (dense_trigPolynomial (d := d) hp') L (A := C * A) (by
    rintro _ ⟨s, c, rfl⟩
    have h1 : ∀ᵐ t ∂torusMeasure d, ∀ k, L k (∑ j ∈ s, c j • torusChar p j) t =
        ∑ j ∈ s, Λ k (freqVec j) * c j * UnitAddTorus.mFourier j t := ae_all_iff.2 fun k => by
      rw [hL, (hasSum_torusBlock_trig (Λ k) s c).tsum_eq]
      exact coeFn_sum_smul_torusChar s _
    rw [eLpNorm_congr_ae (coeFn_sum_smul_torusChar s c)]
    refine le_trans (hP.monoT _ _ ?_ ?_) (h s c)
    · exact AEMeasurable.iSup fun k => (Lp.aestronglyMeasurable _).eNorm
    · filter_upwards [h1] with t ht
      simp only [ht]; rfl)
  intro f
  have : torusMaximalSum Λ (fun n => torusBlock n f) = fun t => ⨆ k, ‖L k f t‖ₑ := by
    funext t; unfold torusMaximalSum; simp only [hL]
  rw [this]; exact hgoal f

/-- Maximal bound for `𝒯_𝐧` on `𝕋^d` implies maximal bound for `ℝ^d` (blueprint Sections 3-6,
truncation, strong and weak). -/
theorem exists_maximalSum_sharp_le {NL : ((Fin d → ℝ) → ℝ≥0∞) → ℝ≥0∞}
    {NT : (UnitAddTorus (Fin d) → ℝ≥0∞) → ℝ≥0∞}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hP : NormPairL d p NL NT) (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ T : LpFamily d p, (∀ n, HasSymbol (T n) (blockSymbol n)) →
      ∀ Λ : ℕ → (Fin d → ℕ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) → ∀ A : ℝ≥0∞,
        (∀ f : TorusLp d p, NT (torusMaximalSum Λ fun n => torusBlock n f) ≤
          A * eLpNorm f p (torusMeasure d)) →
        ∀ f : LpSpace d p,
          NL (maximalSum (lineArray Λ) fun n => T n f) ≤ C * A * eLpNorm f p volume := by
  classical
  obtain ⟨C0, hC0⟩ := exists_lineOp d hp hp'
  obtain ⟨C1, hC1⟩ := exists_summable_torusBlock (p := p) d hp hp'
  obtain ⟨C, hC⟩ := exists_line_le_torus_cell hP hp hp'
  refine ⟨C * C1, fun T hT Λ hΛ A hA f => ?_⟩
  -- truncation
  let E : ℕ → Finset (Fin d → ℕ) := fun N => Fintype.piFinset fun _ => Finset.range (N + 1)
  let LN : ℕ → ℕ → (Fin d → ℕ) → ℂ := fun N k n => if n ∈ E N then Λ k n else 0
  have hLN : ∀ N k n, ‖LN N k n‖ ≤ 1 := fun N k n => by
    simp only [LN]; split_ifs; exacts [hΛ k n, by simp]
  let s : ℕ → Finset (Fin d → ℤ) := fun N =>
    (E N).biUnion fun n => Fintype.piFinset fun i => frequencyBlock (n i)
  have hs : ∀ N j, j ∈ s N ↔ freqVec j ∈ E N := fun N j => by
    simp only [s, Finset.mem_biUnion, mem_piFinset_frequencyBlock_iff]; simp
  choose R hR hRs _ using fun k => hC0 T hT (Λ k) (hΛ k)
  choose RN hRN hRNs _ using fun N k => hC0 T hT (LN N k) (hLN N k)
  have hbound : ∀ N, ∀ g : TorusLp d p,
      NT (fun t => ⨆ k, ‖torusMultiplier p (s N) (fun j => LN N k (freqVec j)) g t‖ₑ) ≤
        C1 * A * eLpNorm g p (torusMeasure d) := by
    intro N g
    set g' : TorusLp d p := ∑ n ∈ E N, torusBlock n g with hg'
    have h1 : ‖g'‖ₑ ≤ C1 * ‖g‖ₑ := by
      have h2 := ((hC1 g).2 (fun n => if n ∈ E N then 1 else 0)
        (fun n => by split_ifs <;> simp)).2
      rw [tsum_eq_sum (s := E N) fun n hn => by simp [hn],
        Finset.sum_congr rfl fun n hn => show _ = torusBlock n g by simp [hn]] at h2
      simpa [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← NNReal.coe_le_coe] using h2
    have h3 : ∀ k, torusMultiplier p (s N) (fun j => LN N k (freqVec j)) g =
        ∑' n, Λ k n • torusBlock n g' := by
      intro k
      have h4 : ∀ n, torusBlock n g' = if n ∈ E N then torusBlock n g else 0 := fun n => by
        rw [← torusBlockCLM_apply, hg', map_sum]
        simp only [torusBlockCLM_apply, torusBlock_torusBlock]
        simp
      simp only [h4]
      rw [tsum_eq_sum (s := E N) fun n hn => by simp [hn], torusMultiplier_apply,
        Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [ite_eq_left hn, torusBlock, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [mem_piFinset_frequencyBlock_iff] at hj
        rw [hj, smul_smul]
        simp only [LN, hn, ite_true]
        rfl
      · intro m _ n _ hmn
        rw [Function.onFun, Finset.disjoint_left]
        intro j hj hj'
        rw [mem_piFinset_frequencyBlock_iff] at hj hj'
        exact hmn (hj.symm.trans hj')
    have h5 := hA g'
    unfold torusMaximalSum at h5
    simp only [h3]
    refine h5.trans ?_
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, mul_comm (C1 : ℝ≥0∞) A, mul_assoc]
    gcongr
  have hN : ∀ N, NL (fun x => ⨆ k, ‖RN N k f x‖ₑ) ≤ ↑(C * C1) * A * eLpNorm f p volume :=
    fun N => by
    have := hC (LN N) (s N) (fun k j hj => by
      simp only [LN]; rw [ite_eq_right (fun h => hj ((hs N j).2 h))]) (RN N) (hRN N) _ (hbound N) f
    rwa [← mul_assoc, ← ENNReal.coe_mul] at this
  have hlim : ∀ k, Tendsto (fun N => RN N k f) atTop (𝓝 (R k f)) := fun k => by
    have h1 := tendsto_tsum_indicator (hRs k f).summable
      (fun N => {n : Fin d → ℤ | (fun i => (n i + 1).toNat) ∈ E N})
      (fun M N hMN n hn => by
        simp only [E, Set.mem_ofPred_eq, Fintype.mem_piFinset, Finset.mem_range] at hn ⊢
        exact fun i => (hn i).trans_le (by omega))
      (fun n => ⟨∑ i, (n i + 1).toNat, by
        simp only [E, Set.mem_ofPred_eq, Fintype.mem_piFinset, Finset.mem_range]
        exact fun i => Nat.lt_succ_of_le
          (Finset.single_le_sum (f := fun i => (n i + 1).toNat) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i))⟩)
    rw [(hRs k f).tsum_eq] at h1
    convert h1 using 2 with N
    rw [← (hRNs N k f).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [LN, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have := hP.tendL hlim hN
  have h6 : maximalSum (lineArray Λ) (fun n => T n f) = fun x => ⨆ k, ‖R k f x‖ₑ := by
    funext x; unfold maximalSum; simp only [(hRs _ f).tsum_eq]
  rw [h6]; exact this

end

/-- Theorem T3: the maximal operators of `𝒯_𝐧` and of `ΔH_𝐧` on `𝕋^d` have comparable strong
and weak norms, and the series converge (tex:734-741; proof: blueprint Sections 1-6). -/
theorem torusMaximalSum_equiv (d : ℕ) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ Λ : ℕ → (Fin d → ℕ) → ℂ, (∀ k n, ‖Λ k n‖ ≤ 1) →
      (∀ k (f : TorusLp d p), Summable fun n => Λ k n • torusBlock n f) ∧
      (∀ k (f : TorusLp d p), Summable fun n => Λ k n • torusHaarBlock n f) ∧
      ∀ A : ℝ≥0∞,
        ((∀ f : TorusLp d p, eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p
              (torusMeasure d) ≤ A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p, eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p
              (torusMeasure d) ≤ C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p, eLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p
              (torusMeasure d) ≤ A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p, eLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p
              (torusMeasure d) ≤ C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p, torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p, torusWeakLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p ≤
              C * A * eLpNorm f p (torusMeasure d)) ∧
        ((∀ f : TorusLp d p, torusWeakLpNorm (torusMaximalSum Λ fun n => torusBlock n f) p ≤
              A * eLpNorm f p (torusMeasure d)) →
          ∀ f : TorusLp d p, torusWeakLpNorm (torusMaximalSum Λ fun n => torusHaarBlock n f) p ≤
              C * A * eLpNorm f p (torusMeasure d)) := by
  obtain ⟨T, hTb, hT⟩ := exists_sharpBlockFamily d hp hp'
  obtain ⟨C1, hC1⟩ := FourierHaarMultipliers.maximalSum_blockMultiplier_equiv_haar d hp hp'
  obtain ⟨Cs, hs⟩ := exists_torusMaximalSum_block_le (normPair_strong d hp hp') hp hp'
  obtain ⟨Cs', hs'⟩ := exists_maximalSum_sharp_le (normPairL_strong d hp hp') hp hp'
  obtain ⟨Cw, hw⟩ := exists_torusMaximalSum_block_le (normPair_weak d hp hp') hp hp'
  obtain ⟨Cw', hw'⟩ := exists_maximalSum_sharp_le (normPairL_weak d hp hp') hp hp'
  obtain ⟨Cb, hb⟩ := exists_summable_torusBlock (p := p) d hp hp'
  have hcov := isDilationCovariant_sharpBlock hp' hT
  refine ⟨Cs * C1 + C1 * Cs' + Cw * C1 + C1 * Cw', fun Λ hΛ => ⟨fun k f => ((hb f).2 _ (hΛ k)).1,
    fun k f => (hasSum_torusHaarBlock hp hp' f).2 _ (hΛ k), fun A => ?_⟩⟩
  have hiff := torusHaar_le_iff hp hp' Λ hΛ
  obtain ⟨-, -, hT1⟩ := hC1 T hTb (extendArray Λ) fun k n => hΛ k _
  have e1 : lineArray Λ = fun k n => extendArray Λ k (n + fun _ => 1) := rfl
  have e2 : extendArray Λ = fun k n => lineArray Λ k (n + fun _ => -1) := by
    funext k n; simp [lineArray, extendArray]
  refine ⟨fun h f => ?_, fun h f => ?_, fun h f => ?_, fun h f => ?_⟩
  · have h1 := (hT1 A).1 ((hiff A).1.1 h)
    have h2 := hs T hT Λ hΛ _ (by rw [e1]; exact hcov.eLpNorm_maximalSum_shift hp' _ h1 _) f
    refine h2.trans ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    gcongr
    exact le_add_right (le_add_right (le_add_right le_rfl))
  · have h1 := hs' T hT Λ hΛ _ h
    have h2 := hcov.eLpNorm_maximalSum_shift hp' (lineArray Λ) h1 fun _ => -1
    rw [← e2] at h2
    have h3 := (hiff _).1.2 ((hT1 _).2.1 h2) f
    refine h3.trans ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    gcongr
    exact le_add_right (le_add_right (le_add_left le_rfl))
  · have h1 := (hT1 A).2.2.1 ((hiff A).2.1 h)
    have h2 := hw T hT Λ hΛ _ (fun f => by
      have := hcov.weakLpNorm_maximalSum_shift hp' _ h1 (fun _ => 1) f
      rwa [weakLpNorm_eq_weakNorm] at this) f
    rw [torusWeakLpNorm_eq_weakNorm]
    refine h2.trans ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    gcongr
    exact le_add_right (le_add_left le_rfl)
  · have h1 := hw' T hT Λ hΛ _ (fun f => by rw [← torusWeakLpNorm_eq_weakNorm]; exact h f)
    have h2 := hcov.weakLpNorm_maximalSum_shift hp' (lineArray Λ)
      (fun f => by rw [weakLpNorm_eq_weakNorm]; exact h1 f) fun _ => -1
    rw [← e2] at h2
    have h3 := (hiff _).2.2 ((hT1 _).2.2.2 h2) f
    refine h3.trans ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    gcongr
    exact le_add_left le_rfl

end FourierHaarMultipliers
