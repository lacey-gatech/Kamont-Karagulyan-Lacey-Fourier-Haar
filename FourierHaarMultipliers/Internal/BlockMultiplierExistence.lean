-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
module

public import FourierHaarMultipliers.Frozen.IsBlockMultiplier
public import FourierHaarMultipliers.Frozen.LpFamily
import FourierHaarMultipliers.BlockMultiplier
import FourierHaarMultipliers.SharpTransference

/-!
# Provider for the multipliers `𝒯_𝐧`

The proof of the frozen theorem in `FourierHaarMultipliers/Frozen/BlockMultiplierExistence.lean`
(tex:204-214). Existence, orthogonality and the resolution of the identity come from the operators
with symbol `𝟙_{D_𝐧}` (`exists_sharpBlock`) through `isBlockMultiplier_iff_hasSymbol`.
-/

@[expose] public section

namespace FourierHaarMultipliers.Internal

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

/-- The multipliers `𝒯_𝐧` exist on `L^p`, `1 < p < ∞`, and are unique. They are mutually
orthogonal projections: `𝒯_𝐦 𝒯_𝐧 = δ_{𝐦𝐧} 𝒯_𝐧`, and `⟨𝒯_𝐧 f, g⟩ = ⟨f, 𝒯_𝐧 g⟩` for
`f, g ∈ L^p ∩ L^2`, where `⟨f, g⟩` is the integral of `f` times the conjugate of `g`. Moreover
`∑_𝐧 𝒯_𝐧 f = f` unconditionally in `L^p` (tex:204-214, the statements about `𝒯_𝐧`). Provider of the
frozen `FourierHaarMultipliers.exists_unique_blockMultiplier`. -/
theorem exists_unique_blockMultiplier :
    ∀ (d : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ T : LpFamily d p, (∀ n, IsBlockMultiplier n (T n)) ∧
      (∀ n (R : LpSpace d p →L[ℂ] LpSpace d p), IsBlockMultiplier n R → R = T n) ∧
      (∀ m n f, T m (T n f) = if m = n then T n f else 0) ∧
      (∀ n (f g : LpSpace d p), MemLp f 2 volume → MemLp g 2 volume →
        ∫ x, T n f x * conj (g x) = ∫ x, f x * conj (T n g x)) ∧
      ∀ f, HasSum (fun n => T n f) f := by
  intro d p _ hp hp'
  obtain ⟨T, hT, -⟩ := exists_sharpBlock d hp hp'
  obtain ⟨q, hpq⟩ := exists_holderConjugate hp
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp'
  have hq2 : q < ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp
  obtain ⟨T', hT', -⟩ := exists_sharpBlock d hq1 hq2
  obtain ⟨R, hR, -⟩ := exists_sharpBlock d ENNReal.one_lt_two ENNReal.ofNat_lt_top
  refine ⟨T, fun n => (isBlockMultiplier_iff_hasSymbol hp hp' n).2 (hT n), ?_,
    fun m n f => sharpBlock_apply_apply hp' hT m n f, ?_,
    fun f => hasSum_sharpBlock hp hp' hT f⟩
  · intro n R' hR'
    exact HasSymbol.ext hp' ((isBlockMultiplier_iff_hasSymbol hp hp' n).1 hR') (hT n)
  · intro n f g hf hg
    exact integral_mul_conj_blockSymbol hp hp' n (hT n) (hT' n) (hR n) f g hf hg

end FourierHaarMultipliers.Internal
