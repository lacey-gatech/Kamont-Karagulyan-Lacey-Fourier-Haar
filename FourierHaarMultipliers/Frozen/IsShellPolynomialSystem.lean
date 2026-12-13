-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-13 (docs/PROPOSAL-PHASE7-2026-12-12.md),
-- audited in docs/AUDIT-PHASE7-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.FrequencyBlock
public import FourierHaarMultipliers.Frozen.RectangleShell
public import FourierHaarMultipliers.Frozen.TorusLp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The systems (r33) of Corollary C1 (frozen)

Source: tex:1270-1275 and 1298-1305, pinned in `docs/SOURCE.md`. Rulings R43 and R46.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory Filter

/-- `P` is an orthonormal system of trigonometric polynomials (r33) that satisfies the hypothesis
of Corollary C1 for the rectangles given by `r` (tex:1270-1275, 1298-1305): each `r_i` is
non-decreasing and tends to `∞`, and `P_m = ∑_{𝐣 ∈ G_m} c_𝐣 e^{2πi 𝐣·𝐱}`, where the `G_m ⊂ ℤ^d`
are pairwise disjoint finite sets, each a union of some of the sets `⋃_{𝐧 ∈ U_l} Δ_𝐧`. -/
def IsShellPolynomialSystem {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2) : Prop :=
  (∀ i, Monotone fun m => r m i) ∧ (∀ i, Tendsto (fun m => r m i) atTop atTop) ∧
    Orthonormal ℂ P ∧
    ∃ (G : ℕ → Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      Pairwise (Function.onFun Disjoint G) ∧
      (∀ m, ∃ L : Set ℕ, (G m : Set (Fin d → ℤ)) =
        ⋃ l ∈ L, ⋃ n ∈ rectangleShell r l, {j | ∀ i, j i ∈ frequencyBlock (n i)}) ∧
      ∀ m, P m = ∑ j ∈ G m,
        c j • ContinuousMap.toLp 2 (torusMeasure d) ℂ (UnitAddTorus.mFourier j)

end FourierHaarMultipliers
