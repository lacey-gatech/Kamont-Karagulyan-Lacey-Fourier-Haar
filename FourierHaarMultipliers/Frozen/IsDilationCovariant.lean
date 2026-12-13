-- On maximal Fourier multipliers over dyadic blocks.
-- Kamont, Karagulyan, Lacey.
-- FROZEN: author-approved 2026-12-12 (docs/PROPOSAL-PHASE3-2026-12-12.md),
-- audited in docs/AUDIT-PHASE3-2026-12-12.md. One declaration per file. The
-- current proof state is recorded only in docs/frozen-anchors.json. Do not edit
-- without renewed approval and audit.
module

public import FourierHaarMultipliers.Frozen.LpFamily

/-!
# Dilation covariance (frozen)

Source: tex:509-511, pinned in `docs/SOURCE.md`.
-/

@[expose] public section

namespace FourierHaarMultipliers

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Dilation covariance `S_{𝐧+𝐡} σ_𝐡 = σ_𝐡 S_𝐧`, `σ_𝐡 f(𝐱) = f(2^{h_1}x_1,…,2^{h_d}x_d)`
(tex:509-510). -/
def IsDilationCovariant {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : LpFamily d p) : Prop :=
  ∀ (n h : Fin d → ℤ) (f g : LpSpace d p),
    g =ᵐ[volume] (fun x => f fun j => (2 : ℝ) ^ h j * x j) →
      S (n + h) g =ᵐ[volume] fun x => S n f fun j => (2 : ℝ) ^ h j * x j

end FourierHaarMultipliers
