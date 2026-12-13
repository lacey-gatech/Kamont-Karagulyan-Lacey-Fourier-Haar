# Architecture and phase plan

Date: 2026-12-11. Source pins refer to docs/SOURCE.md's hash.

## Mathlib v4.36.0 coverage survey (2026-12-11)

Present and reusable:
- Lebesgue/Bochner integration, `lintegral`, `eLpNorm`, `MeasureTheory.Lp`.
- Conditional expectation (`MeasureTheory.condExp`) and discrete-time
  martingales, Doob inequalities (`Mathlib.Probability.Martingale.*`) — on
  probability spaces; the paper's dyadic martingales on ℝ (σ-finite) will
  mostly be built directly from averages over dyadic intervals instead.
- Fourier transform on ℝ^d and Schwartz space; Plancherel; Fourier series on
  the circle (`fourierCoeff`, `fourierBasis`).
- Uniform convexity (`UniformConvexSpace`); **no** 2-uniform smoothness, no
  Ball–Carlen–Lieb.
- Marcinkiewicz interpolation: absent. Riesz projection L^p bounds: absent.

Absent (project must build or freeze as external-input drafts):
- Haar system, dyadic grid on ℝ, dyadic averaging operators.
- Hardy–Littlewood / strong maximal functions and Fefferman–Stein.
- All Littlewood–Paley theory (Haar, sharp dyadic, periodic blocks).
- Weak-L^p (Lorentz) operator norms (define `wnorm`-style as needed).
- Vector-valued Calderón–Zygmund theory.

The sibling repository PrimeSparseDec2026 has maximal-function and LP modules
but on the discrete carrier ℤ; not reusable here.

## Carrier proposals (author rulings requested at each freeze)

- **Dimension staging.** Build d = 1 (Section 2) concretely on ℝ first; the
  d-dimensional layer (Section 3) uses the carrier `Fin d → ℝ` with
  `MeasureTheory.volume` (product measure), coordinates acted on one at a
  time. `EuclideanSpace` is not needed (no inner product is used).
- **Function values.** ℂ-valued functions; kernels `K : ℤ → ℝ → ℝ → ℂ`
  (modulus hypotheses as `‖·‖`; the applications use real kernels, ℂ is the
  general reading of the source).
- **Dyadic intervals.** `I n x = Set.Ico (2^(-n) ⌊2^n x⌋) (2^(-n)(⌊2^n x⌋+1))`
  (half-open, n ∈ ℤ, length 2^(-n)), matching tex:289 ("unique dyadic
  interval of length 2^{-n} containing x").
- **Maximal operators.** `ℝ≥0∞`-valued via `lintegral`, no integrability side
  conditions in statements; `M_q g x` is the sup over open intervals
  (a, b) ∋ x of the q-average (tex:381-385). Statements that the paper gives
  for "g with finite right-hand side" are stated as unconditional `ℝ≥0∞`
  inequalities, which imply them.
- **Operator-norm equivalences** (T1, T2, T3): stated as pairs of
  implications between best-constant bounds ("if ℋ*_Λ maps L^p to L^p with
  constant A, then 𝒯*_Λ does with constant ≤ C·A", and conversely), with C
  depending only on (d, p) resp. (d, p, μ, δ, ν). Exact shape to be fixed at
  the Phase 3/4 freezes.

## Phases

Phase 0 — infrastructure (no freeze): dyadic interval API (membership,
nesting I_n ⊂ I_{n-1}, endpoints in 2^{-n}ℤ, measure), geometric sums,
`ℝ≥0∞` maximal function API (monotonicity, trivial bounds, average ≤ M_q).

Phase 1 — **keystone: Lemma 2.3 `pointwise`** (tex:405-414). Frozen
definitions: kernel-family conditions K1)–K4) (tex:265-276), transition
kernel `K_{h,n}` (tex:301-309), maximal function `M_q` (tex:381-385), dyadic
interval. Frozen theorem anchor: the pointwise bound with explicit
γ = 2^(-min{δ/2, 1, 1/q′}) and ∃C binder preceding (K, g, n, h, x).
Internal providers: steps 1–5 of §2.2 (osc, u2, y12, y14, trivbd, y22, y13).
This is the paper's key lemma and is fully elementary: it needs only the
*definition* of M_q, no covering theorem.

Phase 2 — operator half of Lemma 2.3 and tensorization (S3.1). Sealed
2026-12-12: the bound for `T_{h,n} g` (tex:411-413) and the d-dimensional
pointwise bound (`pointd`, tex:487-491) for the product kernel. Supporting
modules: `KernelRepresentation` ((repn), tex:301-309, ruling R12),
`MaximalFunctionENNReal` (`M_q` of an `ℝ≥0∞`-valued function, and the transfer of
a kernel bound to such functions), `StrongMaximalFunctionAPI` (recursion in the
dimension, a.e. independence, joint measurability), `TensorIteration` (Tonelli
and induction on `d`). Not done here, by ruling R10: the d-dimensional
operators, their commutation, and the claim that the product kernel is the
kernel of `T_{𝐡,𝐧}` (tex:472-486). They belong to Phase 3.

Phase 3 — subordination and transference (S3.2–3.3). Sealed 2026-12-12: `∑ ΔH_𝐧 = I`
(tex:211-214), P1 (tex:523-535), both parts of T2 (tex:571-586), C-smooth
(tex:646-657), with eleven definitions (statements and rulings R13-R22:
PROPOSAL-PHASE3-2026-12-12.md). No external input. The proofs differ from the
source: the Haar Littlewood–Paley inequality (y21) is proved; Fefferman–Stein
(u41), (y27), K6) and the reduction to finite arrays (tex:517-521) are not
used. P1 rests on an `ℓ²`-valued bound for the transition kernels, proved in one
variable from Lemma 2.3 and iterated over the coordinates, not on (pointd).
Operators on `L^p(ℝ^d)` are handled through products of one-variable kernels
with bounded rows and columns (`TensorOperator.lean`). Plan:
BLUEPRINT-PHASE3-2026-12-12.md (dimension one) and
BLUEPRINT-PHASE3-RD-2026-12-12.md (`ℝ^d`).

Phase 4 — Theorem T1 (S4). Sealed 2026-12-12: T1 (tex:221-232), (sharpLP) (tex:699-704), existence
and uniqueness of the operators `𝒯_𝐧` on `L^p` (tex:204-214), and `ΔH_𝐧` as the projection onto
the Haar block (tex:201-202), with five definitions (statements and rulings R23-R28:
PROPOSAL-PHASE4-2026-12-12.md). No external input. Differences from the source: (sharpLP), tex:699-704, which the paper cites,
is proved (`squareFunction_sharpBlock_equiv`). The half-line projections come from T2 applied
to a smooth one-sided partition of unity (`OrthantProjection.lean`), where the
paper cites the classical theorem; their `ℓ²`-valued form from rotation invariance (`MarcinkiewiczZygmund.lean`); there
is no iteration over the coordinates. Operators are handled through their Fourier symbols
(`FourierSymbol.lean`). Plan: BLUEPRINT-PHASE4-2026-12-12.md.

Phase 5 — periodic case (S5). Sealed 2026-12-12: T3 (tex:734-741), both families of projections
on `𝕋^d` as complete orthogonal families (tex:726-732), `ΔH_𝐧` as the projection onto the Haar
block (tex:728-731), Lemmas `haarshift`, `down`, `up` (tex:827-833, 881-884, 900-906), with twelve
definitions (statements and rulings R29-R35: PROPOSAL-PHASE5-2026-12-12.md). No external input. The
proof is not the paper's: T3 follows from T1 by transference between `𝕋^d` and `ℝ^d`; the de la
Vallée Poussin family, the periodic Littlewood–Paley inequality, the Riesz projections and the
bootstrap are not used. Plan: BLUEPRINT-PHASE5-2026-12-12.md.

Phase 6 — sharp bounds (S6). Sealed 2026-12-12: T4 (tex:248-255), T5 (tex:1072-1077), T8
(tex:1028-1033) and Lemma `ell2smooth` (tex:1060-1062), with four definitions (statements and
rulings R36-R42: PROPOSAL-PHASE6-2026-12-12.md). No external input: the martingale inequalities
that replace (bdg) and the product Littlewood–Paley inequality, the smoothness of `ℓ^{2m}`, Doob's
inequality and a weighted conditional Jensen inequality are proved in the library. Sums over
`ℤ^d` are treated one index at a time, with values in `ℓ²`; no product structure is needed
(`MultiMartingale.lean`), so that the bound applies to `ΔH_𝐧 f` for every `f ∈ L^p(ℝ^d)`. The lower
bound of T4 uses sums of Rademacher functions, for every `1 < p < ∞`, in place of the theorem of
Nikishin and Ul'yanov and interpolation. Plan: BLUEPRINT-PHASE6-2026-12-12.md.

Phase 7 — Weyl multipliers (S7). Sealed 2026-12-13: Corollaries C1 (tex:1298-1308) and C2
(tex:1363-1366), with six definitions (statements and rulings R43-R48: PROPOSAL-PHASE7-2026-12-12.md). No
external input: the maximal inequality (t8) comes from T3 and the one-parameter case of
`exists_multiMartingale_maximal_le`, and both corollaries follow from it with the blocks
`2^{2^k} ≤ n < 2^{2^{k+1}}`; the theorems of Karagulyan and Poleshchuk are not used. Plan:
BLUEPRINT-PHASE7-2026-12-12.md.

All phases are unconditional mathematics with no external inputs. The anchors of Phases 1–6
were sealed on 2026-12-12, those of Phase 7 on 2026-12-13.

## Root theorems to freeze early (once their carriers exist)

T1 (tex:221-232), T2 (tex:571-586), T3 (tex:734-741), T4 (tex:248-255),
T5 (tex:1072-1077), T8 (tex:1028-1033). T1/T2 freezes happen at Phase 3–4
when the L^p operator-norm shape is fixed; freezing them earlier would force
carrier decisions the Phase 1–2 work does not need.
