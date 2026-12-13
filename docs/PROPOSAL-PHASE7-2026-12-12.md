# PROPOSAL — Phase 7 freeze batch (2026-12-12)

**Status: APPROVED by the author on 2026-12-13 ("Approve and freeze"), as the text with
sha256 `1cdcbc59bfdee98637a3e7d44c86a4091c4e7c41a9db1f29868a3c18e75b2590`, and frozen and sealed the
same day. (t8) stays a library theorem (R48).** Only this passage has changed since. Putting back "**Status: DRAFT, awaiting author approval. Nothing below is frozen.**"
in place of everything from "**Status: APPROVED" to the HTML comment that ends this passage, comment included,
reproduces that hash. The file `WeylDefs.lean` was deleted when its definitions moved to `Frozen/`. <!-- end of status passage --> Audited by an independent reader
([AUDIT-PHASE7-2026-12-12.md](AUDIT-PHASE7-2026-12-12.md), PASS WITH FINDINGS, revised text rechecked there); all findings are applied, and the one that the auditor left to the author
(F6, whether to freeze (t8)) is put to the author in R48. Scope: Section 7, that is, Corollary C1
(tex:1298-1308) and Corollary C2 (tex:1363-1366), with the definitions they need. It is the last batch: with it every
theorem, proposition, lemma and corollary that the paper states and proves is covered.

Source: `Fourier_Haar_Multiplers.tex`,
sha256 `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`.
Proof plan: [BLUEPRINT-PHASE7-2026-12-12.md](BLUEPRINT-PHASE7-2026-12-12.md). It uses none of the results that Section 7 cites
(Karagulyan's PC-multiplier theorem for martingale differences, Poleshchuk's theorem, Ul'yanov's theorem `OT1`).

| # | Declaration | Kind | Source pin |
|---|---|---|---|
| 1 | `IsWeylMultiplier` | def | tex:1208-1217 |
| 2 | `IsRCMultiplier` | def | tex:1221-1222 |
| 3 | `IsUCMultiplier` | def | tex:1222-1224 |
| 4 | `IsPCMultiplier` | def | tex:1256-1262 |
| 5 | `rectangleShell` (the shells `U_m`, (rect)) | def | tex:1270-1275 |
| 6 | `IsShellPolynomialSystem` (the systems (r33) with the hypothesis of C1) | def | tex:1270-1275, 1298-1305 |
| 7 | `isPCMultiplier_log_of_isShellPolynomialSystem` (Corollary C1) | theorem | tex:1298-1308 |
| 8 | `isUCMultiplier_of_isShellPolynomialSystem` (Corollary C2) | theorem | tex:1363-1366 |

Both theorems are proved in the library without `sorry`, with the axioms `propext`, `Classical.choice` and `Quot.sound` only, as
`shellPolynomials_log_multiplier` (item 7) and `shellPolynomials_unconditional_multiplier` (item 8) in `WeylCorollaries.lean`; the statements there have
the wording below.

On approval, items 1-6 become frozen definitions and items 7-8 frozen theorems.

## Rulings requested

R1-R42 carry over. New:

- **R43 — numbering.** All sequences are numbered from 0. The paper's `φ_n`, `a_n`, `w(n)`, `P_m`, `G_m`, `U_m`, `R_m` with `n, m ≥ 1` are the members
  `n-1`, `m-1` in Lean. So `w(n) = log n` becomes `n ↦ log (n + 1)`, (a4) becomes `∑ 1/((n+1) w_n) < ∞`, and `U_0 = R_0`, `U_{m+1} = R_{m+1} ∖ R_m`.
- **R44 — multipliers.** The sequence `φ` is in `L²(μ)` for an arbitrary measure `μ`; the paper has `L²(0,1)` in the definitions and needs `L²(𝕋^d)` in
  C1. The coefficients are complex, with `|a_n|²` for `a_n²`; this is the same as with real coefficients: for `w ≥ 0` the real
  and the complex form of each definition are equivalent, for PC-multipliers if `φ` is orthonormal. The definitions do not ask that `w` be positive or tend
  to `∞` (tex:1208-1209): `log n` is 0 for `n = 1`, so with positivity in the definition C1 would be false as printed. `Summable` is absolute convergence,
  so a weight with negative members would count as `|w|`; in C1 and C2 `w ≥ 0`. The definitions do not ask that `φ` be orthonormal either; in C1 and C2 it is a hypothesis. It matters for
  the PC-property: if `φ` has no infinite orthonormal system of polynomials, every `w` is a PC-multiplier, so "PC implies RC" (tex:1262-1263) needs `φ` orthonormal. "Converges a.e." means that for almost every `x` the partial sums have a limit in `ℂ`.
- **R45 — RC, UC, PC.** A subsequence in an arbitrary order is `φ_{σ(0)}, φ_{σ(1)}, …` with `σ : ℕ → ℕ` injective. A rearrangement is a permutation `σ`
  of `ℕ`; the null set may depend on `σ`; with one null set for all `σ` the series would converge absolutely a.e., and C2 would be false. For an RC-multiplier
  the weight `w_k` belongs to the `k`-th member of the new sequence, for a UC-multiplier `w_n` stays with the term `a_n φ_n` (tex:1221-1224). For a PC-multiplier the polynomials `p_m = ∑_{j∈G_m} a_j φ_j` have complex coefficients and form an infinite
  orthonormal system (tex:1256-1260); for finite systems there is nothing to prove.
- **R46 — the systems of C1.** `P_m ∈ L²(𝕋^d)`, the `c_𝐣` are complex, the `G_m ⊂ ℤ^d` are finite and pairwise disjoint, and each is a union of some of the sets
  `⋃_{𝐧∈U_l} Δ_𝐧`, with any set of indices `l`. The hypothesis `r_i(m) → ∞` is kept, as at tex:1272, although the proofs do not use it. The predicate
  can be satisfied for every `d ≥ 1`, for example by `r_i(m) = m` and one exponential in each shell; for `d = 0` it cannot, and C1 and C2 say nothing. One function `c` for all `m`
  is no restriction, because the `G_m` are disjoint.
- **R47 — C2.** `w` is a non-decreasing sequence of positive numbers. Positivity is the standing assumption at tex:1208-1209; `w(n) → ∞` follows from (a4) and
  is not a separate hypothesis. Positivity is needed in Lean, where `1/0 = 0`. The converse, that (a4) is necessary, is not claimed in C2 and is not part of the batch. It is false
  for some of these systems: for `d = 1` and `P_m = e^{2πi 2^m x}` every `w` with `w(n) ≥ c > 0` is a UC-multiplier (AUDIT-PHASE7-2026-12-12.md, remark h).
- **R48 — what is not in the batch.** The inequality (t8), tex:1310-1314, is a step of the proof of C1; it is the library theorem
  `exists_hasLogMaximalBound_shellPolynomials`, for all finite sequences of distinct `P_m` in any order, with a constant that depends on `d` only. As proposed, it stays there. It can be
  frozen too, if you want it: the auditor gives a statement in the printed form, with a proof (AUDIT-PHASE7-2026-12-12.md, F6; the proof is in the section Recheck).
  Also not stated: that a PC-multiplier is an RC-multiplier for every orthonormal `Φ` (tex:1262-1263), which is the library theorem `IsPCMultiplier.isRCMultiplier`;
  for the systems of C1 it is part of C1.
  Not stated: the results of the literature quoted in Section 7 (tex:1217-1265), and the description of `∑_{𝐧∈R_m} ΔH_𝐧` as a conditional expectation and of the
  system `𝓓` (tex:1276-1296); the Lean proof uses instead that the sums over the shells are martingale differences.

## Lean block

sha256 of the block: `397ceaa62fda39f87cfe638a806d6b9e3093b9deeb3b1fc330ad6306e96d008f`. The proofs are omitted. Opened: `MeasureTheory`, `Filter`, `Topology`, `ENNReal`.

```lean
/-- `w` is an a.e. convergence Weyl multiplier for the sequence `φ` in `L²(μ)` (tex:1208-1217):
every series `∑ a_n φ_n` with `∑ |a_n|² w_n < ∞` converges a.e. -/
def IsWeylMultiplier {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (φ : ℕ → Lp ℂ 2 μ)
    (w : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℂ, Summable (fun n => ‖a n‖ ^ 2 * w n) →
    ∀ᵐ x ∂μ, ∃ s : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, a n * φ n x) atTop (𝓝 s)

/-- `w` is an RC-multiplier for `φ` (tex:1221-1222): it is a Weyl multiplier for every subsequence
of `φ`, taken in an arbitrary order. -/
def IsRCMultiplier {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (φ : ℕ → Lp ℂ 2 μ)
    (w : ℕ → ℝ) : Prop :=
  ∀ σ : ℕ → ℕ, Function.Injective σ → IsWeylMultiplier (fun k => φ (σ k)) w

/-- `w` is a UC-multiplier for `φ` (tex:1222-1224): if `∑ |a_n|² w_n < ∞`, then `∑ a_n φ_n`
converges a.e. after every rearrangement `σ` of its terms. The exceptional null set may depend
on `σ`. -/
def IsUCMultiplier {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (φ : ℕ → Lp ℂ 2 μ)
    (w : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℂ, Summable (fun n => ‖a n‖ ^ 2 * w n) → ∀ σ : Equiv.Perm ℕ,
    ∀ᵐ x ∂μ, ∃ s : ℂ,
      Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n) * φ (σ n) x) atTop (𝓝 s)

/-- `w` is a PC-multiplier for `φ` (tex:1256-1262): it is a Weyl multiplier for every orthonormal
system of non-overlapping polynomials `p_m = ∑_{j ∈ G_m} a_j φ_j`, where the `G_m` are pairwise
disjoint finite sets of indices. In the source `φ` is orthonormal; here this is not part of the
definition, and without it there may be no such system. -/
def IsPCMultiplier {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} (φ : ℕ → Lp ℂ 2 μ)
    (w : ℕ → ℝ) : Prop :=
  ∀ (G : ℕ → Finset ℕ) (a : ℕ → ℂ), Pairwise (Function.onFun Disjoint G) →
    Orthonormal ℂ (fun m => ∑ j ∈ G m, a j • φ j) →
      IsWeylMultiplier (fun m => ∑ j ∈ G m, a j • φ j) w

/-- The shells `U_0 = R_0`, `U_{m+1} = R_{m+1} ∖ R_m` of the coordinate rectangles
`R_m = {𝐧 ∈ ℕ^d : n_i ≤ r_i(m)}`, (rect), tex:1270-1275. The paper numbers them from `1`. -/
def rectangleShell {d : ℕ} (r : ℕ → Fin d → ℕ) : ℕ → Finset (Fin d → ℕ)
  | 0 => Finset.Iic (r 0)
  | m + 1 => Finset.Iic (r (m + 1)) \ Finset.Iic (r m)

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

/-- Corollary C1 (tex:1298-1308): `log n` is a PC-multiplier, and in particular a Weyl multiplier
and an RC-multiplier, for every system `{P_m}` as in (r33). The sequences are numbered from `0`, so
the paper's `log n`, `n ≥ 1`, is `log (n + 1)`. -/
theorem isPCMultiplier_log_of_isShellPolynomialSystem :
    ∀ {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      IsPCMultiplier P (fun n => Real.log (n + 1)) ∧
        IsWeylMultiplier P (fun n => Real.log (n + 1)) ∧
        IsRCMultiplier P fun n => Real.log (n + 1)

/-- Corollary C2 (tex:1363-1366): a non-decreasing sequence `w` of positive numbers with
`∑ 1/(n w(n)) < ∞`, (a4), is a UC-multiplier for every system `{P_m}` as in Corollary C1. The
sequences are numbered from `0`. -/
theorem isUCMultiplier_of_isShellPolynomialSystem :
    ∀ {d : ℕ} (r : ℕ → Fin d → ℕ) (P : ℕ → TorusLp d 2), IsShellPolynomialSystem r P →
      ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → Monotone w →
        Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) * w n)) → IsUCMultiplier P w
```
