# Independent statement audit — Phase 1 frozen declarations (pre-freeze)

- Date: 2026-12-11
- Auditor: independent statement auditor (lean-statement-audit procedure)
- Audit target: `<scratch>/probe_phase1.lean`
  (pre-freeze probe; five proposed frozen declarations, namespace `FourierHaarMultipliers`)
- Mathematical source: `Fourier_Haar_Multiplers.tex`
  - sha256 recomputed by auditor:
    `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2` — **matches pin**.
- Toolchain: Lean 4.36.0 + Mathlib v4.36.0.
- Elaboration evidence (run from repo root):
  `lake env lean <scratch>/probe_phase1.lean`
  → sole diagnostic: `probe_phase1.lean:55:8: warning: declaration uses 'sorry'` (the theorem), exit 0. **Confirmed.**
- Manifest pinning: N/A at this stage (pre-freeze proposal audit; no manifest entries exist yet).
  This audit certifies declaration fidelity only. `PROOF_STATUS` of the theorem is `FROZEN_UNPROVED`.
- All source pins below were re-derived by the auditor from the raw LaTeX (lines 210–470, 655–805 read in full),
  not taken from the proposal.

Global convention governing all constants (re-derived pin, tex:215-217):

> "Throughout the paper $a\lesssim b$ means $a\le c\cdot b$ with a constant $c$ depending only on the
> dimension $d$, the exponent $p$, and the parameters of the kernels involved"

For Lemma 2.3 (`pointwise`) there is no $p$ and $d=1$, so the hidden constant depends only on the kernel
parameters $\mu,\delta$ and the lemma's exponent $q$ (the proof visibly uses $\mu$ via K1 in \e{trivbd}
and $q$ via Hölder). This is the uniformity standard enforced below.

---

## 1. `def dyadicLeft` / `def dyadicInterval`

**Re-derived pin: tex:285-289** (display (r15) at 286-288; the defining sentence at tex:289):

> "where $I_n(x)$ is the unique dyadic interval of length $2^{-n}$ containing $x$."

Supporting conventions used elsewhere in the source: tex:310 "Since $I_n(x)\subset I_{n-1}(x)$", and
tex:374 "the endpoints of $I_{n-1}(x)$ and of $I_n(x)$ all lie in $2^{-n}\ZZ$".

**Lean body.** `dyadicLeft n x = 2^(-n) * ⌊2^n x⌋`, `dyadicInterval n x = Set.Ico (dyadicLeft n x) (dyadicLeft n x + 2^(-n))`.
`2^n` elaborates as real `zpow` (verified with `pp.all`), so all powers are positive for every `n : ℤ`.

**Checks performed.**
- Transient Lean check (compiled, then deleted): `x ∈ dyadicInterval n x` and
  `volume (dyadicInterval n x) = ENNReal.ofReal (2^(-n))` both proved. So the interval is a dyadic
  interval of generation `n` (left endpoint `⌊2^n x⌋ · 2^{-n} ∈ 2^{-n}ℤ`), of length `2^{-n}`, containing `x`.
- Uniqueness of the containing interval among half-open generation-`n` dyadic intervals is automatic
  for the `Ico` convention (the intervals `[k2^{-n},(k+1)2^{-n})`, `k ∈ ℤ`, partition ℝ), matching
  "the unique dyadic interval ... containing $x$". With a closed convention uniqueness would fail at
  dyadic rationals, so `Ico` is the only convention under which the source sentence is literally true.
- Nesting `I_n(x) ⊆ I_{n-1}(x)` (tex:310) holds for the floor-based definition (proof content, not asserted
  in the def — correct: it is a lemma, not part of the definition).

**Carrier note.** The source does not spell out the half-open endpoint convention; it is forced by
uniqueness and consistent with tex:374. This is a convention ruling the author should record (R1 below).

**Verdict lines.**
```
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
**Verdict: APPROVE WITH NOTES** (record ruling R1).

---

## 2. `def maximalFunction` (M_q)

**Re-derived pin: tex:381-385**, display (r24) at tex:382-384:

> "$\MM_q (f)(x)=\sup_{I\ni x}\left(\frac{1}{|I|}\int_I|f|^q\right)^{1/q}$,
> the supremum being over all open cubes $I\subset\ZR^d$ containing $x$; for $q=1$ we write $\MM$."

In the one-dimensional setting of Lemma 2.3 the open cubes are precisely the bounded open intervals.

**Lean body.** `⨆ (a b : ℝ) (_ : a < x) (_ : x < b), ((ENNReal.ofReal (b-a))⁻¹ * ∫⁻ t in Set.Ioo a b, ‖g t‖ₑ ^ q) ^ (1/q)`
valued in `ℝ≥0∞`. Verified with `pp.all`: both `^` are `ENNReal.rpow`; the integral is `∫⁻` against
`volume.restrict (Set.Ioo a b)`; `‖·‖ₑ` is the extended norm of `ℂ` (= `|g t|` as `ℝ≥0∞`).

**Checks.**
- Index set: `(a, b)` with `a < x < b` enumerates exactly the bounded open intervals containing `x`
  (`x ∈ Ioo a b ↔ a < x ∧ x < b`). Unbounded intervals are excluded, as the source's "cubes" requires.
  The Prop-binders make the sup over the empty contribution `⊥ = 0` when `a < x < b` fails; the genuine
  index set is always nonempty (`a = x-1, b = x+1`), so no vacuous-degenerate case arises. In particular
  `b - a > 0` throughout the effective range, so `(ENNReal.ofReal (b-a))⁻¹` is finite and positive and
  equals `1/|I|` (`volume (Ioo a b) = ofReal (b-a)`). There is **no** fallback branch for `b - a ≤ 0`;
  those indices simply contribute `0` to the sup, below the value of any genuine interval. No meaning change.
- `∫⁻ ‖g‖ₑ^q` is the unconditional (ℝ≥0∞) form of `∫_I |f|^q`; for the a.e.-measurable `g` of the theorem
  this is the Lebesgue integral of `|g|^q` exactly. Exponents `q` inside and `1/q` outside match (r24).
- Carrier `ℝ≥0∞`: faithful — the source sup can be infinite, and the lemma's side condition "right hand
  side finite" is expressed through this carrier (see §5).
- `g : ℝ → ℂ` with `‖·‖ₑ`: matches `|f|` for the complex-valued functions the paper's operators act on.

**Over-broad parameter note.** The source defines `M_q` for `1 ≤ q < ∞`; the Lean `def` accepts any
`q : ℝ`. The body is the same literal formula with no branch — values at `q ≤ 0` are the formula's own
rpow values, not invented fallback semantics — and the sole consumer (the theorem) imposes `1 < q`.
This is acceptable for a literal definition but should be recorded (R5).

**Verdict lines.**
```
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
**Verdict: APPROVE WITH NOTES** (record rulings R2, R5).

---

## 3. `structure IsAdaptedKernelFamily` (K1–K4)

**Re-derived pin: tex:265-276.** tex:265 "Let $\mu,\delta>0$ be fixed", (r37) at tex:266-268
"$K_n(x,y)\in L^\infty (\ZR^2),\quad n\in \ZZ$", and the displays:

> K1) `|K_n(x, y)| ≤ μ · 2^n / (1+2^n|x-y|)^{1+δ}` (tex:271)
> K2) `|K_n(x, y) - K_n(x, y')| ≤ μ · 2^n (2^n|y-y'|)^δ / (1+2^n|x-y|)^{1+δ}` "whenever |x-y| > 2|y-y'|" (tex:272-273)
> K3) `∫_ℝ K_n(x, y) dy = 0` "for every x ∈ ℝ" (tex:274)
> K4) "K1)–K3) also hold with the roles of the variables x and y interchanged." (tex:275)

**Field-by-field.**

| Field | Source | Finding |
|---|---|---|
| `norm_le` | K1 (tex:271) | Exact: `‖K n x y‖ ≤ μ * 2^n / (1 + 2^n * |x-y|)^(1+δ)`. Verified `2^n` = zpow, `^(1+δ)` = `Real.rpow` (base ≥ 1 > 0, well-posed). |
| `norm_sub_snd_le` | K2 (tex:272-273) | Exact, including the **strict** restriction: source "whenever $|x-y| > 2|y-y'|$" = Lean `2 * |y - y'| < |x - y|`. Numerator `μ·2^n·(2^n|y-y'|)^δ`, denominator `(1+2^n|x-y|)^{1+δ}` both exact. The WLOG weakening of K2 to `2^n|y-y'| ≤ 1` at tex:317-318 is proof-side only; the structure correctly freezes the full display, not the WLOG form. |
| `integral_snd_eq_zero` | K3 (tex:274) | Exact: `∀ n x, ∫ y, K n x y = 0` — Bochner integral, "for every x". Under K1 the integrand is dominated by an integrable function, so the Bochner integral is the genuine integral in every intended use (no junk-value smuggling: a non-integrable section cannot occur for a family satisfying `norm_le` + `measurable`). |
| `norm_sub_fst_le` | K4∘K2 (tex:275) | **Redundancy analysis.** Interchanging variables means K1–K3 hold for `K̃_n(x,y) := K_n(y,x)`. K1 for `K̃` is `|K_n(y,x)| ≤ μ2^n/(1+2^n|x-y|)^{1+δ}`, which after renaming and `|x-y| = |y-x|` is **identical to K1** — so the K1-half of K4 is redundant and the probe docstring's claim is correct. K2 for `K̃` reads, after renaming `(a,b,b') → (y,x,x')`: `|K_n(x,y) - K_n(x',y)| ≤ μ2^n(2^n|x-x'|)^δ/(1+2^n|y-x|)^{1+δ}` whenever `|y-x| > 2|x-x'|`. The Lean field uses `|x-y|` in both the restriction (`2*|x-x'| < |x-y|`, strict, correct direction) and the denominator; since `|x-y| = |y-x|` these are literally equal terms. **Faithful non-redundant half, exact.** |
| `integral_fst_eq_zero` | K4∘K3 (tex:275) | K3 for `K̃`: `∫ K_n(u,t) du = 0` for every `t` = Lean `∀ n y, ∫ x, K n x y = 0`. Exact. (This is the half the source invokes at tex:364: "Here the integration is in the first variable, so we use the hypothesis K4).") |
| `measurable` | (r37), tex:266-268 | **Addition relative to K1–K4, justified by (r37).** See ruling R3 below. |

**Measurability ruling (the flagged question).** `Measurable (Function.uncurry (K n))` (joint, everywhere)
is not among K1–K4 but is the measurability content of (r37) `K_n ∈ L^∞(ℝ²)`. The source's own usage is
*not* purely a.e.-class: K3 is imposed "for every $x\in\ZR$" (tex:274) and K1/K2 are written as pointwise
displays, i.e., the paper works with a chosen everywhere-defined representative. Requiring a genuinely
measurable function with pointwise-everywhere K1/K2/K4 is therefore a faithful reading of the paper as
written, and a mild strengthening only relative to the alternative "a.e.-class" reading. It cannot block
the intended applications: both kernel families the paper feeds into Lemma 2.3 are continuous —
`K_n(x,y) = Φ_n(x-y)` with `Φ = \check φ ∈ 𝒮(ℝ)` (tex:682-689, "the family $\{K_n\}$ satisfies
K1)--K4) with $\delta=1$") and the de la Vallée Poussin kernels `K_n(x,y) = V_n(x-y)` (tex:784-796) —
so they satisfy the everywhere conditions outright. Joint (not merely separate) measurability is the
correct reading of membership in `L^∞(ℝ²)` and is what the proof's Fubini steps need. Note the structure
does **not** add an `L^∞` bound field; none is needed, since K1 already gives `‖K n x y‖ ≤ μ·2^n`
pointwise. Author should record ruling R3; if a genuinely a.e.-defined kernel ever needs the lemma,
the correct route is a representative-selection lemma, not a weakening of this structure.

**Parameter note.** The structure accepts arbitrary `μ δ : ℝ`; the source fixes `μ, δ > 0` (tex:265).
Positivity is carried by the theorem's hypotheses, which is the right placement (the structure is pure
transcription of K1–K4 + (r37); positivity is a standing assumption of the section, consumed where needed).
Degenerate instantiations (e.g. `δ ≤ 0`) are outside every intended use and introduce no fallback semantics.

**Carrier note.** `K : ℤ → ℝ → ℝ → ℂ`. The source does not fix real vs complex scalars; both
applications are real-valued, and ℝ-valued kernels embed in ℂ-valued ones. Taking ℂ **enlarges** the
kernel class, making Lemma 2.3 a stronger theorem whose restriction covers the source. Ruling R2.

**Verdict lines.**
```
BODY_MATCH: OK          (K1, K2, K3, and the two non-redundant halves of K4, exact)
PUBLIC_CARRIER: OK      (ℂ-valued: ruling R2; μ δ unrestricted: positivity lives in the theorem)
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
**Verdict: APPROVE WITH NOTES** (record rulings R2, R3).

---

## 4. `def transitionKernel` (K_{h,n})

**Re-derived pin: tex:301-309**, display (y19) at tex:306-308:

> "$K_{h, n}(x,t) = \frac{1}{|I_{n}(x)|}\int_{I_{n}(x)}K_{n+h}(u,t)\,du-\frac{1}{|I_{n-1}(x)|}\int_{I_{n-1}(x)}K_{n+h}(u,t)\,du$
> $= 2^{n}\int_{I_{n}(x)}K_{n+h}(u,t)\,du-2^{n-1}\int_{I_{n-1}(x)}K_{n+h}(u,t)\,du$."

**Lean body.** `(2:ℝ)^n • (∫ u in dyadicInterval n x, K (n+h) u t) - (2:ℝ)^(n-1) • (∫ u in dyadicInterval (n-1) x, K (n+h) u t)`.

**Checks.**
- Factors: `2^n` against `I_n(x)` and `2^{n-1}` against `I_{n-1}(x)` — exactly the second line of (y19).
  The equality with the first (average) line is the identity `1/|I_n(x)| = 2^n` (interval length `2^{-n}`,
  verified in §1); the Lean body transcribes the labeled display (y19) literally. Correct.
- Kernel index `K (n+h)` in both integrals, integrated in the **first** variable `u` with `t` fixed —
  matches `K_{n+h}(u,t) du`. Correct.
- Argument order `transitionKernel K h n x t` matches `K_{h,n}(x,t)` throughout (def, docstring, theorem).
- Real `smul` on a ℂ-valued Bochner integral = multiplication by the real scalar. Correct.
- Junk-value analysis: Bochner set-integrals default to `0` for non-integrable integrands, but for every
  `K` admitted by `IsAdaptedKernelFamily` the sections `u ↦ K (n+h) u t` are measurable (joint
  measurability) and bounded by `μ·2^{n+h}` (K1) on finite-measure intervals, hence integrable; the def
  equals (y19) in all uses inside the theorem. No fallback papering over mathematics.

**Verdict lines.**
```
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```
**Verdict: APPROVE.**

---

## 5. `theorem transitionKernel_lintegral_le` (Lemma 2.3, `pointwise`)

**Re-derived pin: tex:405-414** (statement), tex:215-217 (constant convention), tex:460-467 (Remark `gammap`):

> "Let $\{K_n\}$ satisfy K1)--K4) and let $q>1$ satisfy $q'\delta\ge2$, where $q'=q/(q-1)$. Then there is
> a constant $\gamma=\gamma(\delta,q)\in(0,1)$ such that
> $\int_\ZR\big|K_{h,n}(x,t)\big|\,|g(t)|\,dt\lesssim \gamma^{|h|}\,\MM_q (g)(x),\qquad x\in\ZR,\ n,h\in\ZZ,$
> for every $g\in L^q_{\rm loc}(\ZR)$ for which the right hand side is finite. ... One may take
> $\gamma=2^{-c}$ with $c=\min\{\delta/2,\,1,\,1/q'\}$."

Remark `gammap` (tex:460-467): "$\gamma$ depends on $\delta$ and on $q$"; any `q` with
`1 < q < min{2,p,p'}` and `q'δ ≥ 2` is admissible downstream. The remark confirms `q` is a free
parameter of the lemma subject only to `q > 1`, `q'δ ≥ 2` — exactly the Lean hypotheses — and that the
`1 < q < min{2,p,p'}` constraint belongs to the *applications*, not to this lemma. Correctly omitted.

**Elaborated type** (recorded from transient `#check @transitionKernel_lintegral_le`):
the lintegral is against `volume` on ℝ (`AEMeasurable g volume`), the exponential factor is
`ENNReal.rpow` of base `2` at real exponent `-min (δ/2) (min 1 ((q-1)/q)) * |↑h|` (parenthesization
verified with `pp.all`: the negation applies to the min, i.e. `(-c)·|h|`, equal to `-(c·|h|)`).

### Five-bin binder table

| # | Binder (expanded) | Bin | Citation |
|---|---|---|---|
| 1 | `{μ : ℝ}` | TYPING | kernel parameter, tex:265 |
| 2 | `{δ : ℝ}` | TYPING | kernel parameter, tex:265 |
| 3 | `{q : ℝ}` | TYPING | lemma exponent, tex:406 |
| 4 | `0 < μ` | SOURCE | tex:265 "Let $\mu,\delta>0$ be fixed" |
| 5 | `0 < δ` | SOURCE | tex:265 |
| 6 | `1 < q` | SOURCE | tex:406 "let $q>1$" |
| 7 | `2*(q-1) ≤ δ*q` | SOURCE | tex:406 "$q'\delta\ge2$, where $q'=q/(q-1)$"; equivalence proved in transient check (see below) |
| 8 | `K : ℤ → ℝ → ℝ → ℂ` | TYPING | tex:266-268 (r37); ℂ carrier = ruling R2 |
| 9a | `IsAdaptedKernelFamily.measurable` | SOURCE | (r37) tex:266-268 `K_n ∈ L^∞(ℝ²)`; ruling R3 |
| 9b | `.norm_le` (K1) | SOURCE | tex:271 |
| 9c | `.norm_sub_snd_le` (K2) | SOURCE | tex:272-273 |
| 9d | `.integral_snd_eq_zero` (K3) | SOURCE | tex:274 |
| 9e | `.norm_sub_fst_le` (K4∘K2) | SOURCE | tex:275 |
| 9f | `.integral_fst_eq_zero` (K4∘K3) | SOURCE | tex:275 |
| 10 | `g : ℝ → ℂ` | TYPING | tex:411 |
| 11 | `AEMeasurable g` | SOURCE | measurability component of tex:411 "$g\in L^q_{\rm loc}(\ZR)$" (weakened: local q-integrability dropped, see implication analysis) |
| 12 | `n h : ℤ`, `x : ℝ` | SOURCE | tex:409 "$x\in\ZR,\ n,h\in\ZZ$" |

**Counts: SOURCE 11, STANDING 0, TYPING 5, RULED 0, EXCESS 0.** No EXCESS → binder test passes.

### Quantifier scope / uniformity of C

`∃ C` sits after `μ, δ, q` (and their Prop constraints) and **before** `∀ K, ∀ g, ∀ n h x`. So
`C = C(μ, δ, q)`, uniform over the kernel family (at fixed `(μ,δ)`), over `g`, and over `n, h, x` —
exactly the tex:215-217 convention specialized to this lemma ("the parameters of the kernels involved"
= `μ, δ`; the lemma's own exponent `q`; no `p`, `d = 1`), and exactly the display tex:409 quantification
"`x∈ℝ, n,h∈ℤ`" inside the implicit constant's scope. `C ≠ ⊤` is essential (a `⊤` constant would make the
`ℝ≥0∞` inequality vacuous) and present; `C ≠ 0` is a harmless strengthening of the existential (any valid
`C` may be enlarged) and is what makes the finiteness-direction analysis below work.

### Hypothesis `2*(q-1) ≤ δ*q` vs source `q'δ ≥ 2`, and `(q-1)/q` vs `1/q'`

Verified by compiled transient checks (deleted after recording):

- `example (q δ : ℝ) (hq : 1 < q) : 2 * (q - 1) ≤ δ * q ↔ 2 ≤ q / (q - 1) * δ` — proved.
  (Multiplication by `q - 1 > 0`; exact equivalence under binder 6, which is in scope.)
- `example (q : ℝ) : (q - 1) / q = 1 / (q / (q - 1))` — proved (and the probe uses it only under `1 < q`).

So `2(q-1) ≤ δq` is exactly `q'δ ≥ 2`, and `(q-1)/q` is exactly `1/q'`. **Exact.**

### Explicit constant

Lean exponent factor: `(2 : ℝ≥0∞) ^ (-(min (δ/2) (min 1 ((q-1)/q))) * |(h:ℝ)|)` = `(2^{-c})^{|h|} = γ^{|h|}`
with `c = min{δ/2, 1, 1/q'}` — the source's explicit "One may take" constant, tex:412-413. Under binders
4–6, `c > 0`, hence `γ = 2^{-c} ∈ (0,1)` as tex:407 requires; the frozen statement commits to the explicit
(sharper) claim rather than the bare `∃ γ ∈ (0,1)`, which is the correct freeze of the source's full claim.
The factor is never `0` or `⊤`, so it cannot absorb or destroy the inequality.

### Unconditional ℝ≥0∞ form vs "for every g ∈ L^q_loc with finite RHS" — implication direction

The source restricts to `g ∈ L^q_loc(ℝ)` with `M_q(g)(x) < ∞`. The Lean statement is unconditional over
`AEMeasurable g`. Verified direction: **Lean ⇒ source.**

1. If `g ∈ L^q_loc` and `M_q g x < ∞`: `g` is a.e.-measurable (ℂ is separable, so
   `AEStronglyMeasurable = AEMeasurable`), the Lean RHS is finite (`C ≠ ⊤`, γ-factor ≤ 1 finite,
   `M_q g x < ∞`), and the `∫⁻` of the nonnegative integrand equals the source's Lebesgue integral.
   The Lean inequality is then literally the source display with implied constant `C`.
2. The extra cases covered by Lean are all trivial, not strengthened mathematics: since `C ≠ 0` and the
   γ-factor is strictly positive, the Lean RHS is `⊤` exactly when `M_q g x = ⊤`, and then the
   inequality says nothing. In particular, if `g ∉ L^q_loc` then some bounded interval carries
   `∫ |g|^q = ∞`; every point of ℝ is eventually inside an open interval containing `x`, so
   `M_q g x = ⊤` and the case is vacuous. Dropping local q-integrability therefore only removes a
   hypothesis whose failure makes the claim vacuous; it smuggles nothing and loses nothing.
3. Conversely nothing stronger than the source is claimed in the nontrivial regime: the nontrivial
   instances of the Lean statement are exactly `M_q g x < ∞`, the source's own domain.

This is the standard faithful unconditional `ℝ≥0∞` formulation. **Approved reading** (record R4).

### No hypothesis smuggling

Checked each hypothesis against the proof's analytic content (tex:415-458): none of (u2), (osc), (y12),
(y13), (y14), (trivbd), (y22), Hölder, or any maximal-function bound appears as a hypothesis; the kernel
hypotheses are the raw K1–K4 displays plus (r37) measurability; `AEMeasurable g` is part of the source's
`L^q_loc` premise; no finiteness of the RHS is assumed; the constant is existential in the correct
position. If the main analytic work were deleted, no remaining hypothesis would yield the conclusion:
the statement is exactly as strong as Lemma 2.3. **No smuggling.**

### Not formalized (correctly out of scope)

The "In particular $|T_{h,n}g(x)|\lesssim\gamma^{|h|}\MM_q(g)(x)$" sentence (tex:411-412) is a corollary
of the frozen display via (repn), not part of the frozen claim. Fine for Phase 1; it must be a separate
declaration if needed later.

**Verdict lines.**
```
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: PASS   (single `by sorry` proof body; definitions 1-4 are sorry-free)
PROOF_STATUS: FROZEN_UNPROVED
```
**Verdict: APPROVE WITH NOTES** (record rulings R2, R3, R4). FROZEN_UNPROVED: this audit confers no
proof status, and the theorem's module is quarantined from consumers until sealed and re-audited.

---

## Rulings the author must record (none blocks approval)

- **R1 (dyadic endpoint convention).** `I_n(x)` is the half-open `[k2^{-n}, (k+1)2^{-n})` (`Set.Ico`),
  `k = ⌊2^n x⌋`. Forced by "the unique dyadic interval ... containing $x$" (tex:289) and consistent with
  tex:374; a closed convention would break uniqueness at dyadic rationals and the constancy claim tex:315.
- **R2 (scalar carrier).** Kernels and `g` are ℂ-valued. The source is silent; both applications
  (tex:677-689, tex:767-796) are real-valued and embed. ℂ enlarges the hypothesis class, so the frozen
  lemma implies the source lemma; restriction-to-ℝ never needs re-auditing.
- **R3 (measurability / everywhere-pointwise reading).** `Measurable (Function.uncurry (K n))` plus
  pointwise-everywhere K1/K2/K4 formalizes (r37) `K_n ∈ L^∞(ℝ²)` with the representative the paper itself
  uses (K3 is stated "for every $x$"). Strengthened relative to an a.e.-class reading; harmless for the
  intended continuous applications. Future a.e.-defined applications require a representative lemma,
  not a change to this structure.
- **R4 (unconditional ℝ≥0∞ statement).** The source's side condition "for every $g\in L^q_{loc}$ for
  which the right hand side is finite" is realized by the `ℝ≥0∞` carrier: with `C ≠ 0`, `C ≠ ⊤`, the Lean
  statement is trivially true when `M_q g x = ⊤` and coincides with the source display otherwise.
  Implication direction Lean ⇒ source verified above.
- **R5 (over-broad `q`).** `maximalFunction` is defined for all `q : ℝ` by the literal (r24) formula
  (source: `1 ≤ q < ∞`). No fallback branch; only `q > 1` instances are consumed.

## Summary of verdicts

| Declaration | Verdict |
|---|---|
| `dyadicLeft` / `dyadicInterval` | APPROVE WITH NOTES (R1) |
| `maximalFunction` | APPROVE WITH NOTES (R2, R5) |
| `IsAdaptedKernelFamily` | APPROVE WITH NOTES (R2, R3) |
| `transitionKernel` | APPROVE |
| `transitionKernel_lintegral_le` | APPROVE WITH NOTES (R2, R3, R4); FROZEN_UNPROVED |

## Evidence log

- sha256 recomputation: match (command and value above).
- `lake env lean <probe>`: exit 0, sole diagnostic `55:8 warning: declaration uses 'sorry'`.
- Transient check file (created in scratchpad, compiled with `lake env lean`, then deleted) proved:
  the `q'δ ≥ 2` and `1/q'` equivalences; `x ∈ dyadicInterval n x`; `volume (dyadicInterval n x) =
  ENNReal.ofReal (2^(-n))`; and recorded `pp.all` elaborations confirming: `2^n` = real `zpow`,
  kernel-bound exponents = `Real.rpow`, maximal-function and conclusion exponents = `ENNReal.rpow`,
  lintegrals against `volume` (restricted to `Set.Ioo a b` in `maximalFunction`), `AEMeasurable g volume`,
  and conclusion exponent parenthesized as `(-min(δ/2, min 1 ((q-1)/q))) * |↑h|`.
