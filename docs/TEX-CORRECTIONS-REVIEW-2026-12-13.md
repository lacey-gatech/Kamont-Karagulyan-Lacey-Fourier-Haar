# Review of the corrections in the TeX file (2026-12-13)

Object: the 48 changed lines of `Fourier_Haar_Multiplers.tex`, from sha256 `b09c996f…` (the formalized version) to
`38aae96c0190ca41eed2bf492974977bad1962309a1c0816a374bf04ac6e103e`. The list of what was corrected is in SOURCE-FINDINGS.md.

The reviewer is an AI agent that did not make the first round of corrections. It worked read-only. Its first two reports concern these lines. The first
report is on the version `3997d39f…`; its replacements R2 to R6 were then applied (R2 at line 1343 in a slightly different form),
and the second report is on the result: **PASS**. For these seven lines the reviewer is therefore not independent; the agent that made the
corrections checked them by hand. R1 concerns an older gap, item 29 of SOURCE-FINDINGS.md. It was not part of the version that passed.

**Added later on 2026-12-13.** At the author's request the final text of R1, as given in the second report, was put into lines 969, 976, 988
and 992. The file then has sha256 `72d836ba3e8315cb1d48b6464272e331367b25fa705d5b0d816f99c2ec01a844`. The text is the reviewer's; the agent that made
the other corrections checked it by hand, with the proof of T3 that uses it. Nobody else has read it.

**Added later on 2026-12-13: item 24.** The Haar side of the proof of Corollary C1 (tex:1268, 1333-1349) was rewritten at the author's
request, with T8 in place of the PC-property of [Kar1]. The agent that made the other corrections wrote the text, and the reviewer checked
it in the version `95f1219c…`: **PASS** (third report). The two replacements it recommended, at lines 1341 and 1342, were then applied word for
word, the optional ones were not. The file then has sha256
`f51900b8ddb96924a45c2d904bfdb455c7e19ed00c9bcbf772c2c4f4596983ad`.

**Added later on 2026-12-13: item 17.** The definition of a martingale difference sequence, the sense of the infinite sums and the
reduction of (bdg) to probability spaces (tex:1023, 1027, 1059, 1108) were added at the author's request. The agent that made the other
corrections wrote the text, and the reviewer checked it in the version `94262fd8…`: **PASS** (fourth report). Its replacements R1, R2 and
R3 (lines 1059, 1023, 1094) were then applied word for word. The file then has sha256
`15ce6c92cd63041f4c1b02e8485828a38a599af3066eb0445abdd29cdeb1313e`.

The four reports follow, unchanged except for the level of the headings.

## Referee report on the edits to Fourier_Haar_Multiplers.tex

46 lines changed; I read each one in context. **No new wording is mathematically false.** Three things should still be fixed: one real gap next to the edited shift lemmas that the 28 remarks do not mention (leftover A), one contradiction that now starts at an edited line (leftover B), and one unclear placement (line 579). The rest is optional.

**How I checked**
- By hand: everything, unless stated otherwise.
- Numerically (script): (haardil), the localized form of 867, `q-1 ≤ 1+log N`, `N^{1/q} ≤ e`, `‖I-ΔH_0‖_{3→3} > 1` (about 1.096), and the `down` example of remark 9 (1.3785 against a best value found of 1.3597).
- LaTeX: I compiled old and new in scratch. The new file has no errors and no undefined references (the old one had `thm:periodic`). It still has 31 pages and no new overfull box.
- No repository file was touched.

### Verdicts

**251-252: OK.** With `sup`, attainment is no longer claimed. Line 1148 ("left side ≥ 1") still works.

**261, 315: OK.** At 315, `K_{h,n}(x,t)` depends on x only through `I_n(x)` and `I_{n-1}(x)`. Nothing later used the old length.

**519-521: OK, with optional clarity (R4).**
- *Restriction.* `ℋ*_{Λ_E} f = ℋ*_Λ(P_E f)` with `P_E = Σ_E ΔH_n`, which is uniformly bounded by (y21). In the reverse inequalities the S_n are mutually orthogonal projections, so `S*_{Λ_E} f = S*_Λ(S_E f)`. There `⟨S_E f,g⟩ = Σ_E⟨S_n f, S_n* g⟩` gives uniform bounds from (S2) and duality. This step uses `S_n² = S_n`. (S2) alone would not give it.
- *A_h.* For finite E the proof of P1 gives `‖Σ_E ΔH_n S_{n+h}f‖_p ≲ γ^{|h|}‖(Σ_E|S_{n+h}f|²)^{1/2}‖_p`. This tends to 0 as E leaves every finite set, by (S2) and dominated convergence.
- *B_h.* The partial sums are adjoint to those of A_h for `{S_n*}` at p'. On finite sums of Haar blocks only finitely many terms are nonzero, and these sums are dense.
- The convergence is strong (for each f), not in operator norm.

**534: OK.** It matches (S2) as used at 556-562.

**579: UNCLEAR, minor.** True, but the sentence stands before "If, in addition, … the reverse inequalities also hold", so it does not visibly cover the reverse constants. Those also depend on ν and the (S2) constant, through B_h. See R3.

**820: OK.** Same argument on 𝕋^d, with the periodic Littlewood-Paley inequalities.

**828, 879, 882, 901: OK.** The proofs use `|λ| ≤ 1` at 849-850, 871-872, 893, 941 and 947. Every later use is covered:
- `Λ_h` and `Λ_{-h}` have entries bounded by 1 (or 0), so (fwdper) for `Λ_{-h}` in (bdb) is fine.
- The iteration at 953 and the mixed shifts in (bda) are fine for the same reason.
- Without the hypothesis, scaling Λ ≡ 1 with h = -1 shows that the old `haarshift` was false.
- For `up` the hypothesis is not needed, since `|λ_k(n)| ≤ ‖𝒯*_Λ‖`. It is harmless.

**836-837: OK.**
- For `m ≥ h` the map is affine and injective on each such interval of 𝕋, so `H_m(σ_h f) = σ_h(H_{m-h}f)`.
- For `m > h`, both m and m-1 are ≥ h, which gives the first identity.
- The case `m = h` gives `H_h σ_h f = ∫f`, hence `H_m σ_h f = ∫f` for all `m ≤ h`. That gives the second identity and the `ΔH_0` case.

**865, 867, 869: OK.**
- All three norms carry the same factor `|I|^{-1/p}`, which cancels. Minkowski in ℓ^p over I gives `(‖ℋ*_Λ‖+1)‖g‖_p`, with factor 1 as the lemma claims.
- The weak version (1004-1005) survives too: by Hölder, `‖F‖_{(p,∞)} ≤ (Σ_I‖F1_I‖^p_{(p,∞)})^{1/p}`.

**957, 961: OK.** (bdb) gives `‖𝒯*_{Λ_{-h}}‖ ≤ A(X+C_3)`, and T3 gives `X ≲ Y`. There is no circularity, because T3 uses `up` only with `C_p^h`. A comma after "above" would help (R6).

**1036, 1064, 1067-1068, 1135: OK.** No leftover `Z` or `\bar λ_n`.

**1125-1126: OK.** The chain is now `=, ≲, ≤, ≲`, so "the middle inequality" at 1128 is the right one.

**1141, 1145: OK.** `‖λ̄_n‖ ≤ N^{1/q} ≤ e`, and `q-1 = max(1, log N - 1) ≤ 1 + log N`.

**1147: OK.** Step by step for `g_n = ΔH_n f`. It is enough to take f a finite sum of blocks: these are dense and N is finite, so all sums are finite.
- *First step (j=1).* With x_2,…,x_d fixed, `Σ_{n_2..n_d} λ_n g_n` is an X-valued martingale difference in n_1 for the dyadic filtration. (bdg) then applies on each interval of the coarsest generation.
- *Step j ≥ 2.* The components of the W-valued difference are indexed by n_1,…,n_{j-1}. They must all be martingale differences for the *same* filtration, which is exactly the clause "does not depend on these values".
- *Last step (Littlewood-Paley).* For `ΔH_n f` this is the d-dimensional form of (y21). For any family as described it follows by applying random signs (Burkholder) in each variable in turn and then Khinchine, so "use that form only to know that" is correct here too.
- *T8.* Uses only `max ≤ ‖·‖_X` and T5. The right side is `‖Σ ΔH_n f‖_p = ‖f‖_p`.
- For d = 1, T8 applies directly.

**1199, 1201: OK.** `(log N)^{d/2}` exceeds `log N` (for large N) exactly when d ≥ 3. (t3) is the right reference.

**1215, 1312, 1317, 1354: OK.**

**1219, 1226: OK.** The reading `log(n+1)` agrees with OT1, C1 and the Lean statements. The series from n ≥ 2 is consistent with it. The Orlicz-Tandori statement matches my memory only.

**1245: OK.** The old "if and only if" reading was false (Rademacher functions). The new claim is true by an independent sketch:
- On the blocks `2^{2^k} ≤ n < 2^{2^{k+1}}`, the RC-property and Nikishin's theorem give `∫_E M_k ≤ C t_k` off small sets, where `t_k = (2^k Σ_block|a_n|²)^{1/2}`.
- Cauchy-Schwarz and (a4) give `Σ t_k < ∞`.

I could not check whether Poleshchuk states exactly this.

**1263-1264: OK only if** "system of martingale differences" means one function per σ-algebra. See leftover B. I could not check the attribution and the optimality against [Kar1].

**1268: OK.**

**1277: OK.** `R_m = {n_i ≤ m-1}`, `R_0 = ∅`, `U_1 = {0}`.

**1285: OK**, also grammatically.

**1362: OK.** C1 gives the RC-property of `{P_m}`, which is the hypothesis of the remark.

### Paper and Lean

| Paper | Lean | Result |
|---|---|---|
| T4, 251-252 | `LogarithmicBound` | Agree. Lean is stronger: one 0/1 array is large for both norms. |
| P1, 533-534 | `HaarBlockDecay` | Agree (γ depends on δ, p only; unconditional convergence). Lean is stronger: linear in the (S2) constant B. |
| T2 forward, 579 | `TransferenceForward` | Agree. Lean is stronger: linear in B, plus summability. |
| T2 reverse | `TransferenceReverse` | Lean's constant is `C·B` with C depending on ν. The paper does not clearly say this (R3). |
| `haarshift`, 828 | `TorusHaarShift` | Agree exactly (d = 1). |
| `down`, 882 | `TorusShiftDown` | Agree exactly (d = 1, constant 2). |
| `up`, 901 | `TorusShiftUp` | Lean is stronger: every array, and a constant independent of h. The edit moved the paper's lemma further from Lean. 961 now states the uniform constant in words. |

### Leftovers

**A. Lines 969-976, Remark `dimd`: a real gap, not among the 28 remarks.**
- The text says "One extra term appears in `up`". For d > 1 the same thing happens in *all three* lemmas. The terms bounded for d = 1 by `|ΔH_0 f|`, `2ℳg` or `|ŵ(0)|` become maximal functions in the other variables, such as `sup_k|Σ_{n'} λ_k(0,n')ΔH_{(0,n')}f|`. A constant does not bound them.
- Read literally for d ≥ 2, `haarshift` with factor 1 and an additive constant is false for p ≠ 2. Take `λ_k(n_1,n') = λ_k(n')` and the shift -1 in n_1. The norm grows from Z to at least `‖I-ΔH_0‖_{p→p} Z`, and Z can be arbitrarily large.
- Repair: these terms are at most a constant times `‖ℋ*_Λ‖‖g‖_p` (or `‖𝒯*_Λ‖‖g‖_p`). T3 survives, because a constant in front of X in (bdb) is absorbed by `ε(H_0)`. See R1.

**B. Lines 1263-1264 against 1295, 1343 and 1250-1251 (remark 23, still open).** Line 1295 calls 𝒟 "a system of martingale differences", with many functions per shell. For d = 1, 𝒟 can be the Walsh system. Then 1263 and 1343 would make `log n` an RC-multiplier for Walsh, which 1250-1251 calls open. See R2.

**C. Line 1249, "the full analog of OT1"** has the old fault of 1245 if it is meant for each single system. The Rademacher functions are non-overlapping Haar polynomials, and `log(n+1)` is a UC-multiplier for them although (a4) fails. The wording needs the authors, since it depends on [KaKa].

**D. Line 1128** has `g_\n^2` while 1125 has `|g_\n|^2`. This matters once 1147 applies the proof to general, possibly complex, f.

**E. Remark 24** (PC-property used as an inequality at 1343-1344) is still open.

**F. Repository bookkeeping.** The file's sha256 is now `3997d39f…`, while docs/SOURCE.md and docs/frozen-anchors.json pin `b09c996f…`. SOURCE.md says a source change requires re-auditing the pins. Line numbers are unchanged.

### Replacement text (each stays in its line)

**R1 (should change).**
- 969, replace `One extra term` by: `In each of the three lemmas the terms with index $0$ in the shifted coordinate, which for $d=1$ are at most $C_p\|g\|_p$, become maximal functions in the remaining variables.  The typical one`
- 976, append after `\|g\|_p$.`: `  The others are controlled in the same way: for $m\ge0$ and $a=a(\x')$ one has $\sup_k\big|\sum_{\n'}\lambda_k(m,\n')\zT_{\n'}a\big|=\zT^*_\Lambda(a\otimes u)$ if $u(x_1)$ is a character with frequency in $\Delta_m$, and the same with $\Delta H_{\n'}$ and $\ZH^*_\Lambda$ if $u$ has values $\pm1$ and lies in the range of $\Delta H_m$.  Hence for $d>1$ \lem{haarshift} and \lem{down} hold with right hand sides $C(\|\ZH^*_\Lambda\|+1)$ and $C(\|\zT^*_\Lambda\|+1)$, where $C=C(d,p)$ does not depend on $\h$, and this is all that is used below.`
- 988: replace `\le C_1^` by `\lesssim C_1^`.
- 992: replace the last `\le A\big(X+C_3\big)` by `\lesssim A\big(X+C_3\big)`.

**R2 (should change, remark 23).**
- 1264: `martingale differences with one function for each $\sigma$-algebra, and it is optimal for the Haar system; by \cite{KaKa} the same is`
- 1343: `inequality.  The $\tilde q_k$ are also non-overlapping polynomials with respect to the normalized non-zero functions among $\sum_{\n\in U_l}\Delta H_\n g$, $l\ge1$, an orthonormal system of martingale differences with one function for each $\sigma$-algebra.  Since $\log n$ is a PC-multiplier for every such system`

**R3 (recommended).** 579: `…, and the implied constants, here and in the reverse inequalities below, depend in addition on $\nu$ and on the constant in \e{S2eq}.`

**R4 (optional).**
- 519: after `in the reverse inequalities` insert `, where the $S_\n$ are mutually orthogonal projections,`
- 520: `converge unconditionally in $L^p$ for every $f\in L^p$.`

**R5 (optional).** 1128: replace `g_\n^2` by `|g_\n|^2` (twice), and `real-valued martingales` by `scalar-valued martingales`.

**R6 (optional).** 957: `In the argument above, the constant`

### Not checkable here
- What [Kar1], [KaKa], [Pol], [Uly3], [Orl], [Tan], [NiUl] and [ZK] actually state.
- The Lean statements were read, not built.

## Recheck of Fourier_Haar_Multiplers.tex (sha256 38aae96c…)

**Overall verdict: PASS.** All 48 changed lines are correct, justified and consistent with the rest. My R1 had a gap and its wording should change; the final text is in section 3. I changed nothing in the repository.

### 1. The seven lines

**519: OK.** The added clause "where the S_n are mutually orthogonal projections" supplies exactly what the argument needs: `S_n² = S_n` for the duality bound, and `S*_{Λ_E} f = S*_Λ(S_E f)`.

**520: OK.** The convergence is now clearly meant for each f, which is the true statement.

**579: OK.** The sentence now covers the reverse inequalities, as in `TransferenceReverse.lean`. The dependence is real: it enters through B_h and through the restriction to finite E.

**957: OK.**

**1128: OK.** It matches 1125. "Scalar-valued" is right, since the complex case follows from real and imaginary parts.

**1264: OK.**
- The qualified statement is true independently of [Kar1]. Partial sums of non-overlapping polynomials in such a system are 0/1 transforms of one martingale. T8 with d = 1, p = 2 on a general measure space, together with doubly exponential blocks, gives the PC-property. This is by hand.
- The attribution to [Kar1], and the optimality for the Haar system, I still cannot check.

**1343: OK.** I checked it as if I had not proposed it. Write `ψ_l = Σ_{n∈U_l} ΔH_n g = (𝔼_l - 𝔼_{l-1})g`, with `𝔼_0 = 0`.
- *Polynomials.* Yes. Every `Δ_n` is nonempty, so the hypothesis on G_k makes B_k a union of shells `U_l`, l ∈ J_k. G_k is finite, so only finitely many of these shells are nonempty. Hence `q_k = Σ_{l∈J_k} ψ_l` is a finite sum. Empty shells give `ψ_l = 0` and drop out under "non-zero".
- *Disjoint index sets.* Yes. The G_k are disjoint, so no nonempty shell belongs to two of them.
- *Orthonormal, one function per σ-algebra.* Yes. The ψ_l are mutually orthogonal, `𝔼_l ψ_l = ψ_l`, and `𝔼_{l-1} ψ_l = 0` for l ≥ 2. This survives dropping the zero functions, because the conditional expectation at the previous retained index also kills ψ_l.
- *First shell.* `ψ_1 = 𝔼_1 g` contains the mean of g, so it is a martingale difference only with the convention `𝔼_0 = 0`. Line 1296 already uses that convention for 𝒟, and the Haar system needs it for its constant function. So 1343 adds no new assumption. If [Kar1] requires mean zero for the first function too, nothing breaks: ψ_1 occurs in at most one q_k, and removing it costs at most `‖g‖_2` in the maximal inequality.
- *Conflict with 1250-1251.* Removed. The proof no longer applies the PC-property to 𝒟. The Walsh system is not a system with one function per σ-algebra, at least in its usual order: `w_3 = w_1 w_2`, so the conditional expectation of `w_3` given `w_1, w_2` is `w_3`, not 0. Line 1295 may keep calling 𝒟 a system of martingale differences, because 1264 is now restricted.
- *Remark 24.* It stays open. It also matters slightly more now, because the system `{ψ_l}` itself depends on g, not only `{q̃_k}`. The needed inequality is true, by T8 with d = 1, p = 2. You may want to add that to the remark.
- I also confirmed the shell facts numerically for d = 2, with an empty shell included.

Remark 23 can be marked as repaired in the text.

### 2. The rest of the diff

- 48 changed lines, still 2113 lines in the file.
- Against the version I reviewed (3997d39f…), exactly these seven lines differ: 519, 520, 579, 957, 1128, 1264, 1343. The other 41 are byte-identical to what I already passed.
- A scratch copy compiles with no errors and no undefined references. It has 31 pages and the same single overfull box as HEAD, in the bibliography.

### 3. R1, rechecked

**The gap itself is confirmed.** For d > 1 such extra terms occur in all three lemmas, not only in `up`.

**My first wording was incomplete, and your suspicion about m = h is right.**
- My text covered only functions `a(x')` that do not depend on x_1. The term with m = h in the upward Haar shift is `sup_k|Σ_{n'} λ_k(0,n')ΔH_{n'} w|` with `w = ΔH_h^{(1)}g`, which is not constant in x_1.
- The repair is to freeze x_1, apply the identity to `w(x_1,·)`, and integrate in x_1. This gives the bound `‖ℋ*_Λ‖‖w‖_p ≤ 2‖ℋ*_Λ‖‖g‖_p`.
- The same step covers every other such term, with w the image of the function under `ΔH_0^{(1)}`, `H_h^{(1)}`, `𝒯_0^{(1)}` or `𝒯_1^{(1)}`.
- I confirmed the slice identity and the m = h term numerically for d = 2.

**Weak type works too.**
- Since |u| = 1, the weak norm of `ℋ*_Λ(v⊗u)` on 𝕋^d equals the weak norm on 𝕋^{d-1} of the maximal function in x'.
- Integrating the distribution function in x_1 gives `|{S>t}| ≤ t^{-p} X^p ∫‖w(x_1,·)‖_p^p dx_1`, so the constant is 1 for the quasi-norm.
- For the norm `‖·‖_{(p,∞)}` the constant is also 1, by Hölder in x_1.

**Final R1 text.** Each replacement stays in its line. It compiles in my scratch copy.

Line 969, replace `One extra term` by:
```
In each of the three lemmas the terms that for $d=1$ are at most $C_p\|g\|_p$ because $|\lambda_k(n)|\le1$ become maximal functions in the remaining variables.  The typical one
```

Line 970 is unchanged ("appears in \lem{up}, namely …").

Line 976, append after `$\|\zT^*_\Lambda\|\,\|g\|_p$.`:
```
  The others are controlled in the same way.  Let $s\ge0$ and let $u=u(x_1)$ be a character with frequency in $\Delta_s$.  Then $\sup_k\big|\sum_{\n'}\lambda_k(s,\n')\zT_{\n'}v\big|=\zT^*_\Lambda(v\otimes u)$ for every $v=v(\x')$.  Applying this to $v=w(x_1,\cdot)$ for almost every fixed $x_1$ and integrating in $x_1$ gives $\big\|\sup_k\big|\sum_{\n'}\lambda_k(s,\n')\zT_{\n'}w\big|\big\|_p\le\|\zT^*_\Lambda\|\,\|w\|_p$ for every $w\in L^p(\ZT^d)$, where $\zT_{\n'}$ acts in the variables $\x'$.  The same holds for $\Delta H_{\n'}$ and $\ZH^*_\Lambda$, with $u$ in the range of $\Delta H_s$ and $|u|=1$, and for the weak type norms.  For instance, the term with $m=h$ in the upward Haar shift is the case $s=0$, $w=\Delta H_h^{(1)}g$.  Hence for $d>1$ the right hand sides in \lem{haarshift} and \lem{down} have to be replaced by $C\big(\|\ZH^*_\Lambda\|+1\big)$ and $C\big(\|\zT^*_\Lambda\|+1\big)$, where $C=C(d,p)$ does not depend on $\h$; this is all that is used below.
```

Line 988: replace `\le C_1^` by `\lesssim C_1^`.

Line 992: replace the last `\le A\big(X+C_3\big)` by `\lesssim A\big(X+C_3\big)`.

Lines 999-1003 need no change: they already carry an implied constant, and H_0 is chosen after it. Lemma `up` keeps its form `C_p(‖𝒯*_Λ‖+1)` for d > 1.

**For remark 29:** the gap does not affect T3. A constant factor in front of X in (bdb) is absorbed by the choice of H_0. The formal proof of T3 does not use the shift lemmas at all, according to remark 12 (I did not check that in the Lean code).

All of R1 is checked by hand only, apart from the two numerical checks above.

## Check of the remark 24 repair

**Version read:** sha256 `95f1219cc826a83169933f1c38eb161d859022b7b5cecf90a380a6ab6df0df08`, unchanged from start to end. Against HEAD the diff is 14 lines: 1268, 1333-1336, 1338, 1340-1345, 1347-1348. Lines 1337, 1339, 1346 and 1349 are unchanged.

**Overall: PASS.** I could not break it. The argument is correct, the constant is uniform, and the Haar side no longer depends on [Kar1]. I recommend one clarification in lines 1341-1343, where "d = 1" can be confused with the dimension d of the torus.

### 1. λ_m on the shells: OK
- The `Δ_n` are nonempty and pairwise disjoint. If `Δ_n ⊂ G_k` and G_k is the union of the frequency sets of the shells `U_l`, l ∈ J_k, then n lies in one of these shells, and conversely. So `B_k = ⋃_{l∈J_k} U_l`.
- G_k is finite, so only finitely many of these shells are nonempty, and B_k is a finite union of shells. It does not matter if J_k contains infinitely many indices of empty shells.
- The shells are disjoint, so `λ_m = 1[B_1∪…∪B_m]` is 0 or 1 on each nonempty shell.
- For an empty shell `ψ_l = 0`, so `μ_m(l) = 0` is a harmless convention.
- The rows with m > n vanish and do not affect the supremum. `1 ≤ m ≤ n` is exactly the range needed.
- The identity at 1338 is a finite sum on both sides.

### 2. ψ_1 and ψ_l: OK
- `U_1 = R_1` because `R_0 = ∅`, so `ψ_1 = 𝔼_1 g`.
- For l ≥ 2, `R_{l-1} ⊂ R_l` gives `ψ_l = 𝔼_l g - 𝔼_{l-1} g`. A repeated rectangle gives `U_l = ∅` and `ψ_l = 0`, which agrees.
- `𝔼_{l-1}ψ_l = 0` because the σ-algebras increase.

I also ran points 1 and 2 numerically for d = 2, on 60 random rectangle sequences with empty shells, complex g with nonzero mean, and random groupings. All identities and the first inequality of 1347 held.

### 3. T8 with d = 1, p = 2: OK
I went through the proofs of T5 and T8 again.
- **What is used for d = 1.** Only the step j = 1 of (t1) occurs, so Lemma `ell2smooth` is not needed. That step is (bdg) for the last term M, not for M*. The inequality `S_1 ≤ (Σ|g_l|²)^{1/2}` is pointwise. The final Littlewood-Paley inequality is an identity for p = 2, by orthogonality. The rest is the smoothness of `ℓ^q_N` and `N^{1/q} ≤ e`. So the claim at 1342 is right.
- **General probability spaces.** This does not depend on what [ZK] states. For r = 2 and M in place of M*, (bdg) follows from (Dsmooth). Put `x = M_{l-1}` and `y = d_l`. By Jensen `∫‖M_{l-1}-d_l‖² ≥ ∫‖M_{l-1}‖²`, hence `∫‖M_l‖² ≤ ∫‖M_{l-1}‖² + 2D²∫‖d_l‖²`. This holds on any probability space and for any filtration.
- **Complex scalars.** `ℓ^q_N(ℂ)` embeds isometrically and real-linearly into a real L^q, so it has the same smoothness constant. Also, the μ_m are real and the `ΔH_n` map real functions to real functions, so one may split g into real and imaginary parts.
- **Start at l = 2.** The vector martingale is `M_L = Σ_{2≤l≤L} μ̄(l)ψ_l` with `M_1 = 0`. Nothing about `𝔼_1 g` enters, and the mean of g is in ψ_1, which is treated separately.
- **N = n.** The array has n rows with entries 0 or 1, so it is admissible.

The smoothness of real ℓ^q with constant q-1 is the cited [BCL] result. I did not check that paper.

### 4. The constant: OK
- The argument above gives `‖max_m|Σ_{l≥2}μ_m(l)ψ_l|‖_2² ≤ 2e²(q-1)Σ_{l≥2}‖ψ_l‖_2²` with `q = max(2, log n)`. The constant is absolute: it does not depend on g, n, the rectangles, the P_k, or even d.
- The term ψ_1 costs `‖g‖_2`. For n ≥ 2, both 1 and `(1+log n)^{1/2}` are at most an absolute constant times `√(log n)`.
- T3 adds a constant that depends on d only (p = 2), uniformly in Λ. So the constant in (t8) depends on d alone.

Remark 24 is settled.

### 5. Fit with the rest: OK
- 1310-1331 fit. The proof shows exactly the bound announced at 1331.
- 1352-1361 use only that (t8) holds for every system (r33) with a uniform constant, which is now proved.
- Nothing refers any more to `A(n)`, `A_k`, `q_k`, `q̃_k` or `b_k`.
- Yes, 𝒟 and (ONMDS) are now unused. Lines 1290-1296 are still true and can stay as orientation. 1278-1288 are needed, since they show that `𝔼_l` is a conditional expectation.
- Since `showonlyrefs` is on, (ONMDS) loses its printed number, so (r33) moves from (7.6) to (7.5) and (t8) from (7.7) to (7.6). The theorem numbers in docs/SOURCE.md are not affected.
- In docs/SOURCE-FINDINGS.md, rows 23 and 24 need new status texts. Row 23 says it is fixed by the sentence at tex:1343, which is gone. It is now fixed because the proof no longer uses 𝒟 or the PC-property. The sha256 in docs/SOURCE.md will change as well.
- Remark 26 (the "standard argument" at 1310) stays open and is not affected.

### 6. Line 1268: OK
It agrees with 1036, which says that (t5) in one dimension was proved in [Kar1, KKN], and with 173-174. "Goes back to" is the right strength: 1036 says that proof used the Chang-Wilson-Wolff inequality for dyadic martingales, while the proof here uses T8 itself. I could not check either paper.

### 7. Comparison with ShellMaximal.lean: the same argument
`exists_shell_maximal_le` splits off the first shell, bounds it by `‖g‖`, and applies the one-parameter maximal inequality to the remaining shell sums for the shell filtration. It then uses that finite block sums are contractions of L². Differences:
- Lean numbers shells from 0, so its first shell `D 0` is ψ_1.
- Lean allows arbitrary finite sets of shells, not only nested ones.
- Lean uses T8 for general measure spaces and general p (`exists_multiMartingale_maximal_le` with d = 1, p = 2), so it passes through the general square function theorem instead of orthogonality.
- Lean's constant is also absolute (`2 + 2C₁`, chosen before d, r, N, g).

I read the Lean code but did not build it.

### Replacement text (same lines, compiles in my scratch copy)

**Recommended.**

1341:
```
	$\ZT^d$.  We apply the one-parameter case of \trm{T8} to them, that is with $1$ in place of $d$, and with $p=2$ and $N=n$.  That theorem is stated for functions on the real line,
```
1342:
```
	but for one parameter and $p=2$ the only facts about martingales in the proofs of \trm{T5} and \trm{T8} are \e{bdg} and the orthogonality of the differences, which replaces the Littlewood--Paley inequality,
```

**Optional.** This makes the step independent of the generality in which [ZK] states (bdg).

1343:
```
	and both hold on every probability space.  (For $r=2$ and $M$ in place of $M^*$, which is all that is needed here, \e{bdg} follows from \e{Dsmooth} with $x=M_{l-1}$ and $y=d_l$: since $\int\|M_{l-1}-d_l\|_X^2\ge\int\|M_{l-1}\|_X^2$ by Jensen's inequality, $\int\|M_l\|_X^2\le\int\|M_{l-1}\|_X^2+2D^2\int\|d_l\|_X^2$.)  The term with $l=1$, which contains the mean of $g$, is at most $|\psi_1|$ in absolute
```

**Optional.** 1296, append: `  The proof below uses only the martingale $\{\ZE_mg\}$, not the system $\ZD$.`

Your version and mine both compile without errors or undefined references. Each has 32 pages (HEAD has 31) and the same single overfull box in the bibliography. I changed nothing in the repository.

## Check of the remark 17 repair

**Version read:** sha256 `94262fd8…`, unchanged from start to end. The diff against HEAD is lines 1023, 1027, 1059, 1108 only.

**Overall: PASS.** The definition, the limit argument and your new reduction to probability spaces are correct. One wording in 1059 should be made precise (the initial value d_k). Two small changes are recommended and one is optional.

### 1. Line 1023: OK
- **Same as Lean.** `IsMartingaleDifference` asks for `ℱ_n`-measurability up to a null set, plus integral 0 over every set of `ℱ_{n-1}` of finite measure. For elements of L^p "up to a null set" is automatic, and integrability over sets of finite measure follows from `g_n ∈ L^p`. The theorems in Lean assume L^p separately.
- **Lebesgue or Borel.** Lean takes sub-σ-algebras of the Borel sets, while the text allows Lebesgue measurable sets. This makes no difference: replace `ℱ_n` by the Borel sets that differ from a set of `ℱ_n` by a null set.
- **σ-finiteness sentence.** True.
- **Generated filtration.** True. If all g_n vanish off `[0,1)`, the complement always lies in an atom of infinite measure. Before the first non-zero g_n the generated σ-algebra is trivial.
- "We do not assume this" is slightly ambiguous; "this" could be read as "the last condition" (R2).

### 2. Line 1059: OK, but the initial value needs a clause
**The decomposition is right.**
- Take `ℱ_j`-measurable representatives. The set where d_k is the first non-zero difference lies in `ℱ_k`.
- It is the disjoint union of its parts with `‖d_k‖ > 1` and `1/(i+1) < ‖d_k‖ ≤ 1/i`. Each part is in `ℱ_k` and has finite measure, because `d_k ∈ L^r`. Null parts are dropped.

**It is a martingale on each A.** For l > k and `B ⊂ A` with `B ∈ ℱ_{l-1}`, B has finite measure, so `∫_B d_l = 0`. The earlier differences vanish on A, so `M_k = d_k` there.

**The summation is right.**
- The factor `1/|A|` cancels, the square function on A contains only the terms j ≥ k, and off all the sets A everything is 0.
- So (bdg) follows with the same constant `C_r D`, independent of the filtration, X and the sequence.

**The initial value.**
- If "differences" means only `M_{l}-M_{l-1}` for l > k, then (bdg) is false for a martingale with `M_k ≠ 0`. The constant martingale 1 is a counterexample.
- So d_k must be counted as a difference. Line 1340 uses the word the other way: there ψ_1 is not among "the differences".
- If (bdg) is only known for martingales starting at 0, then `‖M*‖ ≤ ‖d_k‖ + ‖(M-d_k)*‖` gives the constant `(1+C)D`. This uses `D ≥ 1`, which holds for X ≠ {0} (put x = 0 in (Dsmooth)). It stays linear in D. See R1.

**Your two tests.**
- *Only member `1_{[0,1]}`.* It is a difference sequence for its generated filtration. Here A = [0,1], the martingale is constantly 1, and both sides of (bdg) have norm 1. This is exactly the case that needs d_k counted.
- *σ-finite on a part of the line only.* Nothing changes. On an atom of infinite measure every L^r function measurable there is 0, so the first non-zero difference appears only after a set of finite measure has split off.
- I simulated both effects on random trees with atoms of infinite measure, with values in `ℓ^q_N(ℂ)` and r = 1, 1.5, 2, 4. The decomposition held exactly. The ratios stayed below 1.13 times D.

**Last sentence (Littlewood-Paley).** True for 1 < r < ∞.
- On each A, `‖d_k‖_r ≤ ‖M_last‖_r` because conditional expectation is a contraction. So the initial value costs only a constant.
- *Product version at 1126-1128.* For finite boxes of a product system both sides factorize, so the one-variable inequality gives it. For families as in 1147 it follows by random signs in each variable and Khinchine.

I could not check in what form [ZK] and [Pis] state (bdg), in particular their convention for the initial value. Lean does not use your reduction: it proves the inequality directly for such sequences on any measure space. So the reduction is new, and it is right.

`d_j ∈ L^r(ℝ)` should be `L^r(ℝ,X)`, since the d_j are X-valued.

### 3. Line 1027: OK, not circular
- The reading is the Lean one: the limit over the cubes is a hypothesis, and unconditional convergence is a conclusion.
- *Convergence.* For finite E the chain 1123-1125, with λ_n = 0 off E, gives `‖Σ_E λ_n g_n‖_p ≤ C D^d ‖(Σ_E|g_n|²)^{1/2}‖_p`. It uses (t1) only, not the final inequality.
- *Square function.* The finite Littlewood-Paley inequality on the cubes, together with the assumed limit and monotone convergence, gives `(Σ|g_n|²)^{1/2} ∈ L^p`. Dominated convergence then makes the partial sums Cauchy.
- *Passing to the limit.* Both sides of T5 converge over the cubes. For T8 the maximum of N functions is continuous in L^p.
- Only the finite case of T5 is used, so there is no circle.

### 4. Line 1108: OK
- *j ≥ 2.* The component with index (n_1,…,n_{j-1}) is `g^{(j)}_{n_j}(x_j)` times an element of X that does not depend on x_j. So it is `ℱ^{(j)}_{n_j}`-measurable with the right integrals. The filtration is the same for all components, so the W-valued function is a difference sequence. For finite sums only finitely many components are non-zero.
- *j = 1.* The same reason works, with values in X. The text at 1094 says only "immediately follows" (optional R3).

### 5. Other uses: OK
- **1147.** `Σ ΔH_n f` converges to f over the cubes, so the sense of 1027 applies. The dyadic filtration is σ-finite. "Martingale difference sequence … for a filtration" now has a definition that fits. The argument of 1027 uses only the proof of T5, so it also covers these non-product families.
- **1340-1345.** Only finitely many μ_m(l) are non-zero, so the finite case is enough. On a probability space the definition is the usual one. The martingale there starts at 0, so the point in item 2 does not arise.
- **p = 2, N = 1.** Then q = 2, the space is `ℓ²_1`, `q-1 = 1` and `1+log 1 = 1`. T8 reads `‖Σλ_n g_n‖ ≲ ‖Σg_n‖`, which is correct.

### 6. Repetitions and conflicts: none
- 1021 announces T8 for "general martingales", which is now made precise.
- 1036-1043 describe the method and are not affected.
- 1073 refers to (t2), whose sequences are now defined.
- The Littlewood-Paley inequality is named at 1027, 1059 and 1128, each time for a different purpose.

### Replacement text (same lines, compiles in my scratch copy)

**R1, line 1059 (should change).**
- Replace `d_j\in L^r(\ZR)$` by `d_j\in L^r(\ZR,X)$`.
- After `over all $k$ and $A$.` insert:
```
  Here $d_k$ has to be counted among the differences; this changes only the implied constant, since $\|d_k\|_X\le\big(\sum_j\|d_j\|_X^2\big)^{1/2}$ and $D\ge1$, as \e{Dsmooth} with $x=0$, $y\ne0$ shows.
```

**R2, line 1023 (recommended).** Replace `We do not assume this, because it fails in general` by:
```
We do not assume that it is $\sigma$-finite there, because this fails in general
```

**R3, line 1094 (optional).** Replace `which immediately follows from the inequality \e{bdg} with $M$ instead of the maximal martingale $M^*$.` by:
```
which follows from the inequality \e{bdg} in the variable $x_1$, for fixed values of the other variables and the filtration $\{\ZF^{(1)}_n\}$, with $M$ instead of the maximal martingale $M^*$.
```

Your version and mine both compile without errors or undefined references, with 32 pages and the same single overfull box in the bibliography. Row 17 of docs/SOURCE-FINDINGS.md and the second sha256 in docs/SOURCE.md need updating. I changed nothing in the repository.
