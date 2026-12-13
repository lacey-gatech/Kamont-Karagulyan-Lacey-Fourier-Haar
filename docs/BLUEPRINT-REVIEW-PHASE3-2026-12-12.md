# Review of BLUEPRINT-PHASE3-2026-12-12.md (2026-12-12)

**Verdict: no false step and no false constant in §§1-5 and §7; §6 is incomplete
(infinite arrays in T2, strong convergence of `B_𝐡`), with short repairs below.**

Independent referee. Checked by hand; numerics (scripts not kept in the repo) only
as a cross-check. Not a Lean result.

| § | Result |
|---|---|
| 1 | PASS |
| 2a, 2b, 2c | PASS; add the hypotheses listed below |
| 3 | PASS; the "price" remark in §0 is too pessimistic |
| 4a, 4b, 4c, 4d | PASS |
| 5 | PASS |
| 6 P1 | `A_𝐡` PASS; `B_𝐡` FAIL (convergence argument missing) |
| 6 T2 | FAIL (only finite arrays treated; a liminf formula is garbled) |
| 7 | PASS: K6) does follow from K1)-K4); the `d`-dimensional (S2) must be added |

## §1 PASS
`{Mφ>λ} ⊂ {M(φ1_{φ>λ/2})>λ/2}`; integrating gives `C s 2^s/(s-1) ∫φ^s`, finite
for `s>1`. `{Mφ>λ}` is open, so `Mφ` is measurable. `E_nφ ≤ Mφ` holds at left endpoints
too, though `M` uses open intervals: enlarge `[a,b)` to `(a-ε,b)`.

## §2 PASS
**2a.** With `r=p/2`, `s=r'`: `w^s=F^r`, `‖Nw‖_s ≤ c^{1/s}(∫F^r)^{1/s}`, so
`(∫F^r)^{1/r} ≤ ab c^{1/s}‖Φ‖_r` and `r/s=r-1`: exactly the stated constant
`(ab)^{p/2}c^{p/2-1}`. Finiteness: `F^r ≤ #^{r-1} Σ(P_iφ_i)^p`, `∫(P_iφ_i)^p ≤ a^{p-1}a'∫φ_i^p ≤
a^{p-1}a'∫Φ^r`. This is enough, and it is the only use of the columns.
**2b.** `∫(P_iφ_i)² ≤ a∫∫k_iφ_i² ≤ aa'∫φ_i²`.
**2c.** `Σψ_i²=F^{p-1}`, `(p-1)p'/2=p/2`; pairing gives `X ≤ Y^{1/p}D^{1/p'}X^{1/p'}`,
hence `X ≤ D^{p/p'}Y`, as stated.
3000 random finite measure spaces: no violation of either constant. To add for Lean:
1. Take `0<a,b,c,D<∞`. If `∫Φ^{p/2}=∞` the bound is trivial only when the constant is
   nonzero (`0·∞=0` in `ℝ≥0∞`).
2. 2c needs its own a priori bound `X<∞`: here `F^{p/2} ≤ Σ(P_iφ_i)^p` (`p/2<1`),
   then Schur, so **both** rows and columns of `k` are hypotheses of 2c.
3. In 2c, at `F=0`: `F^{p/2-1}=∞`, `P_iφ_i=0`, and `0·∞=0` gives both identities.
   At `F=∞`: `ψ_i=0` but `F^{p/2}=∞`, so the first identity is false. Use item 2 to
   discard that null set first.

## §3 PASS
- (row): `M_q1=1`, any admissible `q`. Uniform in `n`.
- (col): two averages, each integral-preserving: `≤ 2·∫|K_{n+h}(u,t)|du ≤ 4μ/δ`.
- (point): Lemma 2.3. For `w:ℝ→[0,∞]`: if `w=∞` on a positive set, `M_qw≡∞`.
- (copoint): Tonelli moves `E_l`, `l∈{n,n-1}`, onto `w`; constant `2C(δ)μ`. Uniform.
- Roles. Direct, `p>2`: `a`=(row), `a'`=(col), `b`=(copoint), `N=M∘M` on `L^s`, `s>1`.
  Transposed, `p>2`: `a`=(col), `a'`=(row), `b`=(point), `N=M_q`, `q<s`. `p=2`: (row)(col).
  `p<2`: 2c swaps the two kernels, `D=Cγ^{|h|p'/2}`, `D^{p/p'}=Cγ^{|h|p/2}`.
- Admissible `q`: need `1<q<(p/2)'` and `1/q' ≤ δ/2`. Both hold for `q` near 1, since
  `(p/2)'>1` for every `p∈(2,∞)`. The rate depends on `(δ,p)`, `C` on `(μ,δ,p)`.
- Repeated `n_i` are harmless (§2 uses no relation between the `k_i`); §5 needs them.

**The loss.** (copoint)/(col) have no decay as `h→+∞` (near `t∈2^{-n}ℤ`; numerically
`col → 1.88` at `δ=1`), so `ab=Cγ^{|h|}` and the norm rate is `γ^{1/2}` for this
method, for `p<2` exactly as for `p>2` (duality swaps `a` and `b`) and for `p=2`.
It is not intrinsic: at `p=2`, `δ=1` the observed norm rate is `2^{-h/2}=2^{-hδ/2}`.

**Repair of the "price" (§0): P1 holds with the constant of Lemma 2.3 itself.**
`q` is a free choice (Remark `gammap`). Let `1<q<min{2,p,p'}` with `q'δ≥4`. Apply §3
with `q_0'=q'/2`: then `q_0'≥2/δ`, `q_0>1`, and `q_0<(p/2)'` iff `q<p'` (for `p>2`), and
`(ab)^{1/2} = C2^{-|h|/q'} = Cγ(δ,q)^{|h|}`. So the true price is `q'δ≥4` in place of
`q'δ≥2`. If the frozen P1 quantifies over **every** `q` of (qchoice), that is not
enough; then replace Cauchy-Schwarz in 2a by `(∫kφ)² ≤ (∫k²/κ)(∫κφ²)` for the direct
kernel and `≤ (∫κ)(∫(k²/κ)φ²)` for the transposed one (`p≥2`; `p<2` by 2c), where for
`h≥0`, `κ = 2^n1_{t∈J_0} + 2^n(1+2^n|x-t|)^{-1-δ}`, using (y12), (y13); for `h<0` the bounds
(trivbd), (y14) give (copoint) the decay `2^{-|h|min(δ,1)}` directly. The rate is then
`1/q'` for all of (qchoice). It needs the kernel bounds, not only Lemma 2.3.

## §4 PASS
**4a.** Symmetric kernel, rows = columns = 1, `E_nw≤Mw`. `D_n` costs a factor 2.

**4b.** *Two-point inequality: true with `c_p=p(p-1)/2`, which is sharp* (`|a|→∞`).
Reduction: with `A=|a|²+|d|²`, `B=2Re⟨a,d⟩`, the left mean is
`((A+B)^{p/2}+(A-B)^{p/2})/2`, even and concave in `B`, so smallest at `|B|=2|a||d|`.
That is the scalar inequality, for `a,d≥0` real:
`((a+d)^p+|a-d|^p)/2 - a^p ≥ c_p d²(a+d)^{p-2}`.
Scalar proof without singular integrals: both sides vanish at `d=0`. Fix `d`, replace
the increment by `t∈[0,d]` and keep the factor `(a+d)^{p-2}`; it suffices that
`(a+t)^{p-1} - sgn(a-t)|a-t|^{p-1} ≥ 2(p-1)t(a+t)^{p-2}`, as `(a+t)^{p-2}≥(a+d)^{p-2}`.
For `t<a` this is the mean value theorem; for `t≥a` the left side is at least
`(t+a)^{p-2}[(t+a)+(t-a)]=2t(t+a)^{p-2}`. Numerics in `ℂ^k`, `k≤5`, `p` from 1.01 to 2: the
minimum ratio is `c_p` to within 1% and never below it.
- `|a|+|d|≤3m` at every point: `|a|=|E_{n-1}G(x)|`, `|d|=|E_nG(x)-E_{n-1}G(x)|` on both
  halves. This needs `m` to include the indices `n-1`: for `F⊂[A,B]` take
  `m=sup_{A-1≤n≤B}|E_nG|` and telescope over all of `[A,B]` (extra terms are `≥0`).
- Each `∫|E_nG|^p≤∫|G|^p<∞`, so telescoping is legitimate; the sum is `≤∫|G|^p`.
- Hölder: the powers of `m` cancel, `p(p-2)/2+p(2-p)/2=0`, and the last factor is `∫m^p`.
- `m(x)=0` forces `a=d=0` there, so `S=0`: no loss with `0·∞=0`. Treat `p=2`
  separately (the exponent `2/(2-p)` is infinite); there `c_2=1` is Pythagoras.

**4c.** `D_nG_n=±d` on the halves of an interval of generation `n-1`, whatever `G_n` is;
for `m<n`, `|d_m|` is constant on the larger intervals of generation `m-1`. So `S_n` is
constant on generation `n-1` and `S_n^{-θ}` commutes with `E_n` and `E_{n-1}`.
- `e_n∈L²`: `|e_n|²=S_n^{p-2}|d_n|²≤|d_n|^p∈L¹` because `S_n≥|d_n|`, `p≤2`. State this:
  it is what justifies orthogonality (`e_n` is constant on generation `n≤m-1`, and
  `E_{m-1}e_m=0`).
- `(p/2)S_n^{p-2}(S_n²-S_{n-1}²)≤S_n^p-S_{n-1}^p`: concavity of `u^{p/2}`. OK.
- `E_kW=W_k`: `E_ke_n=e_n` for `n≤k`, `=E_kE_{n-1}e_n=0` for `n>k`. Abel:
  `S_N^θW_N-Σ(S_{j+1}^θ-S_j^θ)W_j`, `S` nondecreasing, so the constant is 2. Hölder gives
  `(∫S^p)^{(2-p)/2}(∫W*²)^{p/2}`, total power 1. OK.
- `L²` facts used: pairwise orthogonality of finitely many `e_n`, and §1 at exponent 2.
Random `ℂ^k`-valued martingales, 12 generations: no violation of 4b, 4c or `3m`.

**4d.** Order: 4a ← §2; 4b, 4c ← §1; lower(`p≤2`) ← 4c, 4a; lower(`p>2`) ← 4b at `p'`;
upper(`p>2`) ← lower(`p'`). No cycle. Extremizers `V|V|^{p-2}` and
`g_n=D_nG·U^{p-2}`, `U=sq(D_nG)`, are used only for `p>2`, so there is no problem at 0,
and `sq(g)=U^{p-1}`. A priori finiteness holds: finite sums of `L^p` functions.

## §5 PASS
- Positive kernels: `|T_{𝐡,𝐧}g|` is at most the product of the one-variable positive
  operators on `|g|`; apply §3 once per variable to the resulting nonnegative family.
- Lower bound, `d=2`: first variable with scalar values, then second with
  `H=ℓ²(n_1)` and `G_{n_2}=(g_{n_1,n_2})_{n_1}`. Upper bound: `H=ℓ²(n_2)`. Both need the
  `H`-valued 4b-4d, which is what §4 states. For `F` not a box, extend by 0.
- `Σ_{|n|≤N}D_n=E_N-E_{-N-1}`; `E_{-N}→0` by `‖E_{-N}f‖_p^p≤2·2^{N(1-p)}‖f‖_1^p` on
  compactly supported bounded `f`; in `ℝ^d` a product of `d` commuting operators of norm
  `≤2`, each strongly convergent.

## §6 P1: `A_𝐡` PASS, `B_𝐡` FAIL. T2: FAIL
**`A_𝐡` PASS.** (S1) in the form `S=𝒰^±S`; `2^{-c‖𝐡+𝐣‖₁}≤2^{cdν}2^{-c‖𝐡‖₁}`; at most
`(2ν+1)^d` terms. Tails: the full square function is in `L^p` by monotone convergence,
so its tails tend to 0 by dominated convergence. Constant: `C(μ,δ,p,d,ν)·B`, with `B`
the (S2) constant of `S` at `r=p`.

**`B_𝐡` FAIL (incomplete).** Uniform bounds for the adjoint partial sums do not by
themselves give convergence of `Σ S_{𝐧+𝐡}ΔH_𝐧f`. *Repair:* for finite `G`, `g∈L^{p'}`,
`|⟨Σ_G S_{𝐧+𝐡}ΔH_𝐧f, g⟩| = |Σ_G⟨ΔH_𝐧f, ΔH_𝐧S*_{𝐧+𝐡}g⟩|`
`≤ ‖sq_G(ΔH_𝐧f)‖_p ‖sq(ΔH_𝐧S*_{𝐧+𝐡}g)‖_{p'} ≤ C B' 2^{-c‖𝐡‖₁}‖sq_G(ΔH_𝐧f)‖_p‖g‖_{p'}`,
`B'` = (S2) constant of `S*` at `p'`. Tails of `sq(ΔH_𝐧f)` vanish, so the series converges
unconditionally, with the bound. Here `S*_𝐧` acts on `L^{p'}` by `⟨S_𝐧f,g⟩=⟨f,S*_𝐧g⟩`;
(S1) is used as `S=S𝒰^±`, i.e. `S*=(𝒰^±)*S*`, and `𝒰*_𝐧` has the kernel
`conj K_𝐧(𝐲,𝐱)`, again K1)-K4) with the same `(μ,δ)`. The claim "only (S2) for `S` at `p`
and `S*` at `p'`" is correct.

**T2 FAIL (incomplete).** The steps written are right: signs (`𝐦=𝐧-𝐡` gives
`λ_k(𝐦+𝐡)=Λ_𝐡`; reverse gives `Λ_{-𝐡}`), `H_{𝐧+𝐡}σ_𝐡=σ_𝐡H_𝐧`, equal strong and weak norms,
`𝐡`-sum, union bound with constant `Z(Σ2^{-cp‖𝐡‖₁/2})^{1/p}`, `S_𝐦B_𝐡f=S_𝐦ΔH_{𝐦-𝐡}f`.
Missing: (i) T2 is about every `Λ`, the plan only treats finite ones; (ii) the displayed
liminf has no `N` on its right side: `P_N` couples `𝐧` and `𝐡` (`‖𝐧-𝐡‖_∞≤N`). *Repair:*
1. **Lemma R.** For finite `F`, `|λ|≤1`: `‖Σ_Fλ(𝐧)S_𝐧f‖_p ≤ C‖sq_F(S_𝐧f)‖_p`. Proof:
   `S_𝐧f=Σ_𝐡ΔH_{𝐧-𝐡}S_𝐧f`; for each `𝐡` use §5 lower, then (S1) and §5; sum over `𝐡`. So
   `Σ_𝐧λ_k(𝐧)S_𝐧f` converges unconditionally in `L^p` and `S*_Λf` is defined a.e.
2. Finite `F`: truncate in `𝐡`, not `𝐦`. `Σ_{‖𝐡‖_∞≤H}ΔH_{𝐧-𝐡}S_𝐧f → S_𝐧f` in `L^p`, a.e. along
   one subsequence for all `𝐧∈F`, hence for all `k` at once. So, with no liminf,
   `sup_k|Σ_{𝐧∈F}λ_k(𝐧)S_𝐧f| ≤ Σ_𝐡 ℋ*_{Λ_𝐡}(A_𝐡^F f)`, `A_𝐡^F=Σ_{𝐦+𝐡∈F}ΔH_𝐦S_{𝐦+𝐡}`.
   `Λ_𝐡` is the **full** array: the restriction sits in `A_𝐡^F` (so a finite set suffices),
   and `‖A_𝐡^F‖≤CB2^{-c‖𝐡‖₁}` uniformly in `F`.
3. `F_j↑ℤ^d`: diagonal subsequence, a.e. for every `k`, gives
   `S*_Λf ≤ liminf_j Σ_𝐡ℋ*_{Λ_𝐡}(A_𝐡^{F_j}f)`. Strong: Fatou. Weak: for each `j` the union
   bound, then `|{liminf X_j>λ}| ≤ liminf|{X_j>λ}|`.
4. Reverse: same with `B_𝐡^F=Σ_{𝐧∈F}S_{𝐧+𝐡}ΔH_𝐧` and `S*_{Λ_{-𝐡}}`; `Σ_𝐦S_𝐦g=g` along any
   exhaustion, unconditionally by Lemma R.

**Does tex:517-521 need more than Fatou? Yes.** It needs Lemma R (the meaning of the
series), and `‖ℋ*_{Λ1_F}‖ ≤ C‖ℋ*_Λ‖`, which is the uniform boundedness of
`P_F=Σ_FΔH_𝐧` on `L^p` (`ℋ*_{Λ1_F}f=ℋ*_Λ(P_Ff)`; `‖P_F‖≤2^d` for boxes). For the reverse
it needs the same for `Q_F=Σ_FS_𝐧`, from Lemma R and (S2). Step 2 above avoids both
norms. Truncating `k` is only monotone convergence.

## §7 PASS
True, and standard: size, regularity in `y` and `∫K_n(x,y)dy=0` give the bound. Checked:
- `U_nD_m` has kernel `D_m` applied to `K_n(x,·)`, which is `K^T_{n-m,m}(t,x)`, with
  `K^T_n(x,y)=K_n(y,x)`. So the transposed half of §3 applies with `n_i=m=n-h`, fixed `h`.
- No relation between different `K_n` enters: all are tested on one Haar system.
- Triangle inequality in `ℓ²` over `h`; `P_Nf→f` and boundedness of `U_n` for finitely many
  `n`; then monotone convergence. `η` depends only on `(μ,δ)`.
- Hypotheses: K3) is used in (y22) for `K^T`, for `h=n-m≥0`; K2) in the far field. K4) is
  not needed mathematically, only to invoke Lemma 2.3. K3) is indispensable:
  `K_n(x,y)=2^nΣ_kψ(2^nx-k)φ(2^ny-k)`, `supp ψ⊂(0,1)`, `∫ψ=0`, `∫φ=1`, `ψ,φ∈C_c^∞`, satisfies
  the rest of K1)-K4) and fails K6) (test `f=1_{[0,1]}`, `n≥0`).
- Counterexample hunt: `‖ΣU_n*U_n‖` for odd kernels with a jump on the diagonal, also with
  random modulations unrelated in `n`, 10 scales. It levels off for `δ=1`; for `δ=1/4` it was
  still growing, ever more slowly, so the numerics decide nothing there.

*Addition needed* before "so the corollary holds": (S2) is `d`-dimensional, and §7 is
scalar and one-dimensional. Repeat §7 with bold indices, using the transposed form and
the upper bound of §5 and summing over `𝐡∈ℤ^d`; do the same for `K^T` (adjoints). (S1)
tensorizes, since `Σ_{‖𝐣‖_∞≤ν}` is a product of one-dimensional sums.

## Source statements: false, ambiguous, or missing hypotheses
1. **(S2) constant (P1, T2).** By tex:215 `≲` hides only `d,p` and the kernel parameters;
   P1 adds `ν`. The bounds also depend on the (S2) constant `B`, and are **false** if it is
   not tracked: (S1) is linear in `S`, so `{cS_𝐧}` satisfies (S1), and
   `‖(cS)*_Λ‖=c‖S*_Λ‖`. State: `∃C(μ,δ,p,d,ν)` with `C·B` (`A_𝐡`, T2 forward) and `C·B'`
   (`B_𝐡`, T2 reverse).
2. **P1 quantifier.** "Subordinate" already fixes `p`; "and let `1<p<∞`" must mean the
   same `p`.
3. **`γ` in P1.** `γ(δ,p)` depends on the choice of `q`. "For some `q` in (qchoice)" is
   proved by the blueprint; "for every `q`" needs the variant in §3 above.
4. **(S2) at `r=p'` for `S`, and at `r=p` for `S*`.** `S_𝐧` is only given on `L^p`, so this
   needs an extension from `L^p∩L^{p'}`. Not needed: drop both.
5. **Infinite sums** in `A_𝐡`, `B_𝐡`, `S*_Λ`, `ℋ*_Λ`: no mode of convergence is given. Use
   unconditional convergence in `L^p`; it is provable (above), not a hypothesis.
6. **"Mutually orthogonal projections", `ΣS_𝐧=I`** on `L^p`, `p≠2`: read as
   `S_𝐦S_𝐧=δ_{𝐦𝐧}S_𝐧` and strong convergence. By Lemma R convergence is automatic, so only
   the value of the sum is a hypothesis. Self-adjointness is not used.
7. **C-smooth.** K6) is redundant (§7); the constant depends on `ν`, not on `η`. K5) uses the
   case `d=1` of `𝒰_𝐧^±`. `𝒰*_Λ` is the maximal operator, not an adjoint.
I found no other false statement in P1, T2 or C-smooth.
