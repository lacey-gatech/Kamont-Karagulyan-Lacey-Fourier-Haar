PASS

# Global root-closure topology review, Phases 1-2

- Reviewer: reviewer-global-phase2-2026-12-12. Not the writer, not an extractor, not a slice reviewer.
- Scope: the three roots l-pointwise, l-pointwise-op, e-pointd; all 40 nodes, 104 edges and 49 coverage items. I re-walked the Phase 1 closure too, so this report covers the whole graph.
- Source re-read: tex:215-217, 257-491, and 523-569 for the later use of (pointd).
- Lean read: `FourierHaarMultipliers/Frozen/` (statements) only. The LEAN_* fields and proof bodies were visible and not used.
- Files as read (sha256):
  - DEPGRAPH.md `672ed1cd76d5da2e44f8da22c54925223b4d935e7d5492917f0ff36d09e2268a`
  - DEPGRAPH_COVERAGE.md `356653a30904b2457abb556f6b08891ce9e76db02ea9dcf69412d1de6f3dfdd2`
  - docs/frozen-anchors.json `05a87bbc412dae831f215e0cfefa97591169e3c282e7070804fe3e960a374d9b`
  - Fourier_Haar_Multiplers.tex `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2`
- Linter: exit 0 as given. It also exits 0 on a scratch copy with every replacement below applied (40 nodes, 106 edges, 50 items).

**Meaning of blocking:** a false statement, a wrong root, an obligation that the direct dependencies cannot supply by more than a routine step, a wrong gap label, or uncovered source. I found none. Finding 1 is the closest call. All six findings should still be applied before the nodes are marked REVIEWED.

## The repaired records

All replacement lines of the slice review are in the files verbatim (checked by script). Each was then checked against the source.

| Record | Verdict | Reason |
|---|---|---|
| e-repn | PASS, finding 1 | Fubini on I_k(x) × ℝ is true under the stated weight: K1) gives ∣K_m(u,t)∣ ≤ C(1+∣t∣)^(-1-δ) for u in I_k(x). The seven edges are direct |
| s-op-convergence | PASS, finding 1 | true; its conclusion is now the weight hypothesis of e-repn |
| s-enn-transfer | PASS | true; B ≠ 0 is needed when M_q(φ)(x) = ∞, and q > 0 gives φ < ∞ a.e. when it is finite |
| s-ms-measurable | PASS, finding 4 | true for every measurable space α, with no measure on α |
| s-ms-congr | PASS, finding 4 | true at every 𝐱, also for d = 0: for a.e. s the slices agree a.e., then induct on d |
| s-tensor-iteration | PASS, finding 5 | true for all B, P_j in [0,∞]; the order of iteration agrees with R6 |
| e-pointd | PASS, finding 5 | fields agree with tex:463-465, 471-472, 487-491; measurability of the factors now has an edge |
| cov-r15-haar-operators-h-n-h | PASS | L285-L289 |
| cov-s3-tensor-kernels-u-bold-n | PASS | L472-L477; the exclusion agrees with R10 |
| cov-s3-standing-premise (new) | PASS | tex:471-472 is the premise cited by e-pointd |

Reworded Phase 1 text: the NOTEs of l-pointwise, d-transition-kernel and d-maximal-function and the REASON of cov-uniform-l-p-boundedness-of-u are correct. I agree with the slice review on the eight nodes it passed.

## Roots

| Root | Closure | Verdict |
|---|---|---|
| l-pointwise | 25 nodes | PASS. Frozen statement agrees with tex:405-414: C after (μ,δ,q) and before K, g, n, h, x; γ explicit |
| l-pointwise-op | 32 nodes | PASS. Frozen statement agrees with tex:411-413 and is unconditional in [0,∞]; if M_q(g)(x) = ∞ the right side is ∞, because C ≠ 0 |
| e-pointd | 33 nodes | PASS. Frozen statement agrees with tex:487-491; C after (d,μ,δ,q); d = 0 allowed (R9) |

How each proof is assembled from direct dependencies:

- **l-pointwise** (tex:415-458): s-annuli splits the integral. For h < 0 use s-y15a and s-y15; for h ≥ 0 use s-y7 and s-u56; s-mq-mono gives M ≤ M_q. I re-derived the exponents and the four constants.
- **l-pointwise-op** (tex:411-412): if M_q(g)(x) < ∞, s-op-convergence supplies the hypothesis of e-repn; then |∫ K g| ≤ ∫ |K||g| and l-pointwise.
- **e-pointd** (tex:487): l-pointwise, then s-enn-transfer with k = K_{h_j,n_j}(x_j,·) and B = C₁γ^|h_j|; then s-tensor-iteration with P_j = γ^|h_j|; s-ms-congr replaces g by a measurable representative; d-tensor-kernel gives the product.

## Checklist

1. Root and anchor identity: confirmed. All 14 anchors match the manifest by id, path, export, contract and ABI hash. File hashes of the 11 definitions match. All nine Phase 2 declarations agree with the approved proposal text.
2. Statement fields: confirmed for all 40 nodes, with findings 1 and 5.
3. Edges: DEPS and EDGE agree at every node; locators point to use sites; direct edges complete except finding 4.
4. Cycles, unreachable nodes, duplicate contracts: none. No routes. No external or assumption node, and none is needed.
5. Phase 1 against Phase 2: no duplicate node and no contradiction. Phase 1 still has its 25 nodes and 41 items; it has 64 edges, which is 63 plus the edge added after the first global review.
6. Carriers: ℂ to [0,∞] happens only at s-enn-transfer, as it should. The one measurability mismatch is finding 1.
7. SOURCE_GAP: the seven labels are honest, and I found no unlabelled gap. s-tensor-iteration is rightly unlabelled: tex:487 names the method.
8. Coverage: the 49 items cover tex:263-467 and 470-491 except headers, proof delimiters and connecting prose. Two dispositions are out of date (findings 2 and 3).

## Findings (all advisory)

**1. Measurability at l-pointwise-op.** The root has g in L^q_loc (frozen: a.e.-measurable). Ruling R12 and the NOTE of e-repn say a.e.-measurable, but the hypothesis fields of e-repn and s-op-convergence say "measurable", and e-repn attributes this to R12. The graph uses the two words differently (s-ms-congr). Not blocking: in one variable, changing g on a null set changes none of the integrals. Replace, in e-repn and then in s-op-convergence:
```text
SOURCE_HYPOTHESES: {K_n} satisfies K1)-K4) (with parameters μ, δ > 0); f in the domain of T_{h,n}: no condition is displayed at L301-L309, L281 names L^p, 1 ≤ p ≤ ∞, and L411-L412 uses T_{h,n} g for g with M_q(g)(x) < ∞; normalized by ruling R12 to f a.e.-measurable with ∫ |f(t)|(1+|t|)^{-1-δ} dt < ∞, which contains both cases

SOURCE_HYPOTHESES: δ > 0; q > 1; g a.e.-measurable with M_q(g)(x) < ∞ at one point x
```

**2. (qchoice) is excluded, but e-pointd uses it.** The item cov-remark-2-4-gammap-qchoice says "no closure edges". That was true in Phase 1. Now tex:491 imports tex:463-465 as a hypothesis of e-pointd. Insert the new item before it, and replace its REASON:
```text
ITEM: cov-qchoice-conditions-on-q
KIND: display
SOURCE: Fourier_Haar_Multiplers.tex#S2@L463-L465
DISPOSITION: NODE e-pointd
REASON: L491 imports these conditions into (pointd): q > 1 and q'δ ≥ 2 are hypotheses of e-pointd, and q < min{2,p,p'} is not used (ruling R9) [qchoice]
COVERAGE_STATUS: PROPOSED
EXTRACTOR: orchestrator-phase2-2026-12-12
REVIEWER: -

REASON: no root uses the two claims of the remark, γ = γ(δ,p) and the existence of an admissible q for every δ > 0 and p > 1; they are first needed in Phase 3; the display (qchoice) has its own item [Remark 2.4 gammap]
```

**3. Out-of-date coverage entries.** tex:405-414 is the statement source of both lemma roots but is mapped to one. The item for tex:315 says "presumably consumed in later sections" and does not record that the sentence is false as printed (I checked this). The item for (u41) argues only from Lemma 2.3. In order: cov-lemma-2-3-statement-point-incl, cov-constancy-of-k-h-n-t, cov-u41-fefferman-stein-vector-valued-maximal.
```text
DISPOSITION: NODE l-pointwise, l-pointwise-op
REASON: the two root anchors for Lemma 2.3 (ruling R11); the premises L406-L407 and the rate L412-L413 belong to both [Lemma 2.3 statement (point) incl. explicit γ]

REASON: not used in the proof of any root; false as printed, the correct length is 2^{-n}, since the first average in (y19) changes between the two halves of I_{n-1}(x) (docs/SOURCE-FINDINGS.md, 1) [constancy of K_{h,n}(·,t) on dyadic intervals of length 2^{-n+1}]

REASON: recalled for later sections; not used in the proof of any root (would be external:Ste1#FS-maximal if a future slice consumes it) [u41 Fefferman-Stein vector-valued maximal inequality (and its iterated d-dimensional form)]
```

**4. Two missing definition edges.** The proofs of s-ms-measurable and s-ms-congr open formula (r24), not only the coordinate operators. By the slice review's own rule B both need the edge to d-maximal-function. Reachability does not change. Replace DEPS and add the edge, in s-ms-measurable and then in s-ms-congr:
```text
DEPS: d-strong-maximal, d-coord-maximal, d-maximal-function
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L487-L487 | the supremum in (r24) is opened: intervals with rational endpoints suffice, so it is a countable supremum of functions measurable in (s,𝐱)

DEPS: d-strong-maximal, d-coord-maximal, d-maximal-function
EDGE: d-maximal-function | Fourier_Haar_Multiplers.tex#S3@L487-L487 | (r24) is opened: its averages are integrals over intervals, so they do not change when the slice changes on a null set
```

**5. Notation and constants used but not recorded.**
(a) s-tensor-iteration takes the meaning of M_q(φ) from s-enn-transfer, which is not one of its dependencies. Three steps use M_q^S(φ) for a [0,∞]-valued φ, and four assume only q > 0, while the definitions say 1 ≤ q < ∞. Ruling R5 settles this but is missing from the header.
(b) s-enn-transfer needs B ≠ 0, and e-pointd does not say where it comes from.

Replace the header line, then the hypotheses of s-tensor-iteration, then the NOTE of e-pointd:
```text
CONVENTIONS: half-open dyadic intervals Ico on the standard grid (ruling R1); C-valued kernels and functions (R2); everywhere-pointwise K1-K4 with joint measurability (R3); M_q and the lemma's inequality are ENNReal-valued via lintegral (R4); the formulas for M_q and M_q^S are read literally for every real q (R5), so a step may assume only q > 0; q' = q/(q-1), q'delta >= 2 rendered 2(q-1) <= delta*q; gamma = 2^{-min{delta/2, 1, 1/q'}} explicit; all implied constants depend only on (mu, delta, q) and precede K, g, n, h, x; in dimension d they may also depend on d; M_q^S iterates M_q with the first coordinate outermost (R6); for a [0,∞]-valued φ, M_q(φ) and M_q^S(φ) are the same formulas with φ in place of the modulus of f (R7); divergent Bochner integrals have the value 0 (R8)

SOURCE_HYPOTHESES: q > 0; a point 𝐱 ∈ ℝ^d; measurable kernels k_j on ℝ and constants B, P_j ∈ [0,∞] with ∫ |k_j(t)| φ(t) dt ≤ B P_j M_q(φ)(x_j) for every measurable φ : ℝ → [0,∞], 1 ≤ j ≤ d, with M_q(φ) as in the graph conventions (R7)

NOTE: The constant is C₁^d with C₁ > 0 the constant of l-pointwise; s-enn-transfer is applied with B = C₁γ^{|h_j|} ≠ 0 and s-tensor-iteration with B = C₁, P_j = γ^{|h_j|}. ∏_j γ^{|h_j|} = γ^{‖𝐡‖₁} is routine algebra kept inside this node.
```
(c) The rule for split anchors asks for the constant policy in both records. In the NOTE of l-pointwise replace `(ruling R11), which` by `(ruling R11; the constants of the two anchors are chosen independently), which`.

**6. Header.** It still names the Phase 1 global review. After the findings are settled:
```text
GLOBAL_REVIEWER: reviewer-global-phase2-2026-12-12
GLOBAL_REVIEW_REF: docs/GLOBAL-REVIEW-PHASE2-2026-12-12.md
```
Question for the orchestrator: WRITER is `fable-orchestrator-2026-12-12`, while the 15 new nodes were extracted by `orchestrator-phase2-2026-12-12`. If that agent also wrote the current file, WRITER should say so.

## Not checked

- The ABI hashes were compared, not recomputed. No build was run.
- `DEPGRAPH.md` is not in git, so I cannot confirm that only the four named Phase 1 texts changed; I checked the present text instead.
- Not read: tex after line 600, the PDF, and the cited works (Kar6, Ste1).
- My replacement lines have passed the linter, but no one else has reviewed them.
