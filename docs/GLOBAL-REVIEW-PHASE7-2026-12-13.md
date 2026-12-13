PASS

# Global root-closure topology review, Phases 1-7

- Reviewer: reviewer-global-phase7-2026-12-13. Not the writer, not a slice reviewer. I wrote no line of the graph as it was given to me.
- Scope: twenty-five roots, 215 nodes, 879 edges, 315 coverage items. The records under review are the 24 PROPOSED nodes (8 frozen anchors, 16 intermediate nodes) and the 60 PROPOSED coverage items (59 items `cov7-*` and the revised `cov6-intro-organization`).
- Source re-read: tex:131-262 and tex:1207-1366.
- Lean read, statements and proofs: LogMaximalBound, WeylMultiplier, UCMultiplier, ShellFiltration, ShellMaximal, ShellPolynomials, WeylCorollaries, `Internal/{LogPCMultiplier, ShellUCMultiplier}.lean`; the eight new files in `Frozen/`. Of the older modules I read the statements that Phase 7 uses.
- Linter (`scripts/proof_depgraph.py`, exit code read from the program itself, options `--require-complete-coverage --require-all-reachable`): exit 0 on the files as given; exit 0 (`--write-dashboard`, then `--check`) on the corrected copies; exit 0 with `--require-reviewed --check` on a further copy in which the 24 nodes and 60 items are marked REVIEWED. In that copy s-log-weyl and s-log-uc carry a placeholder as REVIEWER, so it is a test and must not be installed. With `--require-reviewed` on the corrected copies themselves the exit code is 1, as it must be while the records are PROPOSED.
- Corrected copies, in `<scratch>/workers/GLOB7/`: `DEPGRAPH.corrected.md` (`bae037d151c81004ef8d1202f59cd0bc653c9c29626190e6c8bd3961088b7568`) and `DEPGRAPH_COVERAGE.corrected.md` (`43f5dc34ec3a69b9b8a6b80f3bc994ed9ab4383184deeba530716a04dd9d3831`). They contain the replacements below and nothing else. The script is `build.py` there.

**Files as read (sha256)**

| File | sha256 |
|---|---|
| DEPGRAPH.md (snapshot, equal to the live file) | `2080a41de6fddfe96d09574fc4c8e2be0ad5f1d6e1e837db51a1b934c26432ef` |
| DEPGRAPH_COVERAGE.md (snapshot, equal to the live file) | `a0b08bd51b97f59bda40e524f13bea4da1f72711f241d6eea2d0e48f5b401d05` |
| phase6.DEPGRAPH.md (equal to the marked copy named in the Phase 6 review) | `ac32c541c6a361093dbda6fcb8cae292ac76554f1dd8828f83a69dc8ecc87a70` |
| phase6.COVERAGE.md (equal to the marked copy named in the Phase 6 review) | `d2962f0aca292f9f621486448b292c8e6058c974340428af5f4247b811407448` |
| depcheck.txt | `aec63934915958aedb488838786cfb638bb939996b424838b7bcef2ed4e2f84c` |
| depcheck-notes.md | `6b7529432cc1c589ab709964ab0c68a0c0332e33d30e31423dd077b1e01d7402` |
| leanref7.json | `3f02af4200a486b7fb6ad9e746929c733321e4131fe0aa2bb8f1c449402e5d0d` |
| uses.tsv | `556091c155b6c81daf17f5970f3314fc64b5d363d9e96efabc2e3541ce8cfd28` |
| Fourier_Haar_Multiplers.tex | `b09c996f787dee1b44161fd7c1666e1a233b6060443cf590215014ba41a0b1f2` |
| AGENTS.md | `622a5c4a19178a7353e129e92e2a1982de4db0568891f1c3316b84e62845174d` |
| docs/frozen-anchors.json | `1853edba92700c24dc4f97f4e8dcca03dcbb871caf33d00bc4f40be7e448b7cf` |
| docs/GRAPH-SLICE-REVIEW-PHASE7A-2026-12-13.md | `172f4d0ffdf5211db5e928e05f29dbb94add97891b04f8aa5d008ff4e44e8e20` |
| docs/GRAPH-SLICE-REVIEW-PHASE7B-2026-12-13.md | `ac5eb7ffeadc80784959c69186cb03541282799498ff8582fe5bb68cbbc24b40` |
| docs/PROPOSAL-PHASE7-2026-12-12.md (rulings R43-R48) | `aba5f913989adcaabaf0dce72fbefd4a9bde6dd836324dc79247d913c97c91dc` |
| docs/SOURCE-FINDINGS.md | `e1293b4e87ff2ec4b82b8d9f964edc955867b618afe1cc935dc78f9fd44bc18d` |
| docs/SEAL-AUDIT-PHASE7-2026-12-13.md (first 150 lines) | `18109881e227cfe79d8bc0a789075886ad6dd489747fc3d250f8ad73d1ec9fcb` |
| docs/GLOBAL-REVIEW-PHASE6-2026-12-12.md | `bb7dd27aeea01a13f2487b6d37391b2106eb086c8e4daa6a281fe67bd51d4653` |
| scripts/proof_depgraph.py (run, not reviewed) | `9919757b86ada5758c3635b521f73ebf8057fa8ae09762f5cf4b63387b6e20ee` |
| UCMultiplier.lean | `7d1c8bca9b9f4200ad7e44531246b9971fe5f552ac05c9f213c5af3776185150` |
| ShellMaximal.lean | `5d9e887ec786a45511852f6653e09ed8f43a07babe260669422d33519ca86b55` |
| `shasum -a 256 *.lean` in `FourierHaarMultipliers/`, piped to `shasum -a 256` (80 files) | `a625b700f4889acb985dc61e3446f15117013efe6d1cf88812e0639c9fffbfc1` |
| the same in `Frozen/` (74 files) | `1edcf2d0a97d6180ca0d1de11795be0bf07434459f6bfca5fa0fad3eec58f1e9` |
| the same in `Internal/` (28 files) | `6977aad6e0d5bc12ebe3fe650b4670569f2c65451403a0f2553f0be3d7a83784` |

The last three rows identify the state of the Lean files during the review; I did not read all of them. UCMultiplier.lean and ShellMaximal.lean do not have the hashes listed in the seal audit. I compared them with the copy in the scratch folder `fresh7`, whose hashes are those of the seal audit: the only differences are in the module comments (UCMultiplier lines 14-16, ShellMaximal lines 16-18), and the new comments are right. All other Lean files there are identical.

**Blocking means:** a false statement, a wrong root, an obligation that the direct dependencies cannot supply by more than a routine step, or uncovered source. I found none. Finding 1 corrects five edge locators in two nodes. Findings 2 to 4 are sentences outside the records. Finding 5 lists preferences.

## May the PROPOSED records be marked REVIEWED?

**Yes, 22 of the 24 nodes and all 60 coverage items, now, with `REVIEWER: reviewer-global-phase7-2026-12-13`.**

**Not yet: s-log-weyl and s-log-uc.** I wrote edge locators in them (one and four; nothing else in these records changes). Another person, who is not the writer, must read these five lines and is then the REVIEWER of the two nodes. I read everything else in them and agree with it. Their EXTRACTOR stays `writer-phase7-2026-12-13`: the linter does not allow the global reviewer as EXTRACTOR.

The 22 nodes and 60 items include those whose EXTRACTOR is a slice reviewer. I checked their wording against the tex and the Lean, and it is right:

- slice A: s-log-bound-basics, s-pc-rc-weyl, cov7-abstract-transference, cov7-abstract-sharp-bound, cov7-pc-optimal;
- slice B: s-shell-md, s-shell-maximal, s-shell-index-sets, s-shell-window, cov7-plan-c1, cov7-shell-partition, cov7-c1-haar-index-sets;
- the LEAN_* fields of the 24 nodes, filled in by the director.

**Other text that I wrote and that another person must read:** the two fields GLOBAL_*, two passages of the intro paragraph on Phase 7, and the end of the preamble of the coverage manifest.

## Replacements of the slice reviews

Every fenced replacement of both slice reviews is in the files. I compared the files with the snapshot that the slice reviewers had (hashes as they cite them): apart from their replacements, the EXTRACTOR lines that go with them, the 24 x 3 LEAN_* fields and the resulting count of excluded items (72 to 71), nothing changed.

Against the final Phase 6 files: the 191 older nodes are equal character by character and in the same order; of the 256 older items only cov6-intro-organization changed.

## Roots

| Root | Closure | Phase 7 nodes in it | Verdict |
|---|---|---|---|
| l-pointwise | 25 | 0 | PASS, unchanged |
| l-pointwise-op | 32 | 0 | PASS, unchanged |
| e-pointd | 33 | 0 | PASS, unchanged |
| c-haar-resolution | 32 | 0 | PASS, unchanged |
| p-p1 | 65 | 0 | PASS, unchanged |
| t-t2-forward | 75 | 0 | PASS, unchanged |
| t-t2-reverse | 76 | 0 | PASS, unchanged |
| cor-c-smooth | 79 | 0 | PASS, unchanged |
| c-haar-block-expansion | 17 | 0 | PASS, unchanged |
| c-block-multiplier-resolution | 97 | 0 | PASS, unchanged |
| e-sharplp | 97 | 0 | PASS, unchanged |
| t-t1 | 98 | 0 | PASS, unchanged |
| c-torus-block-resolution | 116 | 0 | PASS, unchanged |
| c-torus-haar-resolution | 48 | 0 | PASS, unchanged |
| c-torus-haar-expansion | 47 | 0 | PASS, unchanged |
| t-t3 | 130 | 0 | PASS, unchanged |
| l-haarshift | 55 | 0 | PASS, unchanged |
| l-down | 120 | 0 | PASS, unchanged |
| l-up | 137 | 0 | PASS, unchanged |
| l-ell2smooth | 2 | 0 | PASS, unchanged |
| t-t5 | 18 | 0 | PASS, unchanged |
| t-t8 | 26 | 0 | PASS, unchanged |
| t-t4 | 130 | 0 | PASS, unchanged |
| cor-c1 | 173 | 20 | PASS |
| cor-c2 | 169 | 16 | PASS |

The closures count the root. The graph is acyclic, every node lies in the closure of a root, DEPS and EDGE lines agree at every node, and no older node depends on a Phase 7 node. There is no external leaf. Of the 28 leaves 24 are definitions; s-positive-kernel-sq, s-two-point, s-log-blocks and s-a4-blocks are elementary statements proved from nothing in the graph.

For all 74 anchors the path, export name, contract, version and ABI hash in the graph equal those in docs/frozen-anchors.json, and the files in `Frozen/` are exactly those of the manifest. For the 8 new ones I also compared the source range and the hashes of the definition closure. The eight frozen statements agree word by word with the nodes: hypotheses, order of quantifiers, numbering from 0, and the conclusion.

**Lean against graph.** From `uses.tsv` I computed which nodes the compiled proofs of the two roots reach. The only one outside the closure is c-torus-block-resolution, and only through declarations that nodes in the closure also list. Nothing is missing.

## Does the graph prove C1 and C2?

Yes. Read from the nodes alone:

1. **The shells (s-shell-index-sets, s-shell-window).** Let P satisfy d-shell-polynomial-system, τ injective on {0,…,N-1}. Since the G_m are finite, pairwise disjoint and unions of shell sets, there are finite sets J_k of shells such that ν(𝐣) lies in a shell of J_k exactly if i ≤ k, for 𝐣 ∈ G_{τ(i)}. So the array 1_{J_k}, bounded by 1, gives the partial sums ∑_{i≤k} a_i P_{τ(i)} on the trigonometric side and sums of whole shells on the Haar side.
2. **The Haar side (s-shell-maximal).** By s-shell-md the shell sums with l ≥ 1 are a martingale difference sequence for d-shell-filtration. The hypotheses of s-multi-maximal for one index and p = 2 hold: measurability, finite second moments, the array in 𝕃_N^1. The exponent dp/2 is 1, so the bound is C_1(1+log N). The first shell, which contains the mean, and the full sum over the shells 1,…,L are bounded by ‖g‖_2 by s-torus-haar-sum-contraction. This gives C = 2 + 2C_1, absolute.
3. **The transfer (t-t3).** Part (iii), strong type, the implication from Haar to trigonometric, p = 2, with A = (C(1+log N))^{1/2}. Its hypothesis is step 2 for all g, its array condition is s-shell-window (a). The constant depends on d only. With ‖f‖_2² = ∑‖a_i‖², by orthonormality, this is (t8) for every injective τ (s-shell-log-bound).
4. **C1.** A system p_i of non-overlapping polynomials satisfies the hypothesis with the same r (s-shell-stability), so (t8) holds for it with the same C. s-log-weyl, with the blocks 2^{2^k} ≤ n+1 < 2^{2^{k+1}}, gives the Weyl property of log(n+1) for (p_i); this is the PC-property of P. s-pc-rc-weyl gives RC, for which the orthonormality of P is used, and Weyl.
5. **C2.** (t8) holds for every rearrangement with the same C (s-log-bound-basics (a)). s-a4-blocks gives blocks with ∑ 1/d_k < ∞ from (a4), and s-log-uc sums the maxima by 2M_k ≤ 1/d_k + d_k M_k². Positivity and monotonicity of w are used in s-a4-blocks (b) and are hypotheses of C2.

**No circular argument.** Neither closure contains t-t4, t-t5, t-t8 or l-ell2smooth. Both contain t-t3 and s-multi-maximal, which do not depend on Phase 7. C2 does not depend on C1, nor C1 on C2. The theorems of [Kar1] and Poleshchuk are not used, and no node states them.

**Limit cases.** N = 0 does not occur in (t8) (N ≥ 1), and the empty partial sum is 0. d = 0 is allowed and harmless. log(n+1) vanishes at n = 0; s-log-blocks starts at n = 1, and one term does not affect convergence. The sums ∑_𝐧 1_J(𝐧)… have finitely many nonzero terms, so the value 0 of a divergent `∑'` does not arise.

## Nodes

"Lean" answers: do the declarations named in the record, together, state what the node states?

| Node | Verdict | Lean | Remark |
|---|---|---|---|
| d-weyl-multiplier, d-rc-multiplier, d-uc-multiplier, d-pc-multiplier | PASS | yes | frozen; R43-R45; any measure space, complex coefficients |
| d-rectangle-shell | PASS | yes | frozen; R43, the first shell is the whole first rectangle |
| d-shell-polynomial-system | PASS | yes | frozen; R46; the source range is the hull of the two ranges in the Lean file |
| d-log-maximal-bound | PASS | yes | R48, not frozen |
| s-log-bound-basics | PASS | yes | (a), (b) |
| s-log-blocks | PASS | yes | (a)-(c) |
| s-log-weyl | PASS, one locator corrected | yes | finding 1; needs another reader |
| s-pc-rc-weyl | PASS | yes | the NOTE is right on what the source says |
| s-a4-blocks | PASS | yes | primary declaration is private, as LEAN_NOTE says |
| s-log-uc | PASS, four locators corrected | yes | finding 1; needs another reader |
| d-shell-filtration | PASS | yes | |
| s-torus-haar-cells | PASS | yes | private, as noted; (a)-(d) |
| s-shell-md | PASS | yes | |
| s-torus-haar-sum-contraction | PASS | yes | |
| s-shell-maximal | PASS | yes | SOURCE_GAP at tex:1343-1344 is real (source-findings 23, 24) |
| s-shell-index-sets, s-shell-window | PASS | yes | private, as noted |
| s-shell-log-bound | PASS | yes | |
| s-shell-stability | PASS | yes | |
| cor-c1 | PASS | yes | frozen root |
| cor-c2 | PASS | yes | frozen root; sufficiency only, as in the source |

All 24 LEAN_REF and LEAN_NOTE fields agree with leanref7.json, and every declaration named exists. I settled every hit in `depcheck.txt` and agree with depcheck-notes.md, with one remark: for s-shell-window the lemma `rectangleShell_disjoint` is not a merged name but the lemma of its own module, listed with s-shell-index-sets. No edge is needed, since disjointness of the shells is not part of the statement of that node and is two lines from d-rectangle-shell.

## Coverage items

Every nonblank line of tex:131-262 and tex:1207-1366 lies in an item. In tex:263-1205 I found 29 nonblank lines outside every item; they are section headings, `\begin` and `\end` lines and connecting words ("satisfy", "and therefore"), as the preamble says. Every theorem-like environment of tex:131-1366 has an item. Every node named in a disposition exists, every node is named by at least one item, every Phase 7 node by a `cov7` item, and an item is EXCLUDED exactly when its REASON begins with NOT NEEDED.

| Items | Verdict |
|---|---|
| USED (23): cov7-abstract-transference, -abstract-sharp-bound, -weyl-multiplier, -t6, -t7, -rc-multiplier, -uc-multiplier, -a4, -pc-multiplier, -pc-rc, -rect, -c1, -c1-system, -t8, -c1-norm-of-f, -c1-array, -c1-partial-sums, -c1-t3, -c1-haar-bound, -c1-stability, -c1-pc, -c1-rc-weyl, -c2 | PASS |
| USED in part (3): cov7-abstract-indicator-case, -shell-partition, -c1-index-sets | PASS. The unused part is named |
| REPLACED (11): cov7-poleshchuk, -plan-c1, -conditional-expectation, -onmds, -onmds-martingale-differences, -c1-standard-argument, -c1-haar-index-sets, -c1-q, -c1-normalization, -c1-kar1, -combination | PASS. The nodes named take over the work |
| NOT NEEDED, EXCLUDED (22): cov7-abstract-projections, -intro-heading, -intro-r22, -intro-trivial-bound, -intro-menshov-rademacher, -intro-directional, -intro-cz-families, -intro-kaka-kar1, -intro-kln, -intro-main-result-heading, -pointwise-comment, -heading, -weyl-citations, -menshov-rademacher, -orlicz-tandori, -history-log-scale, -ot1, -survey-analogues, -survey-open-problem, -survey-necessity, -pc-optimal, -down-sets | PASS. None is used in a proof, and none is a result of this paper |
| cov6-intro-organization (revised) | PASS |

Of the 49 works cited in the abstract, Section 1.1 and Section 7, the items name 42; the other seven (Mor, Tan2, Tan3, NaK1, NaK2, NaK5, Seroj, all at tex:1254) are the "and others" of cov7-survey-necessity.

## Header, conventions, external policy

- ROOTS (25), FROZEN_ANCHORS (74), CORPUS, FROZEN_MANIFEST and WRITER are right; both hashes agree with the files. STANDING_ASSUMPTIONS `-` is right.
- EXTERNAL_POLICY is true: no node has KIND external, assumption or route, and all 215 have LEAN_STATUS PROVED.
- CONVENTIONS is the Phase 6 text with R43-R48 added; the addition agrees with the proposal and with the frozen statements.
- Intro of DEPGRAPH.md: counts, modules and the description of the proofs are right, except for findings 2 and 3.
- Preamble of DEPGRAPH_COVERAGE.md: right, except that its end goes out of date (finding 4). No sentence of an older record became false through Phase 7.

## Decision: edges to d-torus-measure

**The present reading stands.** No edge is missing in s-shell-maximal or in the five reviewed Phase 5 nodes s-torus-le-line-cell, s-line-le-torus-cell, s-torus-maximal-from-line, s-line-maximal-from-torus and s-torus-haar-norms.

Taken literally, "its statement names it" would ask for the edge, because these statements write a norm or an integral over 𝕋^d. But the Phase 6 rule also excludes what "only occurs in a type". The measure in ‖g‖_2 or ∫_{𝕋^d} ‖g‖² is the one that belongs to the space L²(𝕋^d) in which g lives. The statement says nothing about it, and the proof of s-shell-maximal uses no property of it: s-multi-maximal holds on every measure space. The edge is right where the proof uses a property (s-shell-md: the measure is finite, so L² ⊂ L¹; s-torus-haar-cells: it is a product measure) and where the definition is the content (d-shell-polynomial-system: e_𝐣 is a class for this measure). In Phase 7 the rule is applied in this way throughout.

In Phase 5 the practice is not uniform: t-t3, s-transfer-to-torus, l-haarshift, l-down and l-up have the edge because of the norms on 𝕋^d or 𝕋. These edges are true and harmless. Adding or dropping edges would change no closure of a root, since d-torus-measure is in all the closures concerned, and I ask for neither. As the literal wording invites the question, one sentence is added to the intro paragraph (finding 3).

## Findings

**1. s-log-weyl and s-log-uc: five edge locators point to the prerequisite and not to its use (not blocking; apply).** The locator of an edge cites the place where the node uses the prerequisite. The edge of s-log-weyl to d-weyl-multiplier cites the definition (tex:1208-1217); the property is concluded at tex:1357-1358. All four edges of s-log-uc cite the places where the prerequisites stand (tex:1310-1313, 1222-1224, 1310, 1238-1242), outside the statement (tex:1244-1246) and the proof (tex:1362) of the node. The hypothesis and the conclusion belong to the remark, the two auxiliary nodes to the combination at tex:1362. The reasons are right and stay. Two further edges lie outside the spans of their node and are right, because they cite a use: s-pc-rc-weyl to d-weyl-multiplier (tex:1358-1360) and s-shell-log-bound to d-shell-polynomial-system (tex:1298-1305, the hypothesis of the corollary that is being proved). Some edges of Phases 1-6 have the same defect; they were reviewed and accepted, and I leave them.

**2. Intro paragraph on Phase 7, "PC => RC => Weyl" (not blocking; apply).** The sentence calls this the frame of the paper's proof. The paper deduces the Weyl property from the PC-property, with singletons (tex:1359-1360); only the Lean goes through RC. The NOTE of s-pc-rc-weyl says this correctly.

**3. Intro paragraph on Phase 7, its end, and the fields GLOBAL_* (not blocking; apply).** The text says that the records are not reviewed. The replacement also has the sentence on spaces and measures.

**4. Preamble of DEPGRAPH_COVERAGE.md, its end (not blocking; apply).** "Not reviewed" goes out of date.

**5. Preferences (no replacement; not in the corrected copies).**
- The NOTE of s-multi-maximal names t-t8 and s-haar-log-upper as its uses; s-shell-maximal is now a third. The sentence is still true, and I do not touch a reviewed record for it.
- LEAN_NOTE names some declarations that are in another file than LEAN_REF, without the file: HasLogMaximalBound.comp (LogMaximalBound.lean), shellPolynomials_log_multiplier and shellPolynomials_unconditional_multiplier (WeylCorollaries.lean). All exist.
- s-log-uc, the reason of the edge to s-a4-blocks: (a) is used also for the fact that every n lies in exactly one s_k.
- cov7-survey-necessity could name the seven remaining references.
- The seal audit lists the hashes of UCMultiplier.lean and ShellMaximal.lean from before the last change of their comments.

## Replacements

No DEPS line changes. No edge is added or dropped. No coverage item changes.

### header of DEPGRAPH.md
```text
GLOBAL_REVIEWER: reviewer-global-phase7-2026-12-13
GLOBAL_REVIEW_REF: docs/GLOBAL-REVIEW-PHASE7-2026-12-13.md
```

### intro paragraph of DEPGRAPH.md (Phase 7), first passage
OLD
```text
non-overlapping polynomials, PC => RC => Weyl. It differs at three places. The "standard argument" from (t8) to
```
NEW
```text
non-overlapping polynomials, PC => RC and PC => Weyl (the latter here by way of RC). It differs at three places.
The "standard argument" from (t8) to
```

### intro paragraph of DEPGRAPH.md (Phase 7), its last lines
OLD
```text
The rule for edges to definitions is that of Phase 6. No older record was changed. Every new record is
TOPOLOGY_STATUS PROPOSED and not reviewed, and GLOBAL_REVIEWER / GLOBAL_REVIEW_REF are `-`: the global reviews of
Phases 1-6 (docs/GLOBAL-REVIEW-*.md) cover the older part only.
```
NEW
```text
The rule for edges to definitions is that of Phase 6. The space L^2(T^d) and its measure count as part of the type,
also where a statement writes a norm or an integral over T^d: a Phase 7 node has an edge to d-torus-lp or
d-torus-measure only if the definition is its content (d-shell-polynomial-system) or its proof uses a property of the
measure (s-torus-haar-cells, s-shell-md). Older nodes that have such an edge for the norms keep it. No older record
was changed. The Phase 7 part was reviewed in docs/GRAPH-SLICE-REVIEW-PHASE7A-2026-12-13.md,
docs/GRAPH-SLICE-REVIEW-PHASE7B-2026-12-13.md and docs/GLOBAL-REVIEW-PHASE7-2026-12-13.md.
```

### NODE s-log-weyl, one edge
```text
EDGE: d-weyl-multiplier | Fourier_Haar_Multiplers.tex#S7@L1357-L1358 | the conclusion, proved from its definition
```

### NODE s-log-uc, its four edges
```text
EDGE: d-log-maximal-bound | Fourier_Haar_Multiplers.tex#S7@L1244-L1246 | the hypothesis
EDGE: d-uc-multiplier | Fourier_Haar_Multiplers.tex#S7@L1244-L1246 | the conclusion, proved from its definition
EDGE: s-log-bound-basics | Fourier_Haar_Multiplers.tex#S7@L1362-L1362 | (a) for σ, then (b) for the finite sets s_k = σ^{-1}(D_k)
EDGE: s-a4-blocks | Fourier_Haar_Multiplers.tex#S7@L1362-L1362 | (a) for the number of elements of s_k, (b) for ∑_k 1/d_k < ∞, (c) for the convergence at almost every point
```

### preamble of DEPGRAPH_COVERAGE.md, its last lines
OLD
```text
cov6-intro-organization, because it said that Section 7 is not part of the graph; it is PROPOSED again. The new items have
ids cov7-*; they and the revised item are not reviewed.
```
NEW
```text
cov6-intro-organization, because it said that Section 7 is not part of the graph. The new items have ids cov7-*; they and
the revised item were reviewed in docs/GRAPH-SLICE-REVIEW-PHASE7A-2026-12-13.md,
docs/GRAPH-SLICE-REVIEW-PHASE7B-2026-12-13.md and docs/GLOBAL-REVIEW-PHASE7-2026-12-13.md.
```

### 22 nodes (all but s-log-weyl and s-log-uc) and 60 items, when they are marked
```text
TOPOLOGY_STATUS: REVIEWED
REVIEWER: reviewer-global-phase7-2026-12-13
```
In the coverage items the first field is `COVERAGE_STATUS`. s-log-weyl and s-log-uc get the name of the person who reads their five new lines. Run `--write-dashboard` afterwards.

## Judgement on the source

Entries 22 to 27 of docs/SOURCE-FINDINGS.md, as the Phase 7 records cite them, are right. I found no new error in tex:131-181 or 1207-1366.

## Not checked

- No Lean or lake was run, no axiom audit, no recomputation of the ABI hashes or of the prefix and suffix hashes of the theorem anchors. LEAN_STATUS and the words "orchestrator-verified" rest on the director's script.
- `uses.tsv` and `depcheck.txt` were taken as given.
- The 191 older nodes and 255 unchanged items were compared with the final Phase 6 files and not reviewed again. Of the older nodes I read the statements of those that a Phase 7 node uses, not their proofs.
- The blueprint and the audit of Phase 7 were not compared with the graph; of the seal audit I read the first 150 lines.
- The works cited in the paper were not consulted; that the survey passages of Section 1.1 and Section 7 report them correctly is not claimed.
- No one else has read my replacement lines.
- Departure from my instructions: I ran `git status --short` once, although git was excluded. It only lists files. Nothing in the repository was changed by me except this report.
