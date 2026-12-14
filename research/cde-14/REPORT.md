# CDE-14: constructive order arithmetic and a quantified fractional bound

Base CDE-13: 8c0f0387e9533be1d912611a865937ca8da574b0. Final experimental source: 9bb22f6d55ca7ed056e835664a7824e248c9d53b. Result commit: f1f498ce0852304da9962ab0fbd3495440bfc108. Sheridan upstream pin 10d28d81e67c5d8907b804326211042880934c62. **PASS_RESTRICTED** for the final core and expanded campaigns, **PARTIAL_RESTRICTED** for the original 2 MB fractional base-word cap. All generated words are checked against their exact closed surface goals by the source-derived JS port; native Lean acceptance remains UNQUALIFIED. AGENTS.md was checked at root, research/, the target directory and CDEBot/, and was absent. No upstream files changed.

## 1. Dependency-aware Hilbert proof generation

The compiler uses the original ordinary PA A/M/G records, nullary declarations, graph translation and certificate tags 0–3. Temporary assumptions are identified by proof-line ID. Compute the set of assumptions on which each line depends. Discharging an assumption translates only the dependent subgraph into an implication; independent established lines are reused through scheme 0. Modus ponens under the assumption uses scheme 1. Generalization under a discharged assumption uses scheme 4 and checks that the generalized variable is not free in that assumption. Generalization also checks freshness against every other live assumption. A final dependency traversal requires an empty hypothesis set and removes all dead lines, renumbering references before serialization. The emitted payload contains no hypothesis records. Classical contradiction, projection and existential elimination are derived using the existing Hilbert schemes, rather than added as trusted operations.

For existential elimination, instantiate the body at a fresh variable, derive the implication to the desired conclusion, contrapose, generalize that variable and use universal distribution. Its freshness is checked against the conclusion and all retained hypotheses. For a composite term's graph, recursively eliminate its children and prove equality of the graph value with the original term. This extends CDE-13's variable-only graph elimination. Equation replacement then obtains the ordinary atom from its graph-translated premise. The symbolic graph-introduction layer lifts ordinary arithmetic conclusions back to the exact translated target.

The compiler and serialized parser share source-derived syntax and scheme definitions. Dependency checks are engineering safeguards for constructing valid Hilbert proofs, not additional upstream checker rules. No full equivalence theorem to Sheridan's Lean checker is claimed.

## 2. Matched compression result

Exact surface formula byte strings match CDE-13 in these two comparisons; all fixed payloads and end fields are counted.

| Rule | CDE-13 bytes | CDE-14 bytes | Reduction |
|---|---:|---:|---:|
| eq-sym | 724945 | 81561 | 88.75% |
| eq-add-cong | 796397 | 103135 | 87.05% |

Composite equality symmetry, with premise x+z=y, also compiles. The comparison combines dependency-aware deduction, liveness pruning and revised classical proof construction; it is not a measured ablation of each change. Neither proof lengths nor discovery time are claimed optimal.

## 3. Reusable order rules

The natural-number domain is PA's ordinary domain. Encode a≤b as a<S(b), with strict order lowered to the existential equality a+S(w)=b. For a≤b, successor recursion and injectivity give the witness equation a+w=b. Conversely, that witness establishes the desired non-strict bound. Addition of two witness equations and explicit associativity/commutativity rewrites establish inequality addition, right-addition monotonicity and transitivity. The compiler normalizes additive expressions using checked PA equalities, not an arithmetic oracle.

The distributive equality k(a+b)=ka+kb is proved by induction on b, using the recursion axioms, associativity and replacement. From a+w=b obtain ka+kw=kb. For a<b and multiplier S(k), the positive slack equation uses S(k)·S(w)=S(S(k)·w+k), so strict order is preserved. Additive cancellation is proved by induction on the common addend using successor injectivity. It gives (a+c≤b+c)→a≤b, and the strict analogue. These are forward scaling and additive cancellation; a general positive-factor order cancellation theorem is still uncompiled.

All 13 core rules have concrete closed base words:

| Rule | Bytes | Live Hilbert lines | Discovery lines |
|---|---:|---:|---:|
| eq-sym | 81561 | 505 | 596 |
| eq-add-cong | 103135 | 593 | 684 |
| eq-composite-sym | 166451 | 950 | 1119 |
| le-add | 539669 | 2571 | 2917 |
| le-trans | 427653 | 2127 | 2471 |
| le-add-right | 311911 | 1578 | 1734 |
| lt-add | 500097 | 2395 | 2647 |
| lt-trans | 429019 | 2131 | 2381 |
| lt-add-right | 285663 | 1464 | 1574 |
| le-scale | 237051 | 1210 | 1373 |
| lt-scale-positive | 195177 | 988 | 1107 |
| le-cancel-right | 483201 | 2399 | 2724 |
| lt-cancel-right | 453683 | 2285 | 2564 |

The 26 numeral specializations use first-operand widths of 8 and 128 bits. All antecedents and conclusions in these ground instances are independently evaluated as true. The two 128-bit MP compositions use an independently printed successor-order certificate, specialize the appropriate right-addition rule, and apply tag 1. Their complete lengths are mp-lt-add-right-128: 331852; mp-le-add-right-128: 358102 bytes. Wrong-premise MP controls are rejected.

## 4. First nontrivial universal fractional fixture

Let x,y be natural variables. The exact generated closed surface goal is the universal closure (forall y, forall x) of the nested implications

    2x+y < S(5) -> x+2y < S(5) -> x+y < S(4).

Here 2, 4 and 5 are ordinary unary numerals, multiplication is the actual ordinary multiplication constructor, and the two hypotheses are equivalent to the advertised conjunction of non-strict bounds. The goal is not merely a ground scalar-coverage condition.

From the premises derive nonnegative slack witnesses u,v with

    (2x+y)+u=5,  (x+2y)+v=5.

An explicit inductive proof gives 2t=t+t; additive normalization derives, for t=x+y,

    (t+t+t)+(u+v)=10.

The fixed-cap lemma proves that this equation implies t<5. The PA predecessor lemma is proved by induction: each natural is zero or the successor of another natural. Under the negation of t<5, each of the first five predecessor zero cases gives an explicit witness of t<5 and contradicts the negation. In the remaining case t=S^5(q), move fifteen successor symbols outside the triple sum using the recursion and left-successor identities. The equation becomes S^15((q+q+q)+(u+v))=10. Ten applications of successor injectivity leave a successor equal to zero, contrary to PA scheme 8. Discharge the negated goal using the classical axiom. Lift the resulting bound to the surface graph, discharge both original translated premises and universally generalize.

This is a fully printed Hilbert derivation for the specified universal natural-number goal in the restricted port. It is a fixed-cap argument, not a general LP compiler and not a proof over rational-valued or signed latent variables.

The initial 2,000,000-byte base-word cap returns UNKNOWN (payload byte cap). An exploratory larger-cap run of the first implementation gave 5,727,403 bytes. Pulling successors directly out of sums instead of sorting an expanded multiset of ones reduced that to approximately 3.4 MB. A later single-contradiction variant was retained as the final source even though it slightly increased the serialized size. These optimizations occurred after the original cap miss and are development results. The final expanded campaign explicitly uses 4,000,000 base bytes and 8,000,000 combined bytes.

| Expanded campaign item | Exact bytes | Hilbert lines |
|---|---:|---:|
| Universal fractional bound | 3411811 | 14639 |
| Feasible (1,2) specialization | 3412039 | 14639 |
| Infeasible (3,3) specialization | 3412069 | 14639 |
| Actual MP proof at (1,2) | 3605095 | 15877 |

The final composition includes the universally specialized certificate and independently generated ordinary ground proofs of both row premises (192962 bytes total). Its closed end is exactly the bound 1+2<5. The infeasible specialization proves an implication, with false premises; it is not a permit. The size cap increase is explicit and the original refusal remains in capped-results.json. A smaller proof of the same formula may exist.

## 5. Qualification and reproduction

Core and expanded runs together accept 14 closed universal rule words, 28 numeral specializations (26 core + two fixture), and three actual MP compositions. 45 exact word-length boundary tests, 138 negative controls (under-budget, wrong target, trailing data and wrong MP) pass in the port. The cap failure is separately retained and excluded from accepted-word counts. The output records proof-line and declaration counts, exact target strings, and SHA-256 hashes. Large words regenerate deterministically rather than bloating the Git tree; they are not all committed as raw bytes.

Commands from repository root:

    node research/cde-14/run.mjs core > cde14-core.json
    node research/cde-14/run.mjs capped > cde14-capped.json
    node research/cde-14/run.mjs expanded > cde14-expanded.json
    node research/cde-14/export-words.mjs
    LEAN_NUM_THREADS=1 lake build
    LEAN_NUM_THREADS=1 lake env lean -j 1 research/cde-14/Replay.lean

The exporter compares the complete results with committed JSON, verifies generated word hashes using Node's native SHA-256, and writes .word/.formula pairs locally. Replay.lean is a candidate harness for the actual upstream Surface.decode with dummy verifier and registry inputs (ordinary terms, unpadded, tags 0–2 here). It additionally compares the fractional expected end with an explicitly constructed Lean formula. Native Lean execution has not been performed: lean/lake/elan absent on PATH; Node v22.16.0 available. Earlier shell GitHub DNS failures blocked toolchain installation. All experiment execution in this campaign used the connector JS runtime. Native decoder runtime and memory are unmeasured; large words may be expensive for the upstream list-based parser.

The next qualification should first execute the actual decoder and check the exact goal, then compress the finite fractional proof through parameterized declarations and more reusable arithmetic theorems. General rational LP erasure would additionally require positive-factor cancellation, a sound rational encoding, and a compiler for arbitrary coefficient rows. Do not treat the current fixture as a completed general authorization system.
