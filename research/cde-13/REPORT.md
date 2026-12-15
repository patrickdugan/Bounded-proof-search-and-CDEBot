# CDE-13: constructive universal PA arithmetic rules

Base CDE-12 f5c52a6c6dd90de24ae7281e944c381b87e88c97. Tested source and conditional results: 1e4affe248c7b1c6dab9bc36bb5b96625791d9b6. Upstream Sheridan pin: 10d28d81e67c5d8907b804326211042880934c62. Status: **PASS_RESTRICTED** for concrete arithmetic proof words replayed by the source-derived JavaScript port. Actual upstream Lean decoder replay remains unqualified. No AGENTS.md was found at the repository root, research/, target directory or CDEBot/. All changes remain under research/cde-13.

## 1. Constructive rules rather than certificate existence alone

CDE-12 generated closed ground-expression certificates, but the universal arithmetic examples were either propositional projections or uncompiled Lean existence candidates. CDE-13 actually constructs ordinary PA Hilbert derivations with free variables, introduces the surface value graphs, generalizes, and serializes closed tag-0 base certificates in Sheridan's format.

The equational layer uses PA schemes 5, 6, 9–13, modus ponens and generalization. Equality symmetry, transitivity and congruence are derived by equality replacement with fresh variable indices. The induction compiler proves a base and a successor step; the temporary hypothesis in the step is discharged through the implication-fragment deduction theorem before generalizing and applying scheme 13. There are no serialized hypothesis records.

For an ordinary symbolic term t, its value-graph witnesses can be the term's own symbolic subexpressions. For a variable or zero, the instantiated graph is reflexive equality. For successor, addition and multiplication, instantiate the graph's child witnesses with those subexpressions, prove each child graph recursively, establish the defining equality by reflexivity, combine and introduce the existentials. No concrete numeric value need be computed.

To lift an ordinary proof of s=t into the exact lowered graph translation of the surface equality, choose s and t as witnesses for the two graph values, prove both value graphs, combine them with the established equality and introduce the outer existential quantifiers. For strict order, a proof of s+S(w)=t first yields the ordinary lowered order formula by exhibiting w, and then the same graph introduction works. Open existential introduction chooses a fresh free index v, checks the generalization and instantiation against the exact lowered body, then applies universal-instantiation and propositional axioms. Finally close all free slots by G records.

The source-derived decoder now distinguishes syntactic recursion depth from binder depth. Open nullary declarations are used only at depth zero by the producer; the reader shifts them by the actual number of enclosing binders as in upstream Reader.lean. Closed declarations may be reused at any depth. An exploratory version initially conflated these depths and failed serialized replay; this was corrected before the committed passing campaign. Three explicit binder-expansion controls cover a free variable below a binder, two nonbinder children, and an open term declaration below a formula quantifier. The producer and parser share syntax/substitution/translation code, so neither these controls nor replay establish independent equivalence to Lean.

## 2. Concrete fixed rule words

The first fourteen rules are proved without un-discharged premises. The conditional rules in the separate campaign use actual graph elimination (section 3). The symbol names below denote universally closed surface formulas over the PA natural domain. The proof words are complete serialized certificates, with the original base payload charged each time a word is used.

| Rule | Statement before closure | Bytes | Hilbert lines | Declarations |
|---|---|---:|---:|---:|
| refl | x=x | 5647 | 45 | 13 |
| add-zero-right | x+0=x | 13229 | 89 | 32 |
| add-succ-right | x+S(y)=S(x+y) | 32335 | 177 | 73 |
| mul-zero-right | x·0=0 | 13007 | 89 | 32 |
| mul-succ-right | x·S(y)=x·y+x | 37427 | 198 | 86 |
| add-zero-left | 0+x=x | 21597 | 138 | 57 |
| mul-zero-left | 0·x=0 | 22885 | 150 | 59 |
| add-succ-left | S(x)+y=S(x+y) | 49549 | 274 | 114 |
| add-assoc | (x+y)+z=x+(y+z) | 68141 | 342 | 170 |
| add-comm | x+y=y+x | 62855 | 355 | 145 |
| mul-one-right | x·S(0)=x | 28423 | 172 | 73 |
| lt-succ | x<S(x) | 12113 | 81 | 32 |
| lt-add-succ | x<x+S(y) | 19709 | 118 | 43 |
| lt-comm-succ | x+y<S(y+x) | 72615 | 399 | 165 |
| eq-sym | x=y → y=x | 724945 | 3019 | 1795 |
| eq-add-cong | x=y → x+z=y+z | 796397 | 3281 | 1958 |

All 16 fixed rules pass the restricted wire parser. In particular, associativity and commutativity are genuinely inductive arithmetic proofs, not evaluated ground identities. The conditional rules are much more expensive than the simple equational rules.

## 3. Graph elimination and actual modus ponens

The two conditional rules establish a first constructive bridge for premise-bearing arithmetic goals. The graph translation of a variable equality has two existential value witnesses and nested conjunctions. Instantiate these binders with fresh variables. Derive conjunction projections using the classical PA propositional schemes, recover the raw variable equality from the three ordinary equalities by replacement and transitivity, and derive the requested raw equality using symmetry or addition congruence. Lift the conclusion to its graph formula.

Discharge the instantiated graph-body assumption. Eliminate each existential by contraposition, generalizing a fresh variable in the negated premise, using universal distribution (scheme 4), and applying the classical propositional scheme 2. This construction requires the eliminated variable not to occur free in the resulting conclusion; the compiler checks it. The final implication is exactly lower(tr F) for the intended surface formula. No assumptions or existential-elimination opcodes occur in the resulting PA payload.

The rule x=y → x+z=y+z is then specialized at x=a+0, y=a, z=b. An independently specialized add-zero-right word proves (a+0)=a. Tag 1 joins them to obtain the actual goal

    (a+0)+b=a+b.

The symmetry rule is similarly specialized and applied to derive a=a+0. Both compositions succeed for 8-bit and 128-bit base operands. These are nonvacuous uses of true premises; the independent BigInt evaluator checks the ground conclusions.

| Base operand bits | Composition | Complete bytes | Hilbert lines |
|---:|---|---:|---:|
| 8 | add-congruence | 812028 | 3370 |
| 8 | symmetry | 739587 | 3108 |
| 128 | add-congruence | 843708 | 3370 |
| 128 | symmetry | 758307 | 3108 |

A substitution with the wrong premise word is rejected even though that premise is independently true. This demonstrates exact goal and premise matching for the compiled arithmetic rule, in the restricted source port. It does not establish a general graph-elimination compiler for composite-term hypotheses or the arbitrary signed linear inequality implication.

## 4. Specialization cost

Freeze base operand widths 1, 8, 32, 128 and 256 before the campaign. Each of the 16 rules is instantiated at Horner-encoded closed numerals 2^(bits-1)+j, where j is the free-slot index. The width refers to the first operand; other operands can cross that width for the smallest case. Specialization does not evaluate arithmetic or enumerate unary values. The independent ground truth evaluation occurs only after proof replay, and is not part of proof discovery.

All 80/80 numeral instances pass. At 256 base bits, the extra serialized bytes over the fixed base word range from 6,163 to 46,245 depending on arity and term occurrences. The largest unconditional instance is 114,386 bytes; the largest conditional instance is 842,642 bytes. Each tag-2 node embeds the complete previous certificate and its new end and term field. Reusable discovery does not mean reusable uncharged bytes in bounded PA. For a fixed rule and fixed number of specializations, binary numeral syntax and the additional printed formula/term fields grow linearly in bit length, with coefficients depending on repeated occurrences. The benchmark illustrates this statement and does not claim optimal proof lengths or exhaustive shortlex cost.

On five exactly matched small ground formulas (unary inputs 2 and 3 where applicable), compare direct CDE-12 style arithmetic/value-graph proof generation with the full fixed rule plus specialization. Both are printed and independently parsed under the same serializer.

| Rule | Direct ground bytes | Rule + specialization bytes |
|---|---:|---:|
| add-zero-right | 32389 | 13256 |
| add-succ-right | 91345 | 32433 |
| mul-zero-right | 25643 | 13030 |
| lt-succ | 31611 | 12138 |
| lt-add-succ | 60413 | 19783 |

Aggregate 241401 vs 90640 bytes (62.45% reduction, 2.66x ratio). This is a small matched size control, not a universal compression or CPU-time result. Large substituted operands would exceed the earlier direct ground evaluator's unary intermediate ceiling. The fixed proof can still be specialized because the symbolic proof never computes those values.

## 5. Qualification and limits

Across the two campaigns: 16 universal certificates, 80 closed numeral specializations, 4 explicit MP compositions, 111 accepted-word exact length-boundary checks (one byte less is rejected), 336 negative controls including wrong goal, extra bytes, wrong specialization and incorrect MP premises, and three positive binder controls. Fixed rules contain 8927 Hilbert lines and 4847 declarations in aggregate; this counts separate payloads, not unique lemmas. The compiler limits base words to 1,500,000 bytes, combined MP words to 3,000,000 bytes, payloads to 80,000 Hilbert lines and unique serializer AST nodes to one million. Ground proof comparison uses the inherited unary value ceiling 32. The fixed rule and composition words are ASCII and all generated lengths stayed within these caps.

results.json and conditional-results.json include deterministic SHA-256 manifests. The fourteen original rule words plus one nested-expression instance are committed as actual .word/.formula files in words/. The much larger conditional words (aggregate 4674972 bytes) are regenerated from the pinned source rather than duplicating them in Git. The export runner checks every manifest digest against native Node SHA-256 and writes all generated representative words to generated/. The ordinary numeral test campaign contains additional instances which are regenerated and replayed by the JS runner, not all saved as individual files.

The restricted parser implements only ordinary terms, nullary T/F declarations, the fourteen PA schemes, and certificate tags 0–3. It shares formal syntax, substitution, translation and axiom code with the producer, and has not been proven equivalent to upstream Lean. Actual CDEBot Surface.decode replay is required before asserting that these are accepted by Sheridan's checker. The existing graph and PA erasure lemmas would then establish the corresponding theorem for a correctly qualified accepted word. Full rational/signed-variable semantics, universal inequality addition/scaling/cancellation, and the fractional fixture's nontrivial quantified bound are still open. In particular, the two conditional equality rules do not by themselves supply general LP proof erasure.

## 6. Reproduction and next step

From repository root:

    node research/cde-13/run.mjs > cde13-unconditional.json
    node research/cde-13/conditional.mjs > cde13-conditional.json
    node research/cde-13/export-words.mjs
    LEAN_NUM_THREADS=1 lake build
    LEAN_NUM_THREADS=1 lake env lean -j 1 research/cde-13/Replay.lean

The export runner writes deterministic local files, with no external network or downloads. Replay.lean invokes the actual Surface.decode on the generated fixed rule and composition words. Its dummy verifier and registry are appropriate only for these ordinary tag-0–3 words, whose branches never consult the verifier or ground-symbol registry. The harness is an uncompiled candidate in this environment. Lean/lake/elan are absent; shell git ls-remote fails DNS with "Could not resolve host: github.com". Node v22.16.0 is available, but this campaign executed in the connector JS runtime. No native CPU latency/RSS, fresh kernel proof, actual decoder parity, padded or quotation verifier qualification is claimed.

Next: generalize graph elimination to composite terms, reduce classical projection/deduction expansion, and construct actual inequality-combination and positive-scaling/cancellation rule certificates; then print and qualify the universally quantified fractional fixture under explicit size caps. The 725–796 kB conditional words make abbreviation/derivation sharing a priority. The standalone CDE-07 sparse witness remains far smaller, and certificate-size results here do not prove that bounded shortlex search is tractable.
