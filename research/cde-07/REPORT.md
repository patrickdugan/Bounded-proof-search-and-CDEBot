# CDE-07: exact sparse rational certificates beyond difference constraints

Base CDE-06 21fd56a9e206ca91e533951179169a4edd9ec4a6. Source and fixture commit 40c530827ce990e601704fbd1922c801d74c5232. Upstream CDEBot pin 10d28d81e67c5d8907b804326211042880934c62. Status: PASS for the finite rational LP controls, with a negative learned-search result against stronger symbolic constraint generation. Fresh Lean replay and full upstream PA checker integration remain open. No upstream files changed. No AGENTS.md at root, research/ or target directory.

## 1. Evidence contract

An abstract resource context is a trusted integer matrix A, right-hand side b and nonnegative latent variables x. A request asks whether cᵀx <= cap holds for every feasible x >= 0 with Ax <= b. A and c may have signed coefficients. Each tested context has b_i > 0 and explicit finite singleton upper bounds, so the feasible polytope is nonempty and bounded. The zero vector is a feasibility witness. These are synthetic resource constraints, not real permissions or financial transactions.

A sparse dual certificate comprises nonnegative rational row multipliers λ. The checker requires Aᵀλ >= c and bᵀλ <= cap. Then cᵀx <= λᵀAx <= λᵀb <= cap. This uses x >= 0. For free variables require Aᵀλ = c (or split variables into nonnegative parts); alternatively incorporate -I rows to turn the nonnegative-variable domination into equality. Arbitrarily signed row coefficients do not invalidate the argument. A single feasible primal witness with cᵀx > cap proves NO. An exact primal-dual pair with matching objective proves the optimum independently of discovery method. No existence claim for a dual on arbitrary ill-posed contexts is needed to accept a proof.

For rational λ=p/D, D>0, the binary checker tests integer inequalities Aᵀp >= Dc and bᵀp <= D cap, with unsigned row numerators and signed coefficients. BigInt accumulators prevent fixed-width multiplication overflow. For support size k and t total nonzero terms of its rows, the implemented verification uses O(n+k+t) counted scalar operations (the n term includes checking every column, including untouched columns and negative cancellation). Actual bit complexity depends on integer lengths. The trusted matrix is already loaded.

DualBound.lean contains candidate rational proofs of dual soundness and exact primal-dual attainment. It is a mathematical specification, not a proof of the JS checker. Fresh kernel replay is required.

## 2. Discovery and exact qualification

Use a compact floating-point primal simplex dictionary with singleton upper bounds present in every relaxation. Floats choose a basis only. Reconstruct primal or dual from the active integer submatrix by fraction-free Bareiss elimination, exact common-denominator back-substitution and gcd reduction. The oracle qualifies a case only if the independently checked primal and dual are feasible and have exactly equal rational objective values. A nonconvergent, singular, numerically unsuitable, out-of-wire-range or mismatching result is UNKNOWN; it cannot authorize or provide a definitive NO.

Every bounded arm checks a cheap box-only certificate first. Other arms:

- Full simplex: solve all constraints.
- Dynamic constraint generation: solve current relaxation, scan omitted rows for violated inequalities and add up to six of the most violated rows per iteration. A dual proof for a relaxation also proves the bound on the original feasible set. A primal witness for NO is checked against all original rows.
- Static heuristic ranking: sort omitted rows by a fixed combination of violation at the box optimizer and positive objective overlap; expand in six-row chunks.
- Learned ranking: same chunk schedule with a trained seven-feature linear logistic score.
- Cached dynamic constraint generation and cached learned ranking: rebind one previously accepted sparse multiplier vector to the current trusted context and verify. On failure to meet the cap, continue search. Cached proof feasibility survives right-hand-side-only revisions because A and c are fixed for the query. Old envelopes cannot be replayed as current envelopes.

The learned ranker uses 120 exactly qualified training queries on six small worlds, yielding 7440 row examples (362 positive dual-support labels). Eighteen deterministic SGD epochs, positive-class weight 19.552; weighted cross-entropy 0.778387 -> 0.563471. Parameters occupy 56 float64 bytes. Public row/objective/box features only at inference. No held-out tuning or neural recurrent training. The label is membership in one optimum dual's support; alternative optima need not share that support.

Held-out worlds: eight deterministic sparse systems, 14–32 variables, 98–224 constraints, two-to-five-variable couplings, four topology/sign distributions including a family absent from training. Twenty fixed objectives per world, tested at three trusted context versions. Integer caps are generated from epoch-zero certified exact optima plus a fixed near-threshold slack schedule; thus the measured offer mix is synthetic. Seeded revisions alter b only. All cases have a feasible bounded context.

Budgets are 32,000 and 96,000 units per query of a deterministic checker-inclusive work meter. It charges specified setup, tableau scanning/pivot updates, rank feature/scoring/sorting, exact basis arithmetic and gcd iterations, envelope construction, proof checks and cache reads. A stage exceeding the cap returns UNKNOWN; no unchecked partial proof authorizes. These units are a declared implementation work proxy, not exact instruction counts or equal-cost CPU operations. They do not fully price allocation, JS object overhead, memory locality, cache writes, integer bit complexity or wall time. Training is offline and excluded from online budgets. No timing or energy superiority is claimed.

## 3. Held-out results

480/480 cases exactly qualified by matching feasible rational primal-dual pairs; 296 safe, 184 unsafe. 346 fractional optimum values, 417 dual vectors requiring a denominator >1, 184 cases whose optimum dual uses a signed-coefficient row. Largest reduced dual denominator 3138. 253 RHS changes; 19 exact decision changes (6 safe-to-unsafe, 13 unsafe-to-safe).

| Budget | Search | Safe permits | Availability | Definitive NO | UNKNOWN | Total metered work | Cache hits/trials |
|---:|---|---:|---:|---:|---:|---:|---:|
| 32000 | full | 248/296 | 83.78% | 134 | 98 | 8248340 | 0/0 |
| 32000 | constraint-gen | 294/296 | 99.32% | 165 | 21 | 5488612 | 0/0 |
| 32000 | heuristic-rank | 265/296 | 89.53% | 106 | 109 | 8528850 | 0/0 |
| 32000 | learned-rank | 269/296 | 90.88% | 123 | 88 | 8907943 | 0/0 |
| 32000 | cached-cg | 294/296 | 99.32% | 165 | 21 | 3885868 | 184/192 |
| 32000 | cached-learned | 271/296 | 91.55% | 123 | 86 | 6503665 | 168/176 |
| 96000 | full | 296/296 | 100.00% | 177 | 7 | 9887205 | 0/0 |
| 96000 | constraint-gen | 296/296 | 100.00% | 181 | 3 | 5980004 | 0/0 |
| 96000 | heuristic-rank | 287/296 | 96.96% | 126 | 67 | 13613429 | 0/0 |
| 96000 | learned-rank | 294/296 | 99.32% | 167 | 19 | 11336371 | 0/0 |
| 96000 | cached-cg | 296/296 | 100.00% | 181 | 3 | 4377660 | 184/193 |
| 96000 | cached-learned | 294/296 | 99.32% | 167 | 19 | 8381881 | 182/191 |

All 5,760 bounded arm-case evaluations had zero unsafe permits and zero false definitive NOs. At 32k, learned rank improves on static heuristic by four permits, but loses 25 permits to dynamic constraint generation and spends more metered work. Cached dynamic generation retains 294/296 safe permits with 184/192 cache hits; compared with uncached constraint generation, it cuts total metered work by 29.20%. At 96k the cached symbolic arm permits 296/296 safe cases and definitively rejects 181/184 unsafe cases. The remaining three unsafe cases are UNKNOWN and must fail closed or be escalated. Static learned rankings miss two safe cases at 96k. The strong symbolic baseline is the useful successor to CDE-06's edge-ranking experiment.

For identical 296 successful oracle queries, full simplex plus exact dual extraction costs 5437724 metered units; independent sparse dual checking costs 37055. Aggregate discovery/verification work ratio 146.75x. This is a same-query implementation-specific arithmetic proxy, excluding envelope construction and the primal witness check from the comparison; it is not a complexity lower bound or a timing measurement. Median/P90 dual support 3/6 rows; certificate 72/108 bytes. Matrix storage, authenticated loader, query metadata and cache overhead remain separate. The strong dynamic solver can reduce discovery work relative to the full simplex reference; the ratio is not against that optimized solver.

## 4. Binary integrity and negative controls

Header 36 bytes, big-endian: magic, world ID, epoch, query ID, signed cap, variable count, support count, unsigned 64-bit common denominator. Each support entry is a 4-byte row ID and 8-byte positive numerator. IDs must be strictly increasing; no zero denominator, zero multiplier, duplicate or out-of-range row; exact length enforced. Trusted caller supplies expected objective and context, so the arithmetic is recomputed for those values, not a candidate's preferred objective. The identifier mapping and context immutability are assumptions; there is no cryptographic authentication. A deployed gate needs a binding authenticated context/objective commitment and atomic version checks. Reuse is re-verification against current trusted rows and b.

4324 generated malformed/stale/unsafe-bound controls rejected. The hand-derived fixtures certify optima 10/3 (two fractional mixed inequalities), 5/2 (signed cancellation on a zero-objective column), and 1 (signed objective). All fixture coverage-deletion, empty-proof, unsafe-cap, stronger-objective and budget-exhaustion checks passed. A 64-bit maximum denominator and numerator sum 61489146912365172050 (>2^64-1) pass exact BigInt arithmetic. Negative multiplier encoding is rejected and a zero objective legitimately permits an empty support certificate. These fixtures directly test column coverage rather than only header binding.

## 5. Reproducibility, limits and next work

Run `node research/cde-07/audit.mjs`. results.json contains all deterministic seed tuples, learned weights, per-world results, exact fixture results and twelve sample binary envelopes with corresponding primal/dual witnesses. No external dependencies, GPU, or live deployment. Same-runtime remote replay required; floating basis discovery and training may vary slightly across JS engines, but an accepted witness is checked exactly.

CDE-07 is a standalone LP proof language experiment, not a port of Sheridan's PA checker. The earlier Barasz/Christiano/Yudkowsky and Critch cross-references remain the conceptual motivation for proof-backed cooperation and authorization. No new bibliographic claims. The environment check found Node v22.16.0, no lean/lake, and shell git ls-remote failed with Could not resolve host: github.com. Connector Git writes and reads available.

Next: make the strong symbolic baseline a warm-start incremental constraint generator with verified bound reuse, retaining exact sparse certificates; test true CPU latency including checker and cache memory before claiming a performance improvement. For a more direct CDEBot bridge, qualify the pinned Lean toolchain and implement a verified certificate interpretation/erasure interface translating checked linear bounds into a formal proof of the precise authorization goal. Do not claim the current binary certificate is an upstream PA certificate. 
