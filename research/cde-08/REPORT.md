# CDE-08: warm-started constraint generation and sparse-certificate interpretation

Base CDE-07 f0e89b7463918e15918260caeefaecd294aa9b80; tested source commit b7f91ce746d16f9c01c71abdc5756763d64d7e98; upstream CDEBot pin 10d28d81e67c5d8907b804326211042880934c62. Status: PASS for finite computational checks. The low-memory symbolic cache is the preferred default for the tested family; cross-revision warm starts close the last unresolved cases at the larger work budget. Fresh Lean replay and actual upstream PA certificate erasure remain open. No upstream files changed. Root, research/, and target AGENTS.md were checked and absent.

## 1. Exact evidence contract and warm-start mechanics

Reuse all 480 exactly qualified CDE-07 query/version cases, with the same fixed graph of integer inequalities A x <= b, x >= 0, fixed objective per query, and right-hand-side-only revisions. All singleton upper bounds are present. Every tested context is feasible and bounded. Full floating simplex is used only to propose an active basis; exact rational primal and dual certificates establish each reference optimum. Every YES has an independently checked sparse nonnegative rational dual, every NO has a feasible exact rational primal witness violating the cap. Exhaustion/error yields UNKNOWN. Nothing in the model concerns live authorization or deployment.

Dictionary convention: for each basic variable, its value equals rhs minus the row coefficients times the nonbasic vector. Slack coordinates have stable IDs n+i (global row ID i). At an optimal relaxation, its reduced costs are dual feasible. Add an omitted row with its own basic slack, substituting the current basic primal coordinates into the row. This preserves reduced costs but can introduce a negative slack RHS. Use dual simplex to restore primal feasibility: choose a negative-RHS row, then a negative coefficient with minimum nonnegative reduced-cost ratio; stable variable IDs break ties. In exact arithmetic this preserves dual feasibility under the usual pivot assumptions; floating errors remain untrusted and all definitive decisions require independent exact checks. Initial zero-basis solves still use primal simplex.

For a revision of b_i by Δ_i, if the associated slack is basic, its own RHS shifts by Δ_i. If it is nonbasic, substitute old slack = new slack - Δ_i, shifting every dictionary RHS (including the objective) by its slack-column coefficient times Δ_i. The matrix and objective must be unchanged. Clone the previously retained dictionary before cross-version mutation. A partially updated dictionary on a capped or invalid solve is discarded, leaving the original saved basis if any. Reusing a dictionary is only a discovery optimization. Each proof is reconstructed exactly for the current trusted context, so an incorrect warm basis cannot authorize without a valid proof.

A previously valid dual remains dual-feasible when only b changes; its current upper bound changes by λᵀΔ. Rechecking the current cap permits reuse. A previously valid primal counterexample may cease to satisfy the new rows; it must be rechecked against all rows and current cap. Old serialized envelopes are rejected under a new version. No cryptographic authenticity, crash consistency or atomic context loading is implemented; trusted IDs, expected query and immutable context are assumptions.

## 2. Comparative contract

Same budgets (32k and 96k units) and six-row addition chunk as CDE-07. Use the same deterministic checker-inclusive work proxy (charges specified setup, pivot and scan operations, exact extraction, wire construction, proof verification, cache reads, plus copying/revising saved dictionaries). It is not a wall-clock benchmark, and does not fully price allocation, JS objects, cache writes, BigInt bit lengths or memory locality. The expanded proof interpretation audit in section 4 is post-run validation outside the online budget; it is not charged to one arm selectively. No learning or new held-out tuning. The six arms are:

* Cold CG: rebuild primal simplex from the zero dictionary for every new relaxation.
* Cached CG: same with a prior successful dual cache, reproducing CDE-07.
* Cached both CG: retain and recheck one previous exact YES or NO witness per query.
* Warm CG: dual-simplex continuation as constraints are added within a query; discard state between versions.
* Warm revision: retain each query's final dictionary across RHS revisions; use no decision-witness shortcut.
* Cached warm: retain the dictionary and previous exact decision witness, trying the witness first.

Every search begins with the cheap singleton box proof unless an eligible cached decision is revalidated first. All arms use the same violation-driven row selection and exact proof language. Retained-cache payload estimates count only objects actually reused: raw float64 dictionary entries, 32-bit index arrays and RHS snapshot entries, epoch, sparse witness numerator/denominator estimates, and query IDs. Actual process memory is greater; these are estimated serialized payloads, not peak RSS. Warm-cg has transient dictionary storage but zero retained cross-query cache.

## 3. Results

480/480 exactly qualified reference cases: 296 safe, 184 unsafe. 253 changed RHS entries, 19 decision changes. All 5,760 solver-case outcomes have zero unsafe permits and zero false definitive NO.

| Budget | Arm | YES | NO | UNKNOWN | Work | Retained-cache peak bytes |
|---:|---|---:|---:|---:|---:|---:|
| 32000 | cold-cg | 294 | 165 | 21 | 5488612 | 0 |
| 32000 | cached-cg | 294 | 165 | 21 | 3885868 | 948 |
| 32000 | cached-both-cg | 294 | 167 | 19 | 2909385 | 1608 |
| 32000 | warm-cg | 290 | 166 | 24 | 5876019 | 0 |
| 32000 | warm-revision | 291 | 171 | 18 | 3547571 | 204760 |
| 32000 | cached-warm | 291 | 171 | 18 | 2832002 | 206000 |
| 96000 | cold-cg | 296 | 181 | 3 | 5980004 | 0 |
| 96000 | cached-cg | 296 | 181 | 3 | 4377660 | 948 |
| 96000 | cached-both-cg | 296 | 181 | 3 | 3285826 | 1608 |
| 96000 | warm-cg | 296 | 183 | 1 | 6404495 | 0 |
| 96000 | warm-revision | 296 | 184 | 0 | 3572495 | 251880 |
| 96000 | cached-warm | 296 | 184 | 0 | 2791429 | 253696 |

At 32k, cold cached-both preserves 294/296 safe permits with 46.99% less work than cold CG. Cached warm loses three safe permits relative to cached-both CG and saves only 2.66% additional work; the larger dictionary cache is not justified by those availability results. Warm CG within a query alone is a negative result at both budgets: more total metered work than cold CG. In this implementation, different optimal bases may change which violated constraints are selected, and exact extraction and verification costs can offset pivot savings.

At 96k, both warm-revision arms classify all 480 cases. Cached warm uses 53.32% less aggregate work than cold CG, and 15.05% less than cached-both CG. The latter leaves 3 unsafe cases UNKNOWN but preserves all safe permits. Cached warm records 184 dual hits, 89 primal hits and 1608 dual repair pivots. Peak retained raw payload 253696 bytes vs 1608 bytes for witness-only cache. Compare at equal cap, not equal total storage. The complete warm result is a finite benchmark achievement, not a general termination/efficiency theorem.

## 4. Certificate interpretation and replay

A sparse wire proof contains D>0 and positive row numerators p_i, with integer Aᵀp >= Dc, bᵀp <= D cap. Compile its supported rows into a finite, explicit derivation. The trusted premises are each source row a_iᵀx <= b_i and each nonnegativity premise -x_j <= 0. Rules:

* Load a trusted row or nonnegativity premise; use 0<=0 for the empty proof.
* Multiply a prior inequality by a positive integer.
* Add two prior inequalities.
* Weaken a right-hand side to a greater value.

After combining supported rows, the integer coefficient vector may exceed Dc coordinatewise. For every excess t_j >= 0, add t_j times the nonnegativity premise -x_j <= 0. This yields exactly Dc on the left and the original summed bound on the right. Weaken that right-hand side to D cap. An independent verifier parses the transcript, checks each backward reference and rule, and checks that the final coefficients and RHS match the trusted scaled goal exactly. Divide the resulting valid inequality by positive D to establish cᵀx <= cap. The arithmetic uses BigInt, including signed coefficients. The checker uses dense vectors and trusted rows independently of the sparse binary verifier and floating search. It checks the proof's expected world, epoch, query ID, full objective and cap; context identity and trusted input loading remain assumptions.

The mathematical erasure into ordinary rational inequalities follows by induction on derivations: nonnegativity and row premises hold by assumption, scaling by nonnegative values and addition preserve validity, and RHS weakening preserves validity by transitivity. The candidate Lean file LinearDerivation.lean specifies this proof calculus and positive-denominator cancellation. It does not prove the JS binary parser or interpreter implementation, and it is not a translation into Sheridan's concrete PA payload/quotation checker. A verified PA erasure bridge would still need integer/rational encoding, arithmetic lemma compilation and a checked correspondence between the precise authorization goal and a closed PA formula.

The audit attempts interpretation on every exact oracle envelope (including unsafe ones) and every accepted bounded-arm envelope. 3826 accepted derivations replayed exactly; 184 oracle envelopes with insufficient cap were refused by compilation. Aggregate 85144 primitive derivation nodes, max 49, with 15501 explicit nonnegativity corrections. Expanded ASCII JSON totals 1785495 bytes vs 302808 bytes for the corresponding compact envelopes (5.90x); this is a deliberate audit representation, not a compressed proof format. 4711 malformed transcript rejection controls include stale binding, changed objective, bad indices, negative scaling, forward references, invalid weakening and changed root/length. 4324 inherited wire controls also pass. The same 3 hand-derived signed and wide-arithmetic fixtures from CDE-07 pass. Sample derivations and binary proofs are in results.json.

## 5. Reproduction and follow-on

Run node research/cde-08/audit.mjs. The deterministic results include per-world outcomes, cache metrics, fixtures, transcript/negative-control counts and sample proofs. No external packages, GPU, or live effects. Actual independent Lean kernel qualification is blocked in this environment: no lean/lake/elan on PATH, shell GitHub DNS fails (Could not resolve host: github.com); connector writes work. Upstream CI status from CDE-01 is prior evidence only. No new external bibliographic claims.

Recommended next: bound the retained dictionary memory (LRU or active-basis-only reconstruction) and compare against the 1.6 kB witness-only cache at fixed memory and total work. Measure CPU latency/RSS on an actual connected host. Separately qualify the proof calculus in pinned Lean 4.36.0 and build a narrowly scoped PA arithmetic compiler; retain UNKNOWN for unsupported formulas and actual checker failures. 
