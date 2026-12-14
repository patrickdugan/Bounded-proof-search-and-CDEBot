# CDE-09: memory-budgeted incremental proof search

Base CDE-08 af598f12a4c5c6ac391e3584227270d15ba210bb; tested source commit 1d30e5c61fbc108eb2ca2a3a3025fe56a9b57a0c; upstream Sheridan pin 10d28d81e67c5d8907b804326211042880934c62. Status: PASS on the repeated finite reference family, including all-case resolution with a packed active-basis cache at the 96k budget. The study does not establish general LP termination or production memory/latency guarantees. Root, research/, and target AGENTS.md were checked and absent. No upstream files changed.

## 1. Structural basis descriptor

Retain a previous optimal relaxation's basic primal column set C, nonbasic slack row set R (the active constraints in the dictionary sense), and optionally all additional selected row IDs. Degenerate basic variables or nonbasic slack variables can have zero value; these are basis identifiers, not a claim that only these rows are geometrically tight. The square H = A[R,C] is invertible for a valid simplex basis. Other primal coordinates and the slacks for R form the n nonbasic coordinates y.

At the next RHS revision, solve the small system

    H [D_B | r_B] = [A[R,complement(C)] | I_R | b_R].

With consistent column ordering, x_C = r_B - D_B y. For a retained row i outside R, substitute x_C into its slack definition. Its RHS is b_i - A[i,C] r_B, and its nonbasic coefficient vector is the original coefficient vector (zero in the nonbasic slack slots) minus A[i,C] D_B. The objective RHS is c_C^T r_B, and its dictionary coefficients are c_C^T D_B minus the objective coefficients of the nonbasic primal coordinates. These identities establish that reconstruction has the same dictionary semantics as the original equations; their validity does not depend on primal feasibility of the new RHS. Reduced costs depend on A, c and the basis, not b. Under the fixed A,c contract the old optimum basis is dual feasible, so dual-simplex repair can restore primal feasibility. Float reconstruction is an untrusted proposal. Every permit and definitive rejection still requires an independent exact BigInt witness. Singular or failed numerical reconstruction falls back to fresh discovery when the budget allows; failures and capped search otherwise yield UNKNOWN.

A descriptor can retain only C and R plus the mandatory singleton bounds, dropping all other selected rows. For the old optimal basis, removed rows had basic slacks, so neither the active submatrix nor the objective reduced costs changes. The new relaxation can be weaker; it need not share the full problem's optimum after RHS changes. A certified upper bound from a relaxation is still valid for the original feasible set. Any primal counterexample must satisfy every original row. Add omitted violated rows as required. Never infer definitive NO from an infeasible relaxation witness. Exact oracle comparisons and separate algebraic checks test this contract.

The packed descriptor is a real Uint8Array: 16-byte big-endian header (world ID, query ID, variable count, basis rank, optional row count, mode), followed by sorted uint16 column IDs, active row IDs and optional selected row IDs. Active-only descriptor costs 16+4k bytes at basis rank k; full selected-row mode costs 16+4k+2l bytes for l optional rows. Mandatory singleton row IDs are implicit. The cache adds a four-byte logical query ID charge. IDs and dimensions must fit their fields; malformed descriptors fail validation. This is a trusted internal cache, not an authenticated transport protocol. It deliberately omits epoch because reconstruction uses current b and assumes fixed immutable A,c and stable world/query identity. Changes to A,c or untrusted context loading require separate identity binding and invalidation.

## 2. Registered comparisons and resource contract

Replays all CDE-07/08 480 query/version cases from the identical eight worlds and cap schedule. They are held out relative to earlier learned ranker training, but reused for CDE-09 engineering; new algorithms were designed after observing CDE-08 results. These are development comparisons, not a fresh confirmatory benchmark. All references use exact matching primal and dual rational objective values. Same 32,000 and 96,000 checker-inclusive metered work caps and six-row constraint generation chunk.

Compare cold constraint generation, previous exact primal/dual witness cache, dictionary continuation with LRU retained payload limits, full selected-row packed descriptor, active-only descriptor, and adaptive compact variants. Adaptive compact starts with cold constraint generation when no cached basis is successfully reconstructed; it retains structural IDs from that solve, and uses dual-simplex continuation when an old basis is available. This addresses the negative within-query warm result in CDE-08. Nonadaptive warm arms start warm continuation even on cache miss. No learned model is trained or used.

Reserve 2,048 bytes for witness entries in every caching arm; remaining declared payload cap is a separate LRU basis budget. Limits are per world/solver, not process-wide across simultaneous evaluation arms. Full dictionary estimates count float64 coefficients and RHS snapshot, basis and row IDs, epoch and query key. Witness accounting uses 16 bytes for key/count/denominator and 12 bytes per numerator/index pair, only retaining values fitting the assumed uint64 payload. Packed descriptors count actual byte lengths. Cache lookups touch LRU; replacing a record evicts older records if needed, and an individually oversized entry is skipped. All 12480 arm-case post-update retained payload cap checks passed. Witness and basis budgets do not borrow from one another. Cache peaks do not include transient solver dictionaries, old/new copy overlap, trusted matrix/context, reference and audit objects, actual Map/object overhead, allocation, program text or process RSS. Witness and full dictionary payloads are modeled serialized sizes, not allocated physical memory.

The meter charges reconstruction setup/elimination, decoding, packing, dictionary copying and revision repair in addition to inherited solver and exact checker work. Cache packing may be skipped if the remaining work cap cannot pay for it; a valid current authorization is unaffected by optional retention. LRU bookkeeping, some cache writes, allocation and BigInt bit lengths are not fully priced, and no actual CPU latency comparison is claimed. Expanded proof and reconstruction audits run outside the online work caps and apply uniformly. Every UNKNOWN means fail closed or escalate.

## 3. Results

Exact reference: 480/480, 296 safe, 184 unsafe, 253 RHS changes and 19 exact decision changes.

| Budget | Arm | YES | NO | UNKNOWN | Metered work | Peak retained payload (bytes) | Basis reuse |
|---:|---|---:|---:|---:|---:|---:|---:|
| 32000 | cold-cg | 294 | 165 | 21 | 5488612 | 0 | 0 |
| 32000 | witness-2k | 294 | 167 | 19 | 2909385 | 1688 | 0 |
| 32000 | dictionary-4k | 290 | 168 | 22 | 3140552 | 1868 | 0 |
| 32000 | dictionary-16k | 290 | 168 | 22 | 3124199 | 15884 | 1 |
| 32000 | dictionary-64k | 290 | 169 | 21 | 2961855 | 64516 | 19 |
| 32000 | descriptor-4k | 291 | 170 | 19 | 2921619 | 3366 | 39 |
| 32000 | descriptor-8k | 291 | 170 | 19 | 2921619 | 3366 | 39 |
| 32000 | active-4k | 291 | 170 | 19 | 2905446 | 2900 | 39 |
| 32000 | active-8k | 291 | 170 | 19 | 2905446 | 2900 | 39 |
| 32000 | adaptive-full-4k | 295 | 168 | 17 | 2699283 | 3098 | 35 |
| 32000 | adaptive-active-3k | 295 | 168 | 17 | 2698072 | 2640 | 35 |
| 32000 | adaptive-active-4k | 295 | 168 | 17 | 2698072 | 2640 | 35 |
| 32000 | dictionary-unlimited | 291 | 171 | 18 | 2832002 | 206136 | 39 |
| 96000 | cold-cg | 296 | 181 | 3 | 5980004 | 0 | 0 |
| 96000 | witness-2k | 296 | 181 | 3 | 3285826 | 1688 | 0 |
| 96000 | dictionary-4k | 296 | 183 | 1 | 3526158 | 2048 | 0 |
| 96000 | dictionary-16k | 296 | 183 | 1 | 3526158 | 16068 | 0 |
| 96000 | dictionary-64k | 296 | 183 | 1 | 3329623 | 64740 | 17 |
| 96000 | descriptor-4k | 296 | 184 | 0 | 2940490 | 3590 | 48 |
| 96000 | descriptor-8k | 296 | 184 | 0 | 2940490 | 3590 | 48 |
| 96000 | active-4k | 296 | 184 | 0 | 2943346 | 3132 | 48 |
| 96000 | active-8k | 296 | 184 | 0 | 2943346 | 3132 | 48 |
| 96000 | adaptive-full-4k | 296 | 181 | 3 | 2848497 | 3098 | 42 |
| 96000 | adaptive-active-3k | 296 | 181 | 3 | 2849481 | 2640 | 42 |
| 96000 | adaptive-active-4k | 296 | 181 | 3 | 2849481 | 2640 | 42 |
| 96000 | dictionary-unlimited | 296 | 184 | 0 | 2793723 | 253856 | 48 |

At 96k, active-4k and full-descriptor-4k both classify 480/480. Active-4k retains 3132 bytes versus 253856 bytes for the unlimited dictionary arm: 81.05x smaller peak retained payload, at 5.36% more metered work. It uses 50.78% less work than cold CG and 10.42% less than witness-only CG, while resolving the latter's three UNKNOWNs. Full descriptor needs 3590 bytes and is marginally cheaper in counted work. Dictionary LRU with 64 KiB still leaves one case UNKNOWN. Descriptor-8k and active-8k have identical results to their 4k variants: no extra capacity was needed.

At 32k, adaptive-active-3k resolves 463/480, permits 295/296 safe cases (one more than witness-only), certifies 168/184 unsafe cases and reduces work by 7.26% versus witness-only. Peak retained payload 2640 bytes; the 4k adaptive-active arm is identical. At 96k this adaptive policy leaves three unsafe cases UNKNOWN, so using always-warm compact continuation is preferable when completeness on this family is the objective. A comparison at equal work cap is not a comparison at equal actual CPU cost. No statistical generalization claim is made.

## 4. Independent reconstruction and certificate qualification

For every exact reference case, reconstruct both full-selected and active-only descriptors from its certified optimum basis. For each reconstructed dictionary evaluate every original retained slack equation and the objective equation at three deterministic nonbasic assignments (including nonzero, potentially infeasible assignments). Independently solve and extract exact primal/dual witnesses for the reconstructed dictionary; require feasibility and exact agreement with the original optimum. For both descriptor modes also reconstruct the prior version's basis at each later RHS version; test algebra before repair, then repair and require a valid dual upper bound on the full optimum. When the repaired primal satisfies all original rows, require exact agreement of both witnesses with the full optimum. Otherwise the active-only relaxation is weaker and no definitive NO follows. Full selected-row descriptors in this test retain the full oracle's rows and therefore must match after repair.

Results: 960 current-basis reconstructions, 960 exact pairs, 640 prior-basis reconstructions, 590 repaired matching full-problem pairs. The remaining 50 repaired active-only relaxations did not have a fully feasible primal; their checked upper bounds remained valid. 106800 finite coordinate checks, 438783 slack equations and 4800 objective equations passed at numerical tolerance 1e-7 relative to max(1, magnitudes). Algebraic sampling is not exhaustive symbolic verification. 9570 malformed descriptor controls reject wrong world/query/dimension/mode, oversized rank, truncation, trailing bytes, out-of-range IDs and duplicate columns.

Every accepted binary proof, including the reference cases, passes the separate CDE-08 derivation interpreter: 7942 accepted derivations, 184 insufficient oracle envelopes rejected. 4324 binary and 4711 transcript rejection controls passed. All 12480 solver outcomes have zero unsafe permits and zero false definitive NOs. These checks use the declared synthetic world semantics and do not establish safety under unmodeled effects, malicious context loaders or real concurrent execution.

## 5. Reproduction and next step

Run node research/cde-09/audit.mjs. results.json includes the fixed seed family, per-world arms, memory/eviction/reconstruction metrics, exact fixtures, proof envelopes and packed basis samples. Exact same-runtime remote replay is required. Floating discovery can vary across engines; the accepted final witness is checked exactly. Node is available locally (v22.16.0); fresh environment check found no Lean/lake/elan and shell git ls-remote fails DNS resolution to github.com. The experiment ran in the connector JS runtime; it was not a native-Node CPU latency or RSS measurement. Upstream files are unchanged, and no fresh Lean kernel or actual Sheridan PA checker qualification is claimed.

For a confirmatory follow-up, freeze two profiles before a new seed family: adaptive active-3k at the smaller budget, always-warm active-4k at the larger budget, with witness-only and unlimited dictionary controls. Stress changing objectives/matrices, invalidation and authenticated checkpoint identity under explicit fail-closed semantics. Measure process latency and memory on a network-enabled host, including transient working state. The separate CDEBot bridge still needs actual PA certificate generation and checked erasure; the existing linear calculus is a distinct witness language.
