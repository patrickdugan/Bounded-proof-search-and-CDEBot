# CDE-06: sparse difference-bound witnesses and bounded learned proof search

Base CDE-05 b74b91ae6bfd73f070f1ca1830602598c065e336; source commit 68af6b6c2f78a96345e5e968d63cb6002c2ce818; upstream CDEBot pin 10d28d81e67c5d8907b804326211042880934c62. Status: PASS for finite synthetic controls, including a positive bounded-search signal and certificate-checking asymmetry. No fresh Lean kernel replay or actual PA checker integration. Root/research/target AGENTS.md absent. No upstream files modified.

## 1. Scope and theorem

CDE-05's symbolic dominance result concerns the same local containment evidence and closure family. Here change the representation/evidence contract to a factored system of integer difference constraints, in which verifying a proposed implication need not compute full belief or shortest distances. This is the classical difference-bound/shortest-path construction applied to a safety gate; no novelty claim for the graph theorem.

A trusted context contains a strongly connected finite directed graph. An edge u->v with integer weight w means z_v-z_u <= w. All weights in the experiment are positive; the zero vector is feasible. At a given version, the latent current vector is x_i=z_i+d_i, where d lies in a product of independently attainable trusted intervals [lo_i,hi_i]. These offsets can describe accumulated bounded additive effects on a fixed latent base. A request asks whether x_t-x_s+delta <= cap for every compatible state (s != t; delta is the proposed known change in this difference). No real accounts, transfers, or permissions are involved.

For any path P from s to t, summing the edge inequalities cancels intermediate coordinates. Therefore

    x_t - x_s + delta <= sum(P weights) + hi_t - lo_s + delta.

If this quantity is <= cap, the path is a sound authorization certificate. If the trusted graph is fixed and additive effects lie in independently guaranteed intervals, propagating those intervals by addition preserves the contract by induction; re-evaluation of the offset term yields a sound updated bound. A changed graph is a new trusted context, not a statement that old constraints remain true. Reusing an old path requires checking its current weights and current offsets.

In this test family the bound is exact:

    sup(x_t-x_s+delta) = dist_G(s,t) + hi_t - lo_s + delta.

The upper bound is the shortest-path case of telescoping. For the lower bound choose z_v=dist_G(s,v). Since the graph is strongly connected, all distances are finite; the triangle inequality along each edge establishes feasibility. z_s=0 and z_t=dist_G(s,t). Independently take d_t=hi_t and d_s=lo_s, possible because s!=t and offsets form a product. This attains the upper bound. If offsets are correlated, the formula remains an upper bound but need not be tight. If additional latent constraints hold, the same witness need not be feasible. For a non-satisfiable or negative-cycle context the experiment's assumptions fail; a production loader must qualify inputs and fail closed.

A simple path suffices here because weights are positive; its length L is at most n-1. A certificate checks endpoints, continuity, edge IDs, version/query binding, absence of repeated vertices, and the telescoped bound. It takes O(L) graph-edge reads, and O(L) auxiliary visited-set storage in the present implementation; the trusted graph itself is already loaded. This is an upper bound for verification, not a universal search lower bound. A strong symbolic solver can discover paths efficiently in favorable graphs. Authentication of graph updates and trusted effect intervals, atomicity of the request gate, and stale-context prevention must be supplied by a separate implementation.

PathBound.lean contains candidate standalone integer telescoping, request bound and conditional attainment theorems. It does not prove shortest-path existence, graph loading, interval semantics or binary checker implementation. No fresh kernel verification is claimed.

## 2. Registered computational contract

Graph families: bidirectional weighted grids with uniform random weights, directional low-cost corridors, expensive boundaries, and unseen long-range shortcut topology. Every edge weight is at least Manhattan displacement, so Manhattan distance is an admissible consistent A* heuristic in all tested worlds. Six small training worlds (side lengths 8..11, three families); eight held-out worlds (side lengths 18..36, all four families). No held-out tuning. Public graph descriptors are visible; there is no oracle distance at inference.

The linear 8-feature next-edge scorer is trained by softmax cross-entropy on all optimal-next-edge labels obtained by reverse shortest-path calculations in training worlds, using sixteen epochs of SGD. 8540 training examples, loss 0.894437 -> 0.879615. Three feature coordinates are constant across a given state's candidate edges, so their gradient cancels and their learned weights remain numerically zero. This is a deliberately small learned ranking model, not a neural recurrent model, transformer, or PA proof search. Its allocated parameters cost 64 bytes in float64. Training work is offline and excluded from online edge counts, but training data and weights regenerate from seeds.

Each held-out world has 30 fixed query pairs, evaluated across three trusted versions. Caps are generated from epoch-zero exact bounds with a fixed mixture of positive and negative slack; this deliberately emphasizes near-threshold decisions and does not represent production frequencies. Only cap, endpoints, request delta and trusted context go to the solver. Between versions a seeded subset of edge bounds changes and offset intervals accumulate. The model permits graph evidence replacement; independent per-version feasibility is assumed and also witnessed. The oracle runs full Dijkstra and verifies the attaining potential on every edge of every query, separately from A*; all reference labels match exact A*.

Search arms:
- exact threshold-pruned A*, with no search cap;
- bounded A*, 256 adjacency-edge reads;
- geometric greedy rollout for up to 64 adjacency-edge reads, then A* with the remaining budget if needed;
- same hybrid with learned next-edge score;
- one previous accepted path per query, revalidated against current version, then bounded A* on miss;
- same cache with learned hybrid fallback.

Search budget excludes checker edge reads, heap work and feature evaluation. All are counted separately; the learned arm incurs extra feature/dot-product work, so edge counts do not establish wall-clock speed. Failed greedy proposals cannot produce NO; exhausted A* budget returns UNKNOWN. A definitive NO from complete threshold-pruned A* agrees with the exact feasibility oracle. Safe offers missed by a bounded arm are false denials/abstentions. All accepted paths must independently pass the binary checker; no learned prediction grants authority.

The online cache holds at most one previous successful path per query and discards it on refusal. For reuse it constructs a new envelope binding the same candidate edge list to the current version and verifies it under current weights and offsets; merely changing a version number does not suffice. The old envelope always fails the version check. This cache is a trusted optimization, not an authentication protocol.

## 3. Results

720 held-out query/version cases, 427 safe and 293 unsafe under exact product-interval semantics. 2238840 independent edge-inequality checks for attaining potentials. 3324 edge-weight changes across revisions, 45 changed exact decisions (39 safe to unsafe, 6 unsafe to safe).

| Arm | Safe permits | Availability | Definitive NO | UNKNOWN | Search edge reads | Certificate edge reads | Rank scores | Cache hits/trials |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| exact-astar | 427/427 | 100.00% | 293 | 0 | 445696 | 5769 | 0 | 0/0 |
| bounded-astar | 142/427 | 33.26% | 127 | 451 | 146709 | 899 | 0 | 0/0 |
| geometric-hybrid | 127/427 | 29.74% | 112 | 481 | 151349 | 751 | 19673 | 0/0 |
| learned-hybrid | 163/427 | 38.17% | 114 | 443 | 139060 | 1153 | 19528 | 0/0 |
| cached-astar | 146/427 | 34.19% | 127 | 447 | 135854 | 1034 | 0 | 87/99 |
| cached-learned | 168/427 | 39.34% | 114 | 438 | 130381 | 1312 | 17420 | 103/117 |

Zero unsafe verified permits in all arms. Relative to bounded A*, learned hybrid adds 21 safe permits (4.92 percentage points) and cached learned adds 26. Both miss most safe offers, and gains are uneven by world (see byWorld). Geometric hybrid is a negative control and underperforms bounded A*. The model's improvement concerns a fixed search-edge budget, not a fixed total operation/time budget. Learned scores require eight weighted products per scored edge, feature extraction, and the remaining heap operations; no timing/energy superiority is claimed. Cache-only baseline controls for reusing witnesses independently of learning.

For successful exact-A* queries, certificate verification reads 5769 path edges versus 275954 search edges, a 47.83x ratio of aggregate edge reads. This compares identical successful queries, with no success-set selection between arms. Exact A* uses threshold pruning and an admissible heuristic; the ratio does not compare against all conceivable exact solvers. Full-distance oracle edge work (2238840) is diagnostic only. A certificate contains a 36-byte header and 4 bytes per path edge. Exact-A* median 80 bytes, P90 140 bytes. Cached learned median 60 bytes, P90 84 bytes. Context payload estimates include 12 bytes per edge and 8 bytes per vertex offset pair, excluding adjacency indexes, program, authentication, persistence, and JS object overhead. A cache's total storage also includes per-query keys and path lengths; do not claim total memory reduction from witness size alone.

## 4. Certificate integrity and reproducibility

The binary envelope has nine big-endian 32-bit words: magic, world identifier, epoch, query ID, source, target, signed cap, signed request delta, path length. Path edge IDs are 32-bit unsigned. The independent checker validates exact length, nonempty simple path, current edge continuity, and integer sum. It uses the expected trusted query and trusted context rather than the candidate's values. For all accepted exact baseline paths mutate the world/version/query/source/target/cap/delta/magic, truncate/append bytes, alter count, edge ID, or continuity, and tighten to an actually unsafe cap. Test genuinely old envelopes at later revisions. 6278 rejection controls pass. There is no cryptographic authenticity or hash binding to untrusted context: world IDs and epochs are meaningful only inside the trusted loader. For a production protocol bind an authenticated context commitment and enforce atomic version comparison at commit.

Run node research/cde-06/audit.mjs. results.json holds all seeds, learned weights, reference and per-world metrics, and eight sample binary proof envelopes. The entire experiment is deterministic in the same JS runtime. No dependencies, GPU, or live systems. Prior CDE reports contain Barasz/Christiano/Yudkowsky, Critch, and Sheridan context; no new external bibliographic assertions. Actual full CDEBot PA verifier/registry materialization and fresh Lean replay remain outstanding.

## 5. Next decision

Test a stronger exact symbolic baseline using reverse-distance reuse for repeated targets, bidirectional search, and incremental distance repair across revisions. Register checker-inclusive budgets and measure end-to-end time including model scoring, validation and cache management on a real CPU host. Extend evidence beyond difference inequalities only if sparse independently checkable dual certificates remain cheap (e.g., nonnegative combinations of authenticated linear inequalities), with fail-closed handling of unsupported inputs. For TraceFixer, prioritize a small trusted witness checker over placing the learner on the authorization path. Continue independent Lean qualification on a host with the pinned toolchain.
