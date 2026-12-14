# CDE-10: fresh-profile confirmation and authenticated structural revision stress

Base CDE-09 d703eda61cd3a64f1e1c673d3faa16edeb74f15a. Frozen protocol/source commit 56c926609b6cf217988941bdd418a2f463d14abb; pre-execution world-signature correction beae71650f22b12912ce9b3ecb5fb401709fde44; outcome commit 79e89f11f6c3034f1618bd71993241dda5ea35b2. The Sheridan upstream pin remains 10d28d81e67c5d8907b804326211042880934c62. Status: finite integrity and exact-witness checks PASS; fresh-family completeness target NOT REPRODUCED. The source and protocol were committed before execution, with the argument-binding correction made before observing outcomes. No upstream files changed. Root, research/, and target AGENTS.md checked and absent.

## 1. Frozen profiles and suites

The two primary profiles are the CDE-09 adaptive active-3k at a 32,000-unit budget and always-warm active-4k at a 96,000-unit budget. We freeze both and evaluate them at both budgets, plus cold CG, 2 KiB primal/dual witness cache, unlimited dictionary and two strict structural-invalidation controls. The fresh RHS suite has eight new seeds and 20 fixed near-threshold objectives over three RHS versions (480 cases). The structural stress suite has four different new seeds and 20 queries over five versions (400 cases). It changes non-box coefficients at versions 2 and 4, selected objective coordinates at versions 3 and 4, and RHS values throughout. The caps remain fixed from the initial exact optimum. Variable nonnegativity, mandatory singleton upper bounds and positive RHS are preserved, hence the origin is feasible and the feasible region bounded. These are synthetic worlds, not operational authorization.

The work cap and six-row chunk rule are inherited from CDE-09. The cache payload model adds 8 bytes per retained record for matrix/objective generations. Basis and witness limits are separate; estimates include raw witness and basis storage and logical key/identity fields, not runtime overhead or transient solver memory. The meter includes solver, certificate checks and charged cache reconstruction/packing; authentication, post-decision gate rechecks, reference qualification and independent proof/descriptor audits are outside that meter and reported separately. Native CPU latency, RSS and integer bit-complexity costs are not measured.

All 880/880 references qualify by matching exact rational primal/dual values, with 513 safe and 367 unsafe cases. All definitive solver decisions require independently checked current exact witnesses; UNKNOWN is a refusal/escalation. No outcome-based choice of parameters or seeds was made.

## 2. Fresh RHS suite

There are 288 safe and 192 unsafe cases. The strict controls equal their corresponding selective arms on this suite because structural generations do not change.

| Budget | Arm | YES | NO | UNKNOWN | Metered work | Peak retained payload (B) |
|---:|---|---:|---:|---:|---:|---:|
| 32000 | cold-cg | 272 | 160 | 48 | 5716970 | 0 |
| 32000 | witness-2k | 273 | 159 | 48 | 3501661 | 1788 |
| 32000 | adaptive-active-3k | 273 | 161 | 46 | 3351652 | 2760 |
| 32000 | active-4k | 271 | 149 | 60 | 3941906 | 2836 |
| 32000 | dictionary-unlimited | 271 | 149 | 60 | 3883187 | 185832 |
| 32000 | strict-adaptive-3k | 273 | 161 | 46 | 3351652 | 2760 |
| 32000 | strict-active-4k | 271 | 149 | 60 | 3941906 | 2836 |
| 96000 | cold-cg | 285 | 192 | 3 | 7116985 | 0 |
| 96000 | witness-2k | 285 | 192 | 3 | 4001017 | 2040 |
| 96000 | adaptive-active-3k | 285 | 192 | 3 | 3473445 | 3064 |
| 96000 | active-4k | 288 | 184 | 8 | 5077365 | 3316 |
| 96000 | dictionary-unlimited | 288 | 184 | 8 | 4768418 | 248784 |
| 96000 | strict-adaptive-3k | 285 | 192 | 3 | 3473445 | 3064 |
| 96000 | strict-active-4k | 288 | 184 | 8 | 5077365 | 3316 |

The 32k adaptive active-3k profile preserves 273/288 safe permits, matching witness-only. It resolves two additional unsafe cases with 4.28% less metered work and 2760 bytes retained. The CDE-09 improvement of one safe permit did not repeat.

The frozen 96k active-4k profile permits all 288 safe cases. It definitively rejects 184/192 unsafe cases and leaves eight UNKNOWN. The unlimited dictionary arm has the same aggregate decision counts; per-query outcome overlap was not recorded. The compression preserves those aggregate endpoints relative to its warm baseline: peak retained payload 3316 vs 248784 bytes (75.03x smaller), with 6.48% extra metered work. However, the earlier 480/480 resolution result does not generalize to this fresh suite. The witness-only arm resolves 477/480 (285 safe permits and all 192 unsafe rejections); always-warm resolves 472/480 (all 288 safe permits but eight unsafe UNKNOWNs) and costs 26.90% more metered work. At 96k the frozen adaptive profile matches witness-only's decision counts with 13.19% less work, while retaining 3064 bytes. This is a secondary cross-budget observation, not a post-hoc selection of a new winner.

The warm path can favor safe-request availability at the expense of definitive rejections. Different selected relaxations and bases change exact extraction costs; budget exhaustion is common at 32k. These results argue for separate availability and completeness endpoints, and for evaluating an escalation policy on a new seed family rather than declaring the prior warm solver universally superior.

## 3. Structural revisions and witness reuse

There are 225 safe and 175 unsafe cases. Across the total authenticated campaign the loader observes 8 matrix-changing revisions, 103 changed rows and 62 changed query objectives. Cache entries carry the matrix and objective generation. On either change discard the basis: its reduced costs or active submatrix may cease to qualify. Under the selective policy, a prior exact primal or dual witness is an untrusted candidate, and may be reused only if exact verification against the current A, b, c, cap succeeds. A cached dual failing current coordinate coverage is a cache miss, not an UNKNOWN by itself; search may continue within the budget. A cached primal failing current feasibility is likewise a miss. Strict comparison additionally discards witnesses on structural change.

| Budget | Arm | YES | NO | UNKNOWN | Metered work | Peak retained payload (B) |
|---:|---|---:|---:|---:|---:|---:|
| 32000 | cold-cg | 213 | 143 | 44 | 4973561 | 0 |
| 32000 | witness-2k | 214 | 147 | 39 | 3000238 | 1332 |
| 32000 | adaptive-active-3k | 214 | 147 | 39 | 3021209 | 2172 |
| 32000 | active-4k | 213 | 143 | 44 | 3286870 | 2472 |
| 32000 | dictionary-unlimited | 213 | 143 | 44 | 3259242 | 213368 |
| 32000 | strict-adaptive-3k | 214 | 143 | 43 | 4125822 | 2236 |
| 32000 | strict-active-4k | 213 | 143 | 44 | 4267665 | 2692 |
| 96000 | cold-cg | 225 | 174 | 1 | 5962916 | 0 |
| 96000 | witness-2k | 225 | 174 | 1 | 3390416 | 2004 |
| 96000 | adaptive-active-3k | 225 | 174 | 1 | 3275945 | 2808 |
| 96000 | active-4k | 225 | 172 | 3 | 3827983 | 3184 |
| 96000 | dictionary-unlimited | 225 | 172 | 3 | 3774261 | 248080 |
| 96000 | strict-adaptive-3k | 225 | 174 | 1 | 4611179 | 3060 |
| 96000 | strict-active-4k | 225 | 172 | 3 | 5028232 | 3288 |

At 32k the selective adaptive profile revalidates 112/177 changed-context witness attempts, giving 214 YES and 147 NO versus strict 214 YES and 143 NO, with 26.77% less work. Its 107 stale basis entries are discarded. At 96k selective always-warm revalidates 102/172 changed-context witnesses, preserves the strict arm's decision counts, and uses 23.87% less work. It invalidates 127 stale basis entries. The compact always-warm arm permits all 225 safe cases, definitively rejects 172 of 175 unsafe cases and leaves three UNKNOWN. On this structural suite the 96k adaptive and witness-only arms each resolve 399/400. The 32k adaptive profile has the same decision counts as witness-only and costs slightly more work. No across-world dominance is claimed.

## 4. Authenticated snapshot model

The test loader accepts a canonical ASCII JSON snapshot binding world, monotonically increasing epoch, dimension and kind, matrix generation, all sparse rows, RHS vector, and full query catalog (IDs, objective generations, objective coefficients, caps). It verifies HMAC-SHA256 before parsing, enforces sorted unique coefficient IDs, positive RHS, singleton bounds, query identity, and checks that structural generation changes agree with actual matrix and objective changes. It deep-freezes the installed context and rejects replay, out-of-order versions, same-epoch equivocation, wrong world and malformed signed snapshots. The key is a public synthetic test fixture, with no secret management or real deployment. The JS reference SHA-256 and HMAC pass three published known-answer vectors (SHA-256 empty/abc and RFC 4231 case 1); this is functional qualification only, not a cryptographic implementation audit.

A solver permit is independently rechecked against the installed expected query. An in-process receipt can be minted only by that verifier, is recognized through an issued-object set, and can be consumed once. The atomic commit function compares its immutable snapshot object to the current installed object. A revision between verification and commit invalidates the receipt. This is a synchronous compare-and-commit model; it does not authorize a real effect, does not survive process restart, and supplies neither distributed consensus nor durable anti-rollback state. The HMAC assumes a trusted signer/key; authorized context lies or compromised signing keys are outside the proof. A production implementation needs bounded inputs, constant-time native crypto, authenticated domain-separated IDs, a durable monotonic version store and an atomic external effect gate. No production claims are made.

44 authenticated snapshots installed. 516 negative snapshot controls rejected, 378 pre-revision receipts and 378 old proof envelopes rejected. 6977 solver permits independently verified and committed in the mock gate; 6977 repeat receipts and 6977 unissued object copies refused. All 367 unsafe oracle proofs were refused at the gate. No unauthorized effect is executed. The HMAC context binds the matrix and expected objective even when a row or query ID is reused. The binary proof itself remains a candidate inequality certificate; it does not need to be signed by the solver, since verification uses authenticated inputs.

## 5. Independent proof and reconstruction checks

All 12320 bounded solver evaluations obey the work and retained payload limits, with zero unsafe permits and zero false definitive NOs. Current optimum basis reconstructions: 1760/1760 exact matching pairs. 892 prior-basis reconstructions are audited only where the structure is unchanged; 823 repaired exact pairs, with 69 valid upper-bound relaxations whose primal was not feasible for the full context. 194 changed-structure transitions explicitly skip prior-basis reconstruction. 763509 sampled slack equation checks and 7956 objective equation checks passed. The algebra checks use floating tolerance 1e-7 relative to max(1, magnitudes); exact witnesses independently determine the reference label.

17546 malformed basis descriptors, 7537 malformed binary certificates, and 8169 malformed arithmetic transcripts rejected. 7490 accepted certificates expanded and replayed in the independent integer derivation interpreter, with 367 insufficient-cap oracle envelopes refused. These counts include repeated certificates across arms. The source tests known rational fixtures and wide BigInt accumulation inherited from CDE-07. The arithmetic witness language remains distinct from Sheridan's concrete PA checker; no fresh Lean kernel proof is claimed.

## 6. Reproduction and follow-up

Run `node research/cde-10/audit.mjs`. PROTOCOL.md pins the pre-outcome design. results.json retains all fresh seed tuples, per-suite/per-world metrics, oracle counts, exact proof samples, descriptor samples and authentication checks. Same-runtime remote replay is required. The source ran in the connector's deterministic JS runtime. A local environment check found Node v22.16.0, no lean/lake on PATH, and shell git ls-remote failed with Could not resolve host: github.com. GitHub connector reads and writes are available. Native CPU timing and RSS (including transient dictionaries and crypto checks) remain unqualified, as do fresh Lean replay and actual PA certificate erasure.

For CDE-11, use a frozen escalation rule: try the adaptive compact solver under a first budget; only if it returns UNKNOWN run a distinct warm or cold alternative under a separately specified incremental budget. Preserve exact witness checking and structural generation invalidation. Measure the per-case overlap of unresolved safe and unsafe instances and compare escalation to simply giving a single solver the combined budget. The CDE-10 data suggests complementary solver errors, but the reported aggregate counts alone do not identify per-query overlap. Use new seeds and predeclare the safety/availability and definitive rejection endpoints. Do not claim the fresh all-case target has passed.
