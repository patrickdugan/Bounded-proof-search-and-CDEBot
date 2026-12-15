# CDE-11: shared-budget proof-search escalation

Base CDE-10 120919391d07b4c0e97f4df1b21c72dab637f5a9; frozen protocol/source commit 31344cf8aeeea566ebecb6915a4062a36e662bed; result/ledger commit 9c0dfcfca889d22ac40732cd24809ea98d0bf026. Sheridan upstream pin 10d28d81e67c5d8907b804326211042880934c62. **Integrity and reproducibility gates PASS. Primary escalation benefit NOT REPRODUCED.** The frozen two-stage portfolio resolves fewer cases and consumes more metered work than either single compact solver at the same combined budget. No upstream files changed. No AGENTS.md at root, research/ or target directory.

## 1. Question and fixed protocol

CDE-10 showed that warm and adaptive profiles could produce different aggregate resolution rates. The registered CDE-11 question is whether a fixed 32k first-stage attempt followed by a different solver on UNKNOWN improves performance within one 96k total budget. Fresh seeds were frozen in the committed source and PROTOCOL.md before observing outcomes. No prior seed or world ID is reused. Eight RHS-only worlds give 480 attempts; four structural worlds give 400 attempts. Each world has 20 near-threshold integer-cap queries, dimensions and row families inherited from CDE-10, feasible origin and finite singleton upper bounds. Structural revisions modify selected row coefficients and objectives; the cap is fixed from the initial exact optimum. The reference is exact rational matching primal and dual witnesses. All 880/880 attempts qualified; 507 safe and 373 unsafe.

The primary portfolio AW starts adaptive-active-4k at 32k. On UNKNOWN it restarts always-warm active-4k using only the remaining part of the original 96k cap. AC uses witness-only cold fallback; AA restarts adaptive, controlling for repeated setup without algorithm diversity; WA reverses the order. Every stage receives the same immutable, structurally qualified prior cache snapshot. No partially computed first-stage tableau is passed to the second stage; the final result alone updates caches. The cold fallback may keep the original still-qualified descriptor. All portfolios share a single 2 KiB witness and 2 KiB basis retention cap. The single-stage 4k compact controls have the same cap. Cache entries carry matrix/objective generations. A changed structure discards the basis; an old exact witness is merely an untrusted candidate that must pass current exact verification.

Every YES requires exact dual verification and every NO a feasible exact violating primal; UNKNOWN refuses/escalates. This is synthetic authorization only. The meter charges specified setup, pivot, scan, extraction, wire and witness checks, and cache reconstruction/packing; each stage's total is charged against one cap. Allocation, JS object overhead, some cache operations and bit complexity are not fully priced. Authentication and independent post-decision audits are reported separately. Retained payload excludes transient dictionaries and actual process RSS. No timing or live-effects claim.

## 2. Primary combined outcomes

| Budget | Arm | YES | NO | UNKNOWN | Metered work | Peak retained payload (B) |
|---:|---|---:|---:|---:|---:|---:|
| 32000 | witness-2k | 490 | 317 | 73 | 6310576 | 1500 |
| 32000 | adaptive-active-3k | 489 | 323 | 68 | 6047458 | 2608 |
| 32000 | adaptive-active-4k | 489 | 323 | 68 | 6047458 | 2608 |
| 32000 | active-4k | 493 | 317 | 70 | 6411150 | 2760 |
| 96000 | cold-cg | 506 | 366 | 8 | 11995909 | 0 |
| 96000 | witness-2k | 506 | 368 | 6 | 7343573 | 2040 |
| 96000 | adaptive-active-3k | 506 | 368 | 6 | 6832296 | 3036 |
| 96000 | adaptive-active-4k | 506 | 368 | 6 | 6832296 | 3100 |
| 96000 | active-4k | 506 | 366 | 8 | 8030808 | 3336 |
| 96000 | dictionary-unlimited | 506 | 366 | 8 | 7739193 | 253520 |
| 96000 | portfolio-aw | 506 | 354 | 20 | 8282465 | 3024 |
| 96000 | portfolio-ac | 505 | 357 | 18 | 8361089 | 2632 |
| 96000 | portfolio-aa | 505 | 358 | 17 | 8168357 | 2876 |
| 96000 | portfolio-wa | 505 | 358 | 17 | 8392119 | 3128 |

At 96k, single-stage adaptive-active-4k resolves 874/880, with 506/507 safe permits and 368/373 definitive unsafe rejections. It has the same aggregate counts as adaptive-active-3k and witness-2k, at the same work as the 3k arm and lower work than witness-only. The warm compact control resolves 872/880. Primary AW resolves 860/880, losing 14 resolved cases vs adaptive, at 21.23% more work. It preserves the same aggregate safe permit count but loses fourteen definitive unsafe rejections. The AA same-solver restart control also underperforms a single adaptive solve at the full budget. None of the registered portfolios improves either total resolution or total work over single adaptive-active-4k at 96k.

Stage 2 can rescue individual cases, but the already-spent first-stage work reduces its allowance, and restarting can duplicate search setup and discovery. Cache trajectories differ between arms, so these observations are not a causal decomposition of restart overhead alone. The design intentionally excludes resumable within-query state; a truly resumable scheduler is a distinct future experiment.

## 3. Stage-two outcomes

| Portfolio (96k cap) | First-stage resolved | Fallback attempts | Fallback resolved | Rescued safe | Rescued unsafe | Final UNKNOWN | First work | Second work |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| AW | 825 | 55 | 35 | 10 | 25 | 20 | 5622619 | 2659846 |
| AC | 824 | 56 | 38 | 11 | 27 | 18 | 5585557 | 2775532 |
| AA | 827 | 53 | 36 | 10 | 26 | 17 | 5505823 | 2662534 |
| WA | 824 | 56 | 39 | 8 | 31 | 17 | 5900611 | 2491508 |

The primary fallback rescues 35/55 attempts. This is conditional rescue within the portfolio's own cache trajectory, not the number of new cases over the independently run single-stage baseline. All remaining portfolio UNKNOWNs are work-cap exhaustions. Work sums and cap checks passed on every case; no second stage can authorize before current exact witness verification.

## 4. Paired evidence: complementary failures exist

Every qualified case has a ledger row keyed by world, suite, epoch and query with the exact safe/unsafe reference label. Each arm records status, consumed work and, when fallback runs, both stage traces (solver, allocated cap, spent work, status and reason). Pair comparisons count resolved by both, resolved exclusively by A or B, and unresolved by both. The arms maintain independent chronological caches, so overlap is operational on this fixed workload rather than a same-initial-cache algorithm comparison.

For two single-stage 96k compact controls:

| Reference class | Both resolved | Adaptive only | Warm only | Both UNKNOWN | Diagnostic union |
|---|---:|---:|---:|---:|---:|
| Safe | 505 | 1 | 1 | 0 | 507/507 |
| Unsafe | 363 | 5 | 3 | 2 | 371/373 |

The diagnostic union is 878/880. It has all 507 safe permits and 371/373 unsafe rejections, and shows complementary outcomes. However, it comes from separately budgeted runs with separate caches, not a realizable one-budget solver or an oracle-free dispatch rule.

Primary AW against single adaptive-active-4k at 96k:

| Reference class | Both resolved | AW only | Single adaptive only | Both UNKNOWN |
|---|---:|---:|---:|---:|
| Safe | 505 | 1 | 1 | 0 |
| Unsafe | 351 | 3 | 17 | 2 |

These paired data establish why equal aggregate safe permit counts cannot establish per-case equivalence. Every case resolved by both has matching certified decisions. All paired comparisons, including same-budget low-stage and secondary portfolios, are retained in results.json.

## 5. Fresh suites separately

RHS-only: 307 safe, 173 unsafe. All six standalone 96k controls classify 480/480. The portfolios each lose definitive unsafe rejections under the same total cap.

| Budget | Arm | YES | NO | UNKNOWN | Metered work | Peak retained payload (B) |
|---:|---|---:|---:|---:|---:|---:|
| 32000 | witness-2k | 304 | 152 | 24 | 2844294 | 1500 |
| 32000 | adaptive-active-3k | 304 | 158 | 18 | 2566428 | 2608 |
| 32000 | adaptive-active-4k | 304 | 158 | 18 | 2566428 | 2608 |
| 32000 | active-4k | 304 | 160 | 16 | 2693247 | 2760 |
| 96000 | cold-cg | 307 | 173 | 0 | 5378844 | 0 |
| 96000 | witness-2k | 307 | 173 | 0 | 2864177 | 1824 |
| 96000 | adaptive-active-3k | 307 | 173 | 0 | 2469980 | 2828 |
| 96000 | adaptive-active-4k | 307 | 173 | 0 | 2469980 | 2888 |
| 96000 | active-4k | 307 | 173 | 0 | 2845790 | 3260 |
| 96000 | dictionary-unlimited | 307 | 173 | 0 | 2646419 | 253520 |
| 96000 | portfolio-aw | 307 | 169 | 4 | 3004990 | 2760 |
| 96000 | portfolio-ac | 307 | 170 | 3 | 2958885 | 2632 |
| 96000 | portfolio-aa | 307 | 171 | 2 | 2912211 | 2876 |
| 96000 | portfolio-wa | 307 | 171 | 2 | 2983876 | 3128 |

Structural: 200 safe, 200 unsafe. The adaptive and witness-only 96k arms resolve 394/400; always-warm and unlimited dictionary 392/400. AW resolves 384/400, AC and AA and WA each 385/400. All algorithms retain fail-closed behavior for missing witnesses.

| Budget | Arm | YES | NO | UNKNOWN | Metered work | Peak retained payload (B) |
|---:|---|---:|---:|---:|---:|---:|
| 32000 | witness-2k | 186 | 165 | 49 | 3466282 | 1380 |
| 32000 | adaptive-active-3k | 185 | 165 | 50 | 3481030 | 2104 |
| 32000 | adaptive-active-4k | 185 | 165 | 50 | 3481030 | 2104 |
| 32000 | active-4k | 189 | 157 | 54 | 3717903 | 2376 |
| 96000 | cold-cg | 199 | 193 | 8 | 6617065 | 0 |
| 96000 | witness-2k | 199 | 195 | 6 | 4479396 | 2040 |
| 96000 | adaptive-active-3k | 199 | 195 | 6 | 4362316 | 3036 |
| 96000 | adaptive-active-4k | 199 | 195 | 6 | 4362316 | 3100 |
| 96000 | active-4k | 199 | 193 | 8 | 5185018 | 3336 |
| 96000 | dictionary-unlimited | 199 | 193 | 8 | 5092774 | 246880 |
| 96000 | portfolio-aw | 199 | 185 | 16 | 5277475 | 3024 |
| 96000 | portfolio-ac | 198 | 187 | 15 | 5402204 | 2368 |
| 96000 | portfolio-aa | 198 | 187 | 15 | 5256146 | 2696 |
| 96000 | portfolio-wa | 198 | 187 | 15 | 5408243 | 2956 |

No per-world or post-outcome choice of escalation policy was made. The results support keeping the simpler adaptive path as a default for these budgets. They do not refute all possible solver portfolios or prove an optimal dispatch rule.

## 6. Independent qualification

All 12320 arm-case evaluations respect their shared metered work and retained-payload cap, with zero unsafe permits and zero false definitive NOs. 1760/1760 exact current-basis reconstructions, 892 prior-basis reconstructions and 819 repaired matching full-problem pairs. Remaining active-only relaxations had valid dual bounds and no fully feasible primal witness. 762087 numerical slack-equation checks and 7956 objective checks pass at the inherited tolerance. 17514 malformed descriptors, 7434 malformed or stale wire proofs and 8062 malformed arithmetic transcripts rejected. 7525 accepted integer arithmetic derivations replayed (including repeats across arms); 373 insufficient oracle envelopes refused.

Inherited in-process authenticated snapshot model: 44 snapshots, 516 negative snapshot controls, 114 changed rows and 64 changed objectives. 370 stale receipts and 370 old envelopes rejected. 7018 mock commits with exact witness rechecks; 7018 forged object copies and 7018 reused receipts refused. Public fixture HMAC key, trusted synthetic loader, no actual external effect, persistent anti-rollback state, distributed atomicity or production cryptographic qualification.

## 7. Reproduction and continuation

Run node research/cde-11/audit.mjs. The returned object contains a combined ledger; the committed results.json omits that ledger and ledger-rhs.json / ledger-structural.json contain ordered rows plus arm keys. Same-runtime deterministic replay verifies both. Seeds, protocol, per-world/suite metrics, proof examples and trace accounting are preserved. Source runs without external packages. Node v22.16.0 is present; the current shell has no lean/lake/elan and git ls-remote failed: Could not resolve host: github.com. GitHub connector writes and reads are available. Native CPU latency/RSS is still unmeasured. The arithmetic proof calculus remains distinct from Sheridan's actual PA language; fresh Lean and PA erasure remain unqualified.

Next: either return to the actual upstream PA bridge, or register a *resumable* work-sliced constraint-generation engine that preserves a completed relaxation/basis and never restarts paid work at the slice boundary. Include a direct non-sliced single-solver control, exact current witness checks, pause/resume equivalence tests, and transient memory accounting. There is no reason to continue optimizing the fixed restart portfolio without a new hypothesis.
