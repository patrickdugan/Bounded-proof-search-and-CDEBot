# CDE-02: atomic coalition authorization and actual checker boundary

Base: 22533042953e7c215729aaf9c69c517949caaf94 (CDE-01), upstream pin 10d28d81e67c5d8907b804326211042880934c62. Status: PARTIAL; exact JS controls pass, formal files are unverified candidate Lean source. No AGENTS.md at repository root, research/, or CDEBot/.

## Literature correction and new evidence

[Barasz et al. (2014; v2 2021), arXiv:1401.5577](https://arxiv.org/abs/1401.5577) includes both Christiano and Yudkowsky and establishes robust, unexploitable two-player source-visible cooperation. It supplies the theoretical commitment model; a distinct joint cartel paper remains unidentified. [Critch, Dennis and Russell (2022), arXiv:2208.07006](https://arxiv.org/abs/2208.07006), open problem 10, is Sheridan's explicit target.

[Feng Wei (2026-12-10), Collusion Is a Game: LLM Agent Cartels on Day One, Without Being Asked, arXiv:2612.16607v1](https://arxiv.org/abs/2612.16607v1) is a very recent independent empirical cross-reference. The abstract reports a shipping task where local inspection missed aggregate violations and a union check detected 12/12 evasions with zero false positives. This is closely related to CDE-01's finite hereditary policy theorem; the empirical claim is the author's report, not independently reproduced here. The present work targets authorization integrity and prevention of third-party harms.

## Theorems (paper proofs; Lean candidate source in CoalitionSafety.lean)

**Observation-fiber theorem.** Let O:S→Y be the data available to a monitor and Safe:S→Prop. There exists an exact monitor M:Y→Prop with M(O(s))↔Safe(s) for all s iff O(s)=O(t) implies Safe(s)↔Safe(t). Necessity follows by substitution. For sufficiency choose M(y):=exists s with O(s)=y and Safe(s). This is an existence theorem, not an efficient computability claim. When a safe and unsafe state share an observation, any randomized monitor using only that observation has the same acceptance probability for each. A state-summary sufficient statistic may be adequate; raw private content is unnecessary when the policy factors through that summary.

**Locality theorem.** CDE-01's characterization follows from the existence of a minimum-cardinality unsafe subset of each unsafe finite set. The proof source formalizes this by strong induction on cardinality, and shows equivalence for downward-closed policies. The theorem is restricted to static subset policies.

**Atomic state preservation.** Let Safe(s) hold initially. For each event e, compute candidate state T(s,e) from the current committed state, and atomically adopt it iff Safe(T(s,e)); otherwise retain s. Induction on event sequences proves safety of the committed state at every prefix. If policy and replay checks concern event history, extend the state/predicate to encode that history. If evaluating and committing occur separately, the proof requires a linearizable commit, e.g. a compare-and-swap over the relevant state and policy revision; stale checks otherwise fail to establish the premise. Safety also assumes effects occur only through the gate. This conditional invariant is not a proof about a distributed implementation.

## Finite dynamic controls

`node research/cde-02/audit.mjs` reproduces results.json. The policy has two finite resources, six abstract allocation requests, three principals, unique request IDs, and a one-time future-only revocation for principal C. Used allocations remain charged. All safe masks at both epochs are represented; preceding snapshots must have compatible monotone histories. Authentication is abstracted as an immutable trusted issuance table, with exact principal/action binding; no cryptographic protocol is implemented.

Test every individually certified nonempty batch issued at a common preceding snapshot; also test every pair of requests from two distinct compatible snapshots, including duplicates. The oracle recomputes permissions, uniqueness and aggregate usage from current state and full batch. Compare snapshot-only authorization, independent current-state checks, a strict atomic snapshot-matching gate, and an atomic gate that fully revalidates all inputs against current state and policy. Strict snapshot matching may reject requests that could safely be authorized after fresh validation. Revalidation may not silently waive changed permissions. The latter two are specification-level atomic routines, not distributed concurrency tests.

## Upstream PA checker interface: restricted port

The relevant source at upstream pin is Surface/Checker.lean (decode/checkC), Surface/Term.lean and Surface/Formula.lean (encodings), Surface/Reader.lean (hex fields), Lob/Certs.lean (decode_cmpWord), Arith/ScanExecution.lean (check_literal_word_iff, scanP_iff_search), and Arith/Verifier.lean (irreducible noncomputable verifier). The closed decoder takes explicit vf and gs inputs. Full verifier/registry materialization is an unresolved practical dependency; the verifier is deliberately irreducible and its encoding is large. An external optimized searcher can propose words only; acceptance must still use the actual checker with exact target, budget and fixed installation.

The JS reference implements only standalone tag-3 comparison nodes with canonical binary Horner numerals, literal Formula.lt targets and complete lowercase hex-field parsing. It checks all ordered pairs of integers 0..63, rejection mutations and longer numerals. This is source-derived fragment testing, not parity against running upstream Lean, not a replacement checker. Other tags are refused, so absence of a fragment proof is not absence of an upstream proof. CheckerSmoke.lean contains proposed actual Lean decoder tests and the theorem specialization to the shared verifier. Numeric log10 lower bounds in results.json are for a full exhausted enumeration up to the example word length; they do not claim that this is the number of checks until the valid word or that other proof types cannot be shorter.

## Remaining gates

1. Build Lean on a network-enabled CPU host: `LEAN_NUM_THREADS=1 lake build`, `LEAN_NUM_THREADS=1 lake env lean -j 1 CDEBot/Audit.lean`, `lake env lean research/cde-02/CoalitionSafety.lean`, and `lake env lean research/cde-02/CheckerSmoke.lean`. Fix any candidate elaboration failures; do not introduce axioms or sorry.
2. Export explicit verifier/registry bytes with hashes and a provenance proof or exact independently checked reconstruction. Cross-check the port and full checker using accepted/rejected certificates, tag coverage, exact target mismatch and bound controls. If the verifier is not practically materializable, document measured blockers.
3. Build a CPU-capped proposal harness with check-count and wall-time ceilings, and honest UNKNOWN for truncated searches. Then benchmark learned vs symbolic proposals under equal budgets.
4. Refine atomic state model to real scheduler linearizability, crash consistency, policy changes and duplicate effects; preserve authorization and replay invariants in the implementation.

Environment: node runtime available via connector JS execution; container lacks lean, lake, elan and DNS access to github.com. No fresh Lean compilation or actual verifier parity is claimed. Upstream files are unchanged. All changes confined to research/cde-02.
