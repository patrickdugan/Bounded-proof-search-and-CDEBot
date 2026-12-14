# CDE-01: bounded cooperation and coalition safety (2026-12-14)

Status: PARTIAL. Static source inspection, upstream CI log audit, an elementary safety theorem, and exact finite control experiments complete. Independent Lean replay and the actual PA proof-search benchmark remain open.

## Source pin and bibliography

* Sheridan, *A bounded proof-search solution to the CDEBot problem*, [source at 10d28d81e67c5d8907b804326211042880934c62](https://github.com/uzum4ke/Bounded-proof-search-and-CDEBot/blob/10d28d81e67c5d8907b804326211042880934c62/Bounded_proof_search_and_CDEBot.tex).
* Barasz, Christiano, Fallenstein, Herreshoff, LaVictoire, Yudkowsky (2014), [Robust Cooperation in the Prisoner's Dilemma: Program Equilibrium via Provability Logic](https://arxiv.org/abs/1401.5577). This is the verified bibliographic match to the requested Christiano/Yudkowsky cross-reference; a separate joint paper specifically titled or framed around cartels was not identified. Their result concerns two-player source-visible program equilibria, not a theorem on real-world cartels.
* Critch (2019), [A Parametric, Resource-Bounded Generalization of Löb's Theorem, and a Robust Cooperation Criterion for Open-Source Game Theory](https://doi.org/10.1017/jsl.2017.42).
* Critch, Dennis, Russell (2022), [Cooperative and uncooperative institution designs](https://arxiv.org/abs/2208.07006), §6.2, open problem 10.

Barasz et al.'s modal agents condition cooperation on proofs of their opponent's cooperation. Sheridan supplies a bounded common-checker/common-budget construction for a three-action problem and extends it to an opaque register-machine benchmark via response certificates. In a wider system, bilateral cooperation can have adverse consequences for an excluded principal or third party. This is a safety interpretation of those constructions, not a result attributed to the 2014 paper.

## Upstream proof audit

Pinned [CI run 49048415828](https://github.com/uzum4ke/Bounded-proof-search-and-CDEBot/actions/runs/49048415828), job 150871344205 (success, including the standalone axiom audit). Parsed 248 axiom rows; 124 distinct declarations, each repeated in two audit passes, zero unexpected axioms or mismatched repeats. 123 use Classical.choice, Quot.sound and propext; one uses propext alone. The inspected headline declarations cdebot_literal, selector_register_outcomes, ladder_consistency_equivalences and uniform_failure have the stated scopes. The actual CI is upstream, not a fresh independent kernel replay.

Theorem 1.4 concerns fixed literal opponent templates and an eventual threshold; the extended register result is for the three specified compiled programs. Proposition 3.6's PA equivalence assumes differing first actions, common default, and well-formed permutations of the menu. The computable threshold is not a reported practical numerical threshold; the source index describes unbounded dovetailing. The manuscript also explicitly rules out one cutoff independent of fallback-tree size.

Cost nuance: with alphabet size 100 and a shortest successful word of length l, shortlex checks at most sum_{j=1}^l 100^j words. For fixed templates on the guaranteed successful tail, l=O(log(k+1)) implies a polynomial *candidate-count* upper bound in numeric k (potentially exponential in log k); it supplies no polynomial checker-time bound. Exhausted scans may still enumerate sum_{j=1}^k 100^j words.

## Coalition safety theorem (elementary, paper proof; not a Lean declaration)

Let U be a finite set of proposed actions; Safe: 2^U -> Bool be downward closed with Safe(empty)=true. Define F as the minimal unsafe subsets, and rank(F)=max{|H|: H in F}, or zero if F is empty. The r-local admission predicate accepts S iff every subset T of S with |T|<=r is safe.

Claim: for every S, r-local admission agrees with Safe(S) iff rank(F)<=r.

Proof: every unsafe S contains an inclusion-minimal unsafe H, by finiteness. If rank(F)<=r the local predicate inspects H and refuses S; every safe S has only safe subsets by downward closure. Conversely, if a minimal unsafe H has |H|>r, every tested subset of H is proper and safe, so local admission accepts H incorrectly. This gives the exact locality boundary. In particular, r+1 independent unit requests for a capacity-r resource witness a failure of r-local assurance, even with correct local certificates. The result is about hereditary static policy; dynamic effects, ordering and nonmonotone policies require a different contract.

For agent safety, bind certificates to actual action, principal, state and policy version, and evaluate the whole candidate batch against shared constraints before commit. An independent authorization gate must reject unsafe aggregate effects. This addresses omitted third-party costs rather than trying to build or strengthen cartels.

## Exact control experiments

Run `node research/cde-01/audit.mjs` from repo root. The source was executed via the JS tool runtime before commit; it requires no GPU, external model, or installed PA prover. Results are recorded in results.json.

* Enumerated all downward-closed policies with the empty set safe for universes of sizes 1 through 4, and every subset and locality radius. Compared the local filter with the minimal-forbidden-set characterization and the rank equivalence.
* Checked synthetic capacity witnesses for locality radii 1 through 12.
* Ran 48 deterministic toy Horn-certificate tasks, with acyclic reachable goals or unreachable cyclic goals, alphabet size 8 and budget 5. Compared shortlex with a backward symbolic proposer; both use the same toy checker. This is an exact negative/positive control for the proof-proposer interface only. It neither benchmarks Sheridan's checker nor trains a model.

## Continuation gates

1. Independent CPU Lean 4.36.0 checkout and cache fetch, then build and audit all headline statements; pin toolchain/dependency revisions and retain raw logs. Verify declaration-to-manuscript correspondence and ensure the actual checker, compiler and trace witness contracts are covered.
2. Build an executable PA checker/selector harness from the actual upstream definitions; verify byte-level parity and invalid-certificate rejections. Treat extraction or noncomputability blockers explicitly. Derive concrete restricted cutoff estimates, register all timeouts and cap CPU usage.
3. Compare uniform/shortlex, deterministic semantic proposal and a small learned proposer on identical verified targets and fixed candidate/check-time budgets. Measure solved rate, proof lengths, checker calls, wall time and missed hits. Never treat a proposer failure as a proof of absence.
4. Add static hereditary safety policies plus dynamic authorization counterexamples. Explore a Lean statement of the locality theorem and a global commit guard; test soundness against stale state, duplicate requests and mixed principals. No live markets or deployment.
5. Preserve upstream theorem scope and classify negative results, especially incomplete search, opaque opponent generalization and state-dependent proof invalidation.

Runtime blocker: the current container has no Lean/lake and cannot resolve github.com. No fresh local Lean build was performed. The fork contains no AGENTS.md at the pinned base. All new files are in a segregated research directory; upstream files are unchanged.
