# CDE-03: minimal sufficient dynamic oversight state

Base 658edfe67381b82538a093c02a76fd89284cac49, research branch research/cde-01. Status: finite exact experiments and paper proofs PASS; candidate Lean source unverified. All upstream files unchanged. No AGENTS.md found at root or research/ or the target directory.

## Question

CDE-02 showed that an exact snapshot decision exists iff the safety label is constant on observation fibers. A stateful monitor must additionally predict its own future behavior after new events. How much information must a state representation carry to support exact authorization indefinitely?

The abstract construction is classical Mealy-machine minimization, specialized here to authorization and anti-replay state; no novelty claim for automata minimization. See Kaloper and Rudnicki, *Minimization of Finite State Machines* (1996), https://mizar.uwb.edu.pl/fm/1996-5/pdf5-2/fsm_1.pdf, and the 2025 conformance-testing paper https://drops.dagstuhl.de/storage/00lipics/lipics-vol348-concur2025/html/LIPIcs.CONCUR.2025.34/LIPIcs.CONCUR.2025.34.html (definition of Mealy equivalence and simulation).

## Theorem: dynamic sufficiency and minimality

Let S be the finite set of reachable states of a deterministic, input-complete reference authorization machine with event alphabet A, output g(s,a) and transition T(s,a). Define R(s,w) as its entire output trace on finite event word w, including rejection. Put s ~ t iff R(s,w)=R(t,w) for every w.

1. If s ~ t, then g(s,a)=g(t,a) (one-letter words), and T(s,a) ~ T(t,a) (compare traces on a followed by arbitrary w and cancel the first output). Thus the equivalence classes carry a well-defined deterministic output and transition table. Induction shows that this quotient exactly simulates all future traces.
2. Any exact deterministic self-contained representation f with fixed decoder and update rule must separate inequivalent states: equal f(s), f(t) would yield identical future traces by induction. Thus the least number of reachable representation values equals q=|S/~|, and a fixed-width encoding requires ceil(log2 q) bits. The bound excludes external state or side channels, and counts state bits only, not the machine/program, authentication, proofs or persistence metadata. A representation that may reread the entire original state has a different contract.
3. Starting with one class, refine by the vector of (g(s,a), class(T(s,a))) over a. The partition after d refinements identifies equal traces of length at most d. Once stable, it is a simulation; every refinement preserves trace-equivalent states. The resulting partition is the quotient. It stabilizes after at most |S|-1 strict splits. One-step output equivalence is therefore insufficient in general.
4. Certificate: give the state-to-class map, one representative per class, quotient transition/output table, and one separating input word for every pair of representatives. Check every state/event row commutes with the quotient and replay each separating word. The first check proves exactness by induction; the second proves minimality, without trusting the producer's partition algorithm. Finite certificate size may be quadratic in q; we make no succinctness or asymptotic efficiency claim.

The file DynamicSummary.lean contains candidate abstract proofs for simulation, trace congruence and the distinguishability/injectivity lower-bound bridge. It does not yet formalize the finite count or certificate verifier.

## Closed-form exact replay-state bound

Consider n distinct, initially unused request IDs, each consuming one unit of a fixed capacity C, 0<=C<=n. Accepted IDs cannot be reused; no release, reset, permission update, audit query or other externally visible output. Every accepted request atomically consumes a unit. Rejections leave the state unchanged. Full states are the used subsets S with |S|<=C.

For C=0 all states have the same residual. For C>0, every saturated state |S|=C rejects every future request and so all saturated states merge. Each unsaturated S is distinguished from every saturated state by a request outside S. Two different unsaturated sets have an ID in their symmetric difference; requesting that ID succeeds in exactly one of the two states. Therefore the exact minimum is

q(n,C) = 1 + sum_{j=0}^{C-1} binomial(n,j).

The minimum bits are ceil(log2 q). For disjoint independently controlled resources with tagged event alphabets, q_total=product_j q(n_j,C_j): the tuple of local classes is sufficient, and a distinguishing word on one differing component proves necessity. The formulas are about a closed event alphabet and exact decision traces. Releases, regranting permissions, external audit queries or archival requirements can require extra distinctions. Persistent cryptographic replay prevention and arbitrary new request IDs require additional design.

## Experiments

Run `node research/cde-03/audit.mjs`. All outputs are deterministic and self-contained. results.json contains the summary; quotient-certificates.json contains the complete finite table/witness certificates. No LLM, GPU, actual permissions or live deployment.

We extend the CDE-02 six-action allocation model, two resources of capacities (2,1), three principals, one revocable principal C. All reachable states are generated from the empty state by BFS. Three policy contracts: irrevocable future-only permission revocation; authenticated administrative regrant; regrant plus authenticated release of reusable slots. The last model intentionally changes semantics: a released slot can be allocated again, and this is not exactly-once request replay protection. Each contract is evaluated on singleton requests and a full nonempty-subset batch alphabet; duplicate members inside a batch must be rejected before this normalized mask interface. All admin inputs are treated as authenticated, revoke/regrant return a constant success even if idempotent, and release succeeds iff its slot is allocated. Outputs record acceptance only. No confidentiality or scheduling guarantee is claimed.

Two independent producers generate a partition: full refinement and counterexample-guided trace-test synthesis. The latter starts from one class and splits on a witnessed output disagreement or prepends an event to a previously learned distinguishing test when successor classes disagree. Each iteration strictly refines, and the final all-transition check certifies closure. Test words are selected from the complete finite state oracle, not from an unknown environment or neural embeddings. This is a small exact control for learning certificate-bearing state summaries. The certificate validator checks commutation and pairwise witness replay; rejection tests alter output, successor, class map and witness set.

The compressed bit counts describe fixed-width indices; the actual reference quotient table and proof bundle are far larger. No memory savings are claimed for a production implementation. Baselines include totals, totals plus policy bit, replay mask alone, and one-step output signature. For an ambiguous cell, accepting when any member permits the event produces unsafe admissions, while allowing only if all members permit produces false denials. Reported counts are uniform over the finite state/event table and are not empirical real-world frequencies. A current-output signature can still fail transition closure. A countdown time-lock model supplies explicit longer distinguishing words; finite-horizon calibration alone cannot certify arbitrary future behavior.

Validated the closed form over all 65 (n,C) pairs, n=1..10, C=0..n, and independent products over 20 capacity pairs. Scaling estimates use exact BigInt binomial arithmetic. All experiments assume a deterministic, complete, atomic reference transition; crash recovery, external effects and omitted inputs require separate qualification.

## Literature and safety interpretation

Verified the public bibliographic records for Barasz et al. (2014), https://arxiv.org/abs/1401.5577 (Christiano and Yudkowsky, source-visible provability cooperation), and Feng Wei (2026-12-10), https://arxiv.org/abs/2612.16607 (empirical multi-agent oversight failures, including reported aggregate-manifest check). A distinct Yudkowsky/Christiano paper specifically about cartels remains unidentified. This work concerns integrity of the oversight gate and prevention of unauthorized joint effects; its formal model does not reproduce either paper's game or prove an empirical anti-collusion claim.

## Follow-on

1. Run pinned Lean and standalone candidate proofs from CDE-02 and CDE-03, repair elaboration and audit axiom dependencies.
2. Move to a genuinely partial-observation, finite-world inference gym: train candidate compressed summaries from sampled histories, evaluate on fresh worlds, and use an independent exhaustive or symbolic validator; any missing certificate forces safe refusal/escalation. Track misses, availability, oracle query cost, encoded bytes and certificate bytes separately.
3. Explore quotient update under policy/version changes, authenticated event completeness, and crash/commit linearizability; measure when a compressed state can be reused and when it must be rebuilt.
4. Actual CDEBot PA checker parity, verifier export and learned certificate proposals remain outstanding. Do not substitute the comparison-node port for the upstream checker.

Environment checked again: node available, lean/lake/elan absent, shell git access fails DNS resolution to github.com. Upstream CI previously passed but no fresh Lean run; fork workflow runs were absent on CDE-02. Remote bundle can be replayed exactly.
