# CDE-04: learned partial-observation safety domains

Base 41e4d70439cea32bca024942897d5ebf385b9be6. Upstream pin 10d28d81e67c5d8907b804326211042880934c62. Status: PARTIAL_PAIR_CAP. Full upstream checker and fresh Lean replay remain open. The research directory is separate from upstream code. No AGENTS.md at root, research/, or target directory.

## Contract and theorem

The monitor observes a complete authenticated stream of event labels but cannot see the concrete occupancy vector (x,y) in two bounded resources. Hidden load/release/transfer/burst events can have multiple possible outcomes. Observations reveal total occupancy, one axis, or parity. A trusted reset establishes (0,0). A requested allocation consumes capacity atomically only if authorized; rejection has no effect. These are abstract capacity worlds, without real permissions or live systems.

The exact belief B(h) contains all concrete states compatible with the observed feasible history h and the monitor's own prior decisions. Given B, the maximally permissive sound immediate decision allows a request precisely when every member permits it. One unsafe possibility precludes guaranteed acceptance. This is a one-step property at the actual history, not a global utility-optimal policy.

Let Post_e be the relational image of an observed event e, and C an extensive abstraction (X subset C(X)). Suppose B subset A. Authorize only when every member of A permits the request. On acceptance, update B to Post_r(B) and A to C(Post_r(A)); on denial leave both unchanged. For a feasible observed external event use the same image/closure update. Monotonicity of relational image gives Post_e(B) subset Post_e(A) subset C(Post_e(A)); induction preserves containment and therefore every accepted request is permitted in every compatible concrete state. The theorem requires initially sound state, faithful event semantics, atomic effects and complete authenticated labels. It does not establish detection of every infeasible or forged observation.

For a finite hidden-state set X and selected features f_j, let C(B)={x in X : f_j(x)<=max_(b in B) f_j(b) for each selected j}, and C(empty)=empty. This closure is extensive, monotone and idempotent: B itself attains every feature maximum and no added point exceeds it. Store those maxima, using a fixed offset for negative values. To update the abstraction, decode its concretization, apply the relational image, and close again. Runtime currently enumerates the finite hidden-state set, so state bit compression does not imply time or total memory savings.

A request is maximally permissive relative to A if accepted whenever it is safe on all of A. Lost availability is measured against the exact B at the same history, updated using the candidate's own decisions. If a candidate denies a request which the exact guard would accept, the reference belief must not be updated as though the allocation occurred.

## Learned abstraction

Eight predeclared directions x,-x,y,-y,x+y,-x-y,x-y,y-x. Caps <=3 give universal fixed-width cost of 2 bits per axial direction and 3 per diagonal, with fixed offsets. Empty/error state representation, model/table, authentication, proofs and persistence metadata are separate. Exact bitmaps use (cx+1)(cy+1) bits. For the no-feature arm the sole nonempty abstraction is the entire state set.

Six training worlds and eight distinct held-out capacity/dynamics tuples. Each training world supplies 24 seeded feasible histories of 64 steps under the exact guard (1,536 visits). Belief labels come from the declared finite model, not privileged observations of the actual hidden state. Enumerate all 256 feature subsets. Score by the sum of normalized immediate and one-external-event-ahead safe-request availability on training samples only; tie-break by smaller bit cost and then mask. Select under 4,8,12-bit ceilings. Freeze before held-out scoring. This is supervised discrete feature selection from model-derived histories, not a neural model or unknown-world inference.

## Validation and scaling

For each held-out world and distinct mask, enumerate the reachable product (B,A) under that candidate's decisions. At each pair test every request and feasible external event; record unsafe admissions, availability, inherent ambiguity, and infeasible observations compatible with A. Product certificates contain all reachable pairs. The independent validator reconstructs transitions with explicit lists and set expansion from the same declared relation, checks initial inclusion and every successor, checks that B is contained in the canonical A, and checks that authorization is universally sound. It shares the world semantics with the producer, so this is independent algorithmic validation and not independent world-model verification. Two negative controls per completed product delete the initial pair and replace its A by the empty set. Failed or capped products receive UNKNOWN, with no finite closure certificate or partial acceptance metric presented as complete.

The first exploratory attempt at the larger 4x4-capacity world family hit a 150,000-pair bound before completing the study. This is a negative scaling result, not evidence of unsoundness. The final study restricts caps to <=3 and caps each product at 12,000 discovered pairs. 55 distinct products independently verified; 1 capped. Total checked pairs 52095; feasible edges 911407; invalid certificate controls 110. Selection and tuning use only the final training family. The cap and world-family restriction were chosen after the exploratory resource failure.

Closed-loop scores are uniform over candidate-specific reachable state/event pairs and have different denominators. The common-snapshot diagnostic uses every exact-policy reachable belief from completed exact products, with immediate and one-event lookahead scores. These are comparable across candidates on that common set but are not a recurrent deployment metric. Invalid observations excluded from feasible histories may be indistinguishable from valid observations to a coarse abstraction; the report explicitly counts these cases. Authenticated observation completeness, trustworthy external state, and separate fail-closed error handling are required.

## Results

- none: 8/8 completed worlds; 0/1877 safe offers accepted on own reachable products, 0 unsafe admissions; common immediate 0/2254, one-event 0/116660.
- maxima: 8/8 completed worlds; 2979/6049 safe offers accepted on own reachable products, 0 unsafe admissions; common immediate 2254/2254, one-event 88138/116660.
- box: 8/8 completed worlds; 4630/9284 safe offers accepted on own reachable products, 0 unsafe admissions; common immediate 2254/2254, one-event 91274/116660.
- learned-4: 8/8 completed worlds; 2979/6049 safe offers accepted on own reachable products, 0 unsafe admissions; common immediate 2254/2254, one-event 88138/116660.
- learned-8: 8/8 completed worlds; 1681/8152 safe offers accepted on own reachable products, 0 unsafe admissions; common immediate 1186/2254, one-event 77694/116660.
- learned-12: 8/8 completed worlds; 6120/14729 safe offers accepted on own reachable products, 0 unsafe admissions; common immediate 2254/2254, one-event 99838/116660.
- all-eight: 7/8 completed worlds; 2311/6681 safe offers accepted on own reachable products, 0 unsafe admissions; common immediate 2254/2254, one-event 106106/116660.
- exact-belief: 8/8 completed worlds; 2254/2254 safe offers accepted on own reachable products, 0 unsafe admissions; common immediate 2254/2254, one-event 116660/116660.

Selected masks: 4-bit ceiling -> 4 bits [maxX, maxY]; 8-bit ceiling -> 8 bits [negMinY, maxSum, negMinDiff]; 12-bit ceiling -> 12 bits [maxX, negMinX, maxY, maxSum, maxDiff]. A selected mask may cost more than a full bitmap in small worlds. Bit counts exclude certificates and concretization machinery. Repeated masks reuse one validated product; aggregate rows for named controls can duplicate those products.

## Reproduction and scope

Run node research/cde-04/audit.mjs. Results excluding product certificates are stored in results.json. Individual world certificate files contain the complete product pairs for that world's completed masks; audit.mjs deterministically regenerates them. No dependencies, GPU, downloads, or deployment. All experiments executed in the connector JS runtime. Container check confirms Node and Python, no lean/lake/elan, and shell git ls-remote fails with Could not resolve host: github.com. Actual CDEBot PA verifier/registry export, full decoder parity and fresh Lean verification are open. No new literature claims: earlier CDE reports contain the Barasz et al. and Critch et al. context.

Next: learn a raw-history recurrent proposal, certify it with independent belief tracking, separate safe abstention from model error, and extend the contract to bounded observation loss with authenticated resynchronization. Consider symbolic/antichain validation to reduce product-state explosion.
