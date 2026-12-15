# From sparse witnesses to bounded arithmetic proofs

**A finite study of proof discovery, compression and verification in Sheridan’s certificate calculus**

## Abstract

Can an external generator produce ordinary arithmetic proofs that an existing bounded proof-search program will actually read? For 15 specified words the answer is yes. Lean 4.36.0 evaluated Sheridan’s unchanged closed decoder on the serialized bytes and returned each expected surface formula. Two nontrivial quantified implications occupy 1,705,213 and 1,961,859 bytes. A complete application to a feasible point occupies 1,835,669 bytes. Kernel proofs establish the arithmetic interpretation, an unconditional proof-sharing invariant, the expansion rule for typed templates, and a conditional bridge to PA erasure. The byte-level observations are executions of Lean code. We do not have kernel derivations of those 15 individual executions.

These results close a sequence of finite experiments on oversight and bounded discovery. Small independently checkable witnesses can make a strong symbolic proposer economical. Replaying the same implication in a prescribed general-purpose proof language can cost orders of magnitude more. A matched compression comparison separates the effect of deleting redundant proof lines from abbreviating their text.

## 1. What the search is trying to establish

In a program equilibrium the strategic choice is a program, and its response may depend on the other program’s source. [Barasz, Christiano, Fallenstein, Herreshoff, LaVictoire and Yudkowsky](https://arxiv.org/abs/1401.5577v2) studied agents whose cooperation depends on what they can prove. Their modal analysis explains how different programs can cooperate and why a suitable agent avoids cooperating with a defector. The revised paper flags the additional problem of bounded analogues. [Critch](https://arxiv.org/abs/1602.04184) developed a parametric bounded Löb argument. [Critch, Dennis and Russell](https://arxiv.org/abs/2208.07006) posed the three-action CDEBot problem in section 6.2, problem 10.

[Sheridan’s construction](../../Bounded_proof_search_and_CDEBot.tex) orders two searches. First seek proof of mutual cooperation. On failure seek proof of mutual defection. If both fail, encroach. DUPOC cooperates on proof of the opponent’s cooperation. EUPOD defects on proof of the opponent’s defection. Against EUPOD the available return instructions exclude cooperation, which matters because the second search must actually be reached. The bounded self-reference argument supplies short certificates on the successful tail. For the specified literal templates Sheridan proves eventual mutual cooperation with DUPOC and mutual defection with EUPOD, with a computable threshold and logarithmic shortest successful certificate lengths. The separate compiled register results concern specified benchmarks. The [declaration index](../../DECLARATIONS.md) identifies the hypotheses and Lean statements.

One checker and a common character budget make proof representation consequential. With 100 printable choices per position, exhausting a nonempty shortlex search through length k takes ∑ᵏⱼ₌₁ 100ʲ candidate checks. A first hit of length ℓ costs at most that sum through ℓ. On a fixed successful tail with ℓ = O(log(k+1)) the latter count is polynomial in numeric k, potentially exponential in its input bit length. This says nothing comparable about time per check. Our generator bypasses enumeration. Its running time measures a specific discovery procedure. Its output length is an upper bound on a sufficient length for that goal. Neither observation identifies the shortest proof.

## 2. Oversight depends on what the checker can see

**Paper argument.** Let safety be downward closed on a finite set of actions and include the empty set. A filter that checks every subset of size at most r is exact precisely when every minimal unsafe set has size at most r. Indeed, every unsafe batch contains a minimal unsafe subset. Conversely all tested proper subsets of a larger minimal obstruction pass. With capacity r, the r+1 distinct unit requests give the simplest counterexample. Bilateral cooperation alone says little about the effect on an excluded principal.

More generally an exact decision based on observation O exists iff safety is constant on each fiber of O. Necessity follows by substituting equal observations. Sufficiency follows by accepting an observation if it has a safe preimage. For a deterministic stateful monitor, identify states only when they produce the same output trace on **every** future input word. Testing one letter fixes the immediate decision. Prepending that letter to arbitrary continuations proves closure under transitions. The equivalence classes therefore give an exact representation, and a distinguishing word rules out merging any two classes. This is classical finite machine minimization applied to oversight.

**Finite results.** In [CDE-02](../cde-02/REPORT.md), 15,326 synthetic cases included 534 acceptable batches. Checking current requests individually admitted 1,177 unsafe batches. Atomic full revalidation accepted all 534 and no unsafe batch. Strict snapshot matching rejected 399 safe batches. In [CDE-03](../cde-03/REPORT.md) the irreversible single-request model had 50 states, 15 immediate decision signatures and 18 residual classes. Some distinctions required two events.

Partial observation changes the evidence. If all that is known is membership in A and an event has relation T, any sound successor enclosure must contain T(A). For a fixed closure operator C the least closed successor is C(T(A)). This explains a limitation of learned summaries. No proposal passing exactly that local test can exclude a state in the least closed successor. A trusted reset and a complete event suffix provide stronger evidence.

[CDE-04](../cde-04/REPORT.md) checked 55 finite products with 52,095 reachable pairs and left one product capped. In [CDE-05](../cde-05/REPORT.md) the local symbolic box admitted 17,833 of 21,883 safe offers on shared histories. The checked neural proposal with fallback admitted 15,601. With bounded replay the corresponding counts were 19,200 and 16,430. Raw recurrent outputs missed possible states. No verified offer was unsafe in the completed arms. The denominators in separate closed-loop runs depend on each policy’s history. These studies assume the event model, identity, ordering and atomic effects. They establish no production authorization guarantee.

## 3. Sparse proofs and bounded discovery

For a difference constraint zᵥ−zᵤ ≤ w, summing the edges of a directed path cancels every interior potential. Conversely, on the strongly connected positive graphs in [CDE-06](../cde-06/REPORT.md), distances from the source are a feasible potential attaining the shortest-path bound. Thus a path is a compact witness. At a fixed edge-read budget the learned hybrid permitted 163 of 427 safe cases versus 142 for bounded A*. This is a real counterexample to a blanket negative conclusion about learning. Scoring and heap work lie outside that edge count.

For a rational system Ax ≤ b, x ≥ 0, consider a request cᵀx ≤ B. Supply only supported rows, with weights λᵢ ≥ 0. Check Aᵀλ ≥ c and bᵀλ ≤ B. Then

> cᵀx ≤ λᵀAx ≤ λᵀb ≤ B.

The first step uses the sign of x. With unrestricted variables, column equality or another encoding is necessary. A feasible primal with cᵀx > B certifies a negative answer. Failure to find either proof within budget is UNKNOWN. A matching primal and dual objective certifies the optimum by the same inequality. The row support may be sparse even with signed coefficients.

[CDE-07](../cde-07/REPORT.md) used floating simplex to propose bases and exact arithmetic to recover and check witnesses. The sparse envelope charged a 36-byte header and 12 bytes per supported row. In 480 qualified cases, 296 were safe. At 32,000 metered units dynamic constraint generation found 294 safe permits, learned ranking 269 and static ranking 265. On identical successful oracle queries, the archived full-discovery to sparse-check work ratio was 146.75. These units charge specified operations and do not calibrate seconds.

[CDE-08](../cde-08/REPORT.md) continued a dual-feasible dictionary after right-hand-side changes. Rechecking a prior dual against the revised bound may avoid pivots entirely. A primal counterexample must remain feasible. [CDE-09](../cde-09/REPORT.md) stored active row and basic column identifiers and reconstructed the basis from current coefficients. Omitted rows must still be checked for primal feasibility. A valid dual of the relaxation extends by zeros. At 96,000 units the active 4 KiB profile resolved 480/480 with 3,132 retained payload bytes versus 253,856 for unlimited dictionaries. These figures exclude process memory.

The confirmation in [CDE-10](../cde-10/REPORT.md) gave a more qualified result. At 32,000 units on fresh RHS cases the adaptive profile matched witness-only at 273/288 safe permits. The prior one-permit gain did not repeat. Structural changes invalidated cached bases. Candidate witnesses could be rebound and checked against the newly installed system. The authentication and one-use receipt model was an in-process simulation.

[CDE-11](../cde-11/REPORT.md) tested a fixed restart rule under a single 96,000-unit allowance on 880 fresh cases. The adaptive solver resolved 874. Restarting with a warm solver after a 32,000-unit first attempt rescued 35 of 55 fallback cases yet resolved only 860 overall. Both allowed 506 safe cases. Definitive rejections fell from 368 to 354. The archived work rose from 6,832,296 to 8,282,465. The current rerun gave 6,832,163 and 8,282,346 with all 12,320 ledger statuses unchanged. Separate runs had complementary successes, but their union spent separate budgets. The experiment does not rule out resumable search.

## 4. From the witness to an arithmetic implication

**Kernel-verified mathematics.** [Arithmetic.lean](Arithmetic.lean) works over finite index types. Every finite nonnegative rational vector has a common positive denominator, for example the product of coordinate denominators. Write λ = p/D, with p natural. Multiplication by D > 0 turns the two checks into Aᵀp ≥ Dc and bᵀp ≤ DB. The code proves their sufficiency and the rational bound. No step requires a trusted simplex solver.

For an integer coefficient z write z = z⁺−z⁻ using natural positive and negative parts. Move each negative term to the opposite side of the inequality, treating the RHS as a constant. Write the resulting rows as Lᵢ ≤ Rᵢ and the target as L ≤ R. Add a constant coordinate of value one with coefficient −bᵢ in each row and −B in the target. The last coverage inequality is now precisely the cost inequality.

Choose wᵢ ≥ 0 with Lᵢ+wᵢ = Rᵢ. Let U be the column surplus evaluated at the extended vector. It is nonnegative by coverage. Distributing the finite sums yields

> ∑ pᵢLᵢ + DR = ∑ pᵢRᵢ + DL + U,
>
> DL + ∑ pᵢwᵢ + U = DR.

The second identity follows from the first by the weighted slack equations and additive cancellation. Cancel the positive factor D to conclude L ≤ R. The theorem `slackFromCover` constructs the natural surplus and row witnesses from coverage and the signed evaluation equalities. This is an invariant of values. Choosing actual PA rewrites that normalize the terms is a further engineering task.

For rational x = n/q, q > 0, an integer row holds exactly when aᵀn ≤ bq. Appending −b as the coefficient of q homogenizes a row and preserves dual coverage. Every feasible rational vector is represented, including zero coordinates. The homogeneous natural statement can also hold at q = 0. That value carries no rational interpretation.

**Worked example.** Add 2x+y ≤ 5 and x+2y ≤ 5 to obtain 3(x+y) ≤ 10. The multipliers are (1,1)/3. The rational optimum 10/3 is attained at (5/3,5/3). The printed theorem asks for the weaker bound 4. Its homogeneous form is

> ∀ q y x : ℕ, 2x+y ≤ 5q → x+2y ≤ 5q → x+y ≤ 4q.

The variable order places x at de Bruijn index zero. At q=1 this gives the natural theorem. At x=1,y=2 both premises hold, and the MP word ends in 1+2 < 5. [Targets.lean](Targets.lean) constructs these syntax trees independently, proves their wire encodings by kernel reduction, and proves their standard-natural meanings and the positive-denominator rational instance.

## 5. Paying for the proof

[Sheridan’s checker](../../CDEBot/Statements/Surface/Checker.lean) reads a complete prefix tree. Every node includes its closed end. Tag 0 carries an ordinary PA payload, tag 1 two MP children and tag 2 a closed specialization term and a universal child. The calculus also supports literal comparison and two kinds of quotation. Our final set uses only the first three tags, unpadded. The decoder requires complete consumption.

The surface statement is not itself the required final payload line. The checker replaces terms by value graphs and binds witnesses for their values. It lowers the result to ordinary syntax. For example, a strict comparison becomes the classical existential assertion that adding a successor slack gives the right side. Weak order uses a strict comparison to a successor. The [payload](../../CDEBot/Statements/Surface/Payload.lean) checks instances of fourteen schemes, MP and generalization, with separate zero-based numbering for proof lines and declarations. No hypothesis instruction is available.

[CDE-12](../cde-12/REPORT.md) distinguished a proof of a precomputed literal comparison from a proof of the expression whose evaluation produced it. [CDE-13](../cde-13/REPORT.md) generated symbolic graph witnesses, induction steps and universal closures. [CDE-14](../cde-14/REPORT.md) tracked dependencies while discharging assumptions and eliminated composite graph witnesses. The fixed fractional theorem occupied 3,411,811 bytes. [CDE-15](../cde-15/REPORT.md) added positive cancellation by showing that a strict opposite inequality survives multiplication by a successor. Normalization of weighted sums and common padding then gave a 2,922,511-byte proof of the same end. The restricted producer allows one to four variables, up to four supported rows, signed input magnitudes through 16, positive weights and denominator through four, and further expansion and proof limits. A valid witness can exceed these bounds.

[CDE-16](../cde-16/REPORT.md) shared exact unconditional formulas. An earlier line can replace a later occurrence because each MP or generalization premise is identified by its formula in the already established prefix. Choosing the first proof of the target and retaining its dependencies avoids printing subsequent work. This would be unsound with arbitrary outstanding assumptions. The sharing proof in [Sharing.lean](Sharing.lean) abstracts line indices by membership. It proves preservation and first occurrence, leaving implementation-specific liveness and renumbering to replay.

The second compression step uses typed declarations. A variable-free, binder-free template can contain typed holes and repeated arguments. The upstream reader first shifts the body through the ambient binder depth and then plugs the parsed arguments. Such a template has no variables to move and introduces no binders to shift its arguments through. The expansion theorems prove this for the restricted grammar, conditional on typed argument parsing. Open nullaries require the ambient shift. Conflating tree depth with binder depth would change the statement.

## 6. Lean qualification and computational economics

The exporter reproduced all five campaign summaries and SHA-256 digests. The [smoke test](../cde-16/Smoke.lean) accepted three committed small words. The [full test](../cde-16/Replay.lean) accepted the 14 selected universal words and one MP composition in 822.916 seconds. Every test compared the decoded formula to a separately parsed expected end. For the four principal words the timed harness also required canonical re-encoding. The test uses Lean’s evaluator on the pinned implementation. An execution receipt is empirical evidence, with runtime, compiler and file handling in its trust boundary.

The verifier and registry matter. A dummy verifier cannot justify arbitrary quotation, and a registry controls the translation of extended symbols even at a base node. [Transport.lean](Transport.lean) proves transfer for successful unpadded base nodes with registry-independent translations. It lifts such leaves through the upstream MP and specialization printers and applies `Verifier.decode_paThm` with a graph provider. Thus the formal conclusion is PA theoremhood of the translated formula under the stated hypotheses. The exercise did not materialize the verifier, execute the arithmetized sentinel-code checker, or supply a proof term witnessing each input file’s acceptance.

| Word | Bytes | Lines | Declarations | Expanded nodes | Generation s | Decode s | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cancellation | 556,387 | 2,516 | 1,304 | 334,510 | 3.068 | 18.623 | 1,353 |
| Natural | 1,705,213 | 6,936 | 3,646 | 1,193,501 | 8.072 | 460.949 | 2,067 |
| Homogeneous | 1,961,859 | 7,694 | 4,260 | 1,455,514 | 11.671 | 465.420 | 2,180 |
| MP at (1,2) | 1,835,669 | 7,644 | 3,956 | 1,379,784 | 14.934 | 378.973 | 2,074 |

Each row is a separate Windows process measurement. Generation includes five alternatives, JS validation and hashing. MP includes regenerating the rule. Expanded nodes count term and formula constructors with multiplicity in scheme arguments and line conclusions after expansion. RSS is the Lean process peak working set. Isolated word processes overlapped the build and one another. Their wall times cannot be added to predict the batch. These are single observations without error bars.

The first 512 MiB stack runs on the three large words stopped in `Wire.hexbytes`. A 1 GiB thread stack resolved the issue. Repeated list lengths, drops, indexed reads and appends are plausible additional costs. There is no measured attribution of time to individual functions. The matched experiment below uses the same limits and serial order within the comparison.

| Theorem | Legacy s | Shared s | Shared with templates s | Expanded nodes before → after sharing |
|---|---:|---:|---:|---:|
| Equality symmetry | 0.821 | 0.288 | 0.326 | 41,530 → 24,104 |
| Cancellation | 74.717 | 27.487 | 26.161 | 592,815 → 334,510 |

Across 14 matched goals selection reduced 14,912,528 bytes to 8,106,698 and 68,618 lines to 34,583. The signed projection examples are unusually easy because the conclusion is already a premise. Both legacy fractional words missed the original 2,000,000-byte gate. Both selected words fit, the homogeneous one by 38,141 bytes. The MP composition includes 130,134 bytes of premise proofs.

Sharing reduced both replay times substantially in this pair. Templates preserved expanded node counts and saved bytes again, but their timing effect changed sign. The smaller printed representation does not reliably predict a faster check. A useful compact reasoning system can retain a sparse evidence format for routine verification and generate a full PA word when the receiving calculus demands it. Whether that architecture wins under other workloads is a conjecture. The present experiments establish a concrete interface for small examples, with no general LP compiler, deployment claim or practical exhaustive-search threshold.

## Evidence guide

[Theorem inventory](THEOREM_INVENTORY.md) · [Reproduction protocol](REPRODUCE.md) · [Limits](LIMITATIONS.md) · [Machine-readable results](QUALIFICATION.json) · [Source pins](source_pins.json). Historical stage reports describe the evidence available at their respective dates. The final receipts supersede their environment and native qualification status.
