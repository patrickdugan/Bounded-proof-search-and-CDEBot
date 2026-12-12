# Formalization milestones

This roadmap follows the final manuscript *A bounded proof-search solution to the
CDEBot problem*. Result numbers refer to that version. A box tracks work needed
for a checked, manuscript-facing result. The linked Lean declarations are starting
points and include existing generalized proofs.

The selector's arithmetic branches, guard correctness, return determinism,
finite selection in PA, and standard-model correspondence with executable play
are checked. Use of the extended return formula in the ordinary PA proofs and
verified compilation of the register bodies remain.
[Guest selector](CDEBot/Statements/Guest/Selector.lean) ·
[Register-source encoding](CDEBot/Statements/Guest/RegisterBenchmark.lean) ·
[Literal names](CDEBot/Abstract/SelectorNames.lean) ·
[Rule decoder](CDEBot/Lob/Selector.lean)

## 1. Restore the rule-decoder build

- [x] Finish `Rule.decode_encode` by proving the offset of the second hexadecimal field.
- [x] Run `lake build +CDEBot.Lob.Selector` successfully to check the round trip,
  the shortlex rank witness for an applicable rule, and the standard-model selector lemmas.

[Rule decoder](CDEBot/Lob/Selector.lean) · [Certificate field lemmas](CDEBot/Lob/Certs.lean)

## 2. Connect uniform scan correctness to execution (Lemma A.2)

- [x] Expose the existing `scanP_hit` result for the installed checker `S_*` in PA.
  Relate an accepted word of length at most the budget to an in-range shortlex rank,
  uniformly in the end code and budget.
- [x] Connect first acceptance and exhaustion to the interpreter’s traces and continuations.
  Prove termination in both cases, including budget zero, and recover the accepted word
  from the successful trace. Reuse this interface for the ladder, selector, and benchmarks.

[Arithmetic bounded search](CDEBot/Arith/BoundedSearch.lean) ·
[PA scan statement](CDEBot/Arith/ScanPA.lean) ·
[Word ranks](CDEBot/Arith/RankWordModel.lean) ·
[Scan traces](CDEBot/Arith/ScanModel.lean) ·
[Executable scan correspondence](CDEBot/Arith/ScanExecution.lean)

## 3. Verify one- and two-input certificate transformations (Lemma 2.2)

- [x] From a supplied PA proof of a fixed unary implication `∀ x, F(x) → G(x)`,
  construct the base, specialization, and modus ponens word. Prove uniformly in PA
  that it produces the exact end `[G]_k` and adds at most `c₀ + c₁ ℓ(k)` characters
  to its input. Derive the explicit cutoff for the half-to-full budget bound.
- [x] Verify the two-input version for `∀ x, F(x) → (G(x) → B(x))`. It must accept
  two independent certificates and use each once, with length bounded by
  `|w| + |v| + c′₀ + c′₁ ℓ(k)`. Cover closed premises and conclusions, in particular
  the literal `0 = 1` end used in Section 3. Make the unbounded correctness claim
  available for certificates obtained by replaying a trace.

[Bounded transforms](CDEBot/Lob/BoundedTransform.lean) ·
[One- and two-input maps](CDEBot/Arith/CertificateTransform.lean) ·
[Half-to-full PA theorem](CDEBot/Install/ClosedCertificate.lean) ·
[PA verification of schemes](CDEBot/Arith/Uniform.lean)

## 4. Prove uniform failure and simultaneous hits (Proposition 3.2 and Lemma 3.3)

Builds on milestone 3 and the existing half-budget lifting construction.

- [x] Turn a PA proof of uniform failure above a given cutoff for any unary target
  into a PA proof of `0 = 1`. Compute a budget and accepted instance certificate,
  and certify the finite check in PA. For two targets, lift their conjunction and
  project both hits at one budget. Cover the consequence for eventual defection
  when a cooperation search always runs and returns `C` on success.
- [x] Define the arithmetic formulas `H_F`, `Ev`, `Cof`, and `Cons` for a full-budget
  hit, eventual truth, cofinal truth, and absence of any certificate for `0 = 1`.
  Inside PA, transform a contradiction word of arbitrary length into eventual hits
  on any two fixed unary targets, with a threshold computed from its length and
  the transformation costs.
- [x] From a PA proof of cofinal failure of simultaneous hits, effectively obtain
  a proof of `Cons` and then a proof of `0 = 1` via the uniform miss for the
  constant contradiction target. Expose the proof transformations on PA proof codes.

[Uniform and cofinal search failure](CDEBot/Install/SearchFailure.lean) ·
[Half-budget lifting](CDEBot/Lob/HalfBudget.lean) ·
[Instance printer](CDEBot/Lob/Dovetail.lean)

## 5. Formalize ordered menus and first-search agreement (Definition 3.4 and Proposition 3.5)

Builds on milestones 2–4. The matching-first part can start with the existing installation.

- [x] Use one return predicate `R` and one action coding for all permutations of the
  fixed finite action set. Prove return-label coverage for printed ladders and compute
  a benchmark’s first eligible position `h` from its leaves. For a root at `i`, cover
  `h = i` whenever no fallback leaf precedes `aᵢ`. The manuscript allows `aᵢ` itself
  as a fallback leaf, so extend beyond the repo’s strictly later `Recognized` condition.
- [x] Prove the first-search table with literal end codes for an arbitrary fixed
  benchmark identifier and tree with a common budget in all tests, and for two
  ladders. In PA the left first return is equivalent to its hit, and a right first
  hit implies its return. Derive the converse for a benchmark when its fallback
  cannot return the root action. The object-language left equivalences and the
  right-hand implication are in `Install/OrderedPA.lean`.
  `benchmark_root_search_of_no_leaf_pa` proves the converse in PA whenever the
  fallback tree has no leaf returning the root action.
- [x] For matching first actions, compute a cutoff and a PA proof of the joint
  return on the tail. Cover projection to a benchmark’s individual target and
  exchange to the other ladder’s reversed joint target. Prove the shortest-word
  `Θ(log(k + 1))` bounds for both first searches. Verify the finite-family maximum
  cutoff, including all pairs of orders with the same first action, and the
  alternative cutoff computed by dovetailing over bounds and proof codes.
- [x] For different first actions, use simultaneous hits and PA determinism to
  prove `Cof(Agr) → Cons` for both right-program types. Verify the effective
  extraction of a PA proof of `0 = 1` from a proof of cofinal or eventual agreement.

[Existing permutation and benchmark theorems](CDEBot/Install/Theorems.lean) ·
[Benchmark returns](CDEBot/Install/OpponentReturn.lean) ·
[Same-first ladder exchange](CDEBot/Install/LadderExchange.lean) ·
[Logarithmic bounds](CDEBot/Lob/Logarithmic.lean) ·
[PA first-search and consistency statements](CDEBot/Install/OrderedPA.lean)

## 6. Prove the explicit fallback-tree cutoff lower bound (Section 3)

- [x] Instantiate the manuscript’s `Bₙ,ₖ` family with one `C` test followed by `n`
  `D` tests on the failure path, each with its own printed budget field. Prove that
  each target tested by either player costs at least `(n + 1) ℓ(k)` characters.
- [x] Use milestone 5 to show eventual `(C, C)` for each fixed `n`. Show that along
  `n = k` both players exhaust their searches and return `(E, E)` for all `k ≥ 1`,
  which rules out a cutoff independent of the fallback tree.

[The explicit fallback-tree family](CDEBot/Install/FallbackTree.lean) ·
[Existing comb constructions and length bounds](CDEBot/Abstract/Combs.lean)

## 7. Certify a return from its trace (Lemma A.3)

- [ ] Implement the primitive-recursive proof printer for ground instances of the
  trace-test graph. Verify the printer in PA, including binary numeral arithmetic,
  composition, and correctness of the intermediate proof codes by induction on
  the recursion counter.
- [x] For each fixed return template `Z(x) = R(U(x), T(x), a)`, specialize the PA
  bridge from the trace test to `Z`. `returnTraceTemplate_pa` proves that `Z`
  is equivalent to the existence of an accepting count for the exact source terms.
- [ ] Use the printer and certificate constructors to turn a trace and budget
  into a word ending in exactly `[Z]_k`.
- [ ] Prove in PA that the checker accepts the computed word whenever the trace
  test accepts. Derive `Z(x) → ∃ z, V(z, inst(⌜Z⌝, x))` uniformly in PA. The
  certificate can have arbitrary length because a player never has to find it in a scan.

For standard budgets, `proof_of_standard_template_trace` gives a PA proof of the
literal budget instance from an accepting count, and
`traceCertificateAt_template_complete` verifies termination of exact-end
certificate search. `finish_trace_certificate` verifies the primitive-recursive
step from an accepted certificate of the trace existential to an accepted
certificate ending in `[Z]_k` in every PA model. Producing the input certificate
from an accepting count remains open.

[Primitive-recursive function graphs](CDEBot/Arith/Trial/Compiler.lean) ·
[Ground arithmetic](CDEBot/Arith/Logic.lean) ·
[Return fixed point](CDEBot/Arith/Return.lean) · [Standard trace replay](CDEBot/Install/TraceReplay.lean) ·
[Exact certificate conclusion](CDEBot/Install/TraceCertificateFinish.lean)

## 8. Prove the agreement and CUPOD consistency equivalences (Propositions 3.6–3.7)

Both proofs use milestones 2–5. The common-default PA proof also uses milestone 7.

- [x] For two ladders with a common default, prove agreement at every standard
  budget by protection and produce PA proofs for each concrete budget from its traces.
- [ ] For different first actions, prove in PA that `Cons`, universal agreement,
  eventual agreement, and cofinal agreement are pairwise equivalent. For
  `Cons → ∀ x, Agr(x)`, obtain the joint certificate from the nondefault return’s
  scan and replay the other return’s trace. Combine the two words to certify
  `0 = 1` using determinism. Handle either player returning the nondefault action.
- [x] Instantiate literal CUPOD with success `D` and fallback `C`. Prove in PA
  that the ordinary ladder’s `(C, D)` outcome occurs exactly when both its `C`
  joint search and CUPOD’s individual `D` search hit. Combine the hit certificates
  using determinism to prove that `Cons` excludes this outcome at every budget.
  Use simultaneous hits for the reverse direction and obtain all four equivalences
  for excluding `(C, D)`.
- [x] Verify the concrete CUPOD budget-one outcome `(E, C)`.

`cupod_consistency_equivalences` gives the exact paired-hit equivalence and the
four PA implications connecting checker consistency and exclusion of `(C, D)`.
The implication from checker consistency to universal agreement for two
ladders is verified in `ladder_consistency_equivalences_of_replay` under the two
uniform replay premises `LadderReplay`. Discharging those premises requires the
printer from milestone 7.

[Actual-play protection](CDEBot/Abstract/Protection.lean) ·
[Literal benchmarks](CDEBot/Install/Benchmarks.lean) ·
[Budget-one proof](CDEBot/Install/BudgetOne.lean) ·
[Common-default agreement](CDEBot/Install/OrderedAgreement.lean)

## 9. Verify and install the arithmetic selector (Definitions 4.1–4.2 and Appendix A)

Builds on milestones 1 and 2.

- [x] Verify the arithmetic decoder of a rule's action and hexadecimal fields, the
  exact-end printer, and the checker on fixed rules with well-formed guards. Check
  that `Aₐ(x,u,v)` tests for a certificate of the selector’s return and that the
  rule consequent gives the opponent’s return.
- [x] Verify that the arithmetic guard evaluator recognizes the surface guard grammar
  and computes its truth at arbitrary PA-model assignments.
- [x] Verify both arithmetic joint searches, the zero-hit and singleton branches, and the
  double-hit scan. Prove selection of the first applicable rule in shortlex order
  and the `C` fallback on exhaustion. Also derive the standard-model exclusion
  of double hits from erasure and return determinism.
- [x] Install the return fixed point for ladders, literal benchmarks, the selector,
  and register programs. Prove its trace equation and determinism in PA and its
  standard-model agreement with executable semantics. Use its exact code and
  `S_*` in the searches and rule sentences.
- [ ] Connect the ordinary-program PA results to this installation so the
  paper-facing proofs use its literal targets.

[Arithmetic guards](CDEBot/Arith/SelectorGuard.lean) ·
[Arithmetic selector](CDEBot/Arith/SelectorLanguage.lean) ·
[Extended return predicate](CDEBot/Arith/SelectorReturn.lean) ·
[Executable return correspondence](CDEBot/Arith/SelectorExecution.lean) ·
[Existing concrete installation](CDEBot/Install/Concrete.lean)

`ruleEndP_nat` verifies the exact rule conclusion, `sat_individualHit_iff`
identifies the individual target in PA models, and `valid_paThm` erases a fixed
valid rule to PA. `ruleCertificate_in_model` verifies the certificate check for
a fixed well-formed rule in every PA model. `ruleFieldsP_nat` and
`ruleFieldsP_model` verify the shared lexical decoder for both hexadecimal fields
and the action. `selectorP_model` and `winnerActionP_model` verify the four
branches and the first applicable rank of the arithmetic rule trial.
`SelectorReturn.ret_paThm` and `ret_functional_paThm` prove the extended return
equation and determinism in PA. `SelectorReturn.returnSpec` verifies executable
returns for the selector and ordinary interpreter branches, including register
sources. Its selector case uses `no_double_joint_words` and the exact joint scan
correspondence `scanP_iff_search`. In PA models, `ret_model` and
`ordinary_ret_model` take the installed menu as a parameter, so different
orders of that menu can use a common return code.

## 10. Prove finite selection in PA (Lemma 4.4)

Builds on milestone 9 and effective erasure from Lemma A.1.

- [x] Use one fixed applicable rule that fits the budget to bound all possible
  winners by its fixed shortlex prefix, even at arbitrary model budgets.
- [x] For fixed candidates, reject malformed lexical fields and verify the exact
  certificate check and individual hit. Derive the opponent's response given
  correctness of the guard evaluator on the candidate.
- [x] Use the guard correspondence from milestone 9 to discharge the prefix response
  premise of `finite_selection_of_prefix`.
- [x] Use PA return determinism to identify the winning action and exhibit the
  selector’s return under the lemma’s rule, budget, joint-hit, guard, and
  individual-hit hypotheses. Include the singleton case.

[Prefix bound in arithmetic](CDEBot/Arith/BoundedSearch.lean) ·
[Finite selection from a certified prefix](CDEBot/Arith/SelectorReturn.lean) ·
[PA finite selection](CDEBot/Arith/SelectorPA.lean)

`fixed_rule_trial_model` characterizes an active fixed rule with a well-formed
guard. `fixed_trial_response` proves the opponent's return when the guard evaluator
soundly recognizes a true guard. `finite_selection_of_certified_prefix` proves
the selector's return when the supplied rule succeeds and those responses are
available throughout the fixed prefix. `finite_selection_model` obtains the
prefix responses from guard correctness. `finite_selection_pa` proves the
universally closed implication for each fixed valid rule in PA.

## 11. Compile the register benchmarks and prove their outcomes (Proposition 4.3)

Instruction compilation can start alongside milestone 10. The outcome proof uses
milestones 3, 9, and 10.

- [ ] Compile DUPOC, EUPOD, and CUPOD to actual guest register instructions. Prove
  block correctness in PA, including input preservation and loop termination.
- [x] Package fixed instruction lists with the zero marker and budget data. Verify
  opacity, budget recovery including `k = 0`, and the literal source terms for
  the guards and encounters.
- [ ] Prove success and exhaustion behavior for each compiled benchmark under the
  shared `R` and `S_*`. Produce a fixed valid response-rule word for each benchmark’s
  success action and verify its exact conclusion.
- [ ] Above the projection cutoff and the applicable rule length, use the joint
  and individual hits to establish the half-budget premise for each encounter.
  Lift to a computable common cutoff for `(C, C)` with register DUPOC and `(D, D)`
  with register EUPOD and CUPOD. Prove register CUPOD’s `C` fallback against an
  unconditional cooperator at every budget.

[Arithmetic benchmark bodies](CDEBot/Arith/RegisterBenchmark.lean) ·
[Guest register instructions](CDEBot/Statements/Guest/RegisterMachine.lean) ·
[Register execution in PA models](CDEBot/Arith/RegisterRun.lean) ·
[Source encoding](CDEBot/Statements/Guest/RegisterBenchmark.lean) ·
[Literal names](CDEBot/Abstract/SelectorNames.lean)

The source format has verified standard opacity. `budgetP_sourceM` and
`prefix_fetch_model` verify budget recovery and instruction fetches at arbitrary
model budgets, including zero. `sourceGuard_model` verifies the literal source
guard in every PA model. `RegisterProg.stepM_register_fetch` connects the packed
source to the interpreter's execution step, and `clear_register_run` verifies a
decrement loop for arbitrary model-valued registers. The arithmetic benchmark
bodies still need verified compilation to guest instructions.

## 12. Expose the first construction and shared lemmas in manuscript form

Much of this milestone reuses existing proofs. The final statements should use the
same closed installation as the ordered menus and selector.

- [x] Expose Definitions 1.1–1.3 and Lemma 2.1 with the exact target syntax, the
  three literal benchmarks, and the naming of all budget fields. Prove Lemma 1.5
  for every opponent in actual play, including that the label check skips no hit
  and a nondefault return forces a matching opponent return.
- [x] Expose Lemma 3.1 with its effective PA tail proof, cutoff, and instance
  printer. Assemble Theorem 1.4 with one computable cutoff, the four shortest-word
  bounds, and the two stated budget-one outcomes.
- [x] Expose Appendix A’s naming and checker constructions and Lemma A.1. Include
  effective erasure to PA and exact quotation with its linear character bound.

[Literal targets](CDEBot/Arith/JointPrintModel.lean) ·
[Protection](CDEBot/Abstract/Protection.lean) ·
[Concrete theorems](CDEBot/Install/Theorems.lean) ·
[Budget-one outcomes](CDEBot/Install/BudgetOne.lean) ·
[Verifier](CDEBot/Arith/Verifier.lean) · [Quotation](CDEBot/Lob/Quotation.lean)

`cdebot_literal` packages the first construction for the closed ordinary
installation. `ladderMap_first_joint` proves that the label check preserves the
first successful actual search. The shared selector installation remains part of
milestone 9.

## 13. Build, audit, and index the final formalization

- [x] Index the numbered manuscript results, Appendix A constructions, and the
  unnumbered cutoff and budget-one claims. Record which claims still need proofs.
- [ ] Check that every PA claim has a proof in the repo’s object-language calculus
  and that each effective claim supplies a verified construction or algorithm.
- [x] Import the checked paper-facing modules in `CDEBot.lean` and audit their
  tagged declarations with `lake build` and `lake env lean CDEBot/Audit.lean`.
- [ ] Repeat the audit after the remaining proofs are integrated. Verify that
  each final statement discharges its installation, checker, and compiler
  hypotheses and uses only the allowed Lean axioms.

The current full build passes. The audit checks 98 headline declarations and
finds only `propext`, `Classical.choice`, and `Quot.sound`.

[Library imports](CDEBot.lean) · [Audit entry point](CDEBot/Audit.lean) ·
[Allowed axioms](CDEBot/Meta/AxiomAudit.lean)

### Manuscript declaration index

The ordinary PA theorems use the closed installation `Install.dC m`.
`Arith.SelectorReturn.returnSpec` covers ordinary and selector execution with the
extended return formula over the naturals. Using that formula in the ordinary
PA theorems is tracked in milestone 9.

| Manuscript result | Lean declarations and remaining work |
| --- | --- |
| Definition 1.1, targets and searches | `Surface.name`, `Interpreter.queryX`, `queryJ`, `search`, and `Install.hit` for the unary arithmetic version. |
| Definition 1.2, literal benchmarks | `Install.du`, `eu`, `cu`, and `printed_single_fallback`. |
| Definition 1.3, the ladder | `Guest.ret`, `Guest.Canonical.ladder`, `Interpreter.ladderMap`, and `Abstract.actionAdequacy`. |
| Theorem 1.4 and budget-one rows | `Install.cdebot_literal` and `Install.budget_one`. `Lob.premise_words` constructs the two instance-word printers for each encounter. |
| Lemma 1.5, actual-play priority and protection | `Abstract.ladderMap_first_joint` and `Abstract.theorem2_1`. |
| Lemma 2.1, literal targets | `Arith.opponentJoint_uniform`, `Arith.ladderJoint_uniform`, `Arith.query_codes_at_budget_action`, `Arith.ladderJoint_code`. |
| Lemma 2.2, certificate transformations | `Install.halfBudget_transform_pa`, `Lob.bounded_transform_of_proof` and the two-input constructions in `Arith/CertificateTransform.lean`. |
| Lemma 3.1, half-budget lifting | `Install.lemma17_dC`, `Lob.halfBudget_tail`, `Lob.tailPrinter` and `Lob.decode_tailWord`. |
| Proposition 3.2, uniform failure | `Install.uniform_failure`, `uniform_failure_two`, `uniform_defection_failure`, `contradictionPayloadAt_of_payload`. |
| Lemma 3.3, simultaneous hits | `Install.simultaneous_hits`. |
| Definition 3.4, ordered menus | `Lob.menugood_perm`, `Abstract.ret_ladder`, `Lob.firstEligibleIndex`, `Lob.firstEligibleIndex_eq_root`. |
| Proposition 3.5, first searches and agreement | `Install.ladder_first_search_pa`, `benchmark_first_search_pa`, `benchmark_root_search_pa`, `benchmark_root_search_of_no_leaf_pa`, `firstEligible_closedPremise`, `firstEligible_tail_dC`, `ladderExchange_dC`, `ladder_pair_shortest`, `ladder_cofinal_agreement`, and `benchmark_cofinal_agreement`. |
| Finite and dovetailed cutoffs | `Lob.common_cutoff`, `Install.corollary20_dC`, `Lob.dovetail_complete`, `Lob.dovetailPrinter`. |
| Explicit fallback-tree lower bound | `Install.fallbackBenchmark_name_length`, `fallbackBenchmark_goal_length`, `fallbackBenchmark_tail`, `fallbackBenchmark_diagonal`, `fallbackBenchmark_no_uniform_cutoff`. |
| Proposition 3.6, common default | `Install.ladder_common_default_standard` and `ladder_common_default_proofs` cover standard budgets. `ladder_consistency_equivalences_of_replay` proves the PA equivalences given the two uniform replay premises. |
| Proposition 3.7, literal CUPOD | `Install.cu`, `cupod_budget_one`, `cupod_bad_impossible_standard`, and `cupod_consistency_equivalences`. |
| Definition 4.1, certified response | `Guest.Selector.Rule.decode_encode`, `Language.ruleEnd`, `Arith.SelectorLanguage.ruleFieldsP_model`, `ruleTrialP`, `valid_paThm`, and `Arith.SelectorGuard.testP_iff_encoded` for guard correctness in PA models. |
| Definition 4.2, selector | `Guest.Selector.Language.select`, `Arith.SelectorLanguage.selectorP`, `winnerActionP_model`, `Arith.SelectorReturn.retFormula`, `ret_paThm`, `returnSpec` and `no_double_joint_words`. |
| Proposition 4.3, opaque encounters | `Guest.RegisterBenchmark.programNumber`, `source_name` and `ret_source`, and `Arith.RegisterBenchmark.budgetP_sourceM`, `prefix_fetch_model`, `sourceGuard_model` and `responseP_model`. `Arith.RegisterProg.stepM_register_fetch` and `clear_register_run` verify instruction execution and the decrement loop. Benchmark compilation, fixed rule certificates and outcomes remain. |
| Lemma 4.4, finite selection | `Arith.SelectorReturn.finite_selection_pa` proves the implication in PA; `finite_selection_model` uses `SelectorGuard.testP_iff_encoded` for the fixed shortlex prefix. |
| Appendix A, naming and syntax | `Abstract.literalRetraction`, `Arith.literalRetraction_pa`, `Arith.ladderName_value`, `Arith.opponentName_value` and the literal name templates in `Abstract/SelectorNames.lean`. |
| Appendix A, checker construction | `Arith.Verifier.verifier`, `verifierIff`, `CertProg.checkCP`, and the constructor and instance-word proofs in `Lob/Certs.lean`. |
| Lemma A.1, erasure and quotation | `Arith.Verifier.decode_paThm`, `Arith.payload_of_paThm`, `Lob.boundedQuotation`, `Lob.length_quot_le`. |
| Appendix A, execution predicate and determinism | `Arith.ret_paThm`, `ret_functional_paThm`, and `returnSpec` for the ordinary interpretation. `Arith.SelectorReturn.ret_paThm`, `ret_functional_paThm`, and `returnSpec` cover the extended predicate. |
| Lemma A.2, scan correctness | `Arith.scanCorrectness_pa`, `RunProg.iterM_closedScan`. |
| Lemma A.3, trace replay | `Arith.returnTraceTemplate_pa` verifies the trace-graph bridge. `Install.proof_of_standard_template_trace` and `traceCertificateAt_template_complete` cover concrete accepting counts for unary templates. `Install.finish_trace_certificate` verifies the exact-end transformation once the trace existential is certified. PA-internal printing from an accepting count remains. |

## Remaining work

The trace printer, shared installation, and register compilation can proceed
independently. The numbered references below point to the milestones above.

### Uniform trace replay and common-default agreement (7–8)

- [ ] Implement a primitive-recursive printer for proofs of ground trace checks in
  the installed PA proof calculus. Verify the numeral arithmetic, composition, and
  recursion steps, including that the intermediate proof codes pass the checker.
- [ ] Use the trace-graph bridge and certificate constructors to print a word whose
  end is exactly `[Z]_k`. Prove in PA that every accepting count produces an
  accepted word at that end. There is no encounter-budget bound on this word.
- [ ] Use Lemma A.3 to discharge both `LadderReplay` premises of
  `ladder_consistency_equivalences_of_replay`. Expose Proposition 3.6 as a PA
  theorem equating checker consistency with universal, eventual, and cofinal
  agreement for different-first ladders with a common default.

[Trace-check graph](CDEBot/Arith/Return.lean) ·
[Certificate replay](CDEBot/Install/TraceReplay.lean) ·
[Common-default PA theorem](CDEBot/Install/OrderedPA.lean)

### Guard correctness and finite selection (9–10)

- [x] Prove that `SelectorGuard.testP` rejects malformed guard words and agrees with
  the truth of the decoded guard at arbitrary PA-model assignments. Cover every
  term constructor in the guard signature, equality, strict inequality, and
  conjunction.
- [x] Use the guard proof with `fixed_rule_trial_model` and `fixed_trial_response`
  to certify the supplied rule and every applicable candidate in its fixed
  shortlex prefix. Prove Lemma 4.4 in PA under its valid-rule, budget, joint-hit,
  true-guard, and individual-hit hypotheses, covering both singleton and double hits.

[Guard evaluator](CDEBot/Arith/SelectorGuard.lean) ·
[Fixed-rule checks](CDEBot/Arith/SelectorExecution.lean) ·
[Finite-selection proof](CDEBot/Arith/SelectorPA.lean)

### Shared return predicate in the ordinary PA proofs (9 and 12)

- [ ] Prove the ordinary ladder and tree execution lemmas with the extended return
  code installed. Use that exact code and `S_*` to print and check the individual
  and joint targets. Preserve one action coding across the ordered menus of each
  fixed action set.
- [ ] Carry the ordinary-program results in Sections 1–3 through the shared
  installation, including the cutoff, first-search, and checker-consistency
  results. Check that the paper-facing statements use the literal targets of that
  installation.

[Ordinary installation](CDEBot/Install/Concrete.lean) ·
[Extended return predicate](CDEBot/Arith/SelectorReturn.lean) ·
[Ordered-menu PA theorems](CDEBot/Install/OrderedPA.lean)

### Opaque register benchmarks (11)

- [ ] Compile the three benchmark bodies to guest register instructions. Prove
  termination, preservation of the input codes, and success and exhaustion
  behavior in PA. Use the verified source encoding and fetch lemmas to connect
  the compiled prefixes to the packed sources for every budget.
- [ ] Under the shared return predicate and checker, produce a fixed valid
  response-rule certificate with the literal guard and exact conclusion for
  each compiled benchmark. Use finite selection and the certificate projections
  to prove the half-budget premises and compute a common cutoff.
- [ ] Prove Proposition 4.3's three encounters above that cutoff, with `(C, C)` for
  register DUPOC and `(D, D)` for register EUPOD and CUPOD. Prove register CUPOD's
  `C` return against an unconditional cooperator at every budget.

[Guest register instructions](CDEBot/Statements/Guest/RegisterMachine.lean) ·
[Register execution in PA models](CDEBot/Arith/RegisterRun.lean) ·
[Arithmetic benchmark bodies and packed sources](CDEBot/Arith/RegisterBenchmark.lean)

### Final coverage and audit (13)

- [ ] Update the declaration index after integrating the remaining results. Check
  that every manuscript PA claim has an object-language proof and that each
  effective claim has its verified algorithm or construction.
- [ ] Import and tag the final manuscript-facing results. Run `lake build` and
  `lake env lean CDEBot/Audit.lean`, verify that the installation, guard, replay,
  and compiler premises are discharged, and record the final audit count.
