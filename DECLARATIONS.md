# Manuscript declaration index

This index maps the results of *A bounded proof-search solution to the CDEBot problem*
to Lean. Declaration names below omit the common prefix `CDEBot.`. All the modules are
available through `import CDEBot`. [Read the paper](Bounded_proof_search_and_CDEBot.pdf)

The manuscript's installation is `Install.dShared m`. The fixed checker is
`Arith.Verifier.verifier false Arith.gsC`, and the shared return predicate is
`Arith.SelectorReturn.retFormula Arith.gsC m`. The same predicate builds the literal
search targets for ladders, benchmarks, the selector, and register programs.

| Manuscript result | Lean declarations |
| --- | --- |
| Definition 1.1, targets and searches | `Surface.name` in [Name.lean](CDEBot/Statements/Surface/Name.lean), `Interpreter.queryX` and `Interpreter.queryJ` in [Config.lean](CDEBot/Statements/Interpreter/Config.lean), `Interpreter.search` in [Ladder.lean](CDEBot/Statements/Interpreter/Ladder.lean), and the PA hit formula `Install.hit` in [SearchFailure.lean](CDEBot/Install/SearchFailure.lean). |
| Definition 1.2, literal benchmarks | `Install.du`, `Install.eu`, `Install.cu`, and `Install.printed_single_fallback` in [Benchmarks.lean](CDEBot/Install/Benchmarks.lean). |
| Definition 1.3, the ladder | `Guest.ret` in [Literal.lean](CDEBot/Statements/Guest/Literal.lean), the source printer `Guest.ladder` in [Recognizer.lean](CDEBot/Statements/Guest/Recognizer.lean), and `Interpreter.ladderMap` in [Ladder.lean](CDEBot/Statements/Interpreter/Ladder.lean). `Abstract.actionAdequacy` connects the map to the interpreter in [Abstract/Ladder.lean](CDEBot/Abstract/Ladder.lean). |
| Theorem 1.4, CDEBot and the budget-one outcomes | `Install.cdebot_literal` and `Install.budget_one` in [LiteralEncounters.lean](CDEBot/Install/LiteralEncounters.lean). `Install.benchmark_return_labels` computes the labels in [Benchmarks.lean](CDEBot/Install/Benchmarks.lean). `Lob.premise_words` prints both certificates in [Logarithmic.lean](CDEBot/Lob/Logarithmic.lean), and `Lob.search_length_le` proves minimality in [Scan.lean](CDEBot/Lob/Scan.lean). |
| Lemma 1.5, actual-play priority and protection | `Install.shared_ladderMap_first_joint`, `Install.shared_partner_of_ladder`, and `Install.shared_ladder_protection` in [SharedReturn.lean](CDEBot/Install/SharedReturn.lean). |
| Lemma 2.1, literal targets | `Arith.ladderName_subst`, `Arith.opponentName_subst`, `Arith.opponentJoint_uniform`, and `Arith.ladderJoint_uniform` in [JointTemplate.lean](CDEBot/Arith/JointTemplate.lean). `Arith.query_codes_at_budget_action` and `Arith.ladderJoint_code` give the code identities in [JointPrintModel.lean](CDEBot/Arith/JointPrintModel.lean). |
| Lemma 2.2, certificate transformations | `Install.halfBudget_transform_pa` in [ClosedCertificate.lean](CDEBot/Install/ClosedCertificate.lean). The one- and two-input maps are verified by `Arith.CertProg.transformM_accept`, `Arith.CertProg.transformM_length`, `Arith.CertProg.transformTwoM_accept`, and `Arith.CertProg.transformTwoM_length` in [CertificateTransform.lean](CDEBot/Arith/CertificateTransform.lean). Inequality (3) is `Lob.thresholds` in [Length.lean](CDEBot/Lob/Length.lean) and `Arith.InstProg.thresholdM` in [LengthModel.lean](CDEBot/Arith/LengthModel.lean). |
| Lemma 3.1, half-budget lifting | `Lob.halfBudget_tail` gives the PA tail proof and `Lob.halfBudgetLifting` includes the logarithmic instance-word printer in [HalfBudget.lean](CDEBot/Lob/HalfBudget.lean). `Install.halfBudget_lifting_shared` specializes the result to the paper's installation in [SharedReturn.lean](CDEBot/Install/SharedReturn.lean). |
| Proposition 3.2, uniform failure | `Install.uniform_failure`, `Install.uniform_failure_two`, `Install.uniform_defection_failure`, and `Install.contradictionPayloadAt_of_payload` in [SearchFailure.lean](CDEBot/Install/SearchFailure.lean). |
| Lemma 3.3, simultaneous hits | `Install.simultaneous_hits` and `Install.cofinal_failure` in [SearchFailure.lean](CDEBot/Install/SearchFailure.lean). |
| Definition 3.4, ordered menus | `Installed.menugood` in [Menu.lean](CDEBot/Statements/Menu.lean), `Claims.opponent` in [Support.lean](CDEBot/Statements/Claims/Support.lean), and `Lob.FirstEligible` and `Lob.firstEligibleIndex` in [Coordinate.lean](CDEBot/Lob/Coordinate.lean). |
| Proposition 3.5, first searches and agreement | `Install.ladder_first_search_shared_pa`, `Install.benchmark_first_search_shared_pa`, `Install.ladder_cofinal_agreement`, and `Install.benchmark_cofinal_agreement` in [OrderedPA.lean](CDEBot/Install/OrderedPA.lean). `Install.firstEligible_joint_tail` and `Install.ladder_pair_joint_tail` give the PA tail proofs in the matching cases. `Install.firstEligible_tail_shared` and `Install.ladder_pair_shortest` give the returns and shortest-word bounds. [SharedReturn.lean](CDEBot/Install/SharedReturn.lean) · [Cutoffs.lean](CDEBot/Install/Cutoffs.lean) |
| Section 3, finite and dovetailed cutoffs | `Install.firstEligible_family_tail` in [Cutoffs.lean](CDEBot/Install/Cutoffs.lean), `Install.ladder_common_first_cutoff_shared` in [SharedReturn.lean](CDEBot/Install/SharedReturn.lean), and `Lob.dovetailPrinter` in [Dovetail.lean](CDEBot/Lob/Dovetail.lean). |
| Section 3, explicit fallback-tree lower bound | `Install.fallbackBenchmark_goal_length`, `Install.fallbackBenchmark_tail`, `Install.fallbackBenchmark_diagonal`, and `Install.fallbackBenchmark_no_uniform_cutoff` in [FallbackTree.lean](CDEBot/Install/FallbackTree.lean). |
| Proposition 3.6, common default | `Install.ladder_common_default_standard` and `Install.ladder_common_default_proofs` cover standard budgets in [OrderedAgreement.lean](CDEBot/Install/OrderedAgreement.lean). `Install.ladder_consistency_equivalences` proves the cycle of PA implications in [TraceGraphCertificate.lean](CDEBot/Install/TraceGraphCertificate.lean). |
| Proposition 3.7, literal CUPOD | `Install.cupod_consistency_equivalences` in [OrderedPA.lean](CDEBot/Install/OrderedPA.lean), `Install.cupod_bad_impossible_standard` in [OrderedAgreement.lean](CDEBot/Install/OrderedAgreement.lean), and `Install.cupod_budget_one` in [LiteralEncounters.lean](CDEBot/Install/LiteralEncounters.lean). |
| Definition 4.1, certified response rules | `Guest.Selector.Language.ruleEnd` in [Selector.lean](CDEBot/Statements/Guest/Selector.lean), `Guest.Selector.Rule.decode_encode` in [Lob/Selector.lean](CDEBot/Lob/Selector.lean), `Arith.SelectorLanguage.valid_paThm` in [SelectorLanguage.lean](CDEBot/Arith/SelectorLanguage.lean), and `Arith.SelectorGuard.testP_iff_encoded` in [SelectorGuard.lean](CDEBot/Arith/SelectorGuard.lean). |
| Definition 4.2, the selector | `Guest.Selector.Language.select` in [Selector.lean](CDEBot/Statements/Guest/Selector.lean), `Arith.SelectorLanguage.selectorP` and `Arith.SelectorLanguage.winnerActionP_model` in [SelectorLanguage.lean](CDEBot/Arith/SelectorLanguage.lean), and `Arith.SelectorReturn.no_double_joint_words` in [SelectorReturn.lean](CDEBot/Arith/SelectorReturn.lean). |
| Proposition 4.3, opaque encounters | `Install.registerProgram`, `Install.register_rule_certificate`, `Install.register_benchmark_dovetail`, `Install.selector_register_outcomes`, and `Install.register_cupod_cooperates` in [OpaqueBenchmarks.lean](CDEBot/Install/OpaqueBenchmarks.lean). `Arith.RegisterProg.compiled_inputs_preserved` and `Arith.RegisterProg.compiled_halt` verify the compiler in [RegisterExecution.lean](CDEBot/Arith/RegisterExecution.lean). `Guest.RegisterBenchmark.ret_source` gives the packed sources' conservative labels in [SelectorNames.lean](CDEBot/Abstract/SelectorNames.lean). |
| Lemma 4.4, finite selection | `Arith.SelectorReturn.finite_selection_pa` and `Arith.SelectorReturn.finite_selection_model` in [SelectorPA.lean](CDEBot/Arith/SelectorPA.lean). |
| Appendix A, naming and syntax | `Abstract.literalRetraction` in [Names.lean](CDEBot/Abstract/Names.lean), `Arith.literalRetraction_pa` in [LiteralRetraction.lean](CDEBot/Arith/LiteralRetraction.lean), and the literal name templates in [SelectorNames.lean](CDEBot/Abstract/SelectorNames.lean). |
| Appendix A, checker construction | `Arith.Verifier.verifier` and `Arith.Verifier.verifier_paThm` in [Verifier.lean](CDEBot/Arith/Verifier.lean), and `Arith.Verifier.verifierIff` in [Uniform.lean](CDEBot/Arith/Uniform.lean). `Arith.CertProg.checkCP` and `Arith.CertProg.checkCP_nat` give the arithmetic checker and its agreement with the executable decoder in [CertProg.lean](CDEBot/Arith/CertProg.lean). |
| Lemma A.1, erasure and quotation | `Arith.Verifier.decode_paThm` in [Verifier.lean](CDEBot/Arith/Verifier.lean). `Lob.boundedQuotation` includes exact quotation and its linear bound in [Quotation.lean](CDEBot/Lob/Quotation.lean). |
| Appendix A, execution predicate and determinism | `Arith.SelectorReturn.retFormula`, `Arith.SelectorReturn.ret_paThm`, and `Arith.SelectorReturn.ret_functional_paThm` in [SelectorReturn.lean](CDEBot/Arith/SelectorReturn.lean). `Arith.SelectorReturn.returnSpec` and `Install.shared_return_nat` connect it to standard-model execution in [SelectorExecution.lean](CDEBot/Arith/SelectorExecution.lean) and [SharedReturn.lean](CDEBot/Install/SharedReturn.lean). |
| Lemma A.2, scan correctness | `Arith.BoundedSearch.scanCorrectness_pa` in [ScanPA.lean](CDEBot/Arith/ScanPA.lean), `Arith.BoundedSearch.scanP_iff_search` in [ScanExecution.lean](CDEBot/Arith/ScanExecution.lean), and `Arith.RunProg.iterM_closedScan` in [ScanModel.lean](CDEBot/Arith/ScanModel.lean). |
| Lemma A.3, trace replay | `Install.GroundCertificate.program_printer` and `Install.ground_test_printer` verify ground computations in [GraphArithmetic.lean](CDEBot/Install/GraphArithmetic.lean) and [TraceGround.lean](CDEBot/Install/TraceGround.lean). `Install.return_replay_printer` and `Install.return_trace_replay_pa` certify the exact return end in [TraceGraphCertificate.lean](CDEBot/Install/TraceGraphCertificate.lean). |

## Reading the Lean statements

- **Provability.** `Claims.paThm` uses Foundation's Peano arithmetic. For the shared
  installation, `d.Thm F` means PA proves the translation of the surface formula `F`.
  `Install.contradictionEnd` is the sentence `0 = 1`.
- **Model statements.** Parts of the arithmetic reasoning are stated directly in arbitrary
  models, including the code identities of Lemma 2.1, the certificate length estimates of
  Lemma 2.2, and the compiled executions of Proposition 4.3. Theorems ending in `_pa` or `_paThm` in the table express provability.
- **Cutoffs.** The outcome theorems quantify over a natural-number cutoff. The dovetail
  results separately prove that a search over cutoff and PA proof payload pairs finds a
  tail proof. Specializing the proof and bounding its printer cost gives a computable budget
  threshold. The construction imposes no time bound on that search.
- **Search and length.** The wire alphabet is the 100 ASCII characters of Python's
  `string.printable`, in that order. The executable scan omits the empty word at positive
  budgets, since the checker rejects it. A length bound `len z ≤ β` is encoded as
  `len z < S β`. The first accepted word in shortlex order has minimum length.
  [Words.lean](CDEBot/Statements/Words.lean) · [Scan.lean](CDEBot/Lob/Scan.lean)
- **Outcomes.** An equality `Out I m s t = ({a}, {b})` says that the sets of returned
  actions are singletons, with `s` returning `a` against `t` and `t` returning `b` against
  `s`. The selector outcomes use the corresponding two return statements.
- **Trace witnesses.** The PA encoding checks a deterministic run for a given number of steps.
  `Arith.returns_iff_iterate` proves equivalence with configuration-list witnesses in the
  standard model. The trace replay printer takes this count and the budget as inputs.
  [RunTrace.lean](CDEBot/Arith/RunTrace.lean) · [TraceGraphCertificate.lean](CDEBot/Install/TraceGraphCertificate.lean)
