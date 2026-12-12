# Manuscript declaration index

This index maps the results of *A bounded proof-search solution to the CDEBot problem*
to their Lean declarations. [Read the paper](Bounded_proof_search_and_CDEBot.pdf)

The revised manuscript's ordinary programs use `Install.dShared m`.
`Arith.SelectorReturn.returnSpec` covers ordinary and selector execution over
the naturals with the shared return formula. General certificate transformations
are parameterized by their literal formulas and use the same checker.

| Manuscript result | Lean declarations |
| --- | --- |
| Definition 1.1, targets and searches | `Surface.name`, `Interpreter.queryX`, `queryJ`, `search`, and `Install.hit` for the unary arithmetic version. |
| Definition 1.2, literal benchmarks | `Install.du`, `eu`, `cu`, and `printed_single_fallback`. |
| Definition 1.3, the ladder | `Guest.ret`, `Guest.Canonical.ladder`, `Interpreter.ladderMap`, and `Abstract.actionAdequacy`. |
| Theorem 1.4 and budget-one rows | `Install.cdebot_literal` and `Install.budget_one`. `Lob.premise_words` constructs the two instance-word printers for each encounter. |
| Lemma 1.5, actual-play priority and protection | `Install.shared_ladderMap_first_joint` and `shared_ladder_protection`. |
| Lemma 2.1, literal targets | `Arith.opponentJoint_uniform`, `Arith.ladderJoint_uniform`, `Arith.query_codes_at_budget_action`, `Arith.ladderJoint_code`. |
| Lemma 2.2, certificate transformations | `Install.halfBudget_transform_pa`, `Lob.bounded_transform_of_proof` and the two-input constructions in `Arith/CertificateTransform.lean`. |
| Lemma 3.1, half-budget lifting | `Install.halfBudget_lifting_shared`, `Lob.halfBudget_tail`, `Lob.tailPrinter` and `Lob.decode_tailWord`. |
| Proposition 3.2, uniform failure | `Install.uniform_failure`, `uniform_failure_two`, `uniform_defection_failure`, `contradictionPayloadAt_of_payload`. |
| Lemma 3.3, simultaneous hits | `Install.simultaneous_hits`. |
| Definition 3.4, ordered menus | `Lob.menugood_perm`, `Abstract.ret_ladder`, `Lob.firstEligibleIndex`, `Lob.firstEligibleIndex_eq_root`. |
| Proposition 3.5, first searches and agreement | `Install.ladder_first_search_shared_pa`, `benchmark_first_search_shared_pa`, `benchmark_root_search_pa`, `benchmark_root_search_of_no_leaf_pa`, `firstEligible_sharedPremise`, `firstEligible_tail_shared`, `ladderExchange_shared`, `ladder_pair_shortest`, `ladder_cofinal_agreement`, and `benchmark_cofinal_agreement`. |
| Finite and dovetailed cutoffs | `Lob.common_cutoff`, `Install.firstEligible_family_tail`, `ladder_common_first_cutoff_shared`, `Lob.dovetail_complete`, and `Lob.dovetailPrinter`. |
| Explicit fallback-tree lower bound | `Install.fallbackBenchmark_name_length`, `fallbackBenchmark_goal_length`, `fallbackBenchmark_tail`, `fallbackBenchmark_diagonal`, `fallbackBenchmark_no_uniform_cutoff`. |
| Proposition 3.6, common default | `Install.ladder_common_default_standard` and `ladder_common_default_proofs` cover standard budgets. `Install.ladder_replay` supplies both replay premises of `ladder_consistency_equivalences`, which proves the PA equivalences. |
| Proposition 3.7, literal CUPOD | `Install.cu`, `cupod_budget_one`, `cupod_bad_impossible_standard`, and `cupod_consistency_equivalences`. |
| Definition 4.1, certified response | `Guest.Selector.Rule.decode_encode`, `Language.ruleEnd`, `Arith.SelectorLanguage.ruleFieldsP_model`, `ruleTrialP`, `valid_paThm`, and `Arith.SelectorGuard.testP_iff_encoded` for guard correctness in PA models. |
| Definition 4.2, selector | `Guest.Selector.Language.select`, `Arith.SelectorLanguage.selectorP`, `winnerActionP_model`, `Arith.SelectorReturn.retFormula`, `ret_paThm`, `returnSpec` and `no_double_joint_words`. |
| Proposition 4.3, opaque encounters | `Install.registerProgram`, `Arith.RegisterProg.compiled_inputs_preserved`, `compiled_halt`, `Install.register_benchmark_model`, `register_rule_certificate`, `register_halfBudget_premise`, `register_benchmark_dovetail`, `selector_register_outcomes`, and `register_cupod_cooperates`. `Guest.RegisterBenchmark.ret_source` proves opacity of the packed sources. |
| Lemma 4.4, finite selection | `Arith.SelectorReturn.finite_selection_pa` proves the implication in PA; `finite_selection_model` uses `SelectorGuard.testP_iff_encoded` for the fixed shortlex prefix. |
| Appendix A, naming and syntax | `Abstract.literalRetraction`, `Arith.literalRetraction_pa`, `Arith.ladderName_value`, `Arith.opponentName_value` and the literal name templates in `Abstract/SelectorNames.lean`. |
| Appendix A, checker construction | `Arith.Verifier.verifier`, `verifierIff`, `CertProg.checkCP`, and the constructor and instance-word proofs in `Lob/Certs.lean`. |
| Lemma A.1, erasure and quotation | `Arith.Verifier.decode_paThm`, `Arith.payload_of_paThm`, `Lob.boundedQuotation`, `Lob.length_quot_le`. |
| Appendix A, execution predicate and determinism | `Arith.ret_paThm`, `ret_functional_paThm`, and `returnSpec` for the ordinary interpretation. `Arith.SelectorReturn.ret_paThm`, `ret_functional_paThm`, and `returnSpec` cover the extended predicate. |
| Lemma A.2, scan correctness | `Arith.scanCorrectness_pa`, `RunProg.iterM_closedScan`. |
| Lemma A.3, trace replay | `Install.GroundCertificate.program_printer` and `Install.ground_test_printer` certify the ground check. `Install.return_replay_printer` prints the exact shared return end, and `Install.return_trace_replay_pa` proves uniform verification in PA. |
