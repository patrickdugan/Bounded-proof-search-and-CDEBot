# CDE-12: source-derived upstream PA wire bridge

Base CDE-11 69e4407fb48bf01593953f53ef141f1de10311fd; tested source/results commit f9c04ccc69531e446ec6b666361a00ecbba2f882. Upstream Sheridan pin 10d28d81e67c5d8907b804326211042880934c62. Status: **PASS_RESTRICTED in the independently replayed JS source port; actual Lean decoder execution remains UNQUALIFIED.** Full universal LP-to-PA certificate compilation is incomplete. Root, research/, target and CDEBot/ AGENTS.md checked and absent. No upstream files changed.

## 1. Actual upstream language and proof boundary

The work returns from the CDE-07–11 standalone rational-witness calculus to Sheridan's own concrete surface wire grammar. Source inspected at the pin:

- CDEBot/Statements/Surface/Term.lean, Formula.lean, Reader.lean: ordinary syntax, Horner numerals, de Bruijn binding/substitution, hexadecimal fields, nullary declarations and classical lowering.
- CDEBot/Statements/Surface/Payload.lean: ordinary Hilbert records A/M/G/D and the 14 PA schemes.
- CDEBot/Statements/Surface/Checker.lean: value-graph translation tr, lower(tr F) as base payload target, tags 0 base, 1 modus ponens, 2 specialization, 3 strict comparison, 4/5 quotation.
- CDEBot/Lob/Certs.lean: parametric decode_baseWord/decode_mpWord/decode_specWord/decode_cmpWord.
- CDEBot/Install/GroundCertificate.lean and NumeralCertificate.lean: existence of accepted fixed/universal certificates from validity in every PA model and arithmetic numeral printers.
- CDEBot/Arith/Verifier.lean and ScanExecution.lean: concrete checker soundness/erasure and scan equivalence.

bridge.mjs implements the actual byte encodings and a restricted decoder for ordinary terms and formula tags, closed nullary T/F payload declarations, Hilbert records, and certificate tags 0–3. The producer writes serialized bytes; a separate parser reconstructs syntax, checks every Hilbert line, translates the exact closed end and checks it equals the payload target. The parser does not consume the generator's proof-line objects. Both use a shared source-derived syntax/substitution/graph/lowering/axiom implementation, so this is an independent serialized replay, not an independently formalized or empirically matched upstream checker. It accepts a subset of the full language and has extra resource bounds; unknown syntax, quotation tags and padded mode are outside the implemented fragment. No materialization of the irreducible concrete verifier/registry is attempted.

The generator uses deduction in the implication fragment, PA equality replacement, addition and multiplication recursion schemes, explicit value-graph witnesses, classical existential introduction, generalization and modus ponens. Repeated closed AST subtrees can be named using nullary upstream-style declarations; the reader expands them. The revised serializer counts DAG multiplicities rather than repeatedly traversing shared nodes, while exact payload bytes remain charged. A complete closed certificate word is required to match the trusted expected surface formula. Each word is checked at its exact character length and refused at one less byte.

## 2. What was compiled

For sparse integer numerators p_i and denominator D>0, split signed coefficients into positive and negative parts. The scalar coverage condition for column j is

    sum_i p_i A^-_ij + D c^+_j <= sum_i p_i A^+_ij + D c^-_j.

Similarly move signed cap/RHS terms across the cap inequality. Encode natural <= as strict comparison to successor, or literal comparison of the evaluated natural left side and right side plus one. The denominator is certified by 0<D.

Two distinct modes:

* **Literal arithmetic facts:** evaluate the scalar sums/products with BigInt, then use upstream tag 3 with canonical binary Horner numerals. These prove the resulting literal comparisons, not the equality of the original arithmetic expressions to those values. That equality and the association with the authenticated sparse witness are external checks in this mode.
* **Ground-expression proof:** preserve the sums/products in the actual surface formula, using small unary ordinary numerals. Compile a Hilbert proof of its exact lower(tr F), with explicit existential values and PA recursion/replacement. This proves the actual closed arithmetic inequality if upstream replay agrees; it is not merely a proof that two precomputed values compare. Unary intermediates are capped at 32, each base word at 600,000 bytes, each combined word at 2,500,000 bytes, each payload proof at 80,000 Hilbert lines, and unique AST traversal at one million nodes. No arbitrary large-number efficiency claim.

The four hand-derived fixtures include a fractional bound (2x+y<=5, x+2y<=5), signed-row cancellation, signed objective, and surplus coordinate. Twelve real accepted sparse-witness samples are reconstructed from the pinned CDE-11 results and its deterministic world generator, all world 41 epoch 0. These are narrow sample/provenance controls, not a fresh statistical LP evaluation. fixtures.json includes exact support rows and coefficients, p,D,c and cap so proof generation is self-contained.

The compiler also produces balanced conjunctions of literal comparisons for the four small fixtures using a base proof of P -> Q -> P and Q and two explicit MP nodes at each join. It produces a genuinely quantified but restricted logical authorization example of the form forall x, P(x) -> Q(x) -> P(x), followed by tag-2 specialization. This proves a requested bound that is literally an existing premise; it is a test of universal syntax/binding and rule composition, not a general universal dual implication.

## 3. Results and cost

| Output | Count | Median bytes | Maximum bytes | Total bytes |
|---|---:|---:|---:|---:|
| Literal comparison leaves | 208 | 94 | 834 | 31912 |
| Ground-expression leaves | 16 | 71175 | 257225 | 1450498 |
| Fixture literal conjunctions | 4 | 90383 | 98311 | 367040 |
| Quantified projection | 1 | 9773 | 9773 | 9773 |
| Specialized projection | 1 | 9948 | 9948 | 9948 |

All 16 scalar-fact sets (4 fixtures + 12 samples) pass literal replay; all four small fixture sets (16 conditions) pass actual ground-expression replay in the restricted port. All four small literal bundles pass. An exploratory attempt to generate and replay all sample conjunctions exceeded the connector execution ceiling; final campaign excludes the 12 full sample bundles, which are explicitly NOT_RUN. An intermediate one-million expanded-node cap refused the small bundles; after switching to DAG-aware frequency counting all four completed. These were engineering changes on the same samples, not an out-of-sample performance comparison. Larger arithmetic expressions and full quantified LP derivations remain unqualified.

284 certificate nodes (including nested nodes), 11549 Hilbert records and 3682 declarations checked. 231 exact boundary checks and 942 malformed/refusal controls pass, including internal wrong axiom, missing/generalized wrong variable, unsupported hypothesis record, invalid literal order and incorrect specialization. No claim of arbitrary-input soundness for the JS reimplementation. Every published fixture word is ASCII. Total 231 generated words, 1896620 bytes; full deterministic SHA-256 manifest in results.json. sample-words.json contains 213 actual words including all 208 literal leaves and representative composed/ground words. run.mjs regenerates the complete set including omitted long words.

The size gap is substantive: closed ground-expression proofs often take tens or hundreds of kilobytes while the prior standalone sparse dual certificate took tens of bytes. The graph translation and explicit Hilbert derivations dominate. These are actual serialized lengths in the restricted compiler, not upstream runtime or shortest PA proof lengths. A finite observed certificate length gives an upper bound on the budget needed for that certificate if it is accepted by the actual decoder; it does not prove an optimal cutoff or efficient exhaustive shortlex search.

## 4. Universal bridge and current blocker

A complete signed linear-bound bridge must prove, for all compatible latent natural variables, that the row premises entail the requested inequality (and separately state the semantics of rational or signed-variable encodings). A conjunction of closed scalar comparisons about multipliers and coefficient coverage does not by itself prove that universal implication. The previous CDE-08 arithmetic derivation theorem supplied mathematical semantics in a distinct rational proof language.

UniversalRules.lean is a candidate Lean library invoking Sheridan's upstream universalCertificate theorem for natural inequality addition, nonnegative scaling, cancellation and transitivity, plus the actual two-variable fractional fixture's universally quantified authorization goal. Its intended proof obligation is validity in every PA model. These declarations are uncompiled candidates; even a verified existential theorem would not supply concrete payload bytes without a constructive proof printer or a bounded witness search. Do not use these declarations as completed PA certificates.

Replay.lean reads five concrete smoke words from the repository, calls the actual Surface.decode and requires the expected surface formula. All selected smoke words are ordinary and use only tags 0–3; the corresponding branches never require the concrete verifier or registry for these inputs. The harness uses dummy inputs to avoid the irreducible verifier materialization. It also includes a comparison lemma specialized from the verified upstream theorem. Native evaluation is a test, not a formal equivalence proof of the port. Actual independent Lean execution is still blocked: no lean/lake/elan on PATH and shell git ls-remote to github.com fails DNS (Could not resolve host: github.com). The connector provides Git reads/writes only. Upstream CI from CDE-01 is earlier evidence, not fresh qualification of these words.

## 5. Reproduce and qualify

From repository root:

    node research/cde-12/run.mjs > cde12-full.json
    LEAN_NUM_THREADS=1 lake build
    LEAN_NUM_THREADS=1 lake env lean -j 1 CDEBot/Audit.lean
    LEAN_NUM_THREADS=1 lake env lean -j 1 research/cde-12/Replay.lean
    LEAN_NUM_THREADS=1 lake env lean -j 1 research/cde-12/UniversalRules.lean

The first command needs no dependencies and reproduces all words/manifest. Remaining commands require the pinned Lean 4.36.0 toolchain and dependencies. Record actual kernel and decoder results; repair any candidate elaboration errors without adding axioms or sorry. The next bounded task is a small verified fixed arithmetic-rule printer with concrete payload exports, then compile one nontrivial universally quantified sparse-dual implication and replay its exact target through the upstream checker. Freeze size and time caps, compare explicit printed words to the existing compressed sparse certificate, and retain UNKNOWN for unsupported instances. The upstream quotation verifier, full PA scan, authenticated runtime effects and general LP-to-PA erasure are not qualified here.
