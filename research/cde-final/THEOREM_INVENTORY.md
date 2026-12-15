# Theorem and evidence inventory

The names below are in namespace `CDEFinal`. All 34 new theorems are checked with Sheridan’s `#audit_axioms`. Its allowed list is `propext`, `Classical.choice` and `Quot.sound`. Each linked log gives the actual subset for every declaration. Lean checks the mathematics in this inventory independently of the timed evaluations.

## Kernel-verified

| Declarations | Statement and boundary | Evidence |
|---|---|---|
| `dual`, `clearWeights`, `integerWitness` | Finite rational weak duality, factor a common denominator through a weighted sum, and deduce the bound from numerator inequalities with positive denominator. Variables must be nonnegative. | [Arithmetic](Arithmetic.lean) · [audit](receipts/Arithmetic.txt) |
| `signed`, `splitRow` | Integer positive-minus-negative identity and equivalence to a natural row including a signed RHS. | [Arithmetic](Arithmetic.lean) |
| `slack`, `weighted`, `cancel` | Weak order as a successor comparison and natural slack, weighted addition of equalities, cancellation of any strictly positive natural factor. | [Arithmetic](Arithmetic.lean) |
| `combine`, `slackFromCover` | Derive slack witnesses and the strict-to-successor goal. The latter derives the necessary surplus from signed evaluations and coefficientwise coverage. Include a constant column of value one for the cap. | [Arithmetic](Arithmetic.lean) |
| `commonDen`, `homogenize`, `transfer` | Existence of a positive common denominator on a finite nonnegative rational vector, row equivalence and transfer of a homogeneous implication to rational inputs. | [Arithmetic](Arithmetic.lean) |
| `printed`, `registryIndependent` | Four explicitly constructed ends have the literal encodings quoted in the source. Their translations are invariant under the choice of graph registry. This concerns ends, not full words. | [Targets](Targets.lean) · [audit](receipts/Targets.txt) |
| `cancelTrue`, `homogeneousMeaning`, `homogeneousTrue`, `naturalTrue`, `mpTrue`, `fractionalRat` | Standard-natural truth of all four ends, exact interpretation of the homogeneous binders and the corresponding bound for positive-denominator fractions. | [Targets](Targets.lean) |
| `retained`, `redirect`, `shareChecked`, `endAtFirst` | For reversed histories of unconditional ordinary lines, exact-formula sharing preserves membership and validity. A checked suffix can end at the first proof of the goal. Steps use upstream `scheme`, MP and generalization. | [Sharing](Sharing.lean) · [audit](receipts/Sharing.txt) |
| `shiftT`, `shiftF`, `termExpansion`, `formulaExpansion` | Zero shifts act identically. Ambient shift and plug agree with typed hole filling for variable-free, binder-free patterns built from zero, successor, addition, multiplication, equality, falsity, implication and typed holes. | [Sharing](Sharing.lean) |
| `readerTerm`, `readerFormula` | The actual reader’s application branch yields that expansion at every binder depth given the tag, parsed index, matching declaration, successful argument parse and typed filling relation. | [Sharing](Sharing.lean) |
| `transportBase`, `Plain.accept`, `Plain.erase` | Successful unpadded tag-zero decoding transfers from dummy inputs if translation is unchanged. The inductive tree includes MP and specialization with the upstream side conditions. A graph provider gives `paThm (tr gs e)` via `Verifier.decode_paThm`. | [Transport](Transport.lean) · [audit](receipts/Transport.txt) |

[Upstream headline audit](receipts/audit.txt) covers the pinned library’s tagged results, including [erasure](../../CDEBot/Arith/Verifier.lean). [Sheridan’s index](../../DECLARATIONS.md) maps results to the original manuscript. The headline audit and the four research audits have separate coverage.

## Other evidence classes

| Class | Claim | Check |
|---|---|---|
| Native-checker-verified | Three committed smoke words and all 15 selected generated words decode to the expected formulas. Six diagnostic encodings of two goals also decode. | [Smoke](receipts/smoke.txt) · [batch](receipts/replay.txt) · [per-process](receipts/measure.txt) |
| Native-checker-verified | Localized declaration, scheme, binder, indexing, graph, length and end controls behave as expected. | [Controls](Controls.lean) · [log](receipts/Controls.txt) |
| Computationally reproduced | CDE-16 manifests and variant sizes, selected records, expansion counts, gate failures, generation time and memory. Times are observations on this host. | [Exporter](receipts/export.txt) · [metrics](receipts/sizes.json) · [generation](receipts/gen.txt) |
| Computationally reproduced | CDE-01–15 finite tests under the comparison contract in [history.mjs](history.mjs). Work and fitted-weight drift are reported in [the log](receipts/history.txt). | [Protocol](REPRODUCE.md) |
| Paper-level argument | Hereditary locality, observation fibers, dynamic minimality and symbolic closure dominance. The mappings from JS data structures to the abstract proof relations and from measured files to `Plain` premises are inspected and tested. | [Manuscript](MANUSCRIPT.md) |
| Unresolved | Kernel equality for each entire decoded file, general compiler correctness, optimal compression, arbitrary LP input coverage, padded or quoted qualification, practical shortlex threshold, live authorization. | [Limits](LIMITATIONS.md) |

Older candidate Lean scripts outside `cde-final` remain historical artifacts. Their presence does not confer a kernel-verified classification. The two executed CDE-16 harnesses are tests.
