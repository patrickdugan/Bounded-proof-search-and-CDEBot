# Bounded proof search and CDEBot

Lean 4 formalization of *A bounded proof-search solution to the CDEBot problem* by Conor Sheridan.

[Read the paper (PDF)](Bounded_proof_search_and_CDEBot.pdf) · [LaTeX source](Bounded_proof_search_and_CDEBot.tex) · [Manuscript declaration index](DECLARATIONS.md)

## Results

The paper constructs a bounded proof-search program that eventually cooperates with DUPOC
and defects with EUPOD, using one certificate checker and a common character budget. The
formalization proves the outcomes and the logarithmic bounds on shortest
certificates. It also covers ordered menus, the connection between agreement and checker
consistency in Peano arithmetic (PA), and a certified selector against three compiled register
benchmarks.

| Manuscript | Lean entry points |
| --- | --- |
| Sections 1–2, the CDEBot construction and certificate transformations | [CDEBot theorem and budget-one outcomes](CDEBot/Install/LiteralEncounters.lean), [certificate transformations](CDEBot/Arith/CertificateTransform.lean) |
| Section 3, bounded Löb, ordered searches, and agreement | [Half-budget lifting](CDEBot/Lob/HalfBudget.lean), [ordered menus in PA](CDEBot/Install/OrderedPA.lean), [uniform search failure](CDEBot/Install/SearchFailure.lean), [fallback-tree lower bound](CDEBot/Install/FallbackTree.lean) |
| Section 4, certified selection and register benchmarks | [Finite selection in PA](CDEBot/Arith/SelectorPA.lean), [compiled benchmark outcomes](CDEBot/Install/OpaqueBenchmarks.lean) |
| Appendix A, the checker, scan correctness, and trace replay | [Verifier and erasure](CDEBot/Arith/Verifier.lean), [scan correctness](CDEBot/Arith/ScanPA.lean), [uniform replay and common-default agreement](CDEBot/Install/TraceGraphCertificate.lean) |

The declaration index maps each numbered result to Lean and explains the encoding conventions,
including how the checker represents the paper’s configuration traces by step counts.
[Reading the Lean statements](DECLARATIONS.md#reading-the-lean-statements)

## Build and audit

The project pins Lean 4.36.0 and compatible revisions of Mathlib and Foundation.
[Lean toolchain](lean-toolchain) · [Lake configuration](lakefile.toml)

Install Elan to use the pinned toolchain. [Elan installation](https://github.com/leanprover/elan)

Run the following commands from the repository root.

```sh
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -j 1 CDEBot/Audit.lean
```

The thread limit reduces memory use during the build. `lake exe cache get` can download the
Mathlib build cache. The standalone audit prints the axioms of each declaration tagged
`@[headline]`, including the main theorems of the paper. The audit accepts only Lean’s standard
axioms `propext`, `Classical.choice`, and `Quot.sound`. CI builds the library and runs the audit.
[CI workflow](.github/workflows/lean_action_ci.yml)

The paper source has an inline bibliography and diagrams. To rebuild the PDF with a TeX
installation that provides the packages listed in the source, run pdfLaTeX twice.

```sh
pdflatex Bounded_proof_search_and_CDEBot.tex
pdflatex Bounded_proof_search_and_CDEBot.tex
```

## Library layout

| Path | Contents |
| --- | --- |
| [`CDEBot.lean`](CDEBot.lean) | Public imports grouped by manuscript section |
| [`CDEBot/Statements/`](CDEBot/Statements/) | Source syntax, certificates, the guest interpreter, and abstract result statements |
| [`CDEBot/Abstract/`](CDEBot/Abstract/) | Standard-model results about the interpreter, return labels, and certificate search |
| [`CDEBot/Lob/`](CDEBot/Lob/) | Bounded Löb arguments, length bounds, and cutoff constructions |
| [`CDEBot/Arith/`](CDEBot/Arith/) | PA encodings and their verification in models of arithmetic |
| [`CDEBot/Install/`](CDEBot/Install/) | Concrete installations and manuscript-facing theorems |
| [`CDEBot/Audit.lean`](CDEBot/Audit.lean) | Axiom audit for headline declarations |

## Provenance

The initial Lean sources came from `PrioritizedCooperationUnderBoundedProofSearch` at commit
`9e02862ede701d2a0b86e9a408b53a78f513536c`.
