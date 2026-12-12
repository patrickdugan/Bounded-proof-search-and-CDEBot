# CDEBot

A Lean 4 formalization, in progress, of *A bounded proof-search solution to the CDEBot problem*.

## Status

The checked results include the ordinary ladder construction, the certificate length bounds,
uniform search failure, matching-first agreement, the fallback-tree cutoff lower bound, the
checker-consistency equivalences for literal CUPOD, and the extended return predicate's agreement
with executable play. [MILESTONES.md](MILESTONES.md) maps the final manuscript's numbered results
to their Lean declarations and tracks the remaining proofs.

| Manuscript | Lean entry point |
|---|---|
| Sections 1–2, literal ladder and certificates | [`Install/BudgetOne.lean`](CDEBot/Install/BudgetOne.lean), [`Arith/CertificateTransform.lean`](CDEBot/Arith/CertificateTransform.lean) |
| Section 3, ordered menus and consistency | [`Install/OrderedPA.lean`](CDEBot/Install/OrderedPA.lean), [`Install/SearchFailure.lean`](CDEBot/Install/SearchFailure.lean), [`Install/FallbackTree.lean`](CDEBot/Install/FallbackTree.lean) |
| Section 4, certified selector and register sources | [`Arith/SelectorReturn.lean`](CDEBot/Arith/SelectorReturn.lean), [`Arith/SelectorExecution.lean`](CDEBot/Arith/SelectorExecution.lean), [`Arith/RegisterBenchmark.lean`](CDEBot/Arith/RegisterBenchmark.lean) |
| Appendix A, verifier, scan, and trace certificates | [`Arith/Verifier.lean`](CDEBot/Arith/Verifier.lean), [`Arith/ScanPA.lean`](CDEBot/Arith/ScanPA.lean), [`Install/TraceReplay.lean`](CDEBot/Install/TraceReplay.lean) |

## Layout

| Path | Content |
|---|---|
| `CDEBot/Statements/` | Executable definitions (byte strings, menus, words, the guest language, the certificate checker, the interpreter) and the statements of the results |
| `CDEBot/Abstract/` | Results that need only soundness in the standard model and counting |
| `CDEBot/Lob/` | Bounded Löb over an abstract certificate calculus, including half-budget lifting and logarithmic certificates |
| `CDEBot/Arith/` | Definable functions in Peano arithmetic, the diagonal lemma, the checker, and the interpreter in every model |
| `CDEBot/Install/` | The concrete installation over Peano arithmetic and the unconditional theorems, including the benchmark outcomes against DUPOC and EUPOD |
| `CDEBot/Meta/` | The `@[headline]` attribute and the axiom audit commands |
| `CDEBot.lean` | Public imports grouped by manuscript section, with their supporting modules imported transitively |
| `CDEBot/Audit.lean` | Prints the axioms of every `@[headline]` declaration and fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound` |

Add a module to `CDEBot.lean` when it has no import path from an existing public entry point.

## Building

Lean and Mathlib are pinned to `v4.36.0` and the
[Foundation](https://github.com/FormalizedFormalLogic/Foundation) library to the commit in
`lakefile.toml`. Foundation pins its own Mathlib, so update all three together, never Mathlib
alone.

```sh
lake exe cache get   # Mathlib binaries (Foundation builds from source)
lake build           # builds the library and runs the axiom audit
```

## Provenance

The initial sources under `CDEBot/` came from the repository
`PrioritizedCooperationUnderBoundedProofSearch` at commit
`9e02862ede701d2a0b86e9a408b53a78f513536c`. The original package used the `PriorityGames`
namespace and a longer manuscript's numbering. Some supporting declarations retain those
numbers for compatibility.
