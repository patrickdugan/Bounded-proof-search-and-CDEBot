import CDEBot.Statements.Claims.Phase2
import CDEBot.Statements.Claims.Phase3
import CDEBot.Statements.Claims.Compared
import CDEBot.Statements.Claims.Main
import CDEBot.Statements.Claims.Phase5

/-!
# Statements of results

The namespace `CDEBot.Claims` packages the propositions used by the abstract and concrete
formalizations.

* `Claims/Phase2.lean` collects results about the interpreter in the standard model.
* `Claims/Phase3.lean` states results over the abstract certificate calculus `CertLaws`.
* `Claims/Compared.lean` describes a comparison with a calculus that counts proof steps.
* `Claims/Main.lean` states the combined result from the named installation hypotheses.
* `Claims/Phase5.lean` states the corresponding results for a concrete PA installation.

The definitions used by these statements are in `Claims/Support.lean`, `Claims/Games.lean`,
`Claims/Lob.lean` and `Claims/Calculus.lean`.
-/
