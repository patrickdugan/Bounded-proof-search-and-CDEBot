import Lean

/-!
# The `@[headline]` attribute

Tag a declaration with `@[headline]` to mark it as a result of the manuscript whose axioms CI
prints and checks. `#audit_headlines` (in `CDEBot.Meta.AxiomAudit`) lists every tagged
declaration that the current file imports or declares, together with its axioms, and fails if
any of them uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`.
`CDEBot.Audit` runs it over the whole library.

The attribute lives in a file of its own because an attribute registered with `initialize` can
only be used in files that import the file declaring it.
-/

open Lean

namespace CDEBot.Meta

/-- Marks a manuscript result whose axioms `#audit_headlines` prints and checks. -/
initialize headlineAttr : TagAttribute ←
  registerTagAttribute `headline
    "a headline result: `#audit_headlines` prints its axioms and rejects non-standard ones"

end CDEBot.Meta
