import CDEBot

/-!
# Axiom audit of the headline results

`#audit_headlines` lists every declaration tagged `@[headline]` in the library together with its
axioms, and fails the build if any of them depends on an axiom outside `propext`,
`Classical.choice` and `Quot.sound`. CI prints this list with
`lake env lean CDEBot/Audit.lean`.
-/

#audit_headlines
