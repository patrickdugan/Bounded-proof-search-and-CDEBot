import CDEBot.Meta.Headline

/-!
# Axiom audit commands

* `#audit_axioms d₁ d₂ …` prints the axioms of each named declaration.
* `#audit_headlines` does the same for every declaration tagged `@[headline]` in the current
  file or in the modules it imports.

Both commands log an error, and so fail `lake build`, when a declaration depends on an axiom
outside `standardAxioms`. This catches `sorry` (`sorryAx`), `native_decide`
(`Lean.ofReduceBool`) and any `axiom` declared in the project or its dependencies.
-/

open Lean Elab Command

namespace CDEBot.Meta

/-- The axioms that a classical development may use: Lean's three standard axioms. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms in `axioms` that are not in `standardAxioms`. -/
def nonstandardAxioms (axioms : Array Name) : Array Name :=
  axioms.filter (!standardAxioms.contains ·)

/-- Sorts names by their string form, so that output does not depend on traversal order. -/
def sortNames (names : Array Name) : Array Name :=
  names.qsort (·.toString < ·.toString)

/-- One line describing the axioms of `decl`, in the style of `#print axioms`. -/
def axiomsLine (decl : Name) (axioms : Array Name) : MessageData :=
  if axioms.isEmpty then m!"'{decl}' does not depend on any axioms"
  else m!"'{decl}' depends on axioms: {(sortNames axioms).toList}"

/-- Logs the axioms of `decl` and returns its non-standard axioms. An info message reports a
declaration that uses standard axioms only; an error reports any other. -/
def auditDecl (decl : Name) : CommandElabM (Array Name) := do
  let axioms ← collectAxioms decl
  let bad := sortNames (nonstandardAxioms axioms)
  if bad.isEmpty then
    logInfo (axiomsLine decl axioms)
  else
    logError m!"{axiomsLine decl axioms}\nnon-standard axioms: {bad.toList}"
  return bad

/-- `#audit_axioms d₁ d₂ …` prints the axioms of each declaration and logs an error for each
one that depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`. -/
syntax (name := auditAxiomsCmd) "#audit_axioms" (ppSpace ident)+ : command

@[command_elab auditAxiomsCmd, inherit_doc auditAxiomsCmd]
def elabAuditAxioms : CommandElab
  | `(#audit_axioms $ids*) => do
    for id in ids do
      let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      withRef id <| discard <| auditDecl decl
  | _ => throwUnsupportedSyntax

/-- Every declaration tagged `@[headline]` in the imported modules and in the current file,
sorted by name. -/
def headlineDecls (env : Environment) : Array Name := Id.run do
  let mut decls : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    decls := decls ++ headlineAttr.ext.getModuleEntries env i
  for decl in (headlineAttr.ext.getState env).toList do
    decls := decls.push decl
  return sortNames decls

/-- `#audit_headlines` prints the axioms of every declaration tagged `@[headline]` in the current
file or in the modules it imports, and logs an error for each one that depends on an axiom
outside `propext`, `Classical.choice` and `Quot.sound`. -/
syntax (name := auditHeadlinesCmd) "#audit_headlines" : command

@[command_elab auditHeadlinesCmd, inherit_doc auditHeadlinesCmd]
def elabAuditHeadlines : CommandElab := fun _ => do
  let decls := headlineDecls (← getEnv)
  if decls.isEmpty then
    logError "no declaration tagged @[headline] is in scope"
    return
  let mut lines : Array MessageData := #[]
  let mut failures : Array MessageData := #[]
  for decl in decls do
    let axioms ← collectAxioms decl
    lines := lines.push (axiomsLine decl axioms)
    let bad := sortNames (nonstandardAxioms axioms)
    unless bad.isEmpty do
      failures := failures.push m!"'{decl}' depends on non-standard axioms: {bad.toList}"
  logInfo <| m!"{decls.size} headline declaration(s):\n" ++ MessageData.joinSep lines.toList "\n"
  for failure in failures do
    logError failure

end CDEBot.Meta
