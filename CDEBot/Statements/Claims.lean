import CDEBot.Statements.Claims.Phase2
import CDEBot.Statements.Claims.Phase3
import CDEBot.Statements.Claims.Compared
import CDEBot.Statements.Claims.Main
import CDEBot.Statements.Claims.Phase5

/-!
# Statements of Phases 2, 3 and 5

The results of Phases 2, 3 and 5 of `MILESTONES.md`, stated as propositions (`def … : Prop`) in
the namespace `CDEBot.Claims`; the milestone that proves an item states
`theorem … : Claims.X`. Each statement is frozen at the first point where its form is fixed, and
before work on its proof starts:

* `Claims/Phase2.lean` (M7–M12) uses only the definitions of M2–M5 and is frozen at gate G1;
* `Claims/Phase3.lean` (M13–M16) assumes the certificate-calculus interface `CertLaws` of
  `Claims/Calculus.lean` and is frozen at M13, except Lemma 34 (`Claims/Compared.lean`), which
  M16 freezes before its proof;
* `Claims/Main.lean` states Theorem 2 at gate G2, for an arbitrary installation, from named
  hypotheses (Lemmas 16 and 25 among them), and is frozen in M16;
* `Claims/Phase5.lean` (M17b, M20–M23) states the graph provider, the translation identity (15)
  and the concrete installation over Peano arithmetic, with Theorem 2 over PA, and is frozen at
  M17a. The PA-internal intermediate statements of M22a and M22d and the statements of M24 and M25
  are frozen when those milestones start.

The definitions the statements need are in `Claims/Support.lean`, `Claims/Games.lean`,
`Claims/Lob.lean` and `Claims/Calculus.lean`.
-/
