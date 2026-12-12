import CDEBot.Arith.TemplateStatement

/-!
# The ladder-pair statements

The two parser equations concern the actual installed programs with a free budget. The exchange
premise is the hypothesis of the conditional Corollary 20 for pairs of ladder orders.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Surface
open TrialA (Fn)
open MenuProg (wordsCode)

/-- The installed tree view applied to a ladder with a fixed order and an arbitrary budget. -/
noncomputable def ladderViewP (m order : List Bytes) : Fn 1 :=
  .call₂ LiteralProg.treeviewP (.num (wordsCode m))
    (.call₂ LadderProg.ladderP (.var 0) (.num (wordsCode order)))

/-- The installed range applied to a ladder with a fixed order and an arbitrary budget. -/
noncomputable def ladderRangeP (m order : List Bytes) : Fn 1 :=
  .call₂ LiteralProg.retP (.num (wordsCode m))
    (.call₂ LadderProg.ladderP (.var 0) (.num (wordsCode order)))

/-- The installed tree view rejects a ladder print at every budget. -/
noncomputable def ladderOpaqueFormula (m order : List Bytes) : Formula :=
  .all ((graphOf (ladderViewP m order).graph).many [.var 0, Term.num 0])

/-- The installed range admits the whole menu on a ladder print, at every budget. -/
noncomputable def ladderRangeFormula (m order : List Bytes) : Formula :=
  .all ((graphOf (ladderRangeP m order).graph).many [.var 0, Term.num (wordsCode m)])

/-- Exchange the two conjuncts for any pair of ladder orders with the same first action. -/
def LadderExchangePremise (d : LobData) (m : List Bytes) : Prop :=
  ∀ m₁ m₂ a, m₁.Perm m → m₂.Perm m → m₁.head? = some a → m₂.head? = some a →
    Premise8 d d.ret (fun k => (ladder k m₁, ladder k m₂)) a

end CDEBot.Arith
