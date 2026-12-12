import CDEBot.Abstract.Names
import CDEBot.Arith.LiteralProg
import CDEBot.Arith.NameProg
import CDEBot.Arith.Registry

/-!
# The statements for free-budget substitution (M22a)

The source printer fills the fixed text blocks with the decimal of the budget. The instance
printer follows the same term context as the external literal name theorem, filling its numeral
holes with the internal numeral code. The propositions below quantify over the budget in PA.
-/

namespace CDEBot.Arith

open CDEBot.Abstract (Block ladderBlocks opponentBlocks tmpl)
open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Surface
open TrialA (Fn)
open InstProg (numcodeP wordC)
open MenuProg (wordsCode)

/-- Print a fixed list of source blocks with one model budget shared by all decimal holes. -/
def templatePrintP : List Block → Fn 1
  | [] => .one
  | .lit w :: bs => .cat (wordC w) (templatePrintP bs)
  | .hole u v :: bs =>
    .cat (wordC u) (.cat (.call₁ DecProg.decP (.var 0)) (.cat (wordC v) (templatePrintP bs)))

/-- Print the name of the template with the budget numeral inserted into each hole. -/
def templateInstanceFromP (acc : Fn 1) (pend : Bytes) : List Block → Fn 1
  | [] => (runs pend).foldl (fun t c => .cat (wordC [53]) (.cat t (wordC (chunk c).encode))) acc
  | .lit w :: bs => templateInstanceFromP acc (pend ++ w) bs
  | .hole u v :: bs =>
    let t := (runs (pend ++ u)).foldl
      (fun t c => .cat (wordC [53]) (.cat t (wordC (chunk c).encode))) acc
    let d := Fn.cat (wordC [54]) (.call₁ numcodeP (.var 0))
    templateInstanceFromP (.cat (wordC [53]) (.cat t d)) v bs

/-- The instance of the printed name at the internal budget numeral. -/
def templateInstanceP (bs : List Block) : Fn 1 :=
  templateInstanceFromP (wordC (Term.num 1).encode) [] bs

/-- The ladder name as a term with the budget in free slot zero. -/
def ladderName (m : List Bytes) : Term :=
  (tmpl (Term.num 1) [] (ladderBlocks m)).plug [.inl (.var 0)]

/-- The return-label list of a printed opponent at the input budget. -/
noncomputable def opponentRangeP (m : List Bytes) (p a : Bytes) (T : Tree Bytes Bytes) : Fn 1 :=
  .call₂ LiteralProg.retP (.num (wordsCode m)) (templatePrintP (opponentBlocks p a T))

/-- The fixed menu sublist with the labels of the root and fallback leaves. -/
def opponentRange (m : List Bytes) (a : Bytes) (T : Tree Bytes Bytes) : List Bytes :=
  m.filter (fun b => decide (b = a ∨ b ∈ T.leaves))

/-- Equation (4), as a universally quantified PA sentence. -/
noncomputable def opponentRangeFormula (m : List Bytes) (p a : Bytes) (T : Tree Bytes Bytes) :
    Formula :=
  .all ((graphOf (opponentRangeP m p a T).graph).many
    [.var 0, Term.num (wordsCode (opponentRange m a T))])

/-- The instance code of the ladder name is the name of the actual ladder print. -/
noncomputable def ladderNameFormula (m : List Bytes) : Formula :=
  let emitted : Fn 1 :=
    .call₁ NameProg.nameP (.call₂ LadderProg.ladderP (.var 0) (.num (wordsCode m)))
  .all (.all (.imp ((graphOf emitted.graph).many [.var 0, .var 1])
    ((graphOf (templateInstanceP (ladderBlocks m)).graph).many [.var 0, .var 1])))

/-- The ladder name evaluates through the registry to the ladder print at the same budget. -/
noncomputable def ladderValueFormula (m : List Bytes) : Formula :=
  .all ((graphOf LadderProg.ladderP.graph).many
    [.var 0, Term.num (wordsCode m), ladderName m])

end CDEBot.Arith
