import CDEBot.Arith.FiniteStack
import CDEBot.Arith.GoalProg
import CDEBot.Arith.NameBlockModel
import CDEBot.Arith.TemplateModel

/-!
# Substituting model names into the closed return formula (M22c)

The instance program reads the return formula after each substitution. Already substituted
names remain closed syntax blocks while the next open slot is filled.
-/

namespace CDEBot.Arith.GoalProg

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC
open InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- An instance-machine pass fills the next open slot with the supplied closed term code. -/
theorem instTP_fPrintM {L : List (Option V)} (hL : BlockSlots L) {G : Formula}
    (hG : Abstract.fNoParam G) {c : V} (hc : IsWord c) :
    instTP.eval ![fPrintM L 0 G, c] = fPrintM (fillFirst L c) 0 G := by
  let a := fPrintM L 0 G
  have ha : IsWord a := isWord_fPrintM hL.wordSlots 0 G
  have he : wordTestP.eval ![a] ≠ 0 := by
    simp only [wordTestP, Fn.eval_cat, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero,
      wcat_one_right ha]
    exact ne_of_gt (lt_of_lt_of_le one_pos (one_le_of_isWord ha))
  have hacc : acceptAtP.eval ![a] = 1 := acceptAtP_fPrintM hL hG
  obtain ⟨td, -, hout⟩ := run_formulaM hL hc G hG 0 0 []
  change outA initM a c = _ at hout
  change instTP.eval ![a, c] = _
  simp only [instTP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, he, hacc, _root_.one_ne_zero,
    ↓reduceIte, outP_eq_outFM]
  exact hout

/-- Running the installed single-port goal program is the return formula's printer on the
two emitted source names and the action numeral. -/
theorem queryXP_model (R : Formula) (hR : Abstract.fNoParam R) (s t a : V) :
    queryXP.eval ![(wordnum R.encode : V), pair s t, a] =
      fPrintM [some (NameProg.nameM s), some (NameProg.nameM t), some (numcodeM a)] 0 R := by
  let u := NameProg.nameM s
  let v := NameProg.nameM t
  have hu := nameM_block s
  have hv := nameM_block t
  have h₁ : BlockSlots [some u] := blockSlots_fillFirst blockSlots_nil hu
  have h₂ : BlockSlots [some u, some v] := blockSlots_fillFirst h₁ hv
  simp only [queryXP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair]
  change instTP.eval ![instTP.eval ![instTP.eval ![(wordnum R.encode : V), u], v],
    numcodeM a] = _
  rw [← fPrintM_nil 0 R, instTP_fPrintM blockSlots_nil hR hu.1]
  change instTP.eval ![instTP.eval ![fPrintM [some u] 0 R, v], numcodeM a] = _
  rw [instTP_fPrintM h₁ hR hv.1]
  change instTP.eval ![fPrintM [some u, some v] 0 R, numcodeM a] = _
  rw [instTP_fPrintM h₂ hR (isWord_numcodeM a)]
  rfl

/-- The installed joint goal prints the conjoined return formulas in frame order. -/
theorem queryJP_model (R : Formula) (hR : Abstract.fNoParam R) (s t a : V) :
    queryJP.eval ![(wordnum R.encode : V), pair s t, a] =
      wcat (wordnum [52] : V)
        (wcat (fPrintM [some (NameProg.nameM s), some (NameProg.nameM t), some (numcodeM a)] 0 R)
          (fPrintM [some (NameProg.nameM t), some (NameProg.nameM s), some (numcodeM a)] 0 R)) := by
  simp [queryJP, queryXP_model R hR, eval_wordC]

open MenuProg (wordsCode)

/-- For a ladder's fixed query text, the selected end is its joint goal in the model. -/
theorem eventgoalP_joint_ladder {m : List Bytes} {a : Bytes} (ha : a ∈ m) (r s t : V) :
    eventgoalP.eval ![pair r (pair s t), (wordsCode m : V),
        pair (wordnum (jointQuery b!"L_k" a) : V) (wordnum b!"L_k" : V)] =
      queryJP.eval ![r, pair s t, (Installed.aid a : V)] + 1 := by
  have h : selectedP.eval ![(wordsCode m : V),
      pair (wordnum (jointQuery b!"L_k" a) : V) (wordnum b!"L_k" : V)] =
      pair 2 (Installed.aid a : V) + 1 := by
    rw [← pair_model_cast, ← eval_cast₂, selectedP_joint_ladder ha]
    simp [pair_model_cast]
  simp [eventgoalP, h]

/-- A fixed canonical guard has the single-port goal in the swapped frame. -/
theorem eventgoalP_opponent {m : List Bytes} {a p : Bytes} (hp : ident p = true)
    (hpo : p ≠ b!"opp") (ha : a ∈ m) (r s t : V) :
    eventgoalP.eval ![pair r (pair s t), (wordsCode m : V),
        pair (wordnum (Canonical.oppQuery p a) : V) (wordnum p : V)] =
      queryXP.eval ![r, pair t s, (Installed.aid a : V)] + 1 := by
  have h : selectedP.eval ![(wordsCode m : V),
      pair (wordnum (Canonical.oppQuery p a) : V) (wordnum p : V)] =
      pair 1 (Installed.aid a : V) + 1 := by
    rw [← pair_model_cast, ← eval_cast₂, selectedP_opponent hp hpo ha]
    simp [pair_model_cast]
  simp [eventgoalP, h]

end CDEBot.Arith.GoalProg
