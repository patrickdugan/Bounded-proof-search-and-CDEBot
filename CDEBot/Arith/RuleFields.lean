import CDEBot.Arith.Wire
import CDEBot.Statements.Guest.Selector

/-! Arithmetic decoding of a rule word's action and two literal fields. -/

namespace CDEBot.Arith.SelectorLanguage

open CDEBot.Bytes CDEBot.Guest.Selector CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂)

/-- Decode the action and two fields, returning zero on malformed or trailing bytes. -/
def ruleFieldsP : Fn 1 :=
  let word : Fn 1 := .var 0
  let tag := WireProg.byteAt word .zero
  let guardOpt := Fn.call₂ WireProg.hexFieldP word .one
  let guard := guardOpt.sub .one
  let proofOpt := Fn.call₂ WireProg.hexFieldP word guard.fst
  let proof := proofOpt.sub .one
  let fields (a : Action) := .add (.pr (.num a.id) (.pr guard.snd proof.snd)) .one
  let accepted := ifEq tag Action.coop.byte.toNat (fields .coop)
    (ifEq tag Action.defect.byte.toNat (fields .defect) .zero)
  .ite word.len (.ite guardOpt (.ite proofOpt (ifEq₂ proof.fst word.len accepted .zero)
    .zero) .zero) .zero

noncomputable def ruleFieldsCode : Option (Action × Bytes × Bytes) → ℕ
  | none => 0
  | some (a, g, p) => pair a.id (pair (wordnum g) (wordnum p)) + 1

/-- The arithmetic and executable decoders agree on all literal words, including malformed ones. -/
theorem ruleFieldsP_nat (w : Bytes) : ruleFieldsP.eval ![wordnum w] = ruleFieldsCode (Rule.fields w) := by
  cases w with
  | nil => simp [ruleFieldsP, TrialC.wlen_wordnum, Rule.fields, ruleFieldsCode]
  | cons b rest =>
    let w := b :: rest
    have htag : InstProg.byteP.eval ![wordnum w, 0] = b.toNat := by
      exact InstProg.byteP_nat w (by simp [w])
    have hHead : List.head? w = some b := rfl
    have hAct : Action.ofByte b =
        if b = Action.coop.byte then some .coop else if b = Action.defect.byte then some .defect else none :=
      rfl
    have hCoop : Action.ofByte Action.coop.byte = some .coop := by decide
    have hDefect : Action.ofByte Action.defect.byte = some .defect := by decide
    have hDiff : Action.defect.byte.toNat ≠ Action.coop.byte.toNat := by decide
    have hLen : w.length ≠ 0 := by simp [w]
    by_cases hc : b = Action.coop.byte <;> by_cases hd : b = Action.defect.byte
    all_goals
      have hc' : b.toNat = Action.coop.byte.toNat ↔ b = Action.coop.byte := UInt8.toNat_inj
      have hd' : b.toNat = Action.defect.byte.toNat ↔ b = Action.defect.byte := UInt8.toNat_inj
      change ruleFieldsP.eval ![wordnum w] = ruleFieldsCode (Rule.fields w)
      simp only [ruleFieldsP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var,
        Fn.eval_sub, Fn.eval_zero, Fn.eval_one, Fn.eval_len, Fn.eval_fst, Fn.eval_snd, Fn.eval_pr,
        Fn.eval_add, Matrix.cons_val_zero, InstProg.eval_ifEq_nat, InstProg.eval_ifEq₂_nat,
        InstProg.eval_num_nat, TrialC.wlen_wordnum, TrialC.fsub_nat, WireProg.byteAt, htag,
        WireProg.hexFieldP_nat, hc', hd', hc, hd, hLen, ↓reduceIte, Rule.fields, hHead, hAct,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none, hCoop, hDefect, hDiff]
      rcases hg : Wire.hexField w 1 with _ | ⟨q, guard⟩
      · simp only [hg, WireProg.optNB, ↓reduceIte, Option.bind_none, ruleFieldsCode]
      simp only [hg, WireProg.optNB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        pi₁_pair, pi₂_pair, WireProg.hexFieldP_nat, Option.bind_some]
      rcases hp : Wire.hexField w q with _ | ⟨n, proof⟩
      · simp only [hp, WireProg.optNB, ↓reduceIte, Option.bind_none, ruleFieldsCode]
      by_cases hEnd : n = w.length <;>
        simp only [hp, WireProg.optNB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          pi₁_pair, pi₂_pair, Option.bind_some, hEnd, ruleFieldsCode]

/-- The lexical tests of a fixed candidate have the same result in a PA model. -/
@[headline] theorem ruleFieldsP_model {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (w : Bytes) :
    ruleFieldsP.eval ![(wordnum w : M)] = (ruleFieldsCode (Rule.fields w) : M) := by
  rw [← InstProg.eval_cast₁, ruleFieldsP_nat]

end CDEBot.Arith.SelectorLanguage
