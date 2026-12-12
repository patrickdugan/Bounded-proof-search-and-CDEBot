import CDEBot.Arith.MenuProg

/-!
# The canonical line classifier as programs (M21a)

The canonical prints of guarded trees (`Guest/Canonical.lean`) are read line by line: the header
gives the identifier (`headname`), and each body line is classified as a leaf, a guard or an
`else` at an indentation level (`classify`, through `canonask` for guards).

A classified line is coded by `opCode`:
`leaf j a ↦ ⟪0, ⟪j, [a]⟫⟫`, `guard j d b ↦ ⟪1, ⟪j, ⟪d, [b]⟫⟫⟫` and `els j ↦ ⟪2, j⟫`, where `[w]` is
`wordnum w`; an optional line is coded by `optOp` (`none ↦ 0`, `some o ↦ opCode o + 1`).
-/

namespace CDEBot.Arith.CanonProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC encL b2n)
open WireProg (optB optNB)
open MenuProg (wordsCode)

/-- **The code of a classified line.** -/
noncomputable def opCode : Op Bytes Bytes → ℕ
  | .leaf j a => pair 0 (pair j (wordnum a))
  | .guard j d b => pair 1 (pair j (pair d (wordnum b)))
  | .els j => pair 2 j

/-- The code of an optional classified line. -/
noncomputable def optOp : Option (Op Bytes Bytes) → ℕ
  | none => 0
  | some o => opCode o + 1

open MenuProg (memP memP_words)
open TextProg (atP atP_nat scanP scanP_nat blankC blankC_nat dropWordP sliceP_end_nat
  stripPrefixP stripPrefixP_nat stripSuffixP stripSuffixP_nat stripPrefix_drop
  identP identP_nat identPrefixP identPrefixP_nat)
open WireProg (optN sliceP sliceP_nat sepP sepP_nat)
open InstProg (eval_ifEq₂_nat eval_wordC_nat)
open TrialC (fsub_nat wlen_wordnum)

/-- At the start of a word, the byte scan returns the length of a leading run. -/
theorem scanP_zero {cls : Fn 1} {pred : UInt8 → Bool}
    (h : ∀ b : UInt8, cls.eval ![b.toNat] = b2n (pred b)) (w : Bytes) :
    (scanP cls).eval ![wordnum w, 0] = (w.takeWhile pred).length := by
  rw [scanP_nat h]
  cases w <;> simp

/-- At the start of a word, the search for a delimiter returns the length before it. -/
theorem sepP_zero (w : Bytes) (c : UInt8) :
    sepP.eval ![wordnum w, 0, c.toNat] = (w.takeWhile (· != c)).length := by
  rw [sepP_nat]
  cases w <;> simp [Surface.Wire.sep]

/-- Print the fixed middle of a canonical guard at its identifier. -/
def askMidP : Fn 1 :=
  .cat (wordC b!", opp_source, \"opp(") (.cat (.var 0) (wordC b!".source) == "))

theorem askMidP_nat (p : Bytes) : askMidP.eval ![wordnum p] = wordnum (askMid p) := by
  simp [askMidP, askMid, eval_wordC_nat, wcat_nat, InstProg.catCode_wordnum]

/-- Read and check the label after the middle portion of the guard (inputs remainder, budget). -/
def askLabelP : Fn 2 :=
  let a : Fn 2 := .call₂ stripSuffixP (wordC askSuffix) (.var 0)
  .ite a
    (.ite (.call₁ identP (.sub a .one)) (.add (.pr (.var 1) (.sub a .one)) .one) .zero)
    .zero

private theorem askLabelP_nat (r : Bytes) (d : ℕ) :
    askLabelP.eval ![wordnum r, d] =
      optNB ((stripSuffix askSuffix r).bind fun a => if ident a then some (d, a) else none) := by
  simp only [askLabelP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_add, Fn.eval_pr,
    Fn.eval_var, Fn.eval_one, Fn.eval_zero, Fn.eval_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_wordC_nat, stripSuffixP_nat, fsub_nat]
  rcases stripSuffix askSuffix r with _ | a
  · rfl
  cases h : ident a <;> simp [optNB, optB, identP_nat, h]

/-- Read the budget and label of a guard after its prefix. -/
def askRestP : Fn 2 :=
  let q : Fn 2 := .call₃ sepP (.var 0) .zero (.num 44)
  let d : Fn 2 := .call₁ DecProg.canonP (.call₃ sliceP (.var 0) .zero q)
  let r : Fn 2 := .call₂ stripPrefixP (.call₁ askMidP (.var 1)) (dropWordP (.var 0) q)
  .ite d (.ite r (.call₂ askLabelP (.sub r .one) (.sub d .one)) .zero) .zero

private theorem askRestP_nat (r p : Bytes) :
    askRestP.eval ![wordnum r, wordnum p] =
      optNB ((readCanonical (r.takeWhile (· != 44))).bind fun d =>
        (stripPrefix (askMid p) (r.drop (r.takeWhile (· != 44)).length)).bind fun r' =>
          (stripSuffix askSuffix r').bind fun a => if ident a then some (d, a) else none) := by
  have hq : sepP.eval ![wordnum r, 0, 44] = (r.takeWhile (· != 44)).length := sepP_zero r 44
  have hdrop (i : ℕ) : (r.drop i).take (r.length - i) = r.drop i := by
    rw [← List.length_drop, List.take_length]
  simp only [askRestP, dropWordP, Fn.eval_ite, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁,
    Fn.eval_len, Fn.eval_sub,
    Fn.eval_var, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    InstProg.eval_num_nat, hq, sliceP_nat, List.drop_zero, Nat.sub_zero, take_length_takeWhile,
    DecProg.canonP_nat, askMidP_nat, wlen_wordnum, hdrop, stripPrefixP_nat, fsub_nat]
  rcases readCanonical (r.takeWhile (· != 44)) with _ | d
  · rfl
  cases stripPrefix (askMid p) (r.drop (r.takeWhile (· != 44)).length) <;>
    simp [optN, optB, optNB, askLabelP_nat]

/-- **`canonask`** (inputs `w`, `p`): the budget and label of a canonical guard body, coded as
`⟪d, [a]⟫ + 1`, or `0`. -/
def canonaskP : Fn 2 :=
  let r : Fn 2 := .call₂ stripPrefixP (wordC askPrefix) (.var 0)
  .ite r (.call₂ askRestP (.sub r .one) (.var 1)) .zero

theorem canonaskP_nat (w p : Bytes) :
    canonaskP.eval ![wordnum w, wordnum p] = optNB (canonask w p) := by
  simp only [canonaskP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_sub, Fn.eval_var, Fn.eval_one,
    Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, eval_wordC_nat, stripPrefixP_nat,
    fsub_nat, canonask]
  rcases stripPrefix askPrefix w with _ | r
  · rfl
  simp only [optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, askRestP_nat]
  rcases readCanonical (r.takeWhile (· != 44)) with _ | d
  · rfl
  rcases stripPrefix (askMid p) (r.drop (r.takeWhile (· != 44)).length) with _ | s
  · rfl
  cases e : stripSuffix askSuffix s <;> simp [e, Option.bind]

/-- `classifyBody` (inputs identifier, menu stack, packed level and line body). -/
def classifyBodyP : Fn 3 :=
  let j : Fn 3 := .fst (.var 2)
  let s : Fn 3 := .snd (.var 2)
  let a : Fn 3 := dropWordP s (.num 7)
  let r : Fn 3 := .call₂ canonaskP s (.var 0)
  let data : Fn 3 := .sub r .one
  .ite (.mul (.call₃ atP s .zero (wordC b!"return ")) (.call₂ memP a (.var 1)))
    (.add (.pr .zero (.pr j a)) .one)
    (ifEq₂ s (wordC b!"else:") (.add (.pr (.num 2) j) .one)
      (.ite r
        (.ite (.call₂ memP (.snd data) (.var 1)) (.add (.pr .one (.pr j data)) .one) .zero)
        .zero))

private theorem classifyBodyP_nat (p : Bytes) (m : List Bytes) (j : ℕ) (s : Bytes) :
    classifyBodyP.eval ![wordnum p, wordsCode m, pair j (wordnum s)] =
      optOp (classifyBody p m j s) := by
  have hp : (stripPrefix b!"return " s).isSome ↔ s.take 7 = b!"return " := by
    have e := stripPrefix_drop b!"return " s 0
    rw [List.drop_zero, Nat.zero_add] at e
    rw [e]
    change (if s.take 7 = b!"return " then some (s.drop 7) else none).isSome ↔ _
    split <;> simp_all
  simp only [classifyBodyP, dropWordP, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₃, Fn.eval_call₂,
    Fn.eval_var, Fn.eval_zero, Fn.eval_one, Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_sub, Fn.eval_len, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eval_wordC_nat, pi₁_pair, pi₂_pair,
    InstProg.eval_num_nat, eval_ifEq₂_nat, fsub_nat,
    wlen_wordnum, sliceP_end_nat, atP_nat, List.drop_zero, wordnum_injective.eq_iff,
    memP_words, canonaskP_nat, classifyBody, hp]
  simp only [show (b!"return " : Bytes).length = 7 from rfl]
  have hret : b2n (decide (s.take 7 = b!"return ")) * b2n (decide (s.drop 7 ∈ m)) = 0 ↔
      ¬ (s.take 7 = b!"return " ∧ s.drop 7 ∈ m) := by
    by_cases h₁ : s.take 7 = b!"return " <;> by_cases h₂ : s.drop 7 ∈ m <;> simp [h₁, h₂]
  by_cases h : s.take 7 = b!"return " ∧ s.drop 7 ∈ m
  · rw [ite_eq_right (mt hret.mp (not_not_intro h)), ite_eq_left h]
    rfl
  rw [ite_eq_left (hret.mpr h), ite_eq_right h]
  by_cases e : s = b!"else:"
  · simp [e, optOp, opCode]
  rcases canonask s p with _ | ⟨d, a⟩
  · simp [e, optNB, optOp]
  by_cases h : a ∈ m <;> simp [e, h, optNB, optOp, opCode, memP_words]

private def spacesP : Fn 1 := .prec .one (.cat (wordC [32]) (.var 0))

private theorem spacesP_nat (n : ℕ) : spacesP.eval ![n] = wordnum (List.replicate n 32) := by
  induction n with
  | zero => simp [spacesP, wordnum]
  | succ n ih =>
    have e : spacesP.eval ![n + 1] = TrialC.wcat (wordnum [32]) (spacesP.eval ![n]) := by
      simp [spacesP, eval_wordC_nat]
    rw [e, ih, wcat_nat, InstProg.catCode_wordnum]
    rfl

/-- The indentation of a level (input the level). -/
def indentP : Fn 1 := .call₁ spacesP (.mul (.num 4) (.var 0))

theorem indentP_nat (j : ℕ) : indentP.eval ![j] = wordnum (indent j) := by
  simp [indentP, indent, spacesP_nat]

/-- **`classify`** (inputs `p`, `S`, `line`): the classified line, coded by `optOp`. -/
def classifyP : Fn 3 :=
  let n : Fn 3 := .call₂ (scanP blankC) (.var 2) .zero
  let j : Fn 3 := .div n (.num 4)
  ifEq₂ (.call₃ sliceP (.var 2) .zero n) (.call₁ indentP j)
    (.call₃ classifyBodyP (.var 0) (.var 1) (.pr j (dropWordP (.var 2) n))) .zero

theorem classifyP_nat (p : Bytes) (m : List Bytes) (line : Bytes) :
    classifyP.eval ![wordnum p, wordsCode m, wordnum line] = optOp (classify p m line) := by
  have hdrop (i : ℕ) : (line.drop i).take (line.length - i) = line.drop i := by
    rw [← List.length_drop, List.take_length]
  simp only [classifyP, dropWordP, eval_ifEq₂_nat, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁,
    Fn.eval_div, Fn.eval_len, Fn.eval_pr, Fn.eval_var, Fn.eval_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    InstProg.eval_num_nat, scanP_zero blankC_nat, TrialC.fdiv_nat,
    sliceP_nat, List.drop_zero, Nat.sub_zero, indentP_nat, wordnum_injective.eq_iff,
    wlen_wordnum, hdrop, classifyBodyP_nat, classify]
  split <;> rfl

private def headRestP : Fn 1 :=
  let p : Fn 1 := .call₁ identPrefixP (.var 0)
  ifEq₂ (dropWordP (.var 0) (.len p)) (wordC b!"(opp_source):") (.add p .one) .zero

/-- **`headname`** (input `line`). -/
def headnameP : Fn 1 :=
  let r : Fn 1 := .call₂ stripPrefixP (wordC b!"def ") (.var 0)
  .ite r (.call₁ headRestP (.sub r .one)) .zero

theorem headnameP_nat (line : Bytes) : headnameP.eval ![wordnum line] = optB (headname line) := by
  simp only [headnameP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_sub, Fn.eval_var,
    Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, eval_wordC_nat, stripPrefixP_nat, fsub_nat,
    headname]
  rcases stripPrefix b!"def " line with _ | r
  · rfl
  simp only [optB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, headRestP, eval_ifEq₂_nat,
    dropWordP, sliceP_end_nat, Fn.eval_call₃, Fn.eval_var, Fn.eval_len, Fn.eval_call₁,
    Fn.eval_add, Fn.eval_one,
    Fn.eval_zero, Matrix.cons_val_zero, identPrefixP_nat, wlen_wordnum, eval_wordC_nat,
    wordnum_injective.eq_iff]
  split <;> rfl

end CDEBot.Arith.CanonProg
