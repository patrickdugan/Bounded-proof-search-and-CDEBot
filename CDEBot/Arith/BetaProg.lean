import CDEBot.Arith.LadderProg
import CDEBot.Arith.CanonProg

/-!
# `head` and `β` as programs (M21a)

Section 9.1 reads the budget of a source in two ways: from a ladder (`lad`), and from a
well-formed first guard after a header (`head`). `β` takes the first that succeeds, and is zero
otherwise; `betaCode` applies it to sentinel codes. This is ground symbol `6` of the registry.

* `headP`: `head`, coded by `optN`;
* `betaP`: `betaCode`, from `ladreadP` and `headP`.
-/

namespace CDEBot.Arith.BetaProg

open CDEBot.Bytes CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC wordTestP encL b2n)
open WireProg (optN)

open WireProg (decodeP decodeP_nat optB optNB)
open TextProg (linesP linesP_nat lenLP lenLP_nat validtextP validtextP_nat
  stripPrefixP stripPrefixP_nat)
open MenuProg (wordsCode valididP valididP_nat)
open CanonProg (headnameP headnameP_nat canonaskP canonaskP_nat)
open LadderProg (ladreadP ladreadP_nat optLad)
open InstProg (eval_ltP_nat eval_wordC_nat b2n_false b2n_true)
open TrialC (fsub_nat)
open SubstProg (nthP)
open TableProg (nthP_getD)

/-- Find the budget in the guard after a header (inputs header line, guard line). -/
private def headLinesP : Fn 2 :=
  let p : Fn 2 := .call₁ headnameP (.var 0)
  let r : Fn 2 := .call₂ stripPrefixP (wordC (Canonical.indent 1)) (.var 1)
  let a : Fn 2 := .call₂ canonaskP (.sub r .one) (.sub p .one)
  .ite p (.ite (.call₂ valididP (.sub p .one) .zero)
    (.ite r (.ite a (.add (.fst (.sub a .one)) .one) .zero) .zero) .zero) .zero

private theorem headLinesP_nat (h l : Bytes) :
    headLinesP.eval ![wordnum h, wordnum l] =
      optN (match Canonical.headname h with
        | none => none
        | some p =>
          if validid p [] then
            match stripPrefix (Canonical.indent 1) l with
            | none => none
            | some r => (Canonical.canonask r p).map Prod.fst
          else none) := by
  simp only [headLinesP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fn.eval_sub, Fn.eval_one, Fn.eval_zero,
    Fn.eval_add, Fn.eval_fst, fsub_nat, headnameP_nat, stripPrefixP_nat, eval_wordC_nat]
  rcases Canonical.headname h with _ | p
  · rfl
  have hp : valididP.eval ![wordnum p, 0] = b2n (validid p []) := valididP_nat p []
  cases he : validid p []
  · simp [hp, he, optB.eq_2, optN]
  simp only [hp, he, optB.eq_2, Nat.add_one_ne_zero, Nat.add_sub_cancel,
    ↓reduceIte, b2n_true]
  rcases stripPrefix (Canonical.indent 1) l with _ | r
  · rfl
  simp only [optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, canonaskP_nat]
  rcases Canonical.canonask r p with _ | ⟨d, a⟩ <;> simp [optNB, optN]

/-- **`head`** (input `s`). -/
def headP : Fn 1 :=
  let ls : Fn 1 := .call₁ linesP (.var 0)
  .ite (.mul (.call₁ validtextP (.var 0)) (ltP .one (.call₁ lenLP ls)))
    (.call₂ headLinesP (.call₂ nthP .zero ls) (.call₂ nthP .one ls)) .zero

theorem headP_nat (w : Bytes) : headP.eval ![wordnum w] = optN (head w) := by
  simp only [headP, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var,
    Matrix.cons_val_zero, Fn.eval_one, Fn.eval_zero, linesP_nat, validtextP_nat,
    eval_ltP_nat, lenLP_nat, List.length_map, nthP_getD, head]
  cases validtext w
  · simp [optN]
  rcases splitOn newline w with _ | ⟨h, _ | ⟨l, rest⟩⟩
  · simp [optN]
  · simp [optN]
  have hlen : 1 < (h :: l :: rest).length := by simp
  have hg₀ : ((h :: l :: rest).map wordnum).getD 0 0 = wordnum h := rfl
  have hg₁ : ((h :: l :: rest).map wordnum).getD 1 0 = wordnum l := rfl
  simp only [hlen, hg₀, hg₁, b2n_true, ↓reduceIte, Nat.one_mul, Nat.one_ne_zero]
  rw [headLinesP_nat]
  rcases Canonical.headname h with _ | p <;> rfl

/-- **`β` on codes** (input `s`). -/
def betaP : Fn 1 :=
  let w : Fn 1 := .call₁ decodeP (.var 0)
  let s : Fn 1 := .sub w .one
  let r : Fn 1 := .call₁ ladreadP s
  .ite w (.ite r (.fst (.sub r .one)) (.sub (.call₁ headP s) .one)) .zero

/-- **`betaP` computes `β`** on every number. -/
theorem betaP_nat (s : ℕ) : betaP.eval ![s] = Guest.betaCode s := by
  simp only [betaP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_sub, Fn.eval_var, Fn.eval_one, Fn.eval_zero,
    Fn.eval_fst, Matrix.cons_val_zero, decodeP_nat, fsub_nat, Guest.betaCode]
  rcases decodeWord s with _ | w
  · rfl
  simp only [optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, Guest.beta,
    ladreadP_nat, headP_nat]
  rcases ladread w with _ | ⟨k, m⟩
  · cases head w <;> rfl
  · simp [optLad]

end CDEBot.Arith.BetaProg
