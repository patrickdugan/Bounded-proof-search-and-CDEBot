import CDEBot.Arith.LadderProg
import CDEBot.Statements.Words

/-!
# The shortlex scan word (M21b)

`rankwordP` finds the length class of a rank and prints its digits in the fixed printable alphabet.
-/

namespace CDEBot.Arith.RankProg

open CDEBot.Bytes CDEBot.Words
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ltP wordC c256 eval_ifEq_nat eval_ltP_nat eval_wordC_nat byteP_nat
  catCode_wordnum)
open TrialC (fsub_nat fdiv_nat fmod_nat)
open WireProg (byteAt optB optNN)
open LadderProg (iterateP iterateP_succ iterateP_zero iterateP_head)

/-- The size of a fixed-length class in the scan alphabet. -/
def pow100P : Fn 1 := .prec .one (.mul (.var 0) (.num 100))

theorem pow100P_nat (n : ℕ) : pow100P.eval ![n] = 100 ^ n := by
  induction n with
  | zero => simp [pow100P]
  | succ n ih =>
    have e : pow100P.eval ![n + 1] = pow100P.eval ![n] * 100 := by simp [pow100P]
    rw [e, ih, pow_succ]

/-- Try one length class, retaining the result once the local rank is known. -/
def locateStepP : Fn 1 :=
  let s : Fn 1 := .var 0
  let a : Fn 1 := .fst s
  let m : Fn 1 := .fst (.snd s)
  let j : Fn 1 := .snd (.snd s)
  let q : Fn 1 := .call₁ pow100P m
  .ite a s
    (.ite (ltP j q) (.pr (.add (.pr m j) .one) (.snd s))
      (.pr .zero (.pr (.add m .one) (.sub j q))))

private theorem locateStep_nat (a m j : ℕ) :
    locateStepP.eval ![pair a (pair m j)] =
      if a = 0 then
        if j < 100 ^ m then pair (pair m j + 1) (pair m j)
        else pair 0 (pair (m + 1) (j - 100 ^ m))
      else pair a (pair m j) := by
  by_cases h : j < 100 ^ m <;>
    simp [locateStepP, pow100P_nat, eval_ltP_nat, h]

private theorem locateIter_nat (f m j : ℕ) :
    π₁ ((iterateP locateStepP).eval ![f, pair 0 (pair m j)]) = optNN (locate 100 f m j) := by
  induction f generalizing m j with
  | zero => simp [iterateP_zero, locate, optNN]
  | succ f ih =>
    rw [iterateP_head, locateStep_nat, ite_eq_left rfl, locate]
    by_cases h : j < 100 ^ m
    · rw [ite_eq_left h, ite_eq_left h]
      let a := pair m j + 1
      have e (g : ℕ) : (iterateP locateStepP).eval ![g, pair a (pair m j)] = pair a (pair m j) := by
        induction g with
        | zero => exact iterateP_zero _ _
        | succ g ih =>
          rw [iterateP_succ, ih, locateStep_nat, ite_eq_right (by simp [a])]
      simp [a, e f, optNN]
    · rw [ite_eq_right h, ite_eq_right h]
      exact ih _ _

/-- Locate the length and local rank up to the supplied length bound (inputs fuel, length, rank). -/
def locateP : Fn 3 :=
  .fst (.call₂ (iterateP locateStepP) (.var 0) (.pr .zero (.pr (.var 1) (.var 2))))

theorem locateP_nat (f m j : ℕ) : locateP.eval ![f, m, j] = optNN (locate 100 f m j) := by
  simpa [locateP] using locateIter_nat f m j

/-- Consume one base-100 digit and prepend its alphabet byte. -/
def digitStepP : Fn 1 :=
  let n : Fn 1 := .fst (.var 0)
  let a : Fn 1 := .snd (.var 0)
  let c := byteAt (wordC alphabet : Fn 1) (.mod n (.num 100))
  .pr (.div n (.num 100)) (.cat (.add c256 c) a)

private theorem digitStepP_nat (n : ℕ) (a : Bytes) :
    digitStepP.eval ![pair n (wordnum a)] =
      pair (n / 100) (wordnum (letter ⟨n % 100, by omega⟩ :: a)) := by
  have h : n % 100 < alphabet.length := by rw [alphabet_length]; omega
  have e := WireProg.byteAt_nat alphabet h (wordC alphabet : Fn 1)
    (.mod (.fst (.var 0)) (.num 100)) ![pair n (wordnum a)] (by simp [eval_wordC_nat]) (by simp)
  simp only [digitStepP, Fn.eval_pr, Fn.eval_div, Fn.eval_cat, Fn.eval_add, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_var, Matrix.cons_val_zero, pi₁_pair, pi₂_pair,
    InstProg.eval_num_nat, InstProg.eval_c256_nat, fdiv_nat, e]
  rw [wcat_nat, show 256 + alphabet[n % 100].toNat = wordnum [alphabet[n % 100]] by simp [wordnum],
    catCode_wordnum]
  rfl

private theorem digitsIter_nat (m n : ℕ) (a : Bytes) :
    π₂ ((iterateP digitStepP).eval ![m, pair n (wordnum a)]) =
      wordnum (toBytes (fixedDigits 100 m n) ++ a) := by
  induction m generalizing n a with
  | zero => simp [iterateP_zero, fixedDigits, toBytes]
  | succ m ih =>
    rw [iterateP_head, digitStepP_nat, ih]
    simp [fixedDigits, toBytes, List.append_assoc]

/-- The word of a fixed length and local rank. -/
def rankDigitsP : Fn 2 :=
  .snd (.call₂ (iterateP digitStepP) (.var 0) (.pr (.var 1) .one))

theorem rankDigitsP_nat (m n : ℕ) :
    rankDigitsP.eval ![m, n] = wordnum (toBytes (fixedDigits 100 m n)) := by
  simpa [rankDigitsP, wordnum] using digitsIter_nat m n []

/-- **`rankword`** (inputs budget and rank), coded as an optional word. -/
def rankwordP : Fn 2 :=
  let p : Fn 2 := .call₃ locateP (.var 0) .one (.var 1)
  let q : Fn 2 := .sub p .one
  .ite (.var 0)
    (.ite p (.add (.call₂ rankDigitsP (.fst q) (.snd q)) .one) .zero)
    (ifEq (.var 1) 0 (.num 2) .zero)

theorem rankwordP_nat (k j : ℕ) : rankwordP.eval ![k, j] = optB (rankword k j) := by
  simp only [rankwordP, Fn.eval_ite, Fn.eval_var, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_add,
    Fn.eval_sub, Fn.eval_fst, Fn.eval_snd, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_ifEq_nat, InstProg.eval_num_nat, fsub_nat, locateP_nat,
    rankword, unrank, unrankPos]
  by_cases h : k = 0
  · by_cases hj : j = 0 <;> simp [h, hj, optB, toBytes, wordnum]
  rcases locate 100 k 1 j with _ | ⟨m, r⟩ <;> simp [h, optNN, optB, rankDigitsP_nat]

end CDEBot.Arith.RankProg
