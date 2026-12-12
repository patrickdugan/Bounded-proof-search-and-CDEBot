import CDEBot.Arith.ParseProg

/-!
# The recognizer `good` as a program (M21a)

The recognizer (10), `good(⌜A⌝, i, k, t)` on codes (`goodCode`), accepts exactly the prints of
`node(k, a_i, leaf(a_i), V)` with every budget of `V` equal to `k` and every leaf of `V` after
position `i` (`good_print`, `eq_of_good`). This is ground symbol `7` of the registry.

The program decodes the menu (`getmenuP`), parses `t` (`parseTextP`), and reads the shape off the
classified lines of the tree: `ops 1 (node d b (leaf a) V)` is
`guard 1 d b :: leaf 2 a :: els 1 :: ops 2 V`, and the budgets and leaves of `V` are those of the
guards and leaves among `ops 2 V`.

Calls have arity at most three, so the program is `goodCore` with `k` and `t` paired, and
`goodP` unpacks it for the registry.
-/

namespace CDEBot.Arith.GoodProg

open CDEBot.Bytes CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC wordTestP encL b2n)

open MenuProg (wordsCode optWords memP memP_words getmenuP getmenuP_nat menugoodP menugoodP_nat
  allTailP allTailP_nat allTail_ignore)
open CanonProg (opCode)
open ParseProg (parseTextP parseTextP_nat optPT)
open WireProg (optB decodeP decodeP_nat)
open TextProg (lenLP lenLP_nat)
open InstProg (eval_ifEq_nat eval_ifEq₂_nat eval_ltP_nat b2n_true b2n_false)
open TrialC (fsub_nat)
open SubstProg (dropP nthP)
open TableProg (dropP_all nthP_getD)

private def fallbackOK (k : ℕ) (m : List Bytes) : Op Bytes Bytes → Bool
  | .leaf _ a => decide (a ∈ m)
  | .guard _ d _ => decide (d = k)
  | .els _ => true

/-- Check the budget or leaf membership of a single fallback row. -/
def fallbackTestP : Fn 3 :=
  let o : Fn 3 := .var 0
  let data : Fn 3 := .snd o
  let k : Fn 3 := .fst (.var 2)
  let m : Fn 3 := .snd (.var 2)
  ifEq (.fst o) 0 (.call₂ memP (.snd data) m)
    (ifEq (.fst o) 1 (ifEq₂ (.fst (.snd data)) k .one .zero) .one)

private theorem fallbackTestP_nat (k : ℕ) (m : List Bytes) (o : Op Bytes Bytes)
    (ls : List (Op Bytes Bytes)) :
    fallbackTestP.eval ![opCode o, encL (ls.map opCode), pair k (wordsCode m)] =
      b2n (fallbackOK k m o) := by
  cases o <;> simp [fallbackTestP, fallbackOK, eval_ifEq_nat, eval_ifEq₂_nat,
    opCode, memP_words, b2n]

private theorem fallbackOK_ops (k : ℕ) (m : List Bytes) (j : ℕ) (T : Tree Bytes Bytes) :
    (ops j T).all (fallbackOK k m) = true ↔
      (∀ d ∈ T.budgets, d = k) ∧ ∀ b ∈ T.leaves, b ∈ m := by
  induction T generalizing j with
  | leaf => simp [ops, fallbackOK, Tree.budgets, Tree.leaves]
  | node d b U V ihU ihV =>
    simp only [ops, List.all_cons, List.all_append, Bool.and_eq_true, fallbackOK,
      decide_eq_true_eq, true_and, ihU, ihV, Tree.budgets, Tree.leaves,
      List.mem_cons, List.mem_append, or_imp, forall_and]
    have hd : (∀ x : ℕ, x = d → x = k) ↔ d = k := ⟨fun h => h d rfl, by rintro rfl _ rfl; rfl⟩
    rw [hd]
    tauto

private theorem fallbackP_nat (k : ℕ) (m : List Bytes) (j : ℕ) (T : Tree Bytes Bytes) :
    (allTailP fallbackTestP).eval ![encL ((ops j T).map opCode), pair k (wordsCode m)] =
      b2n (decide ((∀ d ∈ T.budgets, d = k) ∧ ∀ b ∈ T.leaves, b ∈ m)) := by
  have e := allTailP_nat opCode fallbackTestP (fun o _ => fallbackOK k m o) _
    (fallbackTestP_nat k m) (ops j T)
  rw [e, allTail_ignore]
  congr 1
  exact Bool.eq_iff_iff.2 (by simpa using fallbackOK_ops k m j T)

/-- Check the root, its positive leaf, and the fallback rows of a canonical parse. -/
def goodShapeP : Fn 3 :=
  let m : Fn 3 := .var 0
  let i : Fn 3 := .var 1
  let k : Fn 3 := .fst (.var 2)
  let rows : Fn 3 := .snd (.var 2)
  let a : Fn 3 := .call₂ nthP (.sub i .one) m
  let g : Fn 3 := .pr .one (.pr .one (.pr k a))
  let r : Fn 3 := .pr .zero (.pr (.num 2) a)
  ifEq₂ (.call₂ nthP .zero rows) g
    (ifEq₂ (.call₂ nthP .one rows) r
      (.call₂ (allTailP fallbackTestP) (.call₂ dropP (.num 3) rows) (.pr k (.call₂ dropP i m)))
      .zero)
    .zero

private theorem goodShapeP_nat (m : List Bytes) (i k : ℕ) (T : Tree Bytes Bytes)
    (hi : i - 1 < m.length) :
    goodShapeP.eval ![wordsCode m, i, pair k (encL ((ops 1 T).map opCode))] =
      b2n (match T with
      | .node d b (.leaf a) V =>
        decide (d = k ∧ b = m[i - 1] ∧ a = m[i - 1] ∧ (∀ e ∈ V.budgets, e = k) ∧
          ∀ c ∈ V.leaves, c ∈ m.drop i)
      | _ => false) := by
  let a := m[i - 1]
  have ha : nthP.eval ![i - 1, wordsCode m] = wordnum a := by
    simp [wordsCode, nthP_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, a]
  have hd : dropP.eval ![i, wordsCode m] = wordsCode (m.drop i) := by
    simp [wordsCode, dropP_all]
  have hg (a b : ℕ) (l : List ℕ) : (a :: b :: l).getD 1 0 = b := rfl
  simp only [goodShapeP, eval_ifEq₂_nat, Fn.eval_call₂, Fn.eval_sub, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_pr, Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, InstProg.eval_num_nat,
    pi₁_pair, pi₂_pair, fsub_nat, ha, hd, nthP_getD, dropP_all]
  cases T with
  | leaf b => simp [ops, opCode, pair_ext_iff]
  | node d b U V =>
    cases U with
    | leaf u =>
      simp only [ops, List.singleton_append, List.map_cons, List.getD_cons_zero, opCode,
        hg, pair_ext_iff, true_and, wordnum_injective.eq_iff, List.drop_succ_cons,
        List.drop_zero, fallbackP_nat, a]
      by_cases h : d = k <;> by_cases hb : b = m[i - 1] <;> by_cases hu : u = m[i - 1] <;>
        simp [h, hb, hu, b2n]
    | node e c U W =>
      simp only [ops, List.cons_append, List.map_cons, List.getD_cons_zero, hg, opCode]
      simp [pair_ext_iff]

/-- Recognize the required root and fallback on a decoded menu and source. -/
def goodTextP : Fn 3 :=
  let m : Fn 3 := .var 0
  let i : Fn 3 := .var 1
  let k : Fn 3 := .fst (.var 2)
  let t : Fn 3 := .snd (.var 2)
  let r : Fn 3 := .call₂ parseTextP m t
  .ite (.mul (.call₁ menugoodP m) (.mul (ltP .zero i) (ltP i (.call₁ lenLP m))))
    (.ite r (.call₃ goodShapeP m i (.pr k (.snd (.sub r .one)))) .zero) .zero

private theorem goodTextP_nat (m : List Bytes) (i k : ℕ) (t : Bytes) :
    goodTextP.eval ![wordsCode m, i, pair k (wordnum t)] = b2n (good m i k t) := by
  have hlen : lenLP.eval ![wordsCode m] = m.length := by simp [wordsCode, lenLP_nat]
  simp only [goodTextP, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_pr, Fn.eval_sub, Fn.eval_var, Fn.eval_one, Fn.eval_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair,
    fsub_nat, menugoodP_nat, hlen, eval_ltP_nat, parseTextP_nat, good]
  by_cases h : Installed.menugood m = true ∧ 1 ≤ i ∧ i < m.length
  · rw [dite_eq_left h]
    have hi : i - 1 < m.length := by omega
    have hi' : 0 < i := by omega
    rcases Canonical.parseText m t with _ | ⟨p, T⟩
    · simp [h.1, hi', h.2.2, optPT]
    simp only [h.1, b2n_true, hi', h.2.2, ↓reduceIte, Nat.mul_one, optPT,
      Nat.add_one_ne_zero, Nat.add_sub_cancel, pi₂_pair, goodShapeP_nat m i k T hi]
    cases T with
    | leaf => rfl
    | node d b U V => cases U <;> rfl
  · rw [dite_eq_right h]
    by_cases hm : Installed.menugood m = true
    · by_cases hi : 0 < i
      · have hr : ¬i < m.length := fun hr => h ⟨hm, hi, hr⟩
        simp [hm, hr]
      · simp [hi]
    · simp [Bool.eq_false_iff.2 hm]

/-- **The recognizer, packed** (inputs `mc`, `i`, `⟪k, t⟫`). -/
def goodCore : Fn 3 :=
  let m : Fn 3 := .call₁ getmenuP (.var 0)
  let t : Fn 3 := .call₁ decodeP (.snd (.var 2))
  .ite (.mul m t)
    (.call₃ goodTextP (.sub m .one) (.var 1) (.pr (.fst (.var 2)) (.sub t .one)))
    .zero

/-- **The recognizer** (inputs `mc`, `i`, `k`, `t`). -/
def goodP : Fn 4 := .call₃ goodCore (.var 0) (.var 1) (.pr (.var 2) (.var 3))

theorem goodCore_nat (mc i k t : ℕ) :
    goodCore.eval ![mc, i, pair k t] = if Guest.goodCode mc i k t then 1 else 0 := by
  change goodCore.eval ![mc, i, pair k t] = b2n (Guest.goodCode mc i k t)
  simp only [goodCore, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair, fsub_nat,
    getmenuP_nat, decodeP_nat, Guest.goodCode]
  cases Installed.getmenu mc <;> cases decodeWord t <;> simp [optWords, optB, goodTextP_nat, b2n]

/-- **`goodP` computes `good`** on every input. -/
theorem goodP_nat (mc i k t : ℕ) :
    goodP.eval ![mc, i, k, t] = if Guest.goodCode mc i k t then 1 else 0 := by
  simp [goodP, goodCore_nat]

end CDEBot.Arith.GoodProg
