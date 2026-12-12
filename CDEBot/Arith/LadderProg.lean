import CDEBot.Arith.MenuProg

/-!
# The ladder print and `lad` as programs (M21a)

The priority program `L_k` is printed by `ladder` (`Guest/Recognizer.lean`), and `lad`
(`ladread`) reads back its budget and menu, accepting only exact reprints. Here both are
programs on word codes:

* `quoteP`: the quoted labels of the menu row (`quotedItems`);
* `ladderP`: the print `ladder z m`, from fixed text, the quoted labels and `dec z`;
* `ladreadP`: `ladread`, coded by `optLad` (`none ↦ 0`, `some (k, m) ↦ ⟪k, wordsCode m⟫ + 1`).

`ladreadP` does not follow the line-by-line reader. It extracts the candidate menu and budget from
their fixed positions in a print, and accepts when the menu is good and the reprint is the input:
`ladread_sound` and `ladread_ladder` show that this computes `ladread` exactly.
-/

namespace CDEBot.Arith.LadderProg

open CDEBot.Bytes CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC encL b2n)
open MenuProg (wordsCode)

/-- The code of an optional budget and menu. -/
noncomputable def optLad : Option (ℕ × List Bytes) → ℕ
  | none => 0
  | some (k, m) => pair k (wordsCode m) + 1

open MenuProg (optWords menugoodP menugoodP_nat)
open TextProg (atP atP_nat dropWordP sliceP_end_nat linesP linesP_nat lenLP lenLP_nat
  stripPrefixP stripPrefixP_nat stripSuffixP stripSuffixP_nat stripPrefix_drop)
open WireProg (sepP sepP_nat sliceP sliceP_nat optB optN)
open SubstProg (nthP)
open TableProg (nthP_getD)
open ReadProg (pushP revP revP_nat)
open InstProg (eval_ifEq_nat eval_ifEq₂_nat eval_wordC_nat catCode_wordnum)
open TrialC (fsub_nat wlen_wordnum)

private def quotedP {k : ℕ} (a : Fn k) : Fn k :=
  .cat (wordC b!"'") (.cat a (wordC b!"'"))

private theorem quotedP_nat {k : ℕ} (a : Fn k) (v : Fin k → ℕ) (s : Bytes)
    (h : a.eval v = wordnum s) : (quotedP a).eval v = wordnum (b!"'" ++ (s ++ b!"'")) := by
  simp [quotedP, eval_wordC_nat, h, wcat_nat, catCode_wordnum]

private def quoteG : Fn 2 :=
  let S : Fn 3 := .var 2
  let i : Fn 3 := .sub (.sub (.call₁ lenLP S) .one) (.var 1)
  let a : Fn 3 := quotedP (.call₂ nthP i S)
  .prec .one (.cat a (.ite (.var 1) (.cat (wordC b!", ") (.var 0)) .one))

/-- **The quoted labels** (input `S`, the stack of the menu). -/
def quoteP : Fn 1 := .call₂ quoteG (.call₁ lenLP (.var 0)) (.var 0)

private theorem quoteG_nat (m : List Bytes) : ∀ j ≤ m.length,
    quoteG.eval ![j, wordsCode m] = wordnum (quotedItems (m.drop (m.length - j)))
  | 0, _ => by simp [quoteG, quotedItems, wordnum]
  | j + 1, hj => by
    let i := m.length - 1 - j
    have hi : i < m.length := by dsimp [i]; omega
    let a : Fn 3 := .call₂ nthP (.sub (.sub (.call₁ lenLP (.var 2)) .one) (.var 1)) (.var 2)
    let v : Fin 3 → ℕ := ![quoteG.eval ![j, wordsCode m], j, wordsCode m]
    have hq : a.eval v = wordnum m[i] := by
      dsimp only [a, v]
      simp [wordsCode, lenLP_nat, nthP_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, i]
    have hstep : quoteG.eval ![j + 1, wordsCode m] =
        wordnum (b!"'" ++ (m[i] ++ b!"'") ++
          if j = 0 then [] else b!", " ++ quotedItems (m.drop (m.length - j))) := by
      simp only [quoteG, Fn.eval_prec_succ, Fn.eval_cat]
      change TrialC.wcat ((quotedP a).eval v)
        ((Fn.ite (.var 1) (.cat (wordC b!", ") (.var 0)) .one).eval v) = _
      rw [quotedP_nat _ _ _ hq]
      have he : (Fn.ite (.var 1) (.cat (wordC b!", ") (.var 0)) .one).eval v =
          wordnum (if j = 0 then [] else b!", " ++ quotedItems (m.drop (m.length - j))) := by
        have hj' := quoteG_nat m j (by omega)
        by_cases h : j = 0
        · simp [v, h, wordnum]
        · simp [v, h, eval_wordC_nat, hj', wcat_nat, catCode_wordnum]
      rw [he, wcat_nat, catCode_wordnum]
    rw [hstep, show m.length - (j + 1) = i by dsimp [i]; omega, List.drop_eq_getElem_cons hi,
      show i + 1 = m.length - j by dsimp [i]; omega]
    cases j with
    | zero => simp [quotedItems]
    | succ j =>
      obtain ⟨b, r, hr⟩ := List.exists_cons_of_ne_nil
        (l := m.drop (m.length - (j + 1))) (by simp [List.drop_eq_nil_iff]; omega)
      simp [hr, quotedItems, List.append_assoc]

theorem quoteP_nat (m : List Bytes) : quoteP.eval ![wordsCode m] = wordnum (quotedItems m) := by
  have h : lenLP.eval ![wordsCode m] = m.length := by simp [wordsCode, lenLP_nat]
  simp [quoteP, h, quoteG_nat m _ le_rfl]

/-- **The ladder print** (inputs `z`, `S`). -/
def ladderP : Fn 2 :=
  let a : Fn 2 := .var 1
  let l : Fn 2 := .call₁ lenLP a
  .cat (wordC (unlines [b!"def L_k(opp_source):"]))
  (.cat (wordC b!"    menu = (")
  (.cat (.call₁ quoteP a)
  (.cat (ifEq l 1 (wordC b!",") .one)
  (.cat (wordC (unlines [b!")", b!"    possible = ret(opp_source, menu)",
      b!"    for a in menu[:-1]:", b!"        if a in possible:"]))
  (.cat (wordC b!"            if search(")
  (.cat (.call₁ DecProg.decP (.var 0))
    (wordC (unlines [b!", opp_source, joint('L_k', a)):", b!"                return a",
      b!"    return menu[-1]"]))))))))

theorem ladderP_nat (z : ℕ) (m : List Bytes) :
    ladderP.eval ![z, wordsCode m] = wordnum (ladder z m) := by
  have h : lenLP.eval ![wordsCode m] = m.length := by simp [wordsCode, lenLP_nat]
  have e : (if m.length = 1 then wordnum b!"," else 1) =
      wordnum (if m.length = 1 then b!"," else []) := by split <;> rfl
  simp only [ladderP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_ifEq_nat, eval_wordC_nat, quoteP_nat, DecProg.decP_nat,
    Fn.eval_one, h, e, wcat_nat, catCode_wordnum]
  simp [ladder, ladderLines, menuRow, searchRow, List.append_assoc]

/-! ## Quoted items -/

private def skipSepP : Fn 1 :=
  .ite (.call₃ atP (.var 0) .zero (wordC b!", ")) (dropWordP (.var 0) (.num 2))
    (.ite (.call₃ atP (.var 0) .zero (wordC b!",")) (dropWordP (.var 0) .one) (.var 0))

private theorem skipSepP_nat (w : Bytes) : skipSepP.eval ![wordnum w] = wordnum (skipSep w) := by
  simp only [skipSepP, Fn.eval_ite, Fn.eval_call₃, Fn.eval_var, Fn.eval_zero, Matrix.cons_val_zero,
    eval_wordC_nat, atP_nat, List.drop_zero, dropWordP, Fn.eval_len, Fn.eval_one,
    InstProg.eval_num_nat, wlen_wordnum, sliceP_end_nat, skipSep, startsWith]
  have e (u : Bytes) : stripPrefix u w =
      if w.take u.length = u then some (w.drop u.length) else none := by
    simpa using stripPrefix_drop u w 0
  simp only [e, List.length_cons, List.length_nil]
  by_cases h : w.take 2 = b!", " <;> by_cases h' : w.take 1 = b!"," <;> simp [h, h']

private def readItem (w : Bytes) : Option (Bytes × Bytes) :=
  match stripPrefix [39] w with
  | none => none
  | some r =>
    let a := r.takeWhile (· != 39)
    if a.length = r.length then none else some (skipSep (r.drop (a.length + 1)), a)

private theorem readItems_cons (c : UInt8) (w : Bytes) :
    readItems (c :: w) = (readItem (c :: w)).bind fun (r, a) =>
      (readItems r).map (a :: ·) := by
  by_cases h : c = 39 <;>
    by_cases h' : (w.takeWhile (· != 39)).length = w.length <;>
    simp [readItems.eq_2, readItem, stripPrefix, h, h', eq_comm (a := (39 : UInt8)) (b := c)]

private theorem readItem_short {w r a : Bytes} (h : readItem w = some (r, a)) :
    r.length < w.length := by
  cases w with
  | nil => simp [readItem, stripPrefix] at h
  | cons c w =>
    by_cases hc : c = 39
    · have e : (w.takeWhile (· != 39)).length ≠ w.length := by
        intro he
        simp [readItem, stripPrefix, hc, he] at h
      simp only [readItem, stripPrefix, hc, ↓reduceIte, e, Option.some.injEq,
        Prod.mk.injEq] at h
      rw [← h.1]
      have := length_skipSep_le (w.drop ((w.takeWhile (· != 39)).length + 1))
      simp only [List.length_drop, List.length_cons] at *
      omega
    · simp [readItem, stripPrefix, hc, eq_comm (a := (39 : UInt8)) (b := c)] at h

private def readItemRestP : Fn 1 :=
  let q : Fn 1 := .call₃ sepP (.var 0) .zero (.num 39)
  ifEq₂ q (.len (.var 0)) .zero
    (.add (.pr (.call₁ skipSepP (dropWordP (.var 0) (.add q .one)))
      (.call₃ sliceP (.var 0) .zero q)) .one)

private def readItemP : Fn 1 :=
  let r : Fn 1 := .call₂ stripPrefixP (wordC [39]) (.var 0)
  .ite r (.call₁ readItemRestP (.sub r .one)) .zero

private noncomputable def optItem : Option (Bytes × Bytes) → ℕ
  | none => 0
  | some (r, a) => pair (wordnum r) (wordnum a) + 1

private theorem readItemP_nat (w : Bytes) : readItemP.eval ![wordnum w] = optItem (readItem w) := by
  simp only [readItemP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_sub,
    Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, eval_wordC_nat, stripPrefixP_nat, fsub_nat,
    readItem]
  rcases stripPrefix [39] w with _ | r
  · rfl
  have hq : sepP.eval ![wordnum r, 0, 39] = (r.takeWhile (· != 39)).length := by
    change sepP.eval ![wordnum r, 0, (39 : UInt8).toNat] = _
    rw [sepP_nat]
    cases r <;> simp [Surface.Wire.sep]
  have hdrop (i : ℕ) : (r.drop i).take (r.length - i) = r.drop i := by
    rw [← List.length_drop, List.take_length]
  simp only [optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, readItemRestP,
    eval_ifEq₂_nat, Fn.eval_len, Fn.eval_call₃, Fn.eval_var, Fn.eval_zero, Fn.eval_add,
    Fn.eval_one, Matrix.cons_val_zero, InstProg.eval_num_nat, hq, wlen_wordnum, Fn.eval_pr,
    Fn.eval_call₁, dropWordP, sliceP_nat, List.drop_zero, Nat.sub_zero,
    take_length_takeWhile, hdrop, skipSepP_nat]
  split <;> rfl

/-- Iterate a unary transition (inputs count and initial state). -/
def iterateP (step : Fn 1) : Fn 2 := .prec (.var 0) (.call₁ step (.var 0))

theorem iterateP_zero (step : Fn 1) (s : ℕ) : (iterateP step).eval ![0, s] = s := by simp [iterateP]

theorem iterateP_succ (step : Fn 1) (n s : ℕ) :
    (iterateP step).eval ![n + 1, s] = step.eval ![(iterateP step).eval ![n, s]] := by
  simp [iterateP]

theorem iterateP_head (step : Fn 1) (n s : ℕ) :
    (iterateP step).eval ![n + 1, s] = (iterateP step).eval ![n, step.eval ![s]] := by
  induction n with
  | zero => rw [iterateP_succ, iterateP_zero, iterateP_zero]
  | succ n ih => simp only [iterateP_succ step (n + 1), ih, iterateP_succ]

private noncomputable def itemsState (w : Bytes) (acc : List Bytes) : ℕ :=
  pair (wordnum w) (wordsCode acc) + 1

private def itemsStep : Fn 1 :=
  let s : Fn 1 := .sub (.var 0) .one
  let w : Fn 1 := .fst s
  let item : Fn 1 := .call₁ readItemP w
  .ite (.var 0)
    (.ite (.len w)
      (.ite item
        (.add (.pr (.fst (.sub item .one)) (pushP (.snd (.sub item .one)) (.snd s))) .one)
        .zero)
      (.var 0))
    .zero

private theorem itemsStep_nat (w : Bytes) (acc : List Bytes) :
    itemsStep.eval ![itemsState w acc] =
      if w = [] then itemsState w acc
      else match readItem w with
        | none => 0
        | some (r, a) => itemsState r (a :: acc) := by
  have hlen : w.length = 0 ↔ w = [] := List.length_eq_zero_iff
  simp only [itemsStep, itemsState, Fn.eval_ite, Fn.eval_call₁, Fn.eval_var, Fn.eval_one,
    Fn.eval_zero, Fn.eval_sub, Fn.eval_fst, Fn.eval_snd, Fn.eval_add, Fn.eval_pr, Fn.eval_len,
    Matrix.cons_val_zero, fsub_nat, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    pi₁_pair, pi₂_pair, wlen_wordnum, hlen, readItemP_nat, pushP]
  split
  · rfl
  rcases readItem w with _ | ⟨r, a⟩ <;> simp [optItem, wordsCode, encL]

private def itemsFinish : Fn 1 :=
  let acc : Fn 1 := .snd (.sub (.var 0) .one)
  .ite (.var 0) (.add (.call₂ revP (.call₁ lenLP acc) acc) .one) .zero

private theorem itemsFinish_nat (w : Bytes) (acc : List Bytes) :
    itemsFinish.eval ![itemsState w acc] = optWords (some acc.reverse) := by
  have e := revP_nat (acc.map wordnum)
  simp only [List.length_map] at e
  simp [itemsFinish, itemsState, wordsCode, lenLP_nat, e, List.map_reverse, optWords]

private theorem itemsIter_zero (n : ℕ) : (iterateP itemsStep).eval ![n, 0] = 0 := by
  induction n with
  | zero => exact iterateP_zero _ _
  | succ n ih =>
    rw [iterateP_succ, ih]
    simp [itemsStep]

private theorem itemsIter_nat (n : ℕ) (w : Bytes) (acc : List Bytes) (h : w.length ≤ n) :
    itemsFinish.eval ![(iterateP itemsStep).eval ![n, itemsState w acc]] =
      optWords ((readItems w).map (acc.reverse ++ ·)) := by
  induction n generalizing w acc with
  | zero =>
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
    simp [iterateP_zero, itemsFinish_nat, readItems.eq_1]
  | succ n ih =>
    rw [iterateP_head, itemsStep_nat]
    cases w with
    | nil => simpa using ih [] acc (by simp)
    | cons c w =>
      simp only [List.cons_ne_nil, ↓reduceIte, readItems_cons]
      rcases hi : readItem (c :: w) with _ | ⟨r, a⟩
      · simp [itemsIter_zero, itemsFinish, optWords]
      · rw [ih r (a :: acc) (by have := readItem_short hi; omega)]
        cases e : readItems r <;> simp [e, List.reverse_cons, List.append_assoc]

/-- Read the quoted tuple items (input the bytes inside the parentheses). -/
def readItemsP : Fn 1 :=
  .call₁ itemsFinish (.call₂ (iterateP itemsStep) (.len (.var 0))
    (.add (.pr (.var 0) .zero) .one))

theorem readItemsP_nat (w : Bytes) : readItemsP.eval ![wordnum w] = optWords (readItems w) := by
  have e := itemsIter_nat w.length w [] le_rfl
  simpa [readItemsP, itemsState, wordsCode, encL, wlen_wordnum] using e

/-! ## Reading the ladder -/

/-- Read the menu from the fixed tuple line of a ladder. -/
def rowMenuP : Fn 1 :=
  let r : Fn 1 := .call₂ stripPrefixP (wordC b!"    menu = (") (.var 0)
  let inner : Fn 1 := .call₂ stripSuffixP (wordC b!")") (.sub r .one)
  .ite r (.ite inner (.call₁ readItemsP (.sub inner .one)) .zero) .zero

private def rowMenu (row : Bytes) : Option (List Bytes) :=
  match stripPrefix b!"    menu = (" row with
  | none => none
  | some r =>
    match stripSuffix b!")" r with
    | none => none
    | some inner => readItems inner

private theorem rowMenuP_nat (row : Bytes) :
    rowMenuP.eval ![wordnum row] = optWords (rowMenu row) := by
  simp only [rowMenuP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_sub, Fn.eval_var,
    Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, eval_wordC_nat, stripPrefixP_nat, fsub_nat,
    rowMenu]
  rcases stripPrefix b!"    menu = (" row with _ | r
  · rfl
  simp only [optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, stripSuffixP_nat]
  rcases stripSuffix b!")" r with _ | r'
  · rfl
  simp [readItemsP_nat]

/-- The tuple reader recovers the menu from the printed line. -/
theorem rowMenuP_menuRow {m : List Bytes} (hm : Installed.menugood m = true) :
    rowMenuP.eval ![wordnum (menuRow m)] = wordsCode m + 1 := by
  have hid := fun a (ha : a ∈ m) => Installed.ident_of_menugood hm ha
  have hne := Installed.ne_nil_of_menugood hm
  let c : Bytes := if m.length = 1 then b!"," else []
  have hc : c = [] ∨ c = b!"," := by unfold c; split <;> simp
  have e : menuRow m = b!"    menu = (" ++ ((quotedItems m ++ c) ++ b!")") := by
    simp [menuRow, c]
  rw [rowMenuP_nat, e]
  simp only [rowMenu, stripPrefix_append, stripSuffix_append, readItems_quotedItems hne hid c hc,
    optWords]

/-- Read the budget from the fixed search line of a ladder. -/
def rowBudgetP : Fn 1 :=
  let r : Fn 1 := .call₂ stripPrefixP (wordC b!"            if search(") (.var 0)
  let w : Fn 1 := .sub r .one
  .ite r (.call₁ DecProg.rdecP (.call₃ sliceP w .zero (.call₃ sepP w .zero (.num 44)))) .zero

private def rowBudget (row : Bytes) : Option ℕ :=
  match stripPrefix b!"            if search(" row with
  | none => none
  | some r => readDecimal (r.takeWhile (· != 44))

private theorem rowBudgetP_nat (row : Bytes) :
    rowBudgetP.eval ![wordnum row] = optN (rowBudget row) := by
  simp only [rowBudgetP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_sub,
    Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, eval_wordC_nat,
    InstProg.eval_num_nat, stripPrefixP_nat, fsub_nat, rowBudget]
  rcases stripPrefix b!"            if search(" row with _ | r
  · rfl
  have hq : sepP.eval ![wordnum r, 0, 44] = (r.takeWhile (· != 44)).length := by
    change sepP.eval ![wordnum r, 0, (44 : UInt8).toNat] = _
    rw [sepP_nat]
    cases r <;> simp [Surface.Wire.sep]
  simp [optB, hq, sliceP_nat, take_length_takeWhile, DecProg.rdecP_nat]

/-- Validate the tuple and budget by reprinting the full ladder. -/
def ladRowsP : Fn 3 :=
  let m : Fn 3 := .call₁ rowMenuP (.var 1)
  let r : Fn 3 := .sub m .one
  let n : Fn 3 := .call₁ rowBudgetP (.var 2)
  let z : Fn 3 := .sub n .one
  .ite m (.ite (.call₁ menugoodP r)
    (.ite n (ifEq₂ (.call₂ ladderP z r) (.var 0) (.add (.pr z r) .one) .zero) .zero)
    .zero) .zero

private def ladRows (w row line : Bytes) : Option (ℕ × List Bytes) :=
  match rowMenu row with
  | none => none
  | some m =>
    if Installed.menugood m then
      match rowBudget line with
      | none => none
      | some z => if ladder z m = w then some (z, m) else none
    else none

private theorem ladRowsP_nat (w row line : Bytes) :
    ladRowsP.eval ![wordnum w, wordnum row, wordnum line] = optLad (ladRows w row line) := by
  simp only [ladRowsP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_sub, Fn.eval_var,
    Fn.eval_one, Fn.eval_zero, Fn.eval_add, Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, rowMenuP_nat, rowBudgetP_nat,
    fsub_nat, eval_ifEq₂_nat, ladRows]
  rcases rowMenu row with _ | m
  · rfl
  cases hm : Installed.menugood m
  · simp [optWords, menugoodP_nat, hm, optLad]
  rcases rowBudget line with _ | z
  · simp [optWords, menugoodP_nat, hm, optN, optLad]
  by_cases e : ladder z m = w <;>
    simp [optWords, menugoodP_nat, hm, optN, optLad, ladderP_nat, wordnum_injective.eq_iff, e]

/-- **`lad`** (input `s`). -/
def ladreadP : Fn 1 :=
  let ls : Fn 1 := .call₁ linesP (.var 0)
  ifEq (.call₁ lenLP ls) 9
    (.call₃ ladRowsP (.var 0) (.call₂ nthP .one ls) (.call₂ nthP (.num 5) ls)) .zero

theorem ladreadP_nat (w : Bytes) : ladreadP.eval ![wordnum w] = optLad (ladread w) := by
  simp only [ladreadP, eval_ifEq_nat, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, InstProg.eval_num_nat, linesP_nat,
    lenLP_nat, List.length_map, nthP_getD, ladread]
  rcases splitOn newline w with
    _ | ⟨l₀, _ | ⟨row, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨l₄, _ | ⟨line,
      _ | ⟨l₆, _ | ⟨l₇, _ | ⟨l₈, _ | ⟨l₉, ls⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    simp only [List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte, optLad]
    try rfl
  change ladRowsP.eval ![wordnum w, wordnum row, wordnum line] = _
  rw [ladRowsP_nat]
  unfold ladRows rowMenu rowBudget
  rcases stripPrefix b!"    menu = (" row with _ | r
  · rfl
  rcases h : stripSuffix b!")" r with _ | inner
  · simp [h, optLad]
  simp only [h]
  rcases readItems inner with _ | m
  · rfl
  cases hg : Installed.menugood m
  · simp [hg, optLad]
  simp only [hg, ↓reduceIte]
  cases stripPrefix b!"            if search(" line <;> rfl

end CDEBot.Arith.LadderProg
