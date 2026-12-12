import CDEBot.Arith.DecProg
import CDEBot.Arith.TextProg

/-!
# Menus as programs (M21a)

The installed menus of `Statements/Menu.lean` as programs. A menu `m` is passed as the stack of
the codes of its labels, `wordsCode m = encL (m.map wordnum)`; the menu code
`menucode m = wordnum (unlines m)` of the recognizer is decoded to that stack by `getmenuP`.

* `memP`: membership of a number in a stack;
* `numbertagP`, `aidP`: `numbertag` and `aid`;
* `menugoodP`: `menugood`;
* `getmenuP`: `getmenu`, with `none ↦ 0` and `some m ↦ wordsCode m + 1` (`optWords`);
* `valididP`: `validid` against a menu.
-/

namespace CDEBot.Arith.MenuProg

open CDEBot.Bytes CDEBot.Installed
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC encL b2n)

/-- **The stack of a list of words**: the codes of its entries, the first on top. -/
noncomputable def wordsCode (m : List Bytes) : ℕ := encL (m.map wordnum)

/-- The code of an optional list of words: `none ↦ 0`, `some m ↦ wordsCode m + 1`. -/
noncomputable def optWords : Option (List Bytes) → ℕ
  | none => 0
  | some m => wordsCode m + 1

open TextProg (lenLP lenLP_nat stripPrefixP stripPrefixP_nat identP identP_nat
  reservedP reservedP_nat linesP linesP_nat orP orP_nat)
open WireProg (optB decodeP decodeP_nat)
open InstProg (eval_ifEq_nat eval_ifEq₂_nat eval_ltP_nat eval_wordC_nat encL_eq_zero)
open TrialC (fsub_nat)
open SubstProg (dropP nthP)
open TableProg (rowP rowP_nat dropP_all nthP_getD)
open ReadProg (pushP)

section Stacks

variable {k : ℕ}

theorem b2n_and (a b : Bool) : b2n (a && b) = b2n a * b2n b := by
  cases a <;> cases b <;> rfl

/-- A constant stack of words. -/
def wordsC (ws : List Bytes) : Fn k := ws.foldr (fun w s => pushP (wordC w) s) .zero

theorem wordsC_nat (ws : List Bytes) (v : Fin k → ℕ) :
    (wordsC ws).eval v = wordsCode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (pushP (wordC w) (wordsC ws)).eval v = _
    simp [pushP, eval_wordC_nat, ih, wordsCode, encL]

/-- The stack `[get(0,x), …, get(n-1,x)]` (inputs `n`, `x`). -/
def tabulateP (get : Fn 2) : Fn 2 :=
  .call₂ (rowP (.call₂ get (.var 0) (.snd (.var 2))) (.fst (.var 0)))
    .zero (.pr (.var 0) (.var 1))

theorem tabulateP_nat (get : Fn 2) (n x : ℕ) :
    (tabulateP get).eval ![n, x] = encL ((List.range n).map fun i => get.eval ![i, x]) := by
  let step : Fn 3 := .call₂ get (.var 0) (.snd (.var 2))
  let size : Fn 1 := .fst (.var 0)
  have hs : size.eval ![pair n x] = n := by simp [size]
  change (rowP step size).eval ![0, pair n x] = _
  rw [rowP_nat step size _ _ _ hs]
  simp [step]

/-- Take the first `n` entries (inputs `n`, stack). -/
def takeLP : Fn 2 :=
  let size : Fn 2 := .call₁ lenLP (.var 1)
  .call₂ (tabulateP nthP) (.ite (ltP (.var 0) size) (.var 0) size) (.var 1)

theorem takeLP_nat (n : ℕ) (l : List ℕ) :
    takeLP.eval ![n, encL l] = encL (l.take n) := by
  have e : (if (if n < l.length then 1 else 0 : ℕ) = 0 then l.length else n) =
      min n l.length := by
    by_cases h : n < l.length
    · simp [h, Nat.min_eq_left h.le]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_gt h)]
  simp only [takeLP, Fn.eval_call₂, Fn.eval_ite, eval_ltP_nat, Fn.eval_call₁, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_nat, e, tabulateP_nat, nthP_getD]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < l.length := by simp only [List.length_take] at h₂; omega
    simp [hi]

/-- Test each entry, with access to the remainder of the list and a fixed parameter. -/
def allTail {α : Type} (test : α → List α → Bool) : List α → Bool
  | [] => true
  | a :: l => test a l && allTail test l

/-- Process a suffix of a stack while testing each entry with its tail. -/
def allTailG (test : Fn 3) : Fn 3 :=
  let stack : Fn 4 := .var 2
  let i : Fn 4 := .sub (.sub (.call₁ lenLP stack) .one) (.var 1)
  let s : Fn 4 := .sub (.call₂ dropP i stack) .one
  .prec .one (.mul (.call₃ test (.fst s) (.snd s) (.var 3)) (.var 0))

/-- Test each entry and its tail (inputs stack, parameter). The test takes the entry, its tail and
the parameter. -/
def allTailP (test : Fn 3) : Fn 2 :=
  .call₃ (allTailG test) (.call₁ lenLP (.var 0)) (.var 0) (.var 1)

private theorem allTailG_nat {α : Type} (code : α → ℕ) (test : Fn 3)
    (pred : α → List α → Bool) (p : ℕ)
    (h : ∀ a l, test.eval ![code a, encL (l.map code), p] = b2n (pred a l))
    (l : List α) : ∀ j ≤ l.length, (allTailG test).eval ![j, encL (l.map code), p] =
      b2n (allTail pred (l.drop (l.length - j)))
  | 0, _ => by simp [allTailG, allTail]
  | j + 1, hj => by
    let i := l.length - 1 - j
    have hi : i < l.length := by dsimp [i]; omega
    have hdrop :
        dropP.eval ![i, encL (l.map code)] = encL (code l[i] :: (l.drop (i + 1)).map code) := by
      rw [dropP_all, ← List.map_drop, List.drop_eq_getElem_cons hi, List.map_cons]
    have hstep : (allTailG test).eval ![j + 1, encL (l.map code), p] =
        b2n (pred l[i] (l.drop (i + 1))) * (allTailG test).eval ![j, encL (l.map code), p] := by
      simp only [allTailG, Fn.eval_prec_succ, Fn.eval_mul, Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd,
        Fn.eval_sub, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, lenLP_nat, List.length_map, fsub_nat]
      change test.eval ![π₁ (dropP.eval ![i, encL (l.map code)] - 1),
        π₂ (dropP.eval ![i, encL (l.map code)] - 1), p] * _ = _
      rw [hdrop]
      simp only [encL, Nat.add_sub_cancel, pi₁_pair, pi₂_pair, h]
    rw [hstep, allTailG_nat code test pred p h l j (by omega),
      show l.length - (j + 1) = i by dsimp [i]; omega, List.drop_eq_getElem_cons hi,
      allTail, b2n_and, show i + 1 = l.length - j by dsimp [i]; omega]

theorem allTailP_nat {α : Type} (code : α → ℕ) (test : Fn 3)
    (pred : α → List α → Bool) (p : ℕ)
    (h : ∀ a l, test.eval ![code a, encL (l.map code), p] = b2n (pred a l))
    (l : List α) : (allTailP test).eval ![encL (l.map code), p] = b2n (allTail pred l) := by
  simp [allTailP, lenLP_nat, allTailG_nat code test pred p h l _ le_rfl]

theorem allTail_ignore {α : Type} (pred : α → Bool) (l : List α) :
    allTail (fun a _ => pred a) l = l.all pred := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [allTail, ih]

/-- **Membership** (inputs `x`, `S`): `1` if `x` is an entry of the stack `S`, else `0`. -/
def memP : Fn 2 :=
  .ite (.call₂ (allTailP (ifEq₂ (.var 0) (.var 2) .zero .one)) (.var 1) (.var 0)) .zero .one

theorem memP_nat (x : ℕ) (l : List ℕ) : memP.eval ![x, encL l] = b2n (decide (x ∈ l)) := by
  let test : Fn 3 := ifEq₂ (.var 0) (.var 2) .zero .one
  have htest (a : ℕ) (r : List ℕ) :
      test.eval ![id a, encL (r.map id), x] = b2n (decide (a ≠ x)) := by
    by_cases h : a = x <;> simp [test, eval_ifEq₂_nat, h]
  have e := allTailP_nat id test (fun a _ => decide (a ≠ x)) x htest l
  simp only [List.map_id, allTail_ignore] at e
  simp only [memP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fn.eval_one, Fn.eval_zero]
  dsimp [test] at e
  simp only [e]
  have hl : l.all (fun a => decide (a ≠ x)) = decide (x ∉ l) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h hx => h x hx rfl, fun h a ha e => h (e ▸ ha)⟩
  simp only [hl]
  by_cases h : x ∈ l <;> simp [h]

/-- Membership of a word in a menu. -/
theorem memP_words (a : Bytes) (m : List Bytes) :
    memP.eval ![wordnum a, wordsCode m] = b2n (decide (a ∈ m)) := by
  simpa [wordsCode, List.mem_map, wordnum_injective.eq_iff] using
    memP_nat (wordnum a) (m.map wordnum)

end Stacks

/-! ## Menus -/

/-- **`numbertag`** (input `a`). -/
def numbertagP : Fn 1 :=
  let s : Fn 1 := .call₂ stripPrefixP (wordC b!"act_") (.var 0)
  .ite s (.sub (.call₁ DecProg.canonP (.sub s .one)) .one) .zero

theorem numbertagP_nat (a : Bytes) : numbertagP.eval ![wordnum a] = numbertag a := by
  simp only [numbertagP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_sub, Fn.eval_one,
    Fn.eval_zero, Fn.eval_var, Matrix.cons_val_zero, eval_wordC_nat, stripPrefixP_nat, fsub_nat,
    numbertag]
  rcases stripPrefix b!"act_" a with _ | w
  · rfl
  simp only [optB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, DecProg.canonP_nat,
    readCanonical]
  cases readDecimal w with
  | none => rfl
  | some n =>
    change WireProg.optN (if decimal n = w then some n else none) - 1 =
      if n ≠ 0 ∧ decimal n = w then n else 0
    by_cases h : decimal n = w
    · rw [ite_eq_left h]
      simp only [WireProg.optN, Nat.add_sub_cancel]
      by_cases e : n = 0 <;> simp [e, h]
    · simp [h, WireProg.optN]

/-- **`aid`** (input `a`). -/
def aidP : Fn 1 :=
  ifEq₂ (.var 0) (wordC b!"C") .one
    (ifEq₂ (.var 0) (wordC b!"D") (.num 2)
      (ifEq₂ (.var 0) (wordC b!"E") (.num 3)
        (ifEq₂ (.var 0) (wordC b!"F") (.num 4) (.call₁ numbertagP (.var 0)))))

theorem aidP_nat (a : Bytes) : aidP.eval ![wordnum a] = aid a := by
  simp [aidP, eval_ifEq₂_nat, eval_wordC_nat, wordnum_injective.eq_iff, aid, numbertagP_nat]

private def nodupTest : Fn 3 := .ite (.call₂ memP (.var 0) (.var 1)) .zero .one

private theorem nodupTest_nat (a : Bytes) (m : List Bytes) :
    nodupTest.eval ![wordnum a, wordsCode m, 0] = b2n (decide (a ∉ m)) := by
  by_cases h : a ∈ m <;> simp [nodupTest, memP_words, h]

private theorem allTail_nodup (m : List Bytes) :
    allTail (fun a l => decide (a ∉ l)) m = decide m.Nodup := by
  induction m with
  | nil => rfl
  | cons a m ih => simp only [allTail, ih, List.nodup_cons, Bool.decide_and]

private def tagTest : Fn 3 :=
  let n : Fn 3 := .call₁ numbertagP (.var 0)
  .mul (ltP .zero n) (ltP n (.add (.var 2) .one))

private theorem tagTest_nat (a : Bytes) (m : List Bytes) (r : ℕ) :
    tagTest.eval ![wordnum a, wordsCode m, r] =
      b2n (decide (0 < numbertag a ∧ numbertag a ≤ r)) := by
  by_cases h : 0 < numbertag a <;> by_cases h' : numbertag a ≤ r <;>
    simp [tagTest, eval_ltP_nat, numbertagP_nat, h, h']

private def benchTest : Fn 3 := .call₂ memP (.var 0) (.var 2)

/-- **`menugood`** (input `S`, the stack of the menu). -/
def menugoodP : Fn 1 :=
  let size : Fn 1 := .call₁ lenLP (.var 0)
  let bs : Fn 1 := .call₂ takeLP size (wordsC bench)
  .ite (.var 0)
    (.mul (.call₂ (allTailP nodupTest) (.var 0) .zero)
      (orP (.mul (ltP size (.num 5)) (.call₂ (allTailP benchTest) (.var 0) bs))
        (.call₂ (allTailP tagTest) (.var 0) size))) .zero

theorem menugoodP_nat (m : List Bytes) : menugoodP.eval ![wordsCode m] = b2n (menugood m) := by
  have hlen : lenLP.eval ![wordsCode m] = m.length := by simp [wordsCode, lenLP_nat]
  have htake : takeLP.eval ![m.length, wordsCode bench] = wordsCode (bench.take m.length) := by
    simp [wordsCode, takeLP_nat]
  have hdup := allTailP_nat wordnum nodupTest (fun a l => decide (a ∉ l)) 0 nodupTest_nat m
  have ht := allTailP_nat wordnum tagTest
    (fun a _ => decide (0 < numbertag a ∧ numbertag a ≤ m.length))
    m.length (fun a l => tagTest_nat a l m.length) m
  have hb := allTailP_nat wordnum benchTest (fun a _ => decide (a ∈ bench.take m.length))
    (wordsCode (bench.take m.length)) (fun a _ => memP_words a (bench.take m.length)) m
  have hempty : wordsCode m = 0 ↔ m = [] := by simp [wordsCode, encL_eq_zero]
  have hw : encL (m.map wordnum) = wordsCode m := rfl
  simp only [hw, allTail_ignore, allTail_nodup] at hdup ht hb
  have hall {p : Bytes → Prop} [DecidablePred p] :
      m.all (fun a => decide (p a)) = decide (∀ a ∈ m, p a) := by
    apply Bool.eq_iff_iff.2
    simp
  simp only [hall] at ht hb
  simp only [menugoodP, Fn.eval_ite, Fn.eval_var, Matrix.cons_val_zero, hempty, Fn.eval_zero,
    Fn.eval_mul, Fn.eval_call₂, hdup, menugood]
  rw [orP_nat (a := decide (m.length ≤ 4 ∧ ∀ a ∈ m, a ∈ bench.take m.length))
    (b := decide (∀ a ∈ m, 0 < numbertag a ∧ numbertag a ≤ m.length))]
  · by_cases h : m = [] <;> simp [h, b2n_and, Bool.decide_and, Bool.decide_or]
  · by_cases h : m.length ≤ 4
    · have h' : m.length < 5 := by omega
      simp [eval_ltP_nat, hlen, wordsC_nat, htake, hb, h, h']
    · have h' : ¬m.length < 5 := by omega
      simp [eval_ltP_nat, hlen, h, h']
  · simpa [hlen] using ht

/-- Drop the last entry of a stack. -/
def dropLastP : Fn 1 := .call₂ takeLP (.sub (.call₁ lenLP (.var 0)) .one) (.var 0)

theorem dropLastP_nat (l : List ℕ) :
    dropLastP.eval ![encL l] = encL l.dropLast := by
  simp [dropLastP, lenLP_nat, fsub_nat, takeLP_nat, List.dropLast_eq_take]

/-- The code of the last entry, defaulting to zero. -/
def lastP : Fn 1 := .call₂ nthP (.sub (.call₁ lenLP (.var 0)) .one) (.var 0)

theorem lastP_nat (l : List ℕ) : lastP.eval ![encL l] = l.getLast?.getD 0 := by
  simp [lastP, lenLP_nat, fsub_nat, nthP_getD, List.getLast?_eq_getElem?, List.getD]

/-- **`getmenu`** (input `n`). -/
def getmenuP : Fn 1 :=
  let w : Fn 1 := .call₁ decodeP (.var 0)
  let a : Fn 1 := .call₁ linesP (.sub w .one)
  let m : Fn 1 := .call₁ dropLastP a
  .ite w (ifEq (.call₁ lastP a) 1
    (.ite (.call₁ menugoodP m) (.add m .one) .zero) .zero) .zero

theorem getmenuP_nat (n : ℕ) : getmenuP.eval ![n] = optWords (getmenu n) := by
  simp only [getmenuP, Fn.eval_ite, eval_ifEq_nat, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero,
    Fn.eval_one, Fn.eval_zero, Fn.eval_add, Fn.eval_sub, fsub_nat, decodeP_nat, getmenu]
  rcases decodeWord n with _ | w
  · rfl
  let a := splitOn newline w
  have e : ((a.map wordnum).getLast?).getD 0 = 1 ↔ a.getLast? = some [] := by
    rw [List.getLast?_map]
    cases a.getLast? with
    | none => simp
    | some r =>
      change wordnum r = wordnum [] ↔ some r = some []
      simp [wordnum_injective.eq_iff]
  have hm := menugoodP_nat a.dropLast
  change menugoodP.eval ![encL (a.dropLast.map wordnum)] = _ at hm
  dsimp [a] at hm e
  simp only [optB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, linesP_nat,
    lastP_nat, dropLastP_nat, ← List.map_dropLast, hm, e]
  by_cases h : a.getLast? = some [] <;> cases menugood a.dropLast <;>
    simp [a, h, optWords, wordsCode]

/-- **`validid`** (inputs `a`, `S`). -/
def valididP : Fn 2 :=
  .mul (.call₁ identP (.var 0))
    (.mul (.ite (.call₁ reservedP (.var 0)) .zero .one)
      (.ite (.call₂ memP (.var 0) (.var 1)) .zero .one))

theorem valididP_nat (w : Bytes) (m : List Bytes) :
    valididP.eval ![wordnum w, wordsCode m] = b2n (validid w m) := by
  by_cases hr : w ∈ reserved <;> by_cases hm : w ∈ m <;>
    simp [valididP, identP_nat, reservedP_nat, memP_words, validid, hr, hm]

end CDEBot.Arith.MenuProg
