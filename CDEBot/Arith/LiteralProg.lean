import CDEBot.Arith.ParseProg
import CDEBot.Arith.LadderProg

/-!
# Literal source lines and parsing

The literal parser reads tokens and quoted guards, tracks indentation, and passes the resulting
classified lines to the same positional parser as the canonical syntax.
-/

namespace CDEBot.Arith.LiteralProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical
open CDEBot.Guest.Literal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL ifEq ifEq₂ ltP wordC c256 b2n eval_ifEq_nat eval_ifEq₂_nat eval_ltP_nat
  eval_wordC_nat catCode_wordnum encL_eq_zero b2n_true b2n_false byteP_nat)
open WireProg (optB optNB optN sliceP sliceP_nat byteAt)
open TextProg (atP atP_nat blankC blankC_nat digitC digitC_nat scanP dropWordP dropWordP_nat
  sliceP_end_nat stripPrefixP stripPrefixP_nat stripPrefix_drop foldWordRP foldWordRP_nat
  foldWordLP foldWordLP_nat identPrefixP identPrefixP_nat identP identP_nat linesP linesP_nat
  validtextP validtextP_nat lenLP lenLP_nat)
open MenuProg (wordsCode memP memP_words valididP valididP_nat tabulateP tabulateP_nat)
open CanonProg (scanP_zero opCode)
open ReadProg (pushP)
open SubstProg (nthP dropP)
open TableProg (nthP_getD dropP_all)
open TrialC (fsub_nat wlen_wordnum)
open LadderProg (iterateP iterateP_zero iterateP_head)
open ParseProg (finishParseP finishParseP_nat optPT parseTextP parseTextP_nat)

/-! ## Whitespace and tokens -/

/-- Find the end of the initial spaces and tabs. -/
def blankEndP : Fn 1 := .call₂ (scanP blankC) (.var 0) .zero

private theorem blankEndP_nat (w : Bytes) :
    blankEndP.eval ![wordnum w] = (w.takeWhile isBlank).length := by
  simp [blankEndP, scanP_zero blankC_nat]

theorem dropBlanks_eq (w : Bytes) : dropBlanks w = w.drop (w.takeWhile isBlank).length := by
  change w.dropWhile isBlank = _
  calc
    w.dropWhile isBlank = ((w.takeWhile isBlank) ++ w.dropWhile isBlank).drop
        (w.takeWhile isBlank).length := List.drop_left.symm
    _ = _ := congrArg (List.drop (w.takeWhile isBlank).length) List.takeWhile_append_dropWhile

/-- Skip leading spaces and tabs. -/
def dropBlanksP : Fn 1 := dropWordP (.var 0) (.call₁ blankEndP (.var 0))

theorem dropBlanksP_nat (w : Bytes) : dropBlanksP.eval ![wordnum w] = wordnum (dropBlanks w) := by
  simp [dropBlanksP, dropWordP, wlen_wordnum, sliceP_end_nat, blankEndP_nat, dropBlanks_eq]

/-- Check for an empty line body or a comment. -/
def isRestP : Fn 1 := .ite (.len (.var 0)) (.call₃ atP (.var 0) .zero (wordC b!"#")) .one

theorem isRestP_nat (w : Bytes) : isRestP.eval ![wordnum w] = b2n (isRest w) := by
  have h := stripPrefix_drop b!"#" w 0
  simp only [List.drop_zero, Nat.zero_add] at h
  cases w with
  | nil =>
    simp only [isRestP, Fn.eval_ite, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero,
      wlen_wordnum, List.length_nil, ↓reduceIte, Fn.eval_one]
    rfl
  | cons b w =>
    simp [isRestP, wlen_wordnum, eval_wordC_nat, atP_nat, isRest, startsWith, h]
    split <;> simp_all

/-- Read a token surrounded by optional horizontal whitespace. -/
def tokenP : Fn 2 :=
  let r : Fn 2 := .call₂ stripPrefixP (.var 0) (.call₁ dropBlanksP (.var 1))
  .ite r (.add (.call₁ dropBlanksP (.sub r .one)) .one) .zero

theorem tokenP_nat (s w : Bytes) :
    tokenP.eval ![wordnum s, wordnum w] = optB (token s w) := by
  simp only [tokenP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_add, Fn.eval_sub,
    Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    dropBlanksP_nat, stripPrefixP_nat, token, fsub_nat]
  cases stripPrefix s (dropBlanks w) <;> simp [optB, dropBlanksP_nat]

private def rawLeafRestP : Fn 2 :=
  let m : Fn 2 := .var 0
  let r : Fn 2 := .var 1
  let s : Fn 2 := .call₁ dropBlanksP r
  let a : Fn 2 := .call₁ identPrefixP s
  let e : Fn 2 := .call₁ dropBlanksP (dropWordP s (.len a))
  ifEq₂ (.len s) (.len r) .zero
    (.ite (.mul (.call₂ memP a m) (.call₁ isRestP e)) (.add a .one) .zero)

private theorem rawLeafRestP_nat (m : List Bytes) (r : Bytes) :
    rawLeafRestP.eval ![wordsCode m, wordnum r] =
      optB (if (dropBlanks r).length = r.length then none
        else if identPrefix (dropBlanks r) ∈ m ∧
          isRest (dropBlanks ((dropBlanks r).drop (identPrefix (dropBlanks r)).length)) = true
        then some (identPrefix (dropBlanks r)) else none) := by
  simp only [rawLeafRestP, dropWordP, eval_ifEq₂_nat, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₃,
    Fn.eval_call₂, Fn.eval_call₁, Fn.eval_len, Fn.eval_add, Fn.eval_var, Fn.eval_one,
    Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, dropBlanksP_nat, wlen_wordnum,
    identPrefixP_nat, sliceP_end_nat, memP_words, isRestP_nat]
  split
  · rfl
  by_cases h : identPrefix (dropBlanks r) ∈ m <;>
    cases isRest (dropBlanks ((dropBlanks r).drop (identPrefix (dropBlanks r)).length)) <;>
    simp [h, optB]

/-- Read a literal return. -/
def rawleafP : Fn 2 :=
  let r : Fn 2 := .call₂ stripPrefixP (wordC b!"return") (.var 1)
  .ite r (.call₂ rawLeafRestP (.var 0) (.sub r .one)) .zero

theorem rawleafP_nat (m : List Bytes) (s : Bytes) :
    rawleafP.eval ![wordsCode m, wordnum s] = optB (rawleaf m s) := by
  simp only [rawleafP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Fn.eval_sub, Fn.eval_one,
    Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, eval_wordC_nat, stripPrefixP_nat,
    fsub_nat, rawleaf]
  cases stripPrefix b!"return" s <;> simp [optB, rawLeafRestP_nat]

/-! ## CRLF and indentation -/

/-- Process one byte of the right-to-left CRLF normalization fold. -/
def crStepP : Fn 2 :=
  let c : Fn 2 := .var 1
  let next : Fn 2 := .fst (.var 0)
  let tail : Fn 2 := .snd (.var 0)
  .pr (.add c .one)
    (ifEq c 13 (ifEq next 11 tail (.cat (.add c256 c) tail)) (.cat (.add c256 c) tail))

private theorem crFold_nat (w : Bytes) :
    w.foldr (fun c s => crStepP.eval ![s, c.toNat]) (pair 0 1) =
      pair (optN (w.head?.map UInt8.toNat)) (wordnum (stripCR w)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.foldr_cons, ih]
    simp only [crStepP, Fn.eval_pr, Fn.eval_add, Fn.eval_var, Fn.eval_one,
      Fn.eval_fst, Fn.eval_snd, eval_ifEq_nat, Fn.eval_cat, Matrix.cons_val_zero,
      Matrix.cons_val_one, pi₁_pair, pi₂_pair, InstProg.eval_c256_nat, List.head?_cons,
      Option.map_some, optN.eq_2, stripCR]
    have hc : c.toNat = 13 ↔ c = 13 := by
      change c.toNat = (13 : UInt8).toNat ↔ _
      exact UInt8.toNat_inj
    have he : optN (w.head?.map UInt8.toNat) = 11 ↔ w.head? = some 10 := by
      cases w with
      | nil => simp [optN]
      | cons a w =>
        have h : a.toNat = 10 ↔ a = 10 := by
          change a.toNat = (10 : UInt8).toNat ↔ _
          exact UInt8.toNat_inj
        simp [optN, h]
    have e : 256 + c.toNat = wordnum [c] := by simp [wordnum]
    rw [e]
    simp only [hc, he]
    by_cases h : c = 13 <;> by_cases h' : w.head? = some 10 <;>
      simp [h, h', wcat_nat, catCode_wordnum]

/-- Drop each carriage return immediately followed by a line feed. -/
def stripCRP : Fn 1 := .snd (.call₂ (foldWordRP crStepP) (.var 0) (.pr .zero .one))

theorem stripCRP_nat (w : Bytes) : stripCRP.eval ![wordnum w] = wordnum (stripCR w) := by
  simp [stripCRP, foldWordRP_nat, crFold_nat]

private def columnStepP : Fn 2 :=
  ifEq (.var 1) 9 (.mul (.num 8) (.add (.div (.var 0) (.num 8)) .one)) (.add (.var 0) .one)

/-- Column after the supplied whitespace, with tab stops of eight. -/
def columnP : Fn 1 := .call₂ (foldWordLP columnStepP) (.var 0) .zero

theorem columnP_nat (w : Bytes) : columnP.eval ![wordnum w] = column w := by
  have h (a : ℕ) (b : UInt8) :
      columnStepP.eval ![a, b.toNat] = if b = 9 then 8 * (a / 8 + 1) else a + 1 := by
    have he : b.toNat = 9 ↔ b = 9 := by
      change b.toNat = (9 : UInt8).toNat ↔ _
      exact UInt8.toNat_inj
    simp [columnStepP, eval_ifEq_nat, he]
  simp [columnP, foldWordLP_nat, h, column]

private def popStepP : Fn 1 :=
  let s : Fn 1 := .fst (.var 0)
  let top : Fn 1 := .fst (.sub s .one)
  let col : Fn 1 := .snd (.var 0)
  .ite (.mul s (ltP col top)) (.pr (.snd (.sub s .one)) col) (.var 0)

private theorem popStepP_nat (col : ℕ) (ls : List ℕ) :
    popStepP.eval ![pair (encL ls) col] =
      match ls with
      | [] => pair 0 col
      | t :: rest => if col < t then pair (encL rest) col else pair (encL ls) col := by
  cases ls with
  | nil => simp [popStepP, encL]
  | cons t ls =>
    by_cases h : col < t <;> simp [popStepP, encL, eval_ltP_nat, h]

private def finishPopP : Fn 1 :=
  let s : Fn 1 := .fst (.var 0)
  .ite s (ifEq₂ (.fst (.sub s .one)) (.snd (.var 0)) (.add s .one) .zero) .zero

private noncomputable def optLevels : Option (List ℕ) → ℕ
  | none => 0
  | some ls => encL ls + 1

private theorem popIter_nat (col : ℕ) (ls : List ℕ) (f : ℕ) (h : ls.length ≤ f) :
    finishPopP.eval ![(iterateP popStepP).eval ![f, pair (encL ls) col]] =
      optLevels (popTo col ls) := by
  induction f generalizing ls with
  | zero =>
    obtain rfl : ls = [] := List.length_eq_zero_iff.1 (by omega)
    simp [iterateP_zero, finishPopP, encL, popTo, optLevels]
  | succ f ih =>
    rw [iterateP_head, popStepP_nat]
    cases ls with
    | nil => simpa only [encL.eq_1] using ih [] (by simp)
    | cons t ls =>
      by_cases he : col < t
      · simp only [he, ↓reduceIte, popTo]
        exact ih ls (by simpa using h)
      · have hf (n : ℕ) :
            (iterateP popStepP).eval ![n, pair (encL (t :: ls)) col] =
              pair (encL (t :: ls)) col := by
          induction n with
          | zero => exact iterateP_zero _ _
          | succ n ihn => simp [iterateP_head, popStepP_nat, he, ihn]
        simp only [he, ↓reduceIte, hf f]
        by_cases hj : col = t
        · simp [finishPopP, popTo, eval_ifEq₂_nat, encL, hj, optLevels]
        · simp [finishPopP, popTo, eval_ifEq₂_nat, encL, he, hj, Ne.symm hj, optLevels]

/-- Return to an earlier indentation column or push a new column. -/
def pushLevelP : Fn 2 :=
  let ls : Fn 2 := .var 0
  let col : Fn 2 := .var 1
  let top : Fn 2 := .fst (.sub ls .one)
  .ite ls
    (.ite (ltP top col) (.add (pushP col ls) .one)
      (.call₁ finishPopP (.call₂ (iterateP popStepP) (.call₁ lenLP ls) (.pr ls col))))
    .zero

theorem pushLevelP_nat (ls : List ℕ) (col : ℕ) :
    pushLevelP.eval ![encL ls, col] = optLevels (pushLevel ls col) := by
  simp only [pushLevelP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var, Fn.eval_add,
    Fn.eval_pr, Fn.eval_fst, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, fsub_nat, eval_ltP_nat, lenLP_nat, popIter_nat col ls _ le_rfl]
  cases ls with
  | nil => rfl
  | cons t ls => by_cases h : t < col <;> simp [pushLevel, encL, pushP, optLevels, h]

/-! ## Quoted guard bodies -/

private noncomputable def optQuoted : Option (Bytes × Bytes) → ℕ
  | none => 0
  | some (body, rest) => pair (wordnum body) (wordnum rest) + 1

private noncomputable def quoteState (mark : UInt8) (s : Bytes) : ℕ :=
  pair mark.toNat (pair (wordnum s)
    (pair (optQuoted (quoted mark s)) (optQuoted (quoted mark (s.drop 1)))))

private def prefixQuoted {k : ℕ} (a : Fn k) (q : Fn k) : Fn k :=
  let r : Fn k := .sub q .one
  .ite q (.add (.pr (.cat a (.fst r)) (.snd r)) .one) .zero

private theorem prefixQuoted_nat {k : ℕ} (a q : Fn k) (v : Fin k → ℕ)
    (s : Bytes) (r : Option (Bytes × Bytes)) (ha : a.eval v = wordnum s)
    (hq : q.eval v = optQuoted r) :
    (prefixQuoted a q).eval v = optQuoted (r.map fun (x, y) => (s ++ x, y)) := by
  rcases r with _ | ⟨x, y⟩ <;>
    simp [prefixQuoted, ha, hq, optQuoted, wcat_nat, catCode_wordnum]

private def quoteStepP : Fn 2 :=
  let state : Fn 2 := .var 0
  let b : Fn 2 := .var 1
  let mark : Fn 2 := .fst state
  let s : Fn 2 := .fst (.snd state)
  let q : Fn 2 := .fst (.snd (.snd state))
  let tail : Fn 2 := .snd (.snd (.snd state))
  let c : Fn 2 := .add c256 b
  let next := ifEq₂ b mark (.add (.pr .one s) .one)
    (ifEq b 92 (.ite (.len s)
      (prefixQuoted (.cat c (.add c256 (byteAt s .zero))) tail) .zero)
      (prefixQuoted c q))
  .pr mark (.pr (.cat c s) (.pr next q))

private theorem quoteStepP_nat (mark c : UInt8) (s : Bytes) :
    quoteStepP.eval ![quoteState mark s, c.toNat] = quoteState mark (c :: s) := by
  let v : Fin 2 → ℕ := ![quoteState mark s, c.toNat]
  let u : Fn 2 := .add c256 (.var 1)
  let q : Fn 2 := .fst (.snd (.snd (.var 0)))
  have hu : u.eval v = wordnum [c] := by simp [u, v, wordnum]
  have hq : q.eval v = optQuoted (quoted mark s) := by simp [q, v, quoteState]
  have hq' := prefixQuoted_nat u q v [c] (quoted mark s) hu hq
  have hc : 256 + c.toNat = wordnum [c] := by simp [wordnum]
  have h92 : c.toNat = 92 ↔ c = 92 := by
    change c.toNat = (92 : UInt8).toNat ↔ _
    exact UInt8.toNat_inj
  simp only [quoteStepP, Fn.eval_pr, Fn.eval_cat, Fn.eval_add, Fn.eval_var, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_len, Fn.eval_ite, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, quoteState, pi₁_pair, pi₂_pair, eval_ifEq₂_nat, eval_ifEq_nat,
    InstProg.eval_c256_nat, wlen_wordnum, hc, h92, UInt8.toNat_inj, wcat_nat, catCode_wordnum,
    List.singleton_append, List.drop_one, List.tail_cons]
  rw [quoted.eq_def mark (c :: s)]
  by_cases hm : c = mark
  · simp [hm, optQuoted, wordnum]
  by_cases he : c = 92
  · cases s with
    | nil => have hh : (92 : UInt8) ≠ mark := he ▸ hm
             simp [he, hh, quoted, optQuoted]
    | cons d s =>
      let tail : Fn 2 := .snd (.snd (.snd (.var 0)))
      let a : Fn 2 := .cat u (.add c256 (byteAt (.fst (.snd (.var 0))) .zero))
      have ha : a.eval ![quoteState mark (d :: s), c.toNat] = wordnum [c, d] := by
        have hd := InstProg.byteP_nat (d :: s) (p := 0) (by simp)
        have e : 256 + d.toNat = wordnum [d] := by simp [wordnum]
        simp [a, u, quoteState, byteAt, hd, hc, e, wcat_nat, catCode_wordnum]
      have ht : tail.eval ![quoteState mark (d :: s), c.toNat] = optQuoted (quoted mark s) := by
        simp [tail, quoteState]
      have ep := prefixQuoted_nat a tail _ [c, d] (quoted mark s) ha ht
      have hh : (92 : UInt8) ≠ mark := he ▸ hm
      simpa [he, hh, a, u, tail, quoteState, List.drop_one, quoted] using ep
  · simpa [hm, he, u, v, q, quoteState, List.drop_one] using hq'

private theorem quoteFold_nat (mark : UInt8) (s : Bytes) :
    s.foldr (fun c x => quoteStepP.eval ![x, c.toNat]) (quoteState mark []) =
      quoteState mark s := by
  induction s with
  | nil => rfl
  | cons c s ih => simp only [List.foldr_cons, ih, quoteStepP_nat]

/-- Read a quoted string body and the text after the closing quote (inputs mark, text). -/
def quotedP : Fn 2 :=
  let s : Fn 2 := .call₂ (foldWordRP quoteStepP) (.var 1)
    (.pr (.var 0) (.pr .one (.pr .zero .zero)))
  .fst (.snd (.snd s))

theorem quotedP_nat (mark : UInt8) (s : Bytes) :
    quotedP.eval ![mark.toNat, wordnum s] = optQuoted (quoted mark s) := by
  have e : pair mark.toNat (pair 1 (pair 0 0)) = quoteState mark [] := rfl
  simp only [quotedP, Fn.eval_fst, Fn.eval_snd, Fn.eval_call₂, Fn.eval_pr, Fn.eval_var,
    Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, foldWordRP_nat,
    e, quoteFold_nat]
  simp [quoteState]

/-! ## Literal guards -/

private def tokens : List Bytes → Bytes → Option Bytes
  | [], s => some s
  | w :: ws, s => (token w s).bind (tokens ws)

private def tokensP : List Bytes → Fn 1
  | [] => .add (.var 0) .one
  | w :: ws =>
    let r : Fn 1 := .call₂ tokenP (wordC w) (.var 0)
    .ite r (.call₁ (tokensP ws) (.sub r .one)) .zero

private theorem tokensP_nat (ws : List Bytes) (s : Bytes) :
    (tokensP ws).eval ![wordnum s] = optB (tokens ws s) := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [tokensP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_sub,
      Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, eval_wordC_nat, tokenP_nat, fsub_nat, tokens]
    cases token w s <;> simp [optB, ih]

private noncomputable def optGuard : Option (ℕ × Bytes × Bytes) → ℕ
  | none => 0
  | some (n, query, tail) => pair n (pair (wordnum query) (wordnum tail)) + 1

private def guardQuoteP : Fn 2 :=
  let w : Fn 2 := .var 0
  let n : Fn 2 := .var 1
  let c := byteAt w .zero
  let q : Fn 2 := .call₂ quotedP c (dropWordP w .one)
  let qr : Fn 2 := .sub q .one
  let r : Fn 2 := .call₁ (tokensP [b!")", b!":"]) (.snd qr)
  .ite (.len w)
    (ifEq c 34
      (.ite q (.ite r (.add (.pr n (.pr (.fst qr) (.sub r .one))) .one) .zero) .zero)
      (ifEq c 39
        (.ite q (.ite r (.add (.pr n (.pr (.fst qr) (.sub r .one))) .one) .zero) .zero) .zero))
    .zero

private def guardQuote (n : ℕ) : Bytes → Option (ℕ × Bytes × Bytes)
  | [] => none
  | mark :: rest => do
    if mark = 34 ∨ mark = 39 then
      let (h, r) ← quoted mark rest
      let r ← token b!")" r
      let r ← token b!":" r
      pure (n, h, r)
    else none

private theorem guardQuoteP_nat (s : Bytes) (n : ℕ) :
    guardQuoteP.eval ![wordnum s, n] = optGuard (guardQuote n s) := by
  cases s with
  | nil =>
    simp only [guardQuoteP, Fn.eval_ite, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero,
      wlen_wordnum, List.length_nil, ↓reduceIte, Fn.eval_zero]
    rfl
  | cons b s =>
    let w : Fn 2 := .var 0
    have hb : (byteAt w .zero).eval ![wordnum (b :: s), n] = b.toNat := by
      change InstProg.byteP.eval ![wordnum (b :: s), 0] = b.toNat
      exact byteP_nat (b :: s) (p := 0) (by simp)
    have ht : (dropWordP w .one).eval ![wordnum (b :: s), n] = wordnum s := by
      rw [dropWordP_nat w .one _ (b :: s) (by simp [w])]
      rfl
    have h34 : b.toNat = 34 ↔ b = 34 := by
      change b.toNat = (34 : UInt8).toNat ↔ _
      exact UInt8.toNat_inj
    have h39 : b.toNat = 39 ↔ b = 39 := by
      change b.toNat = (39 : UInt8).toNat ↔ _
      exact UInt8.toNat_inj
    simp only [w] at hb ht
    simp only [guardQuoteP, eval_ifEq_nat, Fn.eval_ite, Fn.eval_len, Fn.eval_call₂, Fn.eval_call₁,
      Fn.eval_sub, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Fn.eval_add, Fn.eval_var, Fn.eval_zero,
      Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, wlen_wordnum, List.length_cons,
      Nat.succ_ne_zero, ↓reduceIte, hb, ht, quotedP_nat, fsub_nat, h34, h39, guardQuote]
    by_cases h₁ : b = 34
    · subst b
      simp only [true_or, ↓reduceIte]
      rcases hq : quoted 34 s with _ | ⟨q, r⟩
      · simp [optQuoted, optGuard]
      simp only [optQuoted, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, pi₁_pair,
        pi₂_pair, tokensP_nat, tokens, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      rcases token b!")" r with _ | u
      · rfl
      simp only [Option.bind_some]
      cases token b!":" u <;> simp [optB, optGuard]
    · by_cases h₂ : b = 39
      · subst b
        simp only [h₁, false_or, ↓reduceIte]
        rcases hq : quoted 39 s with _ | ⟨q, r⟩
        · simp [optQuoted, optGuard]
        simp only [optQuoted, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, pi₁_pair,
          pi₂_pair, tokensP_nat, tokens, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
        rcases token b!")" r with _ | u
        · rfl
        simp only [Option.bind_some]
        cases token b!":" u <;> simp [optB, optGuard]
      · simp [h₁, h₂, optGuard]


private def guardArgsP : Fn 1 :=
  let q : Fn 1 := .call₂ (scanP digitC) (.var 0) .zero
  let d : Fn 1 := .call₁ DecProg.rdecP (.call₃ sliceP (.var 0) .zero q)
  let r : Fn 1 := .call₁ (tokensP [b!",", b!"opp_source", b!","]) (dropWordP (.var 0) q)
  .ite d (.ite r (.call₂ guardQuoteP (.sub r .one) (.sub d .one)) .zero) .zero

private theorem guardArgsP_nat (s : Bytes) :
    guardArgsP.eval ![wordnum s] = optGuard (do
      let n ← readDecimal (s.takeWhile isDigit)
      let r ← token b!"," (s.drop (s.takeWhile isDigit).length)
      let r ← token b!"opp_source" r
      let r ← token b!"," r
      guardQuote n r) := by
  have hdrop (i : ℕ) : (s.drop i).take (s.length - i) = s.drop i := by
    rw [← List.length_drop, List.take_length]
  simp only [guardArgsP, dropWordP, Fn.eval_ite, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁,
    Fn.eval_len, Fn.eval_sub, Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero,
    scanP_zero digitC_nat, sliceP_nat, List.drop_zero, Nat.sub_zero, take_length_takeWhile,
    wlen_wordnum, hdrop, DecProg.rdecP_nat, tokensP_nat, tokens, fsub_nat, Option.bind_eq_bind]
  rcases readDecimal (s.takeWhile isDigit) with _ | n
  · rfl
  simp only [optN, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, Option.bind_some]
  rcases token b!"," (s.drop (s.takeWhile isDigit).length) with _ | r
  · rfl
  simp only [Option.bind_some]
  rcases token b!"opp_source" r with _ | r
  · rfl
  simp only [Option.bind_some]
  cases token b!"," r <;> simp [optB, optGuard, guardQuoteP_nat]

private def rawGuardRestP : Fn 1 :=
  let s : Fn 1 := .call₁ dropBlanksP (.var 0)
  let r : Fn 1 := .call₁ (tokensP [b!"proof_search", b!"("]) (.var 0)
  ifEq₂ (.len s) (.len (.var 0)) .zero
    (.ite r (.call₁ guardArgsP (.sub r .one)) .zero)

/-- Read a literal guard and any text following its colon. -/
def rawguardP : Fn 1 :=
  let r : Fn 1 := .call₂ stripPrefixP (wordC b!"if") (.var 0)
  .ite r (.call₁ rawGuardRestP (.sub r .one)) .zero

theorem rawguardP_nat (s : Bytes) : rawguardP.eval ![wordnum s] = optGuard (rawguard s) := by
  simp only [rawguardP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_sub, Fn.eval_var,
    Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, eval_wordC_nat, stripPrefixP_nat, fsub_nat,
    rawguard, Option.bind_eq_bind, Option.pure_def, Option.bind_none]
  rcases stripPrefix b!"if" s with _ | r
  · rfl
  simp only [optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, Option.bind_some,
    rawGuardRestP, eval_ifEq₂_nat, Fn.eval_len, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero,
    dropBlanksP_nat, wlen_wordnum, Fn.eval_zero, Fn.eval_ite, tokensP_nat, tokens,
    Fn.eval_sub, Fn.eval_one, fsub_nat]
  by_cases hb : (dropBlanks r).length = r.length
  · simp [hb, optGuard]
  simp only [hb, ↓reduceIte]
  rcases token b!"proof_search" r with _ | q
  · rfl
  simp only [Option.bind_some]
  rcases token b!"(" q with _ | q'
  · rfl
  simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, Option.bind_some,
    guardArgsP_nat]
  rcases readDecimal (q'.takeWhile isDigit) with _ | n
  · rfl
  rcases token b!"," (q'.drop (q'.takeWhile isDigit).length) with _ | afterDigits
  · rfl
  rcases token b!"opp_source" afterDigits with _ | afterSource
  · rfl
  rcases token b!"," afterSource with _ | body
  · rfl
  cases body <;> rfl

/-! ## Header and body rows -/

private noncomputable def rowsCode (rows : List (Op Bytes Bytes)) : ℕ :=
  encL (rows.map fun o => opCode o + 1)

private noncomputable def optRows : Option (List (Op Bytes Bytes)) → ℕ
  | none => 0
  | some rows => rowsCode rows + 1

private noncomputable def optHeader : Option (Bytes × List (Op Bytes Bytes)) → ℕ
  | none => 0
  | some (p, rows) => pair (wordnum p) (rowsCode rows) + 1

private def leafCodeP {k : ℕ} (j a : Fn k) : Fn k := .add (.pr .zero (.pr j a)) .one

private def headerTailP : Fn 3 :=
  let m : Fn 3 := .var 0
  let p : Fn 3 := .var 1
  let r : Fn 3 := .var 2
  let a : Fn 3 := .call₂ rawleafP m r
  .ite (.call₂ valididP p m)
    (.ite (.call₁ isRestP r) (.add (.pr p .zero) .one)
      (.ite a (.add (.pr p (pushP (leafCodeP .one (.sub a .one)) .zero)) .one) .zero))
    .zero

private theorem headerTailP_nat (m : List Bytes) (p r : Bytes) :
    headerTailP.eval ![wordsCode m, wordnum p, wordnum r] =
      optHeader (if validid p m then
        if isRest r then some (p, []) else (rawleaf m r).map fun a => (p, [.leaf 1 a])
        else none) := by
  simp only [headerTailP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_zero,
    Fn.eval_add, Fn.eval_pr, Fn.eval_sub, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, valididP_nat, isRestP_nat,
    rawleafP_nat,
    fsub_nat, pushP, leafCodeP]
  cases hp : validid p m <;> cases hr : isRest r <;>
    cases rawleaf m r <;> simp [optHeader, optB, rowsCode, encL, opCode]

private def headerRestP : Fn 2 :=
  let m : Fn 2 := .var 0
  let s : Fn 2 := .call₁ dropBlanksP (.var 1)
  let p : Fn 2 := .call₁ identPrefixP s
  let r : Fn 2 := .call₁ (tokensP [b!"(", b!"opp_source", b!")", b!":"]) (dropWordP s (.len p))
  ifEq₂ (.len s) (.len (.var 1)) .zero
    (.ite r (.call₃ headerTailP m p (.sub r .one)) .zero)

/-- Read a literal header and its optional inline return. -/
def rawHeaderP : Fn 2 :=
  let r : Fn 2 := .call₂ stripPrefixP (wordC b!"def") (.var 1)
  .ite r (.call₂ headerRestP (.var 0) (.sub r .one)) .zero

theorem rawHeaderP_nat (m : List Bytes) (s : Bytes) :
    rawHeaderP.eval ![wordsCode m, wordnum s] = optHeader (rawHeader m s) := by
  simp only [rawHeaderP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Fn.eval_sub,
    Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, eval_wordC_nat,
    stripPrefixP_nat, fsub_nat, rawHeader, Option.bind_eq_bind, Option.bind_none,
    Option.pure_def]
  rcases stripPrefix b!"def" s with _ | r
  · rfl
  simp only [optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, Option.bind_some,
    headerRestP, eval_ifEq₂_nat, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_len, Fn.eval_zero, Fn.eval_sub, Fn.eval_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, dropBlanksP_nat, identPrefixP_nat, dropWordP, wlen_wordnum,
    sliceP_end_nat, tokensP_nat, tokens, fsub_nat]
  by_cases hb : (dropBlanks r).length = r.length
  · simp [hb, optHeader]
  simp only [hb, ↓reduceIte]
  rcases token b!"(" ((dropBlanks r).drop (identPrefix (dropBlanks r)).length) with _ | a
  · rfl
  simp only [Option.bind_some]
  rcases token b!"opp_source" a with _ | b
  · rfl
  simp only [Option.bind_some]
  rcases token b!")" b with _ | c
  · rfl
  simp only [Option.bind_some]
  rcases token b!":" c with _ | e
  · rfl
  simp only [Option.bind_some, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte,
    headerTailP_nat]
  cases validid (identPrefix (dropBlanks r)) m <;> cases isRest e <;>
    cases rawleaf m e <;> rfl

private noncomputable def optBodyStart : Option (Op Bytes Bytes × Bytes) → ℕ
  | none => 0
  | some (o, r) => pair (opCode o + 1) (wordnum r) + 1

private def bodyStart (j : ℕ) (s : Bytes) : Option (Op Bytes Bytes × Bytes) :=
  match rawguard s with
  | some (n, h, tail) => some (.guard j n h, tail)
  | none => (stripPrefix b!"else" s).bind (token b!":") |>.map fun t => (.els j, t)

private def bodyStartP : Fn 2 :=
  let j : Fn 2 := .var 0
  let s : Fn 2 := .var 1
  let g : Fn 2 := .call₁ rawguardP s
  let q : Fn 2 := .sub g .one
  let e : Fn 2 := .call₂ stripPrefixP (wordC b!"else") s
  let r : Fn 2 := .call₂ tokenP (wordC b!":") (.sub e .one)
  .ite g
    (.add (.pr (.add (.pr .one (.pr j (.pr (.fst q) (.fst (.snd q))))) .one) (.snd (.snd q))) .one)
    (.ite e (.ite r (.add (.pr (.add (.pr (.num 2) j) .one) (.sub r .one)) .one) .zero) .zero)

private theorem bodyStartP_nat (j : ℕ) (s : Bytes) :
    bodyStartP.eval ![j, wordnum s] = optBodyStart (bodyStart j s) := by
  simp only [bodyStartP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_add, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_sub, Fn.eval_pr, Fn.eval_var, Fn.eval_zero, Fn.eval_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, InstProg.eval_num_nat, eval_wordC_nat,
    rawguardP_nat, stripPrefixP_nat, fsub_nat, bodyStart]
  rcases rawguard s with _ | ⟨n, q, r⟩
  · rcases stripPrefix b!"else" s with _ | q
    · rfl
    simp only [optGuard, optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte,
      tokenP_nat, Option.bind_some]
    cases token b!":" q <;> simp [optBodyStart, opCode]
  · simp [optGuard, optBodyStart, opCode]

private def bodyTailP : Fn 3 :=
  let m : Fn 3 := .var 0
  let j : Fn 3 := .var 1
  let o : Fn 3 := .fst (.var 2)
  let t : Fn 3 := .snd (.var 2)
  let a : Fn 3 := .call₂ rawleafP m t
  .ite (.call₁ isRestP t) (.add (pushP o .zero) .one)
    (.ite a (.add (pushP o (pushP (leafCodeP (.add j .one) (.sub a .one)) .zero)) .one) .zero)

private theorem bodyTailP_nat (m : List Bytes) (j : ℕ) (o : Op Bytes Bytes) (r : Bytes) :
    bodyTailP.eval ![wordsCode m, j, pair (opCode o + 1) (wordnum r)] =
      optRows (if isRest r then some [o] else (rawleaf m r).map fun a => [o, .leaf (j + 1) a]) := by
  simp only [bodyTailP, pushP, leafCodeP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_add,
    Fn.eval_sub, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_zero, Fn.eval_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair, rawleafP_nat, isRestP_nat, fsub_nat]
  cases isRest r <;> cases rawleaf m r <;> simp [optB, optRows, rowsCode, encL, opCode]

/-- Classify a literal body line, including an inline leaf when present. -/
def rawBodyP : Fn 3 :=
  let a : Fn 3 := .call₂ rawleafP (.var 0) (.var 2)
  let o : Fn 3 := .call₂ bodyStartP (.var 1) (.var 2)
  .ite a (.add (pushP (leafCodeP (.var 1) (.sub a .one)) .zero) .one)
    (.ite o (.call₃ bodyTailP (.var 0) (.var 1) (.sub o .one)) .zero)

theorem rawBodyP_nat (m : List Bytes) (j : ℕ) (s : Bytes) :
    rawBodyP.eval ![wordsCode m, j, wordnum s] = optRows (rawBody m j s) := by
  simp only [rawBodyP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var, Fn.eval_add,
    Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, rawleafP_nat, bodyStartP_nat,
    pushP, leafCodeP, fsub_nat, rawBody]
  rcases rawleaf m s with _ | a
  · simp only [optB, ↓reduceIte]
    change (if optBodyStart (bodyStart j s) = 0 then 0 else _) =
      optRows (match bodyStart j s with
        | none => none
        | some (o, r) => if isRest r then some [o] else (rawleaf m r).map fun a =>
          [o, .leaf (j + 1) a])
    rcases bodyStart j s with _ | ⟨o, r⟩
    · rfl
    simp [optBodyStart, bodyTailP_nat]
  · simp [optB, optRows, rowsCode, encL, opCode]

/-! ## Normalizing the rows -/

/-- Append two stacks, keeping the first entry on top. -/
def appendLP : Fn 2 :=
  let read : Fn 2 :=
    let s : Fn 2 := .fst (.var 1)
    let t : Fn 2 := .snd (.var 1)
    let n : Fn 2 := .call₁ lenLP s
    .ite (ltP (.var 0) n) (.call₂ nthP (.var 0) s) (.call₂ nthP (.sub (.var 0) n) t)
  .call₂ (tabulateP read) (.add (.call₁ lenLP (.var 0)) (.call₁ lenLP (.var 1)))
    (.pr (.var 0) (.var 1))

theorem appendLP_nat (l r : List ℕ) :
    appendLP.eval ![encL l, encL r] = encL (l ++ r) := by
  simp only [appendLP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_add, Fn.eval_var, Fn.eval_pr,
    Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_nat, tabulateP_nat]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range, Fn.eval_ite, eval_ltP_nat, Fn.eval_call₁,
      Fn.eval_call₂, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_sub, Matrix.cons_val_zero,
      Matrix.cons_val_one, pi₁_pair, pi₂_pair, lenLP_nat, nthP_getD, fsub_nat]
    by_cases h : i < l.length
    · simp [h, List.getD_eq_getElem?_getD, List.getElem_append_left]
    · have hr : i - l.length < r.length := by simp only [List.length_append] at h₂; omega
      simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
        List.getElem_append_right (Nat.le_of_not_gt h)]

private abbrev RowState := Option Bytes × List ℕ × List (Op Bytes Bytes)

private noncomputable def rowStateCode : Option RowState → ℕ
  | none => 0
  | some (p, lev, rows) => pair (optB p) (pair (encL lev) (rowsCode rows)) + 1

private def rowStateAfter (m : List Bytes) (state : Option RowState) (line : Bytes) :
    Option RowState :=
  match state with
  | none => none
  | some (name, lev, rows) =>
    let ws := line.takeWhile isBlank
    let body := line.drop ws.length
    if isRest body then some (name, lev, rows)
    else
      match name with
      | none =>
        if ws.length ≠ 0 then none
        else (rawHeader m body).map fun (p, more) => (some p, lev, rows ++ more)
      | some p =>
        if column ws = 0 then none
        else
          match pushLevel lev (column ws) with
          | none => none
          | some lev' => (rawBody m (lev'.length - 1) body).map fun more =>
              (some p, lev', rows ++ more)

/-- A successful literal row state with its name, indentation stack, and classified rows. -/
def rowStatePackP {k : ℕ} (name lev rows : Fn k) : Fn k :=
  .add (.pr name (.pr lev rows)) .one

/-- Read one line into the current state of the literal parser. -/
def normLineP : Fn 3 :=
  let m : Fn 3 := .var 0
  let s : Fn 3 := .var 1
  let line : Fn 3 := .var 2
  let cfg : Fn 3 := .sub s .one
  let name : Fn 3 := .fst cfg
  let lev : Fn 3 := .fst (.snd cfg)
  let rows : Fn 3 := .snd (.snd cfg)
  let n : Fn 3 := .call₁ blankEndP line
  let body := dropWordP line n
  let col : Fn 3 := .call₁ columnP (.call₃ sliceP line .zero n)
  let newLevel : Fn 3 := .call₂ pushLevelP lev col
  let lev' : Fn 3 := .sub newLevel .one
  let header : Fn 3 := .call₂ rawHeaderP m body
  let more : Fn 3 := .call₃ rawBodyP m (.sub (.call₁ lenLP lev') .one) body
  .ite s
    (.ite (.call₁ isRestP body) s
      (.ite name
        (.ite col (.ite newLevel
          (.ite more (rowStatePackP name lev' (.call₂ appendLP rows (.sub more .one))) .zero)
          .zero) .zero)
        (.ite n .zero
          (.ite header (rowStatePackP (.add (.fst (.sub header .one)) .one) lev
            (.call₂ appendLP rows (.snd (.sub header .one)))) .zero))))
    .zero

private theorem normLineP_nat (m : List Bytes) (s : Option RowState) (line : Bytes) :
    normLineP.eval ![wordsCode m, rowStateCode s, wordnum line] =
      rowStateCode (rowStateAfter m s line) := by
  rcases s with _ | ⟨name, lev, rows⟩
  · simp [normLineP, rowStateCode, rowStateAfter]
  have hdrop (i : ℕ) : (line.drop i).take (line.length - i) = line.drop i := by
    rw [← List.length_drop, List.take_length]
  simp only [normLineP, rowStateCode, rowStatePackP, dropWordP, Fn.eval_ite, Fn.eval_call₃,
    Fn.eval_call₂, Fn.eval_call₁, Fn.eval_add, Fn.eval_sub, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_len, Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, fsub_nat, Nat.add_one_ne_zero,
    Nat.add_sub_cancel, ↓reduceIte, pi₁_pair, pi₂_pair, blankEndP_nat, wlen_wordnum, sliceP_nat,
    List.drop_zero, Nat.sub_zero, hdrop, take_length_takeWhile, isRestP_nat, columnP_nat,
    pushLevelP_nat, rowStateAfter]
  let ws := line.takeWhile isBlank
  let body := line.drop ws.length
  cases hr : isRest body
  · cases name with
    | none =>
      by_cases hn : ws.length = 0
      · simp only [body, ws] at hr hn
        simp only [hn]
        simp only [b2n_false, ↓reduceIte, Bool.false_eq_true, ne_eq, not_true_eq_false,
          List.drop_zero, rawHeaderP_nat]
        rcases rawHeader m line with _ | ⟨p, extra⟩
        · rfl
        simp [optHeader, optB, rowsCode, appendLP_nat, List.map_append]
      · simp [ws, hn, optB]
    | some p =>
      simp only [body, ws] at hr
      simp only [b2n_false, optB, Nat.add_one_ne_zero, ↓reduceIte]
      by_cases hc : column (line.takeWhile isBlank) = 0
      · simp [hc]
      simp only [hc, ↓reduceIte]
      rcases pushLevel lev (column (line.takeWhile isBlank)) with _ | lev'
      · rfl
      simp only [optLevels, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, lenLP_nat,
        rawBodyP_nat]
      cases rawBody m (lev'.length - 1) (line.drop (line.takeWhile isBlank).length) <;>
        simp [optRows, rowsCode, appendLP_nat, List.map_append]
  · simp

private def finishRows (m : List Bytes) (s : Option RowState) (rows : List Bytes) :
    Option (Bytes × List (Op Bytes Bytes)) :=
  match s with
  | none => none
  | some (p, lev, ops) => rawRows m p lev ops rows

private theorem finishRows_cons (m : List Bytes) (s : Option RowState) (line : Bytes)
    (rows : List Bytes) : finishRows m s (line :: rows) =
      finishRows m (rowStateAfter m s line) rows := by
  rcases s with _ | ⟨p, lev, ops⟩
  · rfl
  simp only [finishRows, rowStateAfter, rawRows]
  by_cases hr : isRest (line.drop (line.takeWhile isBlank).length) = true
  · simp only [hr, ↓reduceIte]
  have hfalse : isRest (line.drop (line.takeWhile isBlank).length) = false :=
    Bool.eq_false_iff.2 hr
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  cases p with
  | none =>
    by_cases hl : (line.takeWhile isBlank).length = 0
    · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte, List.drop_zero]
      rcases rawHeader m line with _ | ⟨p, extra⟩ <;> rfl
    · simp [hl]
  | some p =>
    by_cases h : column (line.takeWhile isBlank) = 0
    · simp [h]
    simp only [h, ↓reduceIte]
    rcases pushLevel lev (column (line.takeWhile isBlank)) with _ | lev'
    · rfl
    rcases hb : rawBody m (lev'.length - 1) (line.drop (line.takeWhile isBlank).length) with _ | r
    all_goals simp [hb]

/-- The fixed header and the tuple assignment of a ladder give a failed literal parser state. -/
theorem normLineP_ladder_prefix_nat (m order : List Bytes) :
    normLineP.eval ![wordsCode m,
      normLineP.eval ![wordsCode m, pair 0 (pair (pair 0 0 + 1) 0) + 1,
        wordnum b!"def L_k(opp_source):"], wordnum (menuRow order)] = 0 := by
  change normLineP.eval ![wordsCode m,
    normLineP.eval ![wordsCode m, rowStateCode (some (none, [0], [])),
      wordnum b!"def L_k(opp_source):"], wordnum (menuRow order)] = 0
  rw [normLineP_nat, normLineP_nat]
  have hhead : (b!"def L_k(opp_source):" : Bytes).takeWhile isBlank = [] := by decide
  have hrest : isRest b!"def L_k(opp_source):" = false := by decide
  have htw : (menuRow order).takeWhile isBlank = b!"    " := by
    simp [menuRow, List.takeWhile, isBlank]
  have hbody : rawBody m 1 ((menuRow order).drop 4) = none := by
    simp [menuRow, rawBody, rawleaf, rawguard, stripPrefix]
  have hmore : isRest ((menuRow order).drop 4) = false := by
    simp [menuRow, isRest, startsWith, stripPrefix]
  simp only [rowStateAfter, hhead, List.length_nil, List.drop_zero, hrest]
  rcases rawHeader m b!"def L_k(opp_source):" with _ | ⟨p, ops⟩
  · rfl
  simp [htw, hmore, column, pushLevel, hbody, rowStateCode]

/-- Consume one line from the literal parser's pending line stack. -/
def rowsStepP : Fn 1 :=
  let m : Fn 1 := .fst (.var 0)
  let lines : Fn 1 := .fst (.snd (.var 0))
  let s : Fn 1 := .snd (.snd (.var 0))
  let c : Fn 1 := .sub lines .one
  .ite lines (.pr m (.pr (.snd c) (.call₃ normLineP m s (.fst c)))) (.var 0)

private noncomputable def loopRowsCode (m : List Bytes) (s : Option RowState) (lines : List Bytes) :
    ℕ := pair (wordsCode m) (pair (wordsCode lines) (rowStateCode s))

private theorem rowsStepP_nil (m : List Bytes) (s : Option RowState) :
    rowsStepP.eval ![loopRowsCode m s []] = loopRowsCode m s [] := by
  simp [rowsStepP, loopRowsCode, wordsCode, encL]

private theorem rowsStepP_cons (m : List Bytes) (s : Option RowState) (line : Bytes)
    (ls : List Bytes) : rowsStepP.eval ![loopRowsCode m s (line :: ls)] =
      loopRowsCode m (rowStateAfter m s line) ls := by
  have hw : wordsCode (line :: ls) = pair (wordnum line) (wordsCode ls) + 1 := rfl
  simp [rowsStepP, loopRowsCode, hw, normLineP_nat]

/-- Extract the header and classified rows from a successful literal row state. -/
def rowsFinishP : Fn 1 :=
  let s : Fn 1 := .snd (.snd (.var 0))
  let cfg : Fn 1 := .sub s .one
  let p : Fn 1 := .fst cfg
  .ite s (.ite p (.add (.pr (.sub p .one) (.snd (.snd cfg))) .one) .zero) .zero

private theorem rowsFinishP_nat (m : List Bytes) (s : Option RowState) :
    rowsFinishP.eval ![loopRowsCode m s []] = optHeader (finishRows m s []) := by
  rcases s with _ | ⟨p, lev, rows⟩
  · simp [rowsFinishP, loopRowsCode, rowStateCode, finishRows, optHeader]
  cases p <;>
    simp [rowsFinishP, loopRowsCode, rowStateCode, optB, finishRows, rawRows, optHeader]

private theorem rowsIter_nat (m : List Bytes) (s : Option RowState) (ls : List Bytes) (n : ℕ)
    (h : ls.length ≤ n) :
    rowsFinishP.eval ![(iterateP rowsStepP).eval ![n, loopRowsCode m s ls]] =
      optHeader (finishRows m s ls) := by
  induction n generalizing ls s with
  | zero =>
    obtain rfl : ls = [] := List.length_eq_zero_iff.1 (by omega)
    rw [iterateP_zero, rowsFinishP_nat]
  | succ n ih =>
    rw [iterateP_head]
    cases ls with
    | nil => rw [rowsStepP_nil, ih _ _ (by simp)]
    | cons l ls => rw [rowsStepP_cons, ih _ _ (by simpa using h), finishRows_cons]

/-- The normalized literal rows, paired with the identifier. -/
def normrowsRawP : Fn 2 :=
  let ls : Fn 2 := .call₁ linesP (.call₁ stripCRP (.var 1))
  let cfg : Fn 2 := rowStatePackP .zero (pushP .zero .zero) .zero
  .ite (.call₁ validtextP (.var 1))
    (.call₁ rowsFinishP (.call₂ (iterateP rowsStepP) (.call₁ lenLP ls)
      (.pr (.var 0) (.pr ls cfg)))) .zero

theorem normrowsRawP_nat (m : List Bytes) (s : Bytes) :
    normrowsRawP.eval ![wordsCode m, wordnum s] = optHeader (normrowsRaw m s) := by
  simp only [normrowsRawP, rowStatePackP, pushP, Fn.eval_ite, Fn.eval_call₂,
    Fn.eval_call₁, Fn.eval_add, Fn.eval_pr, Fn.eval_var, Fn.eval_zero, Fn.eval_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, validtextP_nat, stripCRP_nat, linesP_nat,
    lenLP_nat, List.length_map, normrowsRaw]
  by_cases h : validtext s = true
  · simp only [h, b2n_true, Nat.one_ne_zero, ↓reduceIte]
    exact rowsIter_nat m (some (none, [0], [])) _ _ le_rfl
  · simp [Bool.eq_false_iff.2 h, optHeader]

/-- **`parseRaw`** (inputs menu stack and source code). Its output uses the same representation as
`parseTextP`, with guard queries in the guard fields. -/
def parseRawP : Fn 2 :=
  let r : Fn 2 := .call₂ normrowsRawP (.var 0) (.var 1)
  let p : Fn 2 := .sub r .one
  .ite r (.call₂ finishParseP (.fst p) (.snd p)) .zero

theorem parseRawP_nat (m : List Bytes) (s : Bytes) :
    parseRawP.eval ![wordsCode m, wordnum s] = optPT (parseRaw m s) := by
  simp only [parseRawP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_sub, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    fsub_nat, normrowsRawP_nat, parseRaw]
  rcases normrowsRaw m s with _ | ⟨p, ls⟩
  · rfl
  have he : rowsCode ls = encL ((ls.map some).map CanonProg.optOp) := by
    simp [rowsCode, List.map_map, Function.comp_def, CanonProg.optOp]
  simp only [optHeader, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, pi₁_pair, pi₂_pair,
    he, finishParseP_nat, ParseProg.parse_classify_map]
  rcases parse (fun o => some o) 1 ls with _ | ⟨T, _ | ⟨o, r⟩⟩ <;> rfl

/-! ## Syntax views and return labels -/

open MenuProg (allTailP allTailP_nat allTail_ignore)

/-- The query text for a canonical guard (inputs name and label). -/
def oppQueryP : Fn 2 :=
  .cat (wordC b!"opp(") (.cat (.var 0) (.cat (wordC b!".source) == ") (.var 1)))

theorem oppQueryP_nat (p a : Bytes) :
    oppQueryP.eval ![wordnum p, wordnum a] = wordnum (oppQuery p a) := by
  simp [oppQueryP, oppQuery, eval_wordC_nat, wcat_nat, catCode_wordnum]

/-- The classified row with a guard label expanded into its query body. -/
def guardQuery (p : Bytes) : Op Bytes Bytes → Op Bytes Bytes
  | .guard j d a => .guard j d (oppQuery p a)
  | .leaf j a => .leaf j a
  | .els j => .els j

/-- Replace a guard label with its query body, keeping the row level and budget. -/
def guardQueryP : Fn 2 :=
  let o : Fn 2 := .var 1
  let d : Fn 2 := .snd o
  let b : Fn 2 := .snd (.snd d)
  ifEq (.fst o) 1
    (.pr .one (.pr (.fst d) (.pr (.fst (.snd d)) (.call₂ oppQueryP (.var 0) b)))) o

private theorem guardQueryP_nat (p : Bytes) (o : Op Bytes Bytes) :
    guardQueryP.eval ![wordnum p, opCode o] = opCode (guardQuery p o) := by
  cases o <;> simp [guardQueryP, eval_ifEq_nat, guardQuery, opCode, oppQueryP_nat]

theorem ops_mapGuards (p : Bytes) (T : Tree Bytes Bytes) (j : ℕ) :
    ops j (T.mapGuards (oppQuery p)) = (ops j T).map (guardQuery p) := by
  induction T generalizing j with
  | leaf => rfl
  | node d b U V ihU ihV => simp [ops, Tree.mapGuards, guardQuery, ihU, ihV]

/-- Replace guard labels with query bodies throughout the classified rows. -/
def queryRowsP : Fn 2 :=
  let atRow : Fn 2 := .call₂ guardQueryP (.fst (.var 1))
    (.call₂ nthP (.var 0) (.snd (.var 1)))
  .call₂ (tabulateP atRow) (.call₁ lenLP (.var 1)) (.pr (.var 0) (.var 1))

private theorem queryRowsP_nat (p : Bytes) (ls : List (Op Bytes Bytes)) :
    queryRowsP.eval ![wordnum p, encL (ls.map opCode)] =
      encL ((ls.map (guardQuery p)).map opCode) := by
  simp only [queryRowsP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_pr, Fn.eval_fst,
    Fn.eval_snd, Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_nat, List.length_map,
    tabulateP_nat, pi₁_pair, pi₂_pair]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < ls.length := by simpa using h₂
    have he : nthP.eval ![i, encL (ls.map opCode)] = opCode ls[i] := by
      simp [nthP_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [List.getElem_map, List.getElem_range, he, guardQueryP_nat]

/-- **`treeview`** (inputs menu and source). Canonical guards are replaced by their query bodies. -/
def treeviewP : Fn 2 :=
  let r : Fn 2 := .call₂ parseTextP (.var 0) (.var 1)
  let x : Fn 2 := .sub r .one
  .ite r (.add (.pr (.fst x) (.call₂ queryRowsP (.fst x) (.snd x))) .one)
    (.call₂ parseRawP (.var 0) (.var 1))

theorem treeviewP_nat (m : List Bytes) (s : Bytes) :
    treeviewP.eval ![wordsCode m, wordnum s] = optPT (treeview m s) := by
  simp only [treeviewP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_sub, Fn.eval_add, Fn.eval_pr,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    fsub_nat, parseTextP_nat, treeview]
  rcases parseText m s with _ | ⟨p, T⟩
  · simp [optPT, parseRawP_nat]
  · simp [optPT, queryRowsP_nat, ops_mapGuards]

/-- A row avoids a label when it is not an executable leaf returning that label. -/
def avoidsLeaf (a : Bytes) : Op Bytes Bytes → Bool
  | .leaf _ b => decide (b ≠ a)
  | _ => true

/-- Test that a row does not return the indicated leaf label. -/
def avoidsLeafP : Fn 3 :=
  let o : Fn 3 := .var 0
  ifEq (.fst o) 0 (ifEq₂ (.snd (.snd o)) (.var 2) .zero .one) .one

private theorem avoidsLeafP_nat (a : Bytes) (o : Op Bytes Bytes) (ls : List (Op Bytes Bytes)) :
    avoidsLeafP.eval ![opCode o, encL (ls.map opCode), wordnum a] = b2n (avoidsLeaf a o) := by
  cases o <;> simp [avoidsLeafP, eval_ifEq_nat, eval_ifEq₂_nat, opCode, avoidsLeaf,
    wordnum_injective.eq_iff, b2n]

theorem avoidsLeaf_ops (a : Bytes) (T : Tree Bytes Bytes) (j : ℕ) :
    (ops j T).all (avoidsLeaf a) = true ↔ a ∉ T.leaves := by
  induction T generalizing j with
  | leaf b => simp [ops, Tree.leaves, avoidsLeaf, ne_comm]
  | node d b U V ihU ihV => simp [ops, Tree.leaves, avoidsLeaf, ihU, ihV]

/-- Test whether the classified rows contain a return of the indicated label. -/
def hasLeafP : Fn 2 :=
  .ite (.call₂ (allTailP avoidsLeafP) (.var 1) (.var 0)) .zero .one

private theorem hasLeafP_nat (a : Bytes) (T : Tree Bytes Bytes) (j : ℕ) :
    hasLeafP.eval ![wordnum a, encL ((ops j T).map opCode)] = b2n (decide (a ∈ T.leaves)) := by
  have e := allTailP_nat opCode avoidsLeafP (fun o _ => avoidsLeaf a o) (wordnum a)
    (fun o ls => avoidsLeafP_nat a o ls) (ops j T)
  rw [allTail_ignore] at e
  have h : (ops j T).all (avoidsLeaf a) = decide (a ∉ T.leaves) :=
    Bool.eq_iff_iff.2 (by simpa using avoidsLeaf_ops a T j)
  simp only [hasLeafP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Fn.eval_zero, Fn.eval_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, e, h]
  by_cases hx : a ∈ T.leaves <;> simp [hx]

/-- Filter the indicated menu suffix by the leaf labels. -/
def retFilterG : Fn 3 :=
  let m : Fn 4 := .var 2
  let i : Fn 4 := .sub (.sub (.call₁ lenLP m) .one) (.var 1)
  let a : Fn 4 := .call₂ nthP i m
  .prec .zero (.ite (.call₂ hasLeafP a (.var 3)) (pushP a (.var 0)) (.var 0))

private theorem retFilterG_nat (m : List Bytes) (T : Tree Bytes Bytes) : ∀ j ≤ m.length,
    retFilterG.eval ![j, wordsCode m, encL ((ops 1 T).map opCode)] =
      wordsCode ((m.drop (m.length - j)).filter (· ∈ T.leaves))
  | 0, _ => by simp [retFilterG, wordsCode, encL]
  | j + 1, hj => by
    let i := m.length - 1 - j
    have hi : i < m.length := by dsimp [i]; omega
    have hn : nthP.eval ![i, wordsCode m] = wordnum m[i] := by
      simp [wordsCode, nthP_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hl : lenLP.eval ![wordsCode m] = m.length := by simp [wordsCode, lenLP_nat]
    have he : retFilterG.eval ![j + 1, wordsCode m, encL ((ops 1 T).map opCode)] =
        if m[i] ∈ T.leaves then
          pair (wordnum m[i]) (retFilterG.eval ![j, wordsCode m, encL ((ops 1 T).map opCode)]) + 1
        else retFilterG.eval ![j, wordsCode m, encL ((ops 1 T).map opCode)] := by
      simp only [retFilterG, Fn.eval_prec_succ, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁,
        Fn.eval_add, Fn.eval_pr, Fn.eval_sub, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, pushP, hl, fsub_nat]
      dsimp only [i] at hn
      rw [hn, hasLeafP_nat]
      dsimp only [i]
      by_cases h : m[m.length - 1 - j] ∈ T.leaves <;> simp [h, b2n_true, b2n_false]
    rw [he, retFilterG_nat m T j (by omega), show m.length - (j + 1) = i by dsimp [i]; omega,
      List.drop_eq_getElem_cons hi, show i + 1 = m.length - j by dsimp [i]; omega]
    by_cases h : m[i] ∈ T.leaves <;> simp [h, wordsCode, encL]

/-- **`ret`** (inputs menu and source), returning a stack of action labels. -/
def retP : Fn 2 :=
  let r : Fn 2 := .call₂ treeviewP (.var 0) (.var 1)
  .ite r (.call₃ retFilterG (.call₁ lenLP (.var 0)) (.var 0) (.snd (.sub r .one))) (.var 0)

theorem retP_nat (m : List Bytes) (s : Bytes) :
    retP.eval ![wordsCode m, wordnum s] = wordsCode (ret m s) := by
  have hl : lenLP.eval ![wordsCode m] = m.length := by simp [wordsCode, lenLP_nat]
  simp only [retP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_call₁, Fn.eval_sub,
    Fn.eval_snd, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    fsub_nat, treeviewP_nat, hl, ret]
  rcases treeview m s with _ | ⟨p, T⟩
  · rfl
  simp [optPT, retFilterG_nat m T _ le_rfl]

end CDEBot.Arith.LiteralProg
