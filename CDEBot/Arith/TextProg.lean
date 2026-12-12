import CDEBot.Arith.ReadProg
import CDEBot.Statements.Guest.Recognizer

/-!
# A text toolkit as programs (M21a)

The guest parsers of Section 9.1 and Appendix D read text line by line, by prefixes, by runs of a
byte class, and by identifiers. This file gives those readers as programs on word codes, with
their values in ℕ, in the style of `Wire.lean`:

* byte classes (`blankC`, `digitC`, `alphaC`, `identCharC`, `neC b`), each a closed program of
  arity one with value `1` or `0`;
* `scanP cls`: the first position at or after `p` whose byte fails the class `cls`;
* `atP`: whether a word occurs at a position, and `stripPrefix_drop`, `stripSuffix_eq` to read
  `stripPrefix`/`stripSuffix` through it;
* `linesP`: the stack of the pieces of `splitOn newline`, and `lenLP`, the length of a stack;
* `validtextP`: well-formed UTF-8 without NUL (`validtext`);
* `identP`, `identPrefixP`, `reservedP`: identifiers and the reserved words.

Stacks are `encL` codes (`0` for the empty stack, `⟪n, S⟫ + 1` for `n` on top of `S`); entries are
read with `nthP` and dropped with `dropP` (`Subst.lean`).
-/

namespace CDEBot.Arith.TextProg

open CDEBot.Bytes CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC byteP encL b2n c256 eval_ifEq_nat eval_ifEq₂_nat
  eval_ltP_nat eval_wordC_nat byteP_nat encL_eq_zero)
open WireProg (sepP sliceP byteAt optB sliceP_nat)
open TrialC (fle_nat fsub_nat wlen_wordnum)
open SubstProg (dropP nthP)
open TableProg (dropP_all)
open ReadProg (pushP)

section Combinators

variable {k : ℕ}

/-- The inclusive range test `lo ≤ b ≤ hi`. -/
def rangeP (lo hi b : Fn k) : Fn k :=
  .mul (ltP lo (.add b .one)) (ltP b (.add hi .one))

theorem rangeP_nat (lo hi b : Fn k) (v : Fin k → ℕ) :
    (rangeP lo hi b).eval v = b2n (decide (lo.eval v ≤ b.eval v ∧ b.eval v ≤ hi.eval v)) := by
  simp only [rangeP, Fn.eval_mul, eval_ltP_nat, Fn.eval_add, Fn.eval_one]
  by_cases h : lo.eval v ≤ b.eval v <;> by_cases h' : b.eval v ≤ hi.eval v <;> simp [h, h']

/-- Boolean disjunction on program outputs. -/
def orP (f g : Fn k) : Fn k := .ite f .one g

theorem orP_nat (f g : Fn k) (v : Fin k → ℕ) {a b : Bool}
    (hf : f.eval v = b2n a) (hg : g.eval v = b2n b) :
    (orP f g).eval v = b2n (a || b) := by
  cases a <;> simp [orP, hf, hg]

/-- Membership in a fixed list of byte strings. -/
def wordInP (a : Fn k) : List Bytes → Fn k
  | [] => .zero
  | w :: ws => ifEq₂ a (wordC w) .one (wordInP a ws)

theorem wordInP_nat (a : Fn k) (v : Fin k → ℕ) (w : Bytes) (ws : List Bytes)
    (ha : a.eval v = wordnum w) : (wordInP a ws).eval v = b2n (decide (w ∈ ws)) := by
  induction ws with
  | nil => simp [wordInP]
  | cons u ws ih =>
    simp only [wordInP, eval_ifEq₂_nat, ha, eval_wordC_nat,
      wordnum_injective.eq_iff, Fn.eval_one, List.mem_cons]
    by_cases h : w = u <;> simp [h, ih]

/-- A byte string from position `p` to the end. -/
def dropWordP (w p : Fn k) : Fn k := .call₃ sliceP w p (.len w)

theorem sliceP_end_nat (s : Bytes) (p : ℕ) :
    sliceP.eval ![wordnum s, p, s.length] = wordnum (s.drop p) := by
  rw [sliceP_nat, ← List.length_drop, List.take_length]

theorem dropWordP_nat (w p : Fn k) (v : Fin k → ℕ) (s : Bytes)
    (hw : w.eval v = wordnum s) :
    (dropWordP w p).eval v = wordnum (s.drop (p.eval v)) := by
  simp [dropWordP, hw, wlen_wordnum, sliceP_end_nat]

end Combinators

/-! ## Byte classes -/

/-- Space or tab (`Canonical.isBlank`). -/
def blankC : Fn 1 := ifEq (.var 0) 32 .one (ifEq (.var 0) 9 .one .zero)

/-- An ASCII digit (`isDigit`). -/
def digitC : Fn 1 := rangeP (.num 48) (.num 57) (.var 0)

/-- An ASCII letter or the underscore (`isAlpha`). -/
def alphaC : Fn 1 :=
  ifEq (.var 0) 95 .one
    (orP (rangeP (.num 65) (.num 90) (.var 0)) (rangeP (.num 97) (.num 122) (.var 0)))

/-- A byte that may continue an identifier (`isIdentChar`). -/
def identCharC : Fn 1 := orP alphaC digitC

/-- A byte other than `b`. -/
def neC (b : ℕ) : Fn 1 := ifEq (.var 0) b .zero .one

theorem blankC_nat (c : UInt8) : blankC.eval ![c.toNat] = b2n (Canonical.isBlank c) := by
  have h32 : c.toNat = 32 ↔ c = 32 := by
    change c.toNat = (32 : UInt8).toNat ↔ _
    exact UInt8.toNat_inj
  have h9 : c.toNat = 9 ↔ c = 9 := by
    change c.toNat = (9 : UInt8).toNat ↔ _
    exact UInt8.toNat_inj
  simp only [blankC, eval_ifEq_nat, Fn.eval_var, Matrix.cons_val_zero, h32, h9,
    Fn.eval_one, Fn.eval_zero, Canonical.isBlank, b2n, Bool.or_eq_true, beq_iff_eq]
  by_cases h : c = 32 <;> by_cases h' : c = 9 <;> simp [h, h']

theorem digitC_nat (c : UInt8) : digitC.eval ![c.toNat] = b2n (isDigit c) := by
  simp [digitC, rangeP_nat, isDigit]

theorem alphaC_nat (c : UInt8) : alphaC.eval ![c.toNat] = b2n (isAlpha c) := by
  simp only [alphaC, eval_ifEq_nat, Fn.eval_var, Matrix.cons_val_zero, Fn.eval_one]
  rw [orP_nat _ _ _ (rangeP_nat ..) (rangeP_nat ..)]
  simp only [isAlpha, b2n, Bool.or_eq_true, beq_iff_eq]
  by_cases h : c.toNat = 95 <;> simp [h]

theorem identCharC_nat (c : UInt8) : identCharC.eval ![c.toNat] = b2n (isIdentChar c) :=
  orP_nat _ _ _ (alphaC_nat c) (digitC_nat c)

theorem neC_nat (b c : UInt8) : (neC b.toNat).eval ![c.toNat] = b2n (c != b) := by
  simp only [neC, eval_ifEq_nat, Fn.eval_var, Matrix.cons_val_zero, UInt8.toNat_inj,
    Fn.eval_one, Fn.eval_zero, b2n, bne_iff_ne]
  by_cases h : c = b <;> simp [h]

/-! ## Folds on the bytes of a word -/

/-- Accumulate from right to left, with `step` receiving the accumulator and the byte. The inputs
are the number of steps, the word and the initial accumulator. -/
def foldWordRG (step : Fn 2) : Fn 3 :=
  .prec (.var 1)
    (.call₂ step (.var 0) (byteAt (.var 2) (.sub (.sub (.len (.var 2)) .one) (.var 1))))

/-- A right fold over the entire word. -/
def foldWordRP (step : Fn 2) : Fn 2 := .call₃ (foldWordRG step) (.len (.var 0)) (.var 0) (.var 1)

theorem foldWordRG_nat (step : Fn 2) (w : Bytes) (a : ℕ) : ∀ j ≤ w.length,
    (foldWordRG step).eval ![j, wordnum w, a] =
      (w.drop (w.length - j)).foldr (fun b acc => step.eval ![acc, b.toNat]) a
  | 0, _ => by simp [foldWordRG]
  | j + 1, hj => by
    let i := w.length - 1 - j
    have hi : i < w.length := by dsimp [i]; omega
    have hstep : (foldWordRG step).eval ![j + 1, wordnum w, a] =
        step.eval ![(foldWordRG step).eval ![j, wordnum w, a], w[i].toNat] := by
      simp [foldWordRG, byteAt, wlen_wordnum, fsub_nat, byteP_nat w hi, i]
    rw [hstep, foldWordRG_nat step w a j (by omega),
      show w.length - (j + 1) = i by dsimp [i]; omega, List.drop_eq_getElem_cons hi,
      List.foldr_cons, show i + 1 = w.length - j by dsimp [i]; omega]

theorem foldWordRP_nat (step : Fn 2) (w : Bytes) (a : ℕ) :
    (foldWordRP step).eval ![wordnum w, a] =
      w.foldr (fun b acc => step.eval ![acc, b.toNat]) a := by
  simp [foldWordRP, wlen_wordnum, foldWordRG_nat step w a _ le_rfl]

/-- Accumulate the first `j` bytes from the left (inputs `j`, word, initial accumulator). -/
def foldWordLG (step : Fn 2) : Fn 3 :=
  .prec (.var 1) (.call₂ step (.var 0) (byteAt (.var 2) (.var 1)))

/-- A left fold over the entire word. -/
def foldWordLP (step : Fn 2) : Fn 2 := .call₃ (foldWordLG step) (.len (.var 0)) (.var 0) (.var 1)

theorem foldWordLG_nat (step : Fn 2) (w : Bytes) (a : ℕ) : ∀ j ≤ w.length,
    (foldWordLG step).eval ![j, wordnum w, a] =
      (w.take j).foldl (fun acc b => step.eval ![acc, b.toNat]) a
  | 0, _ => by simp [foldWordLG]
  | j + 1, hj => by
    have hstep : (foldWordLG step).eval ![j + 1, wordnum w, a] =
        step.eval ![(foldWordLG step).eval ![j, wordnum w, a], (w[j]'(by omega)).toNat] := by
      simp [foldWordLG, byteAt, byteP_nat w (show j < w.length by omega)]
    rw [hstep, foldWordLG_nat step w a j (by omega),
      List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
      List.foldl_nil]

theorem foldWordLP_nat (step : Fn 2) (w : Bytes) (a : ℕ) :
    (foldWordLP step).eval ![wordnum w, a] =
      w.foldl (fun acc b => step.eval ![acc, b.toNat]) a := by
  simp [foldWordLP, wlen_wordnum, foldWordLG_nat step w a _ le_rfl]

/-! ## Scans and occurrences -/

/-- Extend the run when the byte passes the class test. -/
def scanStep (cls : Fn 1) : Fn 2 :=
  .ite (.call₁ cls (.var 1)) (.add (.var 0) .one) .zero

private theorem scanFold_nat {cls : Fn 1} {pred : UInt8 → Bool}
    (hcls : ∀ c : UInt8, cls.eval ![c.toNat] = b2n (pred c)) (w : Bytes) :
    w.foldr (fun b a => (scanStep cls).eval ![a, b.toNat]) 0 = (w.takeWhile pred).length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.foldr_cons, ih]
    cases h : pred c <;> simp [scanStep, hcls, h]

/-- **Scan a byte class** (inputs `a`, `p`): the first position at or after `p` whose byte fails
`cls`, or the length of the word. -/
def scanP (cls : Fn 1) : Fn 2 :=
  .ite (ltP (.var 1) (.len (.var 0)))
    (.add (.var 1) (.call₂ (foldWordRP (scanStep cls)) (dropWordP (.var 0) (.var 1)) .zero))
    (.len (.var 0))

/-- **`scanP` in ℕ**, for a class program that tests `pred`: the position of the end of the run of
`pred` bytes starting at `p` (the convention of `sep`). -/
theorem scanP_nat {cls : Fn 1} {pred : UInt8 → Bool}
    (hcls : ∀ c : UInt8, cls.eval ![c.toNat] = b2n (pred c)) (w : Bytes) (p : ℕ) :
    (scanP cls).eval ![wordnum w, p] =
      if p < w.length then p + ((w.drop p).takeWhile pred).length else w.length := by
  by_cases h : p < w.length <;>
    simp [scanP, eval_ltP_nat, wlen_wordnum, dropWordP, sliceP_end_nat, foldWordRP_nat,
      scanFold_nat hcls, h]

/-- **An occurrence** (inputs `a`, `p`, `u`): `1` if the word coded by `u` occurs at position `p` of
the word coded by `a`, else `0`. -/
def atP : Fn 3 :=
  ifEq₂ (.call₃ sliceP (.var 0) (.var 1) (.add (.var 1) (.len (.var 2)))) (.var 2) .one .zero

theorem atP_nat (w u : Bytes) (p : ℕ) :
    atP.eval ![wordnum w, p, wordnum u] = b2n (decide ((w.drop p).take u.length = u)) := by
  simp [atP, eval_ifEq₂_nat, wlen_wordnum, sliceP_nat, wordnum_injective.eq_iff, b2n]

/-- `stripPrefix` at a position, through occurrences. -/
theorem stripPrefix_drop (u w : Bytes) (p : ℕ) :
    stripPrefix u (w.drop p) =
      if (w.drop p).take u.length = u then some (w.drop (p + u.length)) else none := by
  split
  next h =>
    apply stripPrefix_eq_some_iff.mpr
    rw [← List.drop_drop]
    exact (List.take_append_drop u.length (w.drop p)).symm.trans
      (congrArg (· ++ (w.drop p).drop u.length) h)
  next h =>
    cases e : stripPrefix u (w.drop p) with
    | none => rfl
    | some r =>
      exfalso
      apply h
      rw [eq_of_stripPrefix e]
      simp

/-- `stripSuffix`, through occurrences. -/
theorem stripSuffix_eq (u w : Bytes) :
    stripSuffix u w =
      if u.length ≤ w.length ∧ w.drop (w.length - u.length) = u then
        some (w.take (w.length - u.length))
      else none := by
  split
  next h =>
    have e := List.take_append_drop (w.length - u.length) w
    rw [h.2] at e
    conv_lhs => rw [← e]
    exact stripSuffix_append _ _
  next h =>
    cases e : stripSuffix u w with
    | none => rfl
    | some r =>
      exfalso
      apply h
      rw [eq_of_stripSuffix e]
      simp

/-- `stripPrefix` on word codes (inputs prefix, word). -/
def stripPrefixP : Fn 2 :=
  .ite (.call₃ atP (.var 1) .zero (.var 0))
    (.add (dropWordP (.var 1) (.len (.var 0))) .one) .zero

theorem stripPrefixP_nat (u w : Bytes) :
    stripPrefixP.eval ![wordnum u, wordnum w] = optB (stripPrefix u w) := by
  rw [← List.drop_zero (l := w), stripPrefix_drop, List.drop_zero, Nat.zero_add]
  by_cases h : w.take u.length = u <;>
    simp [stripPrefixP, atP_nat, dropWordP, sliceP_end_nat, wlen_wordnum, optB, h]

/-- `stripSuffix` on word codes (inputs suffix, word). -/
def stripSuffixP : Fn 2 :=
  let p : Fn 2 := .sub (.len (.var 1)) (.len (.var 0))
  .ite (.mul (ltP (.len (.var 0)) (.add (.len (.var 1)) .one))
      (.call₃ atP (.var 1) p (.var 0)))
    (.add (.call₃ sliceP (.var 1) .zero p) .one) .zero

theorem stripSuffixP_nat (u w : Bytes) :
    stripSuffixP.eval ![wordnum u, wordnum w] = optB (stripSuffix u w) := by
  have hd : ((w.drop (w.length - u.length)).take u.length) = w.drop (w.length - u.length) := by
    apply List.take_of_length_le
    simp only [List.length_drop]
    omega
  simp only [stripSuffixP, Fn.eval_ite, Fn.eval_mul, eval_ltP_nat, Fn.eval_len, Fn.eval_var,
    Fn.eval_add, Fn.eval_one, Fn.eval_call₃, Fn.eval_sub, Fn.eval_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, wlen_wordnum, fsub_nat, atP_nat, hd, sliceP_nat,
    List.drop_zero, Nat.sub_zero, stripSuffix_eq]
  by_cases h : u.length ≤ w.length <;>
    by_cases e : w.drop (w.length - u.length) = u <;> simp [h, e, optB]

/-! ## Lines and stacks -/

/-- Add one byte to the line stack while reading text from its end. -/
def lineStep : Fn 2 :=
  let s : Fn 2 := .sub (.var 0) .one
  ifEq (.var 1) newline.toNat (pushP .one (.var 0))
    (pushP (.cat (.add c256 (.var 1)) (.fst s)) (.snd s))

/-- **The lines** (input `a`): the stack of the pieces of the word at its line feeds. -/
def linesP : Fn 1 := .call₂ (foldWordRP lineStep) (.var 0) (pushP .one .zero)

private theorem linesFold_nat (w : Bytes) :
    w.foldr (fun b a => lineStep.eval ![a, b.toNat]) (encL [1]) =
      encL ((splitOn newline w).map wordnum) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.foldr_cons, ih, splitOn]
    have hb : c.toNat = newline.toNat ↔ c = newline := UInt8.toNat_inj
    by_cases h : c = newline
    · simp [lineStep, eval_ifEq_nat, h, pushP, encL, wordnum]
    · obtain ⟨r, rs, he⟩ := List.exists_cons_of_ne_nil (splitOn_ne_nil newline w)
      have hc : 256 + c.toNat = wordnum [c] := by simp [wordnum]
      simp [lineStep, eval_ifEq_nat, hb, h, pushP, encL, he, hc,
        wcat_nat, InstProg.catCode_wordnum]

theorem linesP_nat (w : Bytes) :
    linesP.eval ![wordnum w] = encL ((splitOn newline w).map wordnum) := by
  simpa [linesP, pushP, encL, foldWordRP_nat] using linesFold_nat w

/-- Count nonzero tails of a stack up to the given recursion bound. -/
def lenLG : Fn 2 :=
  .prec .zero (.add (.var 0) (.ite (.call₂ dropP (.var 1) (.var 2)) .one .zero))

/-- **The length of a stack** (input `S`). -/
def lenLP : Fn 1 := .call₂ lenLG (.var 0) (.var 0)

private theorem lenLG_nat (l : List ℕ) : ∀ j, lenLG.eval ![j, encL l] = min j l.length
  | 0 => by simp [lenLG]
  | j + 1 => by
    have e : lenLG.eval ![j + 1, encL l] =
        lenLG.eval ![j, encL l] + if l.drop j = [] then 0 else 1 := by
      simp [lenLG, dropP_all, encL_eq_zero]
    rw [e, lenLG_nat l j]
    simp only [List.drop_eq_nil_iff]
    split <;> omega

theorem lenLP_nat (l : List ℕ) : lenLP.eval ![encL l] = l.length := by
  have h : l.length ≤ encL l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have hl := (fle_nat _ _).1 (pi₂_le_self (pair a (encL l)))
      simp only [pi₂_pair] at hl
      simp only [List.length_cons, encL]
      omega
  simp [lenLP, lenLG_nat, Nat.min_eq_right h]

/-! ## Text and identifiers -/

/-- A scan state, with zero reserved for an invalid prefix. -/
def utf8State {n : ℕ} (k lo hi : Fn n) : Fn n := .add (.pr k (.pr lo hi)) .one

/-- The UTF-8 scanner state at a character boundary. -/
def utf8Init {n : ℕ} : Fn n := utf8State .zero (.num 128) (.num 191)

/-- Process one byte from the current UTF-8 scanner state. -/
def utf8Step : Fn 2 :=
  let b : Fn 2 := .var 1
  let s : Fn 2 := .sub (.var 0) .one
  let k : Fn 2 := .fst s
  let lo : Fn 2 := .fst (.snd s)
  let hi : Fn 2 := .snd (.snd s)
  .ite (.var 0)
    (.ite k
      (.ite (rangeP lo hi b) (utf8State (.sub k .one) (.num 128) (.num 191)) .zero)
      (ifEq b 0 .zero
        (.ite (ltP b (.num 128)) utf8Init
          (.ite (rangeP (.num 194) (.num 223) b) (utf8State .one (.num 128) (.num 191))
            (.ite (rangeP (.num 224) (.num 239) b)
              (utf8State (.num 2) (ifEq b 224 (.num 160) (.num 128))
                (ifEq b 237 (.num 159) (.num 191)))
              (.ite (rangeP (.num 240) (.num 244) b)
                (utf8State (.num 3) (ifEq b 240 (.num 144) (.num 128))
                  (ifEq b 244 (.num 143) (.num 191))) .zero))))))
    .zero

private noncomputable def utf8Code : Option (ℕ × ℕ × ℕ) → ℕ
  | none => 0
  | some (k, lo, hi) => pair k (pair lo hi) + 1

private def utf8Next (s : Option (ℕ × ℕ × ℕ)) (b : UInt8) : Option (ℕ × ℕ × ℕ) :=
  match s with
  | none => none
  | some (0, _, _) =>
    if b.toNat = 0 then none else if b.toNat < 128 then some (0, 128, 191) else utf8Lead b
  | some (k + 1, lo, hi) =>
    if lo ≤ b.toNat ∧ b.toNat ≤ hi then some (k, 128, 191) else none

private theorem utf8Code_ite (p : Prop) [Decidable p] (x y : Option (ℕ × ℕ × ℕ)) :
    utf8Code (if p then x else y) = if p then utf8Code x else utf8Code y := by
  split <;> rfl

private theorem test_ite (p : Prop) [Decidable p] (x y : ℕ) :
    (if b2n (decide p) = 0 then y else x) = if p then x else y := by
  by_cases h : p <;> simp [h]

private theorem utf8Step_nat (s : Option (ℕ × ℕ × ℕ)) (b : UInt8) :
    utf8Step.eval ![utf8Code s, b.toNat] = utf8Code (utf8Next s b) := by
  rcases s with _ | ⟨k, lo, hi⟩
  · simp [utf8Step, utf8Code, utf8Next]
  cases k with
  | zero =>
    simp only [utf8Step, utf8Next, utf8Code_ite, utf8Init, utf8State, Fn.eval_ite, Fn.eval_var,
      Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_fst, Fn.eval_pr, Fn.eval_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, InstProg.eval_num_nat, fsub_nat,
      Nat.add_one_ne_zero, Nat.add_sub_cancel, pi₁_pair, eval_ifEq_nat, eval_ltP_nat,
      rangeP_nat, test_ite, ↓reduceIte, utf8Lead, utf8Code.eq_1, utf8Code.eq_2]
    by_cases h : b.toNat < 128 <;> simp [h]
  | succ k =>
    by_cases hlo : lo ≤ b.toNat <;> by_cases hhi : b.toNat ≤ hi <;>
      simp [utf8Step, utf8Next, utf8Code, utf8State, rangeP_nat, hlo, hhi]

private theorem utf8Fold_nat (w : Bytes) (s : Option (ℕ × ℕ × ℕ)) :
    w.foldl (fun a b => utf8Step.eval ![a, b.toNat]) (utf8Code s) =
      utf8Code (w.foldl utf8Next s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => simp only [List.foldl_cons, utf8Step_nat, ih]

private def utf8Accept : Option (ℕ × ℕ × ℕ) → Bool
  | some (0, _, _) => true
  | _ => false

private theorem utf8Accept_fold (w : Bytes) (s : Option (ℕ × ℕ × ℕ)) :
    utf8Accept (w.foldl utf8Next s) =
      match s with
      | none => false
      | some (k, lo, hi) => validAux k lo hi w := by
  induction w generalizing s with
  | nil =>
    rcases s with _ | ⟨k, lo, hi⟩
    · rfl
    cases k <;> rfl
  | cons b w ih =>
    simp only [List.foldl_cons, ih]
    rcases s with _ | ⟨k, lo, hi⟩
    · rfl
    cases k with
    | zero =>
      simp only [utf8Next, validAux]
      split_ifs <;> try rfl
      cases utf8Lead b <;> rfl
    | succ k =>
      simp only [utf8Next, validAux]
      split_ifs <;> rfl

/-- **`validtext`** (input `a`): well-formed UTF-8 without a NUL byte. -/
def validtextP : Fn 1 :=
  let s : Fn 1 := .call₂ (foldWordLP utf8Step) (.var 0) utf8Init
  .ite s (ifEq (.fst (.sub s .one)) 0 .one .zero) .zero

theorem validtextP_nat (w : Bytes) : validtextP.eval ![wordnum w] = b2n (validtext w) := by
  have h : (utf8Init : Fn 1).eval ![wordnum w] = utf8Code (some (0, 128, 191)) := by
    simp [utf8Init, utf8State, utf8Code]
  have he := utf8Accept_fold w (some (0, 128, 191))
  simp only [validtextP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero, h,
    foldWordLP_nat, utf8Fold_nat, eval_ifEq_nat, Fn.eval_fst, Fn.eval_sub, Fn.eval_one,
    Fn.eval_zero, fsub_nat]
  rw [show validtext w = _ from he.symm]
  rcases w.foldl utf8Next (some (0, 128, 191)) with _ | ⟨k, lo, hi⟩
  · rfl
  cases k <;> simp [utf8Code, utf8Accept]

/-- **`identPrefix`** (input `a`): the code of the identifier at the head of the word. -/
def identPrefixP : Fn 1 :=
  .ite (.mul (.len (.var 0)) (.call₁ alphaC (byteAt (.var 0) .zero)))
    (.call₃ sliceP (.var 0) .zero (.call₂ (scanP identCharC) (.var 0) .zero)) .one

theorem identPrefixP_nat (w : Bytes) :
    identPrefixP.eval ![wordnum w] = wordnum (identPrefix w) := by
  rcases w with _ | ⟨b, w⟩
  · have h : TrialC.wlen (wordnum []) = 0 := wlen_wordnum []
    simp only [identPrefixP, Fn.eval_ite, Fn.eval_mul, Fn.eval_len, Fn.eval_var,
      Matrix.cons_val_zero, h, zero_mul, ↓reduceIte, Fn.eval_one]
    rfl
  have hb := byteP_nat (b :: w) (p := 0) (by simp)
  simp only [identPrefixP, Fn.eval_ite, Fn.eval_mul, Fn.eval_len, Fn.eval_var, Fn.eval_call₁,
    Fn.eval_zero, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_one, Matrix.cons_val_zero,
    byteAt, hb, List.getElem_cons_zero, alphaC_nat, wlen_wordnum, List.length_cons,
    Nat.succ_ne_zero, mul_eq_zero, false_or, sliceP_nat, List.drop_zero, Nat.sub_zero,
    scanP_nat identCharC_nat, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add,
    take_length_takeWhile, identPrefix]
  cases ha : isAlpha b <;> simp [ha, isIdentChar, wordnum]

/-- **`ident`** (input `a`). -/
def identP : Fn 1 :=
  .ite (.len (.var 0)) (ifEq₂ (.call₁ identPrefixP (.var 0)) (.var 0) .one .zero) .zero

theorem identP_nat (w : Bytes) : identP.eval ![wordnum w] = b2n (ident w) := by
  rcases w with _ | ⟨b, w⟩
  · simp [identP, wlen_wordnum, ident]
  have ht : w.takeWhile isIdentChar = w ↔ w.all isIdentChar = true := by
    constructor
    · intro h
      rw [← h]
      exact List.all_takeWhile
    · intro h
      simpa using List.takeWhile_append_of_pos (l₂ := [])
        (fun x hx => List.all_eq_true.1 h x hx)
  cases ha : isAlpha b <;>
    simp [identP, wlen_wordnum, eval_ifEq₂_nat, identPrefixP_nat, wordnum_injective.eq_iff,
      ident, identPrefix, ha, ht, b2n]

/-- **The reserved words** (input `a`): `1` if the word is one of `reserved`, else `0`. -/
def reservedP : Fn 1 := wordInP (.var 0) reserved

theorem reservedP_nat (w : Bytes) :
    reservedP.eval ![wordnum w] = b2n (decide (w ∈ reserved)) :=
  wordInP_nat _ _ _ _ rfl

end CDEBot.Arith.TextProg
