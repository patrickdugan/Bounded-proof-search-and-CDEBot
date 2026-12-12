import CDEBot.Meta
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction

/-!
# Byte strings

A source is a finite byte string (Definition 1). This file fixes the byte-level vocabulary that the
printers and parsers of the guest language (Appendix D) share with the reference implementation
(Appendix H, `definitions.py`):

* the literal `b!"..."` for the UTF-8 bytes of a string;
* prefix and suffix stripping, and splitting at a byte (`split` in `definitions.py`);
* canonical decimal printing `δ` (`decimal`, Python `digitname(n, 10)`) and its reader
  (`readCanonical`, which accepts exactly the outputs of `δ`);
* identifiers and the reserved words (`ident`, `validid`);
* the UTF-8 test (`validtext`);
* the sentinel byte code `[c]` of Appendix B (`wordnum`) and its partial inverse (`decodeWord`).
-/

namespace CDEBot

/-- A finite byte string. -/
abbrev Bytes := List UInt8

open Lean in
/-- The list literal of the given bytes. -/
def bytesTerm (bs : List UInt8) : MacroM (TSyntax `term) := do
  let nil ← `(([] : List UInt8))
  bs.foldrM (init := nil) fun b acc =>
    `(($(Syntax.mkNumLit (toString b.toNat)) : UInt8) :: $acc)

/-- `b!"text"` is the list of the UTF-8 bytes of `text`, written out as a list literal so that
the kernel can compute with it. -/
syntax:max "b!" str : term

macro_rules
  | `(b! $s:str) => bytesTerm s.getString.toUTF8.toList

namespace Bytes

/-! ## Prefixes and suffixes -/

/-- `stripPrefix pre w` removes the prefix `pre` from `w`, failing if `w` does not start with it. -/
def stripPrefix : Bytes → Bytes → Option Bytes
  | [], w => some w
  | _ :: _, [] => none
  | a :: pre, c :: w => if a = c then stripPrefix pre w else none

@[simp] theorem stripPrefix_append (pre w : Bytes) : stripPrefix pre (pre ++ w) = some w := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp [stripPrefix, ih]

theorem eq_of_stripPrefix {pre w r : Bytes} (h : stripPrefix pre w = some r) : w = pre ++ r := by
  induction pre generalizing w with
  | nil => simp only [stripPrefix, Option.some.injEq] at h; simp [h]
  | cons a pre ih =>
    cases w with
    | nil => simp [stripPrefix] at h
    | cons c w =>
      simp only [stripPrefix] at h
      split at h
      · subst_vars; simp [ih h]
      · simp at h

theorem stripPrefix_eq_some_iff {pre w r : Bytes} : stripPrefix pre w = some r ↔ w = pre ++ r :=
  ⟨eq_of_stripPrefix, fun h => h ▸ stripPrefix_append pre r⟩

/-- `stripSuffix suf w` removes the suffix `suf` from `w`, failing if `w` does not end with it. -/
def stripSuffix (suf w : Bytes) : Option Bytes :=
  (stripPrefix suf.reverse w.reverse).map List.reverse

@[simp] theorem stripSuffix_append (suf w : Bytes) : stripSuffix suf (w ++ suf) = some w := by
  simp [stripSuffix]

theorem eq_of_stripSuffix {suf w r : Bytes} (h : stripSuffix suf w = some r) : w = r ++ suf := by
  simp only [stripSuffix, Option.map_eq_some_iff] at h
  obtain ⟨r', h, rfl⟩ := h
  have := congrArg List.reverse (eq_of_stripPrefix h)
  simpa using this

/-- Whether `w` starts with `pre` (Python `prefix(w, 0, pre)`). -/
def startsWith (w pre : Bytes) : Bool := (stripPrefix pre w).isSome

@[simp] theorem startsWith_append (pre w : Bytes) : startsWith (pre ++ w) pre = true := by
  simp [startsWith]

theorem startsWith_iff {w pre : Bytes} : startsWith w pre = true ↔ ∃ r, w = pre ++ r := by
  simp only [startsWith, Option.isSome_iff_exists, stripPrefix_eq_some_iff]

/-! ## Lines -/

/-- The line feed byte. -/
def newline : UInt8 := 10

/-- `splitOn c w` cuts `w` at every occurrence of `c`; the pieces never contain `c` and there is one
more piece than there are occurrences (Python `bytes.split`, `split` in `definitions.py`). -/
def splitOn (c : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | x :: w =>
    if x = c then [] :: splitOn c w
    else
      match splitOn c w with
      | r :: rs => (x :: r) :: rs
      | [] => [[x]]

theorem splitOn_ne_nil (c : UInt8) (w : Bytes) : splitOn c w ≠ [] := by
  cases w with
  | nil => simp [splitOn]
  | cons x w =>
    simp only [splitOn]
    split
    · simp
    · split <;> simp

theorem splitOn_append_cons {c : UInt8} {l : Bytes} (hc : c ∉ l) (w : Bytes) :
    splitOn c (l ++ c :: w) = l :: splitOn c w := by
  induction l with
  | nil => simp [splitOn]
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at hc
    simp only [List.cons_append, splitOn, Ne.symm hc.1, ↓reduceIte, ih hc.2]

/-- Each line followed by a line feed, concatenated. -/
def unlines (ls : List Bytes) : Bytes := (ls.map (· ++ [newline])).flatten

@[simp] theorem unlines_nil : unlines [] = [] := rfl

@[simp] theorem unlines_cons (l : Bytes) (ls : List Bytes) :
    unlines (l :: ls) = l ++ newline :: unlines ls := by
  simp [unlines]

@[simp] theorem unlines_append (ls ls' : List Bytes) :
    unlines (ls ++ ls') = unlines ls ++ unlines ls' := by
  simp [unlines]

theorem splitOn_unlines {ls : List Bytes} (h : ∀ l ∈ ls, newline ∉ l) :
    splitOn newline (unlines ls) = ls ++ [[]] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.forall_mem_cons] at h
    rw [unlines_cons, splitOn_append_cons h.1, ih h.2, List.cons_append]

/-- Join pieces with the separator `c`, the inverse of `splitOn c`. -/
def joinWith (c : UInt8) : List Bytes → Bytes
  | [] => []
  | [l] => l
  | l :: l' :: ls => l ++ c :: joinWith c (l' :: ls)

theorem joinWith_splitOn (c : UInt8) (w : Bytes) : joinWith c (splitOn c w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [splitOn]
    split
    · subst_vars
      rcases h : splitOn x w with _ | ⟨r, rs⟩
      · exact absurd h (splitOn_ne_nil _ _)
      · rw [h] at ih; simp [joinWith, ih]
    · rcases h : splitOn c w with _ | ⟨r, _ | ⟨r', rs⟩⟩
      · exact absurd h (splitOn_ne_nil _ _)
      · rw [h] at ih
        simp only [joinWith, List.cons.injEq] at ih ⊢
        exact ⟨trivial, ih⟩
      · rw [h] at ih; simp only [joinWith] at ih ⊢; rw [← ih]; rfl

theorem joinWith_append_nil (ls : List Bytes) :
    joinWith newline (ls ++ [[]]) = unlines ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases ls with
    | nil => simp [joinWith, unlines]
    | cons l' ls =>
      simp only [List.cons_append] at ih ⊢
      simp only [joinWith]; rw [ih]; simp

theorem eq_unlines_of_splitOn {w : Bytes} {ls : List Bytes}
    (h : splitOn newline w = ls ++ [[]]) : w = unlines ls := by
  rw [← joinWith_splitOn newline w, h, joinWith_append_nil]

theorem not_mem_of_mem_splitOn {c : UInt8} {w l : Bytes} (hl : l ∈ splitOn c w) : c ∉ l := by
  induction w generalizing l with
  | nil => simp [splitOn] at hl; simp [hl]
  | cons x w ih =>
    simp only [splitOn] at hl
    split at hl
    · simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp
      · exact ih hl
    · rename_i hx
      rcases h : splitOn c w with _ | ⟨r, rs⟩
      · exact absurd h (splitOn_ne_nil _ _)
      · rw [h] at hl ih
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm hx, ih (by simp)⟩
        · exact ih (by simp [hl])

/-! ## Canonical decimals -/

/-- The ASCII byte of a decimal digit. -/
def digitByte (d : ℕ) : UInt8 := UInt8.ofNat (48 + d)

/-- ASCII `0` to `9`. -/
def isDigit (c : UInt8) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- The value of an ASCII digit. -/
def digitVal (c : UInt8) : ℕ := c.toNat - 48

theorem toNat_digitByte {d : ℕ} (h : d < 10) : (digitByte d).toNat = 48 + d := by
  simp only [digitByte, UInt8.toNat_ofNat']
  omega

theorem isDigit_digitByte {d : ℕ} (h : d < 10) : isDigit (digitByte d) = true := by
  simp only [isDigit, toNat_digitByte h, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem digitVal_digitByte {d : ℕ} (h : d < 10) : digitVal (digitByte d) = d := by
  simp only [digitVal, toNat_digitByte h]
  omega

/-- Canonical decimal printing `δ` (Python `digitname(n, 10)`): no leading zero, and `0` prints as
the single digit `0`. -/
def decimal (n : ℕ) : Bytes :=
  if n < 10 then [digitByte n] else decimal (n / 10) ++ [digitByte (n % 10)]
termination_by n
decreasing_by omega

/-- Decimal evaluation `ν` of a digit string, by `v ↦ 10 v + d` on successive digits. -/
def evalDigits (w : Bytes) : ℕ := w.foldl (fun n c => 10 * n + digitVal c) 0

/-- Python `decimal`: the value of a nonempty string of ASCII digits. -/
def readDecimal (w : Bytes) : Option ℕ :=
  if w ≠ [] ∧ w.all isDigit then some (evalDigits w) else none

/-- The value of a canonical decimal: a digit string that `δ` prints. -/
def readCanonical (w : Bytes) : Option ℕ :=
  match readDecimal w with
  | some n => if decimal n = w then some n else none
  | none => none

theorem decimal_zero : decimal 0 = [48] := by rw [decimal]; rfl

theorem decimal_ne_nil (n : ℕ) : decimal n ≠ [] := by
  rw [decimal]; split <;> simp

theorem isDigit_of_mem_decimal {n : ℕ} {c : UInt8} (h : c ∈ decimal n) : isDigit c = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [decimal] at h
    split at h
    · simp only [List.mem_singleton] at h; subst h; exact isDigit_digitByte (by omega)
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact ih _ (by omega) h
      · exact isDigit_digitByte (Nat.mod_lt _ (by omega))

theorem not_mem_decimal {n : ℕ} {c : UInt8} (h : isDigit c = false) : c ∉ decimal n := by
  intro hc; simp [isDigit_of_mem_decimal hc] at h

theorem evalDigits_append_singleton (w : Bytes) (c : UInt8) :
    evalDigits (w ++ [c]) = 10 * evalDigits w + digitVal c := by
  simp [evalDigits, List.foldl_append]

@[simp] theorem evalDigits_decimal (n : ℕ) : evalDigits (decimal n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [decimal]
    split
    · simp [evalDigits, digitVal_digitByte (by omega : n < 10)]
    · rw [evalDigits_append_singleton, ih _ (by omega),
        digitVal_digitByte (Nat.mod_lt _ (by omega))]
      omega

@[simp] theorem readDecimal_decimal (n : ℕ) : readDecimal (decimal n) = some n := by
  have hall : (decimal n).all isDigit = true := List.all_eq_true.2 fun _ => isDigit_of_mem_decimal
  simp [readDecimal, decimal_ne_nil, hall]

@[simp] theorem readCanonical_decimal (n : ℕ) : readCanonical (decimal n) = some n := by
  have hall : (decimal n).all isDigit = true := List.all_eq_true.2 fun _ => isDigit_of_mem_decimal
  simp [readCanonical, readDecimal, decimal_ne_nil, hall]

theorem decimal_of_readCanonical {w : Bytes} {n : ℕ} (h : readCanonical w = some n) :
    decimal n = w := by
  unfold readCanonical at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; assumption
    · simp at h
  · simp at h

theorem readCanonical_eq_some_iff {w : Bytes} {n : ℕ} : readCanonical w = some n ↔ decimal n = w :=
  ⟨decimal_of_readCanonical, fun h => h ▸ readCanonical_decimal n⟩

theorem decimal_injective : Function.Injective decimal := fun m n h => by
  simpa using congrArg evalDigits h

theorem take_length_takeWhile (p : UInt8 → Bool) (l : Bytes) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => rfl
  | cons c l ih => by_cases h : p c <;> simp [h, ih]

/-- The digit string at the head of `w` is exactly `δ(n)` when `δ(n)` is followed by a non-digit. -/
theorem takeWhile_decimal_append {n : ℕ} {c : UInt8} {w : Bytes} (p : UInt8 → Bool)
    (hp : ∀ x, isDigit x = true → p x = true) (hc : p c = false) :
    (decimal n ++ c :: w).takeWhile p = decimal n := by
  rw [List.takeWhile_append_of_pos (fun x hx => hp x (isDigit_of_mem_decimal hx))]
  simp [hc]

/-! ## Identifiers -/

/-- ASCII letters and the underscore. -/
def isAlpha (c : UInt8) : Bool :=
  (65 ≤ c.toNat && c.toNat ≤ 90) || (97 ≤ c.toNat && c.toNat ≤ 122) || c.toNat == 95

/-- Bytes that may continue an identifier. -/
def isIdentChar (c : UInt8) : Bool := isAlpha c || isDigit c

/-- The identifier at the head of `w`, possibly empty (`identend` in `definitions.py`). -/
def identPrefix : Bytes → Bytes
  | [] => []
  | c :: w => if isAlpha c then c :: w.takeWhile isIdentChar else []

/-- An ASCII identifier: a letter or underscore, then letters, digits and underscores. -/
def ident : Bytes → Bool
  | [] => false
  | c :: w => isAlpha c && w.all isIdentChar

/-- The reserved words of `validid` in `definitions.py`: Python's keywords and the guest's names
`opp`, `opp_source` and `proof_search`. -/
def reserved : List Bytes :=
  splitOn 32 b!"False None True and as assert async await break class continue def del elif \
    else except finally for from global if import in is lambda nonlocal not or pass raise return \
    try while with yield opp opp_source proof_search"

/-- An identifier usable as a program name: not reserved and not a menu label. -/
def validid (w : Bytes) (menu : List Bytes) : Bool :=
  ident w && !decide (w ∈ reserved) && !decide (w ∈ menu)

theorem isIdentChar_of_isAlpha {c : UInt8} (h : isAlpha c = true) : isIdentChar c = true := by
  simp [isIdentChar, h]

theorem identPrefix_append {w r : Bytes} (hw : ident w = true)
    (hr : ∀ c ∈ r.head?, isIdentChar c = false) : identPrefix (w ++ r) = w := by
  cases w with
  | nil => simp [ident] at hw
  | cons c w =>
    simp only [ident, Bool.and_eq_true] at hw
    simp only [List.cons_append, identPrefix, hw.1, ↓reduceIte, List.cons.injEq, true_and]
    rw [List.takeWhile_append_of_pos (fun x hx => List.all_eq_true.1 hw.2 x hx)]
    cases r with
    | nil => simp
    | cons x r => simp [hr x (by simp)]

theorem ne_nil_of_ident {w : Bytes} (h : ident w = true) : w ≠ [] := by
  rintro rfl; simp [ident] at h

theorem isIdentChar_of_mem_ident {w : Bytes} (h : ident w = true) {c : UInt8} (hc : c ∈ w) :
    isIdentChar c = true := by
  cases w with
  | nil => simp at hc
  | cons x w =>
    simp only [ident, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact isIdentChar_of_isAlpha h.1
    · exact List.all_eq_true.1 h.2 c hc

/-- Identifier bytes are printable ASCII. -/
theorem toNat_of_isIdentChar {c : UInt8} (h : isIdentChar c = true) :
    48 ≤ c.toNat ∧ c.toNat ≤ 122 := by
  simp only [isIdentChar, isAlpha, isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  omega

/-! ## UTF-8 -/

/-- The lead byte of a multibyte UTF-8 sequence: the number of continuation bytes and the range of
the first one. -/
def utf8Lead (c : UInt8) : Option (ℕ × ℕ × ℕ) :=
  let n := c.toNat
  if 194 ≤ n ∧ n ≤ 223 then some (1, 128, 191)
  else if 224 ≤ n ∧ n ≤ 239 then
    some (2, if n = 224 then 160 else 128, if n = 237 then 159 else 191)
  else if 240 ≤ n ∧ n ≤ 244 then
    some (3, if n = 240 then 144 else 128, if n = 244 then 143 else 191)
  else none

/-- The UTF-8 scanner with `k` continuation bytes still expected, the next in `[lo, hi]`. -/
def validAux : ℕ → ℕ → ℕ → Bytes → Bool
  | 0, _, _, [] => true
  | _ + 1, _, _, [] => false
  | 0, _, _, c :: w =>
    if c.toNat = 0 then false
    else if c.toNat < 128 then validAux 0 128 191 w
    else
      match utf8Lead c with
      | some (k, lo, hi) => validAux k lo hi w
      | none => false
  | k + 1, lo, hi, c :: w =>
    if lo ≤ c.toNat ∧ c.toNat ≤ hi then validAux k 128 191 w else false

/-- Well-formed UTF-8 without a NUL byte (`validtext` in `definitions.py`). -/
def validtext (w : Bytes) : Bool := validAux 0 128 191 w

theorem validtext_of_ascii {w : Bytes} (h : ∀ c ∈ w, 0 < c.toNat ∧ c.toNat < 128) :
    validtext w = true := by
  unfold validtext
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [validAux, show c.toNat ≠ 0 by omega, ↓reduceIte, h.1.2, ↓reduceIte]
    exact ih h.2

/-! ## The sentinel byte code -/

/-- The sentinel byte code `[w]` of Appendix B: a bit `1` followed by the eight bits of each byte,
that is, the base-256 number with digits `1, w₀, w₁, …` (Python `wordnum`). -/
def wordnum (w : Bytes) : ℕ := w.foldl (fun n c => 256 * n + c.toNat) 1

/-- The inverse of `wordnum` on its image. -/
def decodeWord (n : ℕ) : Option Bytes :=
  if n = 1 then some []
  else if n < 256 then none
  else (decodeWord (n / 256)).map (· ++ [UInt8.ofNat (n % 256)])
termination_by n
decreasing_by omega

/-- Python `numword`: the bytes coded by `n`, or the empty string if `n` is not a code. -/
def numword (n : ℕ) : Bytes := (decodeWord n).getD []

/-- Python `validword`: whether `n` is a sentinel byte code. -/
def validword (n : ℕ) : Bool := (decodeWord n).isSome

theorem wordnum_append_singleton (w : Bytes) (c : UInt8) :
    wordnum (w ++ [c]) = 256 * wordnum w + c.toNat := by
  simp [wordnum, List.foldl_append]

theorem one_le_wordnum (w : Bytes) : 1 ≤ wordnum w := by
  induction w using List.reverseRecOn with
  | nil => simp [wordnum]
  | append_singleton w c ih => rw [wordnum_append_singleton]; omega

@[simp] theorem decodeWord_wordnum (w : Bytes) : decodeWord (wordnum w) = some w := by
  induction w using List.reverseRecOn with
  | nil => simp [wordnum, decodeWord]
  | append_singleton w c ih =>
    have h1 := one_le_wordnum w
    have hc := UInt8.toNat_lt c
    rw [wordnum_append_singleton, decodeWord]
    have hdiv : (256 * wordnum w + c.toNat) / 256 = wordnum w := by omega
    have hmod : (256 * wordnum w + c.toNat) % 256 = c.toNat := by omega
    simp only [show 256 * wordnum w + c.toNat ≠ 1 by omega,
      show ¬ 256 * wordnum w + c.toNat < 256 by omega, ↓reduceIte, hdiv, hmod, ih,
      Option.map_some, UInt8.ofNat_toNat]

theorem wordnum_injective : Function.Injective wordnum := fun v w h => by
  simpa using congrArg decodeWord h

@[simp] theorem numword_wordnum (w : Bytes) : numword (wordnum w) = w := by
  simp [numword]

@[simp] theorem validword_wordnum (w : Bytes) : validword (wordnum w) = true := by
  simp [validword]

theorem wordnum_decodeWord {n : ℕ} {w : Bytes} (h : decodeWord n = some w) : wordnum w = n := by
  induction n using Nat.strongRecOn generalizing w with
  | _ n ih =>
    rw [decodeWord] at h
    split at h
    · simp only [Option.some.injEq] at h; subst_vars; rfl
    · split at h
      · simp at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨w', hw', rfl⟩ := h
        rw [wordnum_append_singleton, ih _ (by omega) hw', UInt8.toNat_ofNat']
        omega

end Bytes

end CDEBot
