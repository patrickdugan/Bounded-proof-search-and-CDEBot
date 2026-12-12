import CDEBot.Statements.Bytes

/-!
# Surface terms (Appendix B; the fragment needed in M3)

The ground term signature of Appendix B extends arithmetic (`0`, `S`, `+`, `·`) by word
concatenation, decimal printing, word length, integer quotient, formula self-substitution `d`,
numeral instantiation `inst`, and the source readers `β` and `good`. Words are represented by their
sentinel codes. The thirteen term tags are `0` to `c` in the wire encoding (`tags` and `encode` in
`definitions.py`); a variable is `0`, its index in binary, and `.`.

This file fixes the term syntax, its wire encoding, the binary Horner numerals `num` and the values
of the word fragment (`evalWord`, as `teval` in `definitions.py` on that fragment). Formulas, the
remaining operations and the full wire format are in `Formula.lean` and later files (M4).

Besides the thirteen constructors, a term may be a template argument `param j` (`?j.` on the
wire, node `(30, j)` in `definitions.py`). It only occurs inside the body of a payload
declaration and is replaced when the declaration is used.
-/

namespace CDEBot.Surface

open Bytes

/-- Surface terms, with constructors in tag order `0, …, c`. -/
inductive Term where
  | var (i : ℕ)
  | zero
  | succ (t : Term)
  | add (t u : Term)
  | mul (t u : Term)
  /-- Word concatenation on sentinel codes. -/
  | cat (t u : Term)
  /-- Decimal printing `digits₁₀`. -/
  | dec (t : Term)
  /-- Word length. -/
  | len (t : Term)
  /-- Integer quotient, zero at divisor zero. -/
  | quot (t u : Term)
  /-- Formula self-substitution `d`. -/
  | d (t : Term)
  /-- Numeral instantiation. -/
  | inst (t u : Term)
  /-- The budget reader `β`. -/
  | beta (t : Term)
  /-- The recognizer `good`. -/
  | good (t u v w : Term)
  /-- Argument `j` of a payload declaration (not a wire tag: printed `?j.`). -/
  | param (j : ℕ)
  deriving DecidableEq, Repr, Hashable

namespace Term

/-- The binary digits of `n` as ASCII, `0` for zero (`digitname(n, 2)`). -/
def binary (n : ℕ) : Bytes :=
  if n < 2 then [UInt8.ofNat (48 + n)] else binary (n / 2) ++ [UInt8.ofNat (48 + n % 2)]
termination_by n
decreasing_by omega

/-- The wire encoding of a term (`encode` in `definitions.py`, on terms). -/
def encode : Term → Bytes
  | var i => b!"0" ++ (binary i ++ b!".")
  | zero => b!"1"
  | succ t => b!"2" ++ t.encode
  | add t u => b!"3" ++ (t.encode ++ u.encode)
  | mul t u => b!"4" ++ (t.encode ++ u.encode)
  | cat t u => b!"5" ++ (t.encode ++ u.encode)
  | dec t => b!"6" ++ t.encode
  | len t => b!"7" ++ t.encode
  | quot t u => b!"8" ++ (t.encode ++ u.encode)
  | d t => b!"9" ++ t.encode
  | inst t u => b!"a" ++ (t.encode ++ u.encode)
  | beta t => b!"b" ++ t.encode
  | good t u v w => b!"c" ++ (t.encode ++ (u.encode ++ (v.encode ++ w.encode)))
  | param j => b!"?" ++ (binary j ++ b!".")

/-- The numeral `SS0`. -/
def two : Term := succ (succ zero)

/-- The binary Horner numeral of `n`: `0`, and `t ↦ (SS0 · t) + d` for each bit `d` from the most
significant one (`num` in `definitions.py`). -/
def num (n : ℕ) : Term :=
  if n = 0 then zero else add (mul two (num (n / 2))) (if n % 2 = 1 then succ zero else zero)
termination_by n
decreasing_by omega

/-- The value of a term of the arithmetic and word fragment (`0, S, +, ·`, concatenation, decimal
printing, length, quotient), as `teval` in `definitions.py`; `none` outside the fragment. Word
operations return zero on invalid codes. -/
def evalWord : Term → Option ℕ
  | zero => some 0
  | succ t => t.evalWord.map (· + 1)
  | add t u => do pure ((← t.evalWord) + (← u.evalWord))
  | mul t u => do pure ((← t.evalWord) * (← u.evalWord))
  | cat t u => do
    let a ← t.evalWord
    let b ← u.evalWord
    pure (match decodeWord a, decodeWord b with
      | some v, some w => wordnum (v ++ w)
      | _, _ => 0)
  | dec t => t.evalWord.map fun a => wordnum (decimal a)
  | len t => t.evalWord.map fun a => (numword a).length
  | quot t u => do pure ((← t.evalWord) / (← u.evalWord))
  | _ => none

@[simp] theorem evalWord_num (n : ℕ) : (num n).evalWord = some n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [num]
    split
    · simp_all [evalWord]
    · have h := ih (n / 2) (by omega)
      split <;> simp [evalWord, two, h] <;> omega

theorem evalWord_cat_wordnum {t u : Term} {v w : Bytes} (ht : t.evalWord = some (wordnum v))
    (hu : u.evalWord = some (wordnum w)) : (cat t u).evalWord = some (wordnum (v ++ w)) := by
  simp [evalWord, ht, hu]

end Term

end CDEBot.Surface
