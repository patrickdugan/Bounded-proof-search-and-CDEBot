import CDEBot.Statements.Surface.Reader
import CDEBot.Statements.Guest.Recognizer

/-!
# Values of surface terms and truth of surface formulas (Appendix B, M4)

The eight ground symbols denote total functions on sentinel codes: concatenation, decimal printing
and length (zero on invalid word codes), integer quotient (zero at divisor zero), the
self-substitution `d(u) = inst(u, u)`, numeral instantiation `inst(u, k)` (the code of `φ(k̄)` for
the formula `φ` coded by `u`, else zero), and the source readers `β` and `good` of Section 9.1.

`Term.value ρ` evaluates a term at an assignment `ρ` of numbers to de Bruijn indices, and
`Formula.Holds ρ` is truth in the standard model under the intended reading of the ground symbols.
Ground evaluation `teval` is the value of a closed term (`teval` in `definitions.py`).
-/

namespace CDEBot.Surface

open Bytes

/-- `inst(u, k)` (`instcode`): the code of `φ(k̄)` for the formula `φ` coded by `u`, else `0`. -/
def instcode (code k : ℕ) : ℕ :=
  match decodeWord code with
  | some w =>
    match readFormulaAll w with
    | some f => wordnum (f.instantiate (Term.num k)).encode
    | none => 0
  | none => 0

/-- Concatenation on sentinel codes, zero on an invalid code (`ground_cat`). -/
def catCode (a b : ℕ) : ℕ :=
  match decodeWord a, decodeWord b with
  | some v, some w => wordnum (v ++ w)
  | _, _ => 0

/-- An assignment extended by a value for a new innermost binder. -/
def Env.cons (n : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ := fun i => if i = 0 then n else ρ (i - 1)

namespace Term

/-- The value of a term at the assignment `ρ`; a template argument has value `0`. -/
def value (ρ : ℕ → ℕ) : Term → ℕ
  | var i => ρ i
  | zero => 0
  | succ t => t.value ρ + 1
  | add t u => t.value ρ + u.value ρ
  | mul t u => t.value ρ * u.value ρ
  | cat t u => catCode (t.value ρ) (u.value ρ)
  | dec t => wordnum (decimal (t.value ρ))
  | len t => (numword (t.value ρ)).length
  | quot t u => t.value ρ / u.value ρ
  | d t => instcode (t.value ρ) (t.value ρ)
  | inst t u => instcode (t.value ρ) (u.value ρ)
  | beta t => Guest.betaCode (t.value ρ)
  | good t u v w =>
    if Guest.goodCode (t.value ρ) (u.value ρ) (v.value ρ) (w.value ρ) then 1 else 0
  | param _ => 0

end Term

/-- Ground evaluation of a closed term (`teval`). -/
def teval (t : Term) : ℕ := t.value fun _ => 0

namespace Formula

/-- Truth in the standard model at the assignment `ρ`. A template argument is false. -/
def Holds : (ℕ → ℕ) → Formula → Prop
  | ρ, eq a b => a.value ρ = b.value ρ
  | ρ, lt a b => a.value ρ < b.value ρ
  | _, falsum => False
  | ρ, imp p q => Holds ρ p → Holds ρ q
  | ρ, .and p q => Holds ρ p ∧ Holds ρ q
  | ρ, .or p q => Holds ρ p ∨ Holds ρ q
  | ρ, all p => ∀ n, Holds (Env.cons n ρ) p
  | ρ, ex p => ∃ n, Holds (Env.cons n ρ) p
  | _, param _ => False

/-- Truth of a sentence. -/
def True' (f : Formula) : Prop := f.Holds fun _ => 0

end Formula

end CDEBot.Surface
