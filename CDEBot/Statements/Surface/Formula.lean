import CDEBot.Statements.Surface.Name

/-!
# Surface formulas and their syntax operations (Appendix B, M4)

Formulas have the eight tags of Appendix B in order: equality, strict order, falsity, implication,
conjunction, disjunction, universal and existential quantification (wire tags `0` to `7`).
Variables are de Bruijn indices: index `0` is the innermost binder, and an index at or above the
number of enclosing binders is free. A formula may also be a template argument `param j`
(`?j.`), inside the body of a payload declaration.

`definitions.py` implements every substitution on syntax (`shift`, `plug`, `subst`, `many`) by one
traversal that replaces variables and template arguments and counts the binders passed. Terms
contain no binders, so each of these is an instance of a simultaneous replacement `Term.bind` on
terms and `Formula.bind` on formulas, which passes the current binder depth to the replacement.

## Main definitions

* `Term.shift`, `Formula.shift`, `Formula.plug`, `Formula.subst` (with its three modes),
  `Formula.many`, `Formula.general`, `Formula.instantiate` (`instance`): the operations of
  `definitions.py`.
* `Formula.frees`, `Formula.scope`: freeness test and number of free slots.
* `Formula.lower`: the classical lowering of `<, ∧, ∨, ∃` to the ordinary signature.
* `Term.numer`: the partial inverse of the Horner numerals `num`.
-/

namespace CDEBot.Surface

open Bytes

/-- Surface formulas, with constructors in tag order `0, …, 7`. -/
inductive Formula where
  | eq (a b : Term)
  | lt (a b : Term)
  | falsum
  | imp (p q : Formula)
  | and (p q : Formula)
  | or (p q : Formula)
  | all (p : Formula)
  | ex (p : Formula)
  /-- Argument `j` of a payload declaration (printed `?j.`). -/
  | param (j : ℕ)
  deriving DecidableEq, Repr, Hashable

/-- A template argument: a term or a formula. -/
abbrev Syn := Term ⊕ Formula

namespace Term

/-- Simultaneous replacement of variables by `σ` and template arguments by `π`. -/
def bind (σ π : ℕ → Term) : Term → Term
  | var i => σ i
  | zero => zero
  | succ t => succ (t.bind σ π)
  | add t u => add (t.bind σ π) (u.bind σ π)
  | mul t u => mul (t.bind σ π) (u.bind σ π)
  | cat t u => cat (t.bind σ π) (u.bind σ π)
  | dec t => dec (t.bind σ π)
  | len t => len (t.bind σ π)
  | quot t u => quot (t.bind σ π) (u.bind σ π)
  | d t => d (t.bind σ π)
  | inst t u => inst (t.bind σ π) (u.bind σ π)
  | beta t => beta (t.bind σ π)
  | good t u v w => good (t.bind σ π) (u.bind σ π) (v.bind σ π) (w.bind σ π)
  | param j => π j

/-- Whether some variable satisfies `P`. -/
def anyVar (P : ℕ → Bool) : Term → Bool
  | var i => P i
  | zero | param _ => false
  | succ t | dec t | len t | d t | beta t => t.anyVar P
  | add t u | mul t u | cat t u | quot t u | inst t u => t.anyVar P || u.anyVar P
  | good t u v w => t.anyVar P || u.anyVar P || v.anyVar P || w.anyVar P

/-- One more than the largest variable index, or `0` (`scope`). -/
def scope : Term → ℕ
  | var i => i + 1
  | zero | param _ => 0
  | succ t | dec t | len t | d t | beta t => t.scope
  | add t u | mul t u | cat t u | quot t u | inst t u => max t.scope u.scope
  | good t u v w => max (max t.scope u.scope) (max v.scope w.scope)

/-- `shift by depth t`: add `by` to every variable index at least `depth` (`shift`). -/
def shift (by_ depth : ℕ) (t : Term) : Term :=
  t.bind (fun i => if depth ≤ i then var (i + by_) else var i) param

/-- The ordinary signature: variables, `0`, `S`, `+`, `·` (`ordinary`). -/
def ordinary : Term → Bool
  | var _ | zero => true
  | succ t => t.ordinary
  | add t u | mul t u => t.ordinary && u.ordinary
  | _ => false

/-- The partial inverse of `num` (`numer`): a Horner numeral without a leading zero digit. -/
def numer : Term → Option ℕ
  | zero => some 0
  | add (mul m inner) digit =>
    if m = two ∧ (digit = zero ∨ digit = succ zero) ∧ ¬(inner = zero ∧ digit = zero) then
      (numer inner).map fun n => 2 * n + (if digit = succ zero then 1 else 0)
    else none
  | _ => none

theorem num_eq_zero_iff {n : ℕ} : num n = zero ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    rw [num] at h
    simp only [hn, ↓reduceIte, reduceCtorEq] at h
  · rintro rfl
    rw [num]
    simp only [↓reduceIte]

/-- `numer` inverts the Horner numerals. -/
@[simp] theorem numer_num (n : ℕ) : (num n).numer = some n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [num]
      rfl
    · have e : num n = add (mul two (num (n / 2))) (if n % 2 = 1 then succ zero else zero) := by
        rw [num]
        simp only [show n ≠ 0 by omega, ↓reduceIte]
      rw [e, numer, ih (n / 2) (by omega)]
      by_cases hb : n % 2 = 1
      · simp only [hb, ↓reduceIte, true_and, or_true, reduceCtorEq, and_false,
          not_false_eq_true, Option.map_some, Option.some.injEq]
        omega
      · have hn2 : n / 2 ≠ 0 := by omega
        simp only [hb, ↓reduceIte, true_or, num_eq_zero_iff, hn2, false_and,
          not_false_eq_true, and_self, Option.map_some, Option.some.injEq, reduceCtorEq]
        omega

end Term

namespace Formula

/-- Simultaneous replacement at binder depth: `σ d i` replaces variable `i` at depth `d`, and
`πt d j`, `πf d j` replace term and formula template arguments `j` at depth `d`. -/
def bind (σ πt : ℕ → ℕ → Term) (πf : ℕ → ℕ → Formula) : ℕ → Formula → Formula
  | n, eq a b => eq (a.bind (σ n) (πt n)) (b.bind (σ n) (πt n))
  | n, lt a b => lt (a.bind (σ n) (πt n)) (b.bind (σ n) (πt n))
  | _, falsum => falsum
  | n, imp p q => imp (bind σ πt πf n p) (bind σ πt πf n q)
  | n, and p q => and (bind σ πt πf n p) (bind σ πt πf n q)
  | n, or p q => or (bind σ πt πf n p) (bind σ πt πf n q)
  | n, all p => all (bind σ πt πf (n + 1) p)
  | n, ex p => ex (bind σ πt πf (n + 1) p)
  | n, param j => πf n j

/-- Whether some variable satisfies `P`, given the binder depth (`frees` and similar). -/
def anyVar (P : ℕ → ℕ → Bool) : ℕ → Formula → Bool
  | n, eq a b | n, lt a b => a.anyVar (P n) || b.anyVar (P n)
  | _, falsum | _, param _ => false
  | n, imp p q | n, and p q | n, or p q => anyVar P n p || anyVar P n q
  | n, all p | n, ex p => anyVar P (n + 1) p

/-- The number of free slots (`scope`): one more than the largest free index, or `0`. -/
def scope : Formula → ℕ
  | eq a b | lt a b => max a.scope b.scope
  | falsum | param _ => 0
  | imp p q | and p q | or p q => max p.scope q.scope
  | all p | ex p => p.scope - 1

/-- Add `by` to every free index at least `depth` (`shift`). -/
def shift (by_ depth : ℕ) (f : Formula) : Formula :=
  f.bind (fun n i => if n ≤ i then .var (i + by_) else .var i) (fun _ j => .param j)
    (fun _ j => param j) depth

/-- Fill the template arguments with `args`, shifting each under the binders it is placed below
(`plug`). -/
def plug (args : List Syn) (f : Formula) : Formula :=
  f.bind (fun _ i => .var i)
    (fun n j => match args[j]? with
      | some (.inl t) => t.shift n 0
      | _ => .param j)
    (fun n j => match args[j]? with
      | some (.inr g) => g.shift n 0
      | _ => param j) 0

/-- Template-argument filling on terms, as `plug` on formulas. -/
def _root_.CDEBot.Surface.Term.plug (args : List Syn) (t : Term) : Term :=
  t.bind .var fun j => match args[j]? with
    | some (.inl u) => u.shift 0 0
    | _ => .param j

/-- The replacement of `subst(t, index, term, mode, depth)` at depth `n`. Mode `0` replaces free
variable `index` by `term` and keeps its slot, mode `1` also closes the slot, mode `2` abstracts
the variable into a new outer binder. -/
def substVar (index : ℕ) (term : Term) (mode : ℕ) (n q : ℕ) : Term :=
  if q < n then .var q
  else if q = n + index then (if mode = 2 then .var n else term.shift n 0)
  else if mode = 2 then .var (q + 1)
  else if mode = 1 ∧ n + index < q then .var (q - 1)
  else .var q

/-- `subst(t, index, term, mode, 0)` of `definitions.py`. -/
def subst (index : ℕ) (term : Term) (mode : ℕ) (f : Formula) : Formula :=
  f.bind (substVar index term mode) (fun _ j => .param j) (fun _ j => param j) 0

/-- `subst` on a term, which has no binders. -/
def _root_.CDEBot.Surface.Term.subst (index : ℕ) (term : Term) (mode : ℕ) (t : Term) :
    Term :=
  t.bind (substVar index term mode 0) .param

/-- The replacement of `many(t, args, depth)` at depth `n`. -/
def manyVar (args : List Term) (n i : ℕ) : Term :=
  if i < n then .var i
  else match args[i - n]? with
    | some t => t.shift n 0
    | none => .var (i - args.length)

/-- Simultaneous substitution of `args` for the free slots `0, 1, …`; later free indices move down
by the number of arguments (`many`). -/
def many (args : List Term) (f : Formula) : Formula :=
  f.bind (manyVar args) (fun _ j => .param j) (fun _ j => param j) 0

/-- Whether free variable `i` occurs (`frees(t, i, 0)`). -/
def frees (i : ℕ) (f : Formula) : Bool := f.anyVar (fun n q => q == i + n) 0

/-- Generalize free variable `i` into a new outer binder (`general`). -/
def general (f : Formula) (i : ℕ) : Formula := all (f.subst i .zero 2)

/-- Instantiate the outermost free slot by `arg` and close it (`instance`). -/
def instantiate (f : Formula) (arg : Term) : Formula := f.subst 0 arg 1

/-- `¬p = p → ⊥` (`neg`). -/
def neg (p : Formula) : Formula := imp p falsum

/-- The classical conjunction `¬(p → ¬q)` (`conj`). -/
def lconj (p q : Formula) : Formula := neg (imp p (neg q))

/-- `n` existential binders (`existn`). -/
def existn : ℕ → Formula → Formula
  | 0, f => f
  | n + 1, f => existn n (ex f)

/-- The ordinary signature: `=`, `⊥`, `→`, `∀` over ordinary terms (`ordinary`). -/
def ordinary : Formula → Bool
  | eq a b => a.ordinary && b.ordinary
  | falsum => true
  | imp p q => p.ordinary && q.ordinary
  | all p => p.ordinary
  | _ => false

/-- Lower `<`, `∧`, `∨`, `∃` by their classical definitions (`lower`): `x < y` is
`∃z (x + Sz = y)`. -/
def lower : Formula → Formula
  | eq a b => eq a b
  | lt a b => neg (all (neg (eq (.add (a.shift 1 0) (.succ (.var 0))) (b.shift 1 0))))
  | falsum => falsum
  | imp p q => imp (lower p) (lower q)
  | and p q => lconj (lower p) (lower q)
  | or p q => imp (neg (lower p)) (lower q)
  | all p => all (lower p)
  | ex p => neg (all (neg (lower p)))
  | param j => param j

/-- The wire encoding of a formula (`encode`). -/
def encode : Formula → Bytes
  | eq a b => b!"0" ++ (a.encode ++ b.encode)
  | lt a b => b!"1" ++ (a.encode ++ b.encode)
  | falsum => b!"2"
  | imp p q => b!"3" ++ (p.encode ++ q.encode)
  | and p q => b!"4" ++ (p.encode ++ q.encode)
  | or p q => b!"5" ++ (p.encode ++ q.encode)
  | all p => b!"6" ++ p.encode
  | ex p => b!"7" ++ p.encode
  | param j => b!"?" ++ (Term.binary j ++ b!".")

end Formula

/-- The shift of a template argument. -/
def Syn.shift (by_ depth : ℕ) : Syn → Syn
  | .inl t => .inl (t.shift by_ depth)
  | .inr f => .inr (f.shift by_ depth)

end CDEBot.Surface
