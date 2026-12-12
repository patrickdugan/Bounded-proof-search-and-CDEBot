import CDEBot.Statements.Surface.Reader

/-!
# The ordinary line-list payload (Appendix B, M4)

A base certificate carries an ordinary Hilbert derivation in PA: a concatenation of records, read
to the end, with proof lines and declarations numbered separately from zero.

* `A I(j) I(h) X(b₁)⋯X(b_h) X(H)`: instance of scheme `j` with its `h` arguments;
* `M I(i) I(j) X(H)`: modus ponens, implication at line `i`, premise at line `j`;
* `G I(i) I(v) X(H)`: generalize line `i` on free variable `v`;
* `D s X(σ) X(E)`: declare a template of result sort `s` and argument sorts `σ`.

Every line must be in the ordinary signature, and the last line must be the target
(`payload` in `definitions.py`). Declarations are abbreviations: they are expanded when read.

The fourteen schemes (`scheme`): the three propositional schemes, universal instantiation and
distribution, reflexivity and replacement for equality, successor injectivity, `S s ≠ 0`, the
recursion equations of `+` and `·`, and induction.
-/

namespace CDEBot.Surface

open Bytes Wire Formula

/-- A scheme argument: a variable index (`V`), a term (`T`) or a formula (`F`). -/
inductive SArg where
  | var (i : ℕ)
  | tm (t : Term)
  | fm (f : Formula)
  deriving DecidableEq, Repr

/-- The argument sorts of the fourteen schemes (`schematypes`). -/
def schematypes : List Bytes :=
  [b!"FF", b!"FFF", b!"FF", b!"VFT", b!"VFF", b!"T", b!"VFTT", b!"TT", b!"T", b!"T", b!"TT",
    b!"T", b!"TT", b!"VF"]

/-- The conclusion of scheme `k` at its arguments (`scheme`); `none` for an argument of the wrong
shape, or for scheme `4` when the variable is free in the antecedent. -/
def scheme : ℕ → List SArg → Option Formula
  | 0, [.fm p, .fm q] => some (imp p (imp q p))
  | 1, [.fm p, .fm q, .fm r] => some (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | 2, [.fm p, .fm q] => some (imp (imp (neg q) (neg p)) (imp p q))
  | 3, [.var v, .fm h, .tm t] => some (imp (h.general v) (h.subst v t 0))
  | 4, [.var v, .fm p, .fm q] =>
    if p.frees v then none else some (imp ((imp p q).general v) (imp p (q.general v)))
  | 5, [.tm t] => some (eq t t)
  | 6, [.var v, .fm h, .tm s, .tm t] => some (imp (eq s t) (imp (h.subst v s 0) (h.subst v t 0)))
  | 7, [.tm s, .tm t] => some (imp (eq (.succ s) (.succ t)) (eq s t))
  | 8, [.tm s] => some (neg (eq (.succ s) .zero))
  | 9, [.tm s] => some (eq (.add s .zero) s)
  | 10, [.tm s, .tm t] => some (eq (.add s (.succ t)) (.succ (.add s t)))
  | 11, [.tm s] => some (eq (.mul s .zero) .zero)
  | 12, [.tm s, .tm t] => some (eq (.mul s (.succ t)) (.add (.mul s t) s))
  | 13, [.var v, .fm h] =>
    some (imp (lconj (h.subst v .zero 0) ((imp h (h.subst v (.succ (.var v)) 0)).general v))
      (h.general v))
  | _, _ => none

namespace Payload

/-- Read the `h` scheme arguments of sorts `sig` at `p`. -/
def readSArgs (w : Bytes) (ds : List Decl) : Bytes → ℕ → Option (ℕ × List SArg)
  | [], p => some (p, [])
  | s :: sig, p => do
    let (q, e) ← hexField w p
    let a ← if s = 86 then (numfield e).map SArg.var
      else match readSynAll e s ds with
        | some (.inl t) => if t.ordinary then some (SArg.tm t) else none
        | some (.inr f) => if f.ordinary then some (SArg.fm f) else none
        | none => none
    let (q, rest) ← readSArgs w ds sig q
    pure (q, a :: rest)

/-- The records loop: declarations and lines so far, at position `p`. The result is the list of
proof lines, or `none` on a malformed record. -/
def lines (w : Bytes) : ℕ → List Decl → List Formula → ℕ → Option (List Formula)
  | 0, _, _, _ => none
  | fuel + 1, ds, ls, p =>
    match w[p]? with
    | none => some ls
    | some kind =>
      if kind = 68 then do
        let sort ← w[p + 1]?
        if sort ≠ 70 ∧ sort ≠ 84 then none
        let (q, sig) ← hexField w (p + 2)
        if sig.any (fun c => c ≠ 70 && c ≠ 84) then none
        let (q, body) ← hexField w q
        let t ← readSynAll body sort ds sig
        lines w fuel (ds ++ [⟨sort, sig, t⟩]) ls q
      else do
        let (q, j) ← numField w (p + 1)
        let (q, h) ← numField w q
        let (q, expected) ← (if kind = 65 then do
            let sig ← schematypes[j]?
            if sig.length ≠ h then none
            let (q, args) ← readSArgs w ds sig q
            let e ← scheme j args
            pure (q, e)
          else if kind = 77 then do
            let imp' ← ls[j]?
            let prem ← ls[h]?
            match imp' with
            | imp a b => if a = prem then pure (q, b) else none
            | _ => none
          else if kind = 71 then do
            let l ← ls[j]?
            pure (q, l.general h)
          else none)
        let (q, e) ← hexField w q
        let actual ← readFormulaAll e ds
        if actual = expected ∧ actual.ordinary then lines w fuel ds (ls ++ [actual]) q
        else none

end Payload

/-- **Base acceptance** (`payload`): the records parse, every line checks, and the last line is
`target`. -/
def payload (w : Bytes) (target : Formula) : Bool :=
  match Payload.lines w (w.length + 1) [] [] 0 with
  | some ls => ls.getLast? == some target
  | none => false

end CDEBot.Surface
