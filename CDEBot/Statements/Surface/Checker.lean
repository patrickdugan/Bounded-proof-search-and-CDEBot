import CDEBot.Statements.Surface.Payload

/-!
# The certificate checker `C(v, w, F)` (Appendix B, M4)

A certificate is a tree printed in prefix form. Each node has a tag `0`–`5` and its complete,
closed surface end as a hexadecimal field; then, by constructor:

* `0` **base**: an ordinary payload deriving the graph translation `F°` of the end, lowered to
  the ordinary signature;
* `1` **modus ponens**: two children ending in `H → F` and `H`;
* `2` **specialization**: a closed term `t` and a child ending in `∀x H` with `H[t/x] = F`;
* `3` **comparison**: two closed binary numerals `m < n`, ending in `m̄ < n̄`;
* `4` **bounded quotation**: a formula `φ(x)`, a numeral `k`, a budget instruction (a literal
  bound, or `x ↦ ⌊x/D⌋`), and a child at `φ(k̄)` of at most that many bytes, ending in
  `B^v_{t,φ}(k̄) = ∃z (len(z) ≤ t(k̄) ∧ v(z, inst(⌜φ⌝, k̄)))`;
* `5` **exact quotation**: a child `w₀` with end `F₀`, ending in `v(⌜w₀⌝, ⌜F₀⌝)`.

The checker is parametric in the verifier formula `v` (two free slots) and in the ground-graph
registry `gs`: the eight graph formulas of `cat, dec, len, quot, d, inst, β, good`, each with its
input slots in argument order followed by its output (`cert`, `decode`, `check_C` in
`definitions.py`). In the padded checker every conjunction end is followed by `2^|F|` zero bytes.

## Main definitions

* `graph`, `tr`: the value-graph translation `F°` of Appendix B.
* `cert`, `decode`: the closed decoder `∂*`.
* `checkC`: the checker on codes.
-/

namespace CDEBot.Surface

open Bytes Wire Formula

/-- The graph formula of registry entry `n` at the given slots. -/
def registry (gs : List Formula) (n : ℕ) (args : List Term) : Formula :=
  (gs.getD n falsum).many args

/-- Assemble a value graph: `∃ m witnesses (G₀[a₀] ∧ ⋯ ∧ G_{m-1}[a_{m-1}] ∧ core)`, where `Gᵢ` is
the graph of child `i` with its inputs moved past the witnesses and the parent output, and
`aᵢ = v_{m-1-i}` is its witness. -/
def graphNode (children : List Formula) (core : Formula) : Formula :=
  existn children.length <|
    (children.zipIdx.foldr fun (g, i) acc =>
      .and ((g.shift (children.length + 1) 1).instantiate (.var (children.length - 1 - i))) acc)
      core

/-- The open value graph `D_t(v)` of a term (`graph`): slot `0` is the value, and the term's
variable `i` is slot `i + 1`. -/
def graph (gs : List Formula) : Term → Formula
  | .var i => eq (.var 0) (.var (i + 1))
  | .zero => eq (.var 0) .zero
  | .succ a => graphNode [graph gs a] (eq (.var 1) (.succ (.var 0)))
  | .add a b => graphNode [graph gs a, graph gs b] (eq (.var 2) (.add (.var 1) (.var 0)))
  | .mul a b => graphNode [graph gs a, graph gs b] (eq (.var 2) (.mul (.var 1) (.var 0)))
  | .cat a b => graphNode [graph gs a, graph gs b] (registry gs 0 [.var 1, .var 0, .var 2])
  | .dec a => graphNode [graph gs a] (registry gs 1 [.var 0, .var 1])
  | .len a => graphNode [graph gs a] (registry gs 2 [.var 0, .var 1])
  | .quot a b => graphNode [graph gs a, graph gs b] (registry gs 3 [.var 1, .var 0, .var 2])
  | .d a => graphNode [graph gs a] (registry gs 4 [.var 0, .var 1])
  | .inst a b => graphNode [graph gs a, graph gs b] (registry gs 5 [.var 1, .var 0, .var 2])
  | .beta a => graphNode [graph gs a] (registry gs 6 [.var 0, .var 1])
  | .good a b c e =>
    graphNode [graph gs a, graph gs b, graph gs c, graph gs e]
      (registry gs 7 [.var 3, .var 2, .var 1, .var 0, .var 4])
  | .param _ => falsum

/-- The graph translation `F°` (`tr`): each atomic formula binds the values of its two sides. -/
def tr (gs : List Formula) : Formula → Formula
  | eq a b =>
    existn 2 (.and (((graph gs a).shift 2 1).instantiate (.var 1))
      (.and (((graph gs b).shift 2 1).instantiate (.var 0)) (eq (.var 1) (.var 0))))
  | lt a b =>
    existn 2 (.and (((graph gs a).shift 2 1).instantiate (.var 1))
      (.and (((graph gs b).shift 2 1).instantiate (.var 0)) (lt (.var 1) (.var 0))))
  | falsum => falsum
  | imp p q => imp (tr gs p) (tr gs q)
  | .and p q => .and (tr gs p) (tr gs q)
  | .or p q => .or (tr gs p) (tr gs q)
  | all p => all (tr gs p)
  | ex p => ex (tr gs p)
  | param j => param j

/-- The prescribed end of a bounded quotation (`boxend`):
`∃z (len(z) < S(limit) ∧ v(z, inst(⌜φ⌝, k̄)))`. -/
def boxend (vf phi : Formula) (k : ℕ) (limit : Term) : Formula :=
  ex (.and (lt (.len (.var 0)) (.succ (limit.shift 1 0)))
    (vf.many [.var 0, .inst (Term.num (wordnum phi.encode)) ((Term.num k).shift 1 0)]))

/-- Whether the end is a conjunction (the padded checker pads exactly these). -/
def isConj : Formula → Bool
  | .and _ _ => true
  | _ => false

/-- The bytes of `w` from `p` to `q`. -/
def slice (w : Bytes) (p q : ℕ) : Bytes := (w.drop p).take (q - p)

/-- Check the certificate node at `p` (`cert`): the position after it and its end. -/
def cert (w : Bytes) (vf : Formula) (gs : List Formula) (pad : Bool) :
    ℕ → ℕ → Option (ℕ × Formula)
  | 0, _ => none
  | fuel + 1, p => do
    let tag ← w[p]?
    if tag < 48 ∨ 53 < tag then none
    let (p, raw) ← hexField w (p + 1)
    let fend ← readFormulaAll raw
    if fend.scope ≠ 0 then none
    let p ← if pad && isConj fend then
        (if w.length < p + 2 ^ raw.length then none
        else if (slice w p (p + 2 ^ raw.length)).all (· == 48) then some (p + 2 ^ raw.length)
        else none)
      else some p
    if tag = 48 then do
      let (q, pl) ← hexField w p
      if payload pl (lower (tr gs fend)) then pure (q, fend) else none
    else if tag = 49 then do
      let (q, ea) ← cert w vf gs pad fuel p
      match ea with
      | imp h f =>
        if f ≠ fend then none
        let (q, eb) ← cert w vf gs pad fuel q
        if eb = h then pure (q, fend) else none
      | _ => none
    else if tag = 53 then do
      let (q, ea) ← cert w vf gs pad fuel p
      let want := vf.many [Term.num (wordnum (slice w p q)), Term.num (wordnum ea.encode)]
      if fend = want then pure (q, fend) else none
    else do
      let (p, a) ← hexField w p
      if tag = 50 then do
        let term ← readTermAll a
        if term.scope ≠ 0 then none
        let (q, eb) ← cert w vf gs pad fuel p
        match eb with
        | all h => if h.instantiate term = fend then pure (q, fend) else none
        | _ => none
      else do
        let (p, b) ← hexField w p
        if tag = 51 then do
          let x ← readTermAll a
          let y ← readTermAll b
          let m ← x.numer
          let n ← y.numer
          if m < n ∧ fend = lt x y then pure (p, fend) else none
        else do
          let phi ← readFormulaAll a
          if 1 < phi.scope then none
          let t ← readTermAll b
          let k ← t.numer
          let (p, ib) ← hexField w p
          let ins := ib.headD 0
          let t ← readTermAll (ib.drop 1)
          if ins ≠ 48 ∧ ins ≠ 49 then none
          let m ← t.numer
          let (bound, term) ← if ins = 49 then
              (if m = 0 then none else some (k / m, Term.quot (Term.num k) t))
            else some (m, t)
          let (q, ec) ← cert w vf gs pad fuel p
          if bound < q - p ∨ ec ≠ phi.instantiate (Term.num k) then none
          if boxend vf phi k term = fend then pure (q, fend) else none

/-- **The closed decoder** `∂*` (`decode`): the end of a certificate that is exactly `w`. -/
def decode (w : Bytes) (vf : Formula) (gs : List Formula) (pad : Bool) : Option Formula :=
  match cert w vf gs pad (w.length + 1) 0 with
  | some (q, e) => if q = w.length then some e else none
  | none => none

/-- **The checker** `C(v, w, F)` on sentinel codes (`check_C`): the verifier formula must have at
most two free slots, and the decoded end must print as `F`. -/
def checkC (pad : Bool) (gs : List Formula) (vcode w f : ℕ) : Bool :=
  match decodeWord vcode, decodeWord w, decodeWord f with
  | some vb, some wb, some fb =>
    match readFormulaAll vb with
    | some vf =>
      if vf.scope ≤ 2 then
        match decode wb vf gs pad with
        | some e => e.encode == fb
        | none => false
      else false
    | none => false
  | _, _, _ => false

end CDEBot.Surface
