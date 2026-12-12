import CDEBot.Statements.Surface.Formula

/-!
# Reading the wire format (Appendix B, M4)

Syntax is printed in prefix form: one tag byte per node, the children following as raw
self-delimiting subtrees. A variable is `0`, its index in binary, and `.`. Byte fields are two
lowercase hexadecimal digits per byte followed by `.`; numeric fields are canonical binary
followed by `.` (`field`, `numfield` in `definitions.py`).

Inside a payload, `?j.` is template argument `j` of the declaration being read, and `~i.`
followed by the raw arguments applies earlier declaration `i`: its body, shifted past the binders
of the use site, with the arguments plugged in (`read`).

The readers recurse on a fuel argument. Each nested call first consumes at least one byte, so fuel
`|w| + 1` never runs out on a word `w` (`tree`, `readTermAll`, `readFormulaAll`).
-/

namespace CDEBot.Surface

open Bytes

/-- A payload declaration: result sort (`T` = 84 or `F` = 70), argument sorts, and the body. -/
structure Decl where
  sort : UInt8
  sig : Bytes
  body : Syn
  deriving DecidableEq, Repr

namespace Wire

/-- A hexadecimal digit value; `16` for a non-digit (`digit`). Only lowercase letters count. -/
def hexDigit (c : UInt8) : ℕ :=
  if 48 ≤ c ∧ c ≤ 57 then c.toNat - 48
  else if 97 ≤ c ∧ c ≤ 102 then c.toNat - 87
  else 16

/-- The first index at or after `p` holding `c`, or `|w|` (`sep`). -/
def sep (w : Bytes) (p : ℕ) (c : UInt8) : ℕ :=
  if p < w.length then p + ((w.drop p).takeWhile (· != c)).length else w.length

/-- A canonical binary numeral: nonempty, no leading zero except `0` itself (`numfield`). -/
def numfield (w : Bytes) : Option ℕ :=
  if w.isEmpty || (1 < w.length && w.head? == some 48) then none
  else w.foldlM (fun n c => if hexDigit c < 2 then some (2 * n + hexDigit c) else none) 0

/-- Hexadecimal bytes, two digits each (`field(·, ·, 1)`). -/
def hexbytes : Bytes → Option Bytes
  | [] => some []
  | [_] => none
  | a :: b :: w =>
    if hexDigit a < 16 ∧ hexDigit b < 16 then
      (hexbytes w).map (UInt8.ofNat (16 * hexDigit a + hexDigit b) :: ·)
    else none

/-- The chunk from `p` to the next `.`, which must exist, and the position after the `.`. -/
def chunk (w : Bytes) (p : ℕ) : Option (ℕ × Bytes) :=
  if sep w p 46 = w.length then none
  else some (sep w p 46 + 1, (w.drop p).take (sep w p 46 - p))

/-- A binary field `bin(n).` at `p` (`field(w, p, 0)`). -/
def numField (w : Bytes) (p : ℕ) : Option (ℕ × ℕ) := do
  let (q, c) ← chunk w p
  let n ← numfield c
  pure (q, n)

/-- A hexadecimal byte field at `p` (`field(w, p, 1)`). -/
def hexField (w : Bytes) (p : ℕ) : Option (ℕ × Bytes) := do
  let (q, c) ← chunk w p
  let b ← hexbytes c
  pure (q, b)

/-- The hexadecimal field `X(b)` of a byte string: two lowercase digits per byte, then `.`. -/
def xfield (b : Bytes) : Bytes :=
  (b.map fun c => [hexChar (c.toNat / 16), hexChar (c.toNat % 16)]).flatten ++ b!"."
where
  /-- One lowercase hexadecimal digit. -/
  hexChar (n : ℕ) : UInt8 := if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

/-- The binary field `I(n)`: binary digits, then `.`. -/
def ifield (n : ℕ) : Bytes := Term.binary n ++ b!"."

end Wire

open Wire

namespace Reader

variable (w : Bytes) (ds : List Decl) (params : Bytes)

mutual

/-- Read a term at `p` under `depth` binders (`read(w, p, 84, ds, params, depth)`). -/
def readTerm : ℕ → ℕ → ℕ → Option (ℕ × Term)
  | 0, _, _ => none
  | fuel + 1, p, depth =>
    match w[p]? with
    | none => none
    | some c =>
      if c = 63 then do
        let (q, j) ← numField w (p + 1)
        if params[j]? = some 84 then pure (q, .param j) else none
      else if c = 126 then do
        let (q, j) ← numField w (p + 1)
        match ds[j]? with
        | some ⟨84, sig, .inl body⟩ => do
          let (q, args) ← readArgs fuel q depth sig
          pure (q, (body.shift depth 0).plug args)
        | _ => none
      else
        match hexDigit c with
        | 0 => numField w (p + 1) |>.map fun (q, i) => (q, .var i)
        | 1 => some (p + 1, .zero)
        | 2 => do let (q, a) ← readTerm fuel (p + 1) depth; pure (q, .succ a)
        | 3 => do
          let (q, a) ← readTerm fuel (p + 1) depth
          let (q, b) ← readTerm fuel q depth
          pure (q, .add a b)
        | 4 => do
          let (q, a) ← readTerm fuel (p + 1) depth
          let (q, b) ← readTerm fuel q depth
          pure (q, .mul a b)
        | 5 => do
          let (q, a) ← readTerm fuel (p + 1) depth
          let (q, b) ← readTerm fuel q depth
          pure (q, .cat a b)
        | 6 => do let (q, a) ← readTerm fuel (p + 1) depth; pure (q, .dec a)
        | 7 => do let (q, a) ← readTerm fuel (p + 1) depth; pure (q, .len a)
        | 8 => do
          let (q, a) ← readTerm fuel (p + 1) depth
          let (q, b) ← readTerm fuel q depth
          pure (q, .quot a b)
        | 9 => do let (q, a) ← readTerm fuel (p + 1) depth; pure (q, .d a)
        | 10 => do
          let (q, a) ← readTerm fuel (p + 1) depth
          let (q, b) ← readTerm fuel q depth
          pure (q, .inst a b)
        | 11 => do let (q, a) ← readTerm fuel (p + 1) depth; pure (q, .beta a)
        | 12 => do
          let (q, a) ← readTerm fuel (p + 1) depth
          let (q, b) ← readTerm fuel q depth
          let (q, c) ← readTerm fuel q depth
          let (q, e) ← readTerm fuel q depth
          pure (q, .good a b c e)
        | _ => none

/-- Read a formula at `p` under `depth` binders (`read(w, p, 70, ds, params, depth)`). -/
def readFormula : ℕ → ℕ → ℕ → Option (ℕ × Formula)
  | 0, _, _ => none
  | fuel + 1, p, depth =>
    match w[p]? with
    | none => none
    | some c =>
      if c = 63 then do
        let (q, j) ← numField w (p + 1)
        if params[j]? = some 70 then pure (q, .param j) else none
      else if c = 126 then do
        let (q, j) ← numField w (p + 1)
        match ds[j]? with
        | some ⟨70, sig, .inr body⟩ => do
          let (q, args) ← readArgs fuel q depth sig
          pure (q, (body.shift depth 0).plug args)
        | _ => none
      else
        match hexDigit c with
        | 0 => do
          let (q, a) ← readTerm fuel (p + 1) depth
          let (q, b) ← readTerm fuel q depth
          pure (q, .eq a b)
        | 1 => do
          let (q, a) ← readTerm fuel (p + 1) depth
          let (q, b) ← readTerm fuel q depth
          pure (q, .lt a b)
        | 2 => some (p + 1, .falsum)
        | 3 => do
          let (q, a) ← readFormula fuel (p + 1) depth
          let (q, b) ← readFormula fuel q depth
          pure (q, .imp a b)
        | 4 => do
          let (q, a) ← readFormula fuel (p + 1) depth
          let (q, b) ← readFormula fuel q depth
          pure (q, .and a b)
        | 5 => do
          let (q, a) ← readFormula fuel (p + 1) depth
          let (q, b) ← readFormula fuel q depth
          pure (q, .or a b)
        | 6 => do let (q, a) ← readFormula fuel (p + 1) (depth + 1); pure (q, .all a)
        | 7 => do let (q, a) ← readFormula fuel (p + 1) (depth + 1); pure (q, .ex a)
        | _ => none

/-- Read the arguments of a declaration with argument sorts `sig`. -/
def readArgs : ℕ → ℕ → ℕ → Bytes → Option (ℕ × List Syn)
  | _, p, _, [] => some (p, [])
  | fuel, p, depth, s :: sig =>
    if s = 84 then do
      let (q, a) ← readTerm fuel p depth
      let (q, rest) ← readArgs fuel q depth sig
      pure (q, .inl a :: rest)
    else if s = 70 then do
      let (q, a) ← readFormula fuel p depth
      let (q, rest) ← readArgs fuel q depth sig
      pure (q, .inr a :: rest)
    else none

end

end Reader

/-- A whole word as a term (`tree(w, 84, ds, params)`). -/
def readTermAll (w : Bytes) (ds : List Decl := []) (params : Bytes := []) : Option Term :=
  match Reader.readTerm w ds params (w.length + 1) 0 0 with
  | some (q, t) => if q = w.length then some t else none
  | none => none

/-- A whole word as a formula (`tree(w, 70, ds, params)`). -/
def readFormulaAll (w : Bytes) (ds : List Decl := []) (params : Bytes := []) : Option Formula :=
  match Reader.readFormula w ds params (w.length + 1) 0 0 with
  | some (q, f) => if q = w.length then some f else none
  | none => none

/-- A whole word at the sort `s` (`tree(w, s, ds, params)`). -/
def readSynAll (w : Bytes) (s : UInt8) (ds : List Decl := []) (params : Bytes := []) :
    Option Syn :=
  if s = 84 then (readTermAll w ds params).map .inl
  else if s = 70 then (readFormulaAll w ds params).map .inr
  else none

end CDEBot.Surface
