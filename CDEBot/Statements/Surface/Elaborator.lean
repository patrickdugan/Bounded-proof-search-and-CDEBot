import CDEBot.Statements.Surface.Checker
import CDEBot.Statements.Surface.Eval

/-!
# The contextual elaborator (11) (Section 9.2, M4)

A contextual word is a string of unary instruction characters, `@`, and one raw closed word `w`.
Decode `w` with the closed checker, then apply the instructions from right to left at the frame
`(s, t)`:

| character | required current end | new end |
|---|---|---|
| `s` | `∀z B(z)` | `B(Q(s))` |
| `a` | `∀z B(z)` | `B(Q(t))` |
| `b` | `∀z B(z)` | `B(β(s)‾)` |
| `d` | `E → F`, `E` a true ground comparison | `F` |
| `p` | `F ∧ G` | `F` |

so `∂loc(x, u@w) = A^x_u(∂*(w))` with `A^x_ε = id` and `A^x_{γu} = A^x_γ ∘ A^x_u` (`local` in
`definitions.py`).
-/

namespace CDEBot.Surface

open Bytes Formula

/-- One instruction `A^x_γ` at the frame `(s, t)`. -/
def elabStep (s t : Bytes) (ins : UInt8) (e : Formula) : Option Formula :=
  if ins = 115 ∨ ins = 97 ∨ ins = 98 then
    match e with
    | all body =>
      some (body.instantiate
        (if ins = 115 then name s
        else if ins = 97 then name t
        else Term.num (Guest.betaCode (wordnum s))))
    | _ => none
  else if ins = 100 then
    match e with
    | imp (eq a b) rest => if teval a = teval b then some rest else none
    | imp (lt a b) rest => if teval a < teval b then some rest else none
    | _ => none
  else if ins = 112 then
    match e with
    | .and l _ => some l
    | _ => none
  else none

/-- **The contextual decoder** `∂loc((s, t), u@w)` (11). -/
def elaborate (word s t : Bytes) (vf : Formula) (gs : List Formula) : Option Formula :=
  if Wire.sep word 0 64 = word.length then none
  else
    (word.take (Wire.sep word 0 64)).foldr (fun ins acc => acc.bind (elabStep s t ins))
      (decode (word.drop (Wire.sep word 0 64 + 1)) vf gs false)

/-- **An empty prefix elaborates to the closed end** (the converse half of Lemma 26): a closed
word `w` of end `H` gives the contextual certificate `@w` of `H` at every frame. -/
theorem elaborate_at (w s t : Bytes) (vf : Formula) (gs : List Formula) :
    elaborate (64 :: w) s t vf gs = decode w vf gs false := by
  simp [elaborate, Wire.sep]

end CDEBot.Surface
