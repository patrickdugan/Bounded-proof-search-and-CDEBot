import CDEBot.Statements.Surface.Elaborator
import CDEBot.Statements.Words
import CDEBot.Statements.Guest.RegisterMachine

/-!
# Frames, configurations, queries and installations (Sections 2, 2.1, Appendix D; M5)

A frame `x = (s, t)` holds the caller's source and its argument; `τ(s, t) = (t, s)`. The
interpreter keeps the frame immutable and steps a tagged configuration (Appendix D, tags `0`–`6`):
initial, ladder stage, tree counter, scan, register machine, halt and sink.

For each action `a` the query maps of Section 2.1 are the sentences
`X_a(s, t) = R(Q(s), Q(t), a)`, `Y_a = X_a ∘ τ` and `J_a = X_a ∧ Y_a`, where `R` is the installed
return formula and `Q` the naming fold (1). A guard asks the string `opp(p.source) == b`, the
ladder the string `(L_k(opp.source) == a) and (opp(L_k.source) == a)`; the scan reads the goal
back from the string (`eventgoal` in `definitions.py`).

An `Installation` is a decoder at a frame (`∂^D(x, w)`) together with the installed return
formula. The closed checker `S_*` and its padded variant decode a word at its own end at every
frame; the contextual checker `D_loc` elaborates the word at the frame (11).
-/

namespace CDEBot.Interpreter

open Bytes Surface Formula

/-- A frame `(s, t)`: the caller's source and its argument. -/
abbrev Frame := Bytes × Bytes

/-- The swap `τ(s, t) = (t, s)`. -/
def Frame.swap (x : Frame) : Frame := (x.2, x.1)

/-- A configuration of the interpreter. The frame is not stored: it never changes. -/
inductive Config where
  /-- Initial decoding (tag `0`). -/
  | init
  /-- Ladder stage `i`, counted from zero (tag `1`). -/
  | stage (i : ℕ)
  /-- Tree counter `o` (tag `2`). -/
  | pc (o : ℕ)
  /-- A scan for the query string `query` at budget `k`, at trial `j`, with success and failure
  continuations, asked by the program named `who` (tag `3`). -/
  | scan (query : Bytes) (k j : ℕ) (yes no : Config) (who : Bytes)
  /-- The register machine at instruction `pc` with register vector `mem` (tag `4`). -/
  | rm (pc : ℕ) (mem : List ℕ)
  /-- Return the action with identifier `a` (tag `5`). -/
  | halt (a : ℕ)
  /-- The looping sink (tag `6`). -/
  | sink
  deriving DecidableEq, Repr

/-- The halting configurations (`stop`). -/
def Config.IsHalt : Config → Prop
  | halt _ => True
  | _ => False

instance : DecidablePred Config.IsHalt := fun c => by
  cases c <;> simp only [Config.IsHalt] <;> infer_instance

/-- The list code of a configuration at the frame codes `s, t` (`state` in `definitions.py`;
`κ` of Appendix D): its tag, the two frame codes, and its fields. -/
def Config.code (s t : ℕ) : Config → ℕ
  | init => Guest.listint [0, s, t]
  | stage i => Guest.listint [1, s, t, i]
  | pc o => Guest.listint [2, s, t, o]
  | scan q k j y n who =>
    Guest.listint [3, s, t, wordnum q, k, j, Config.code s t y, Config.code s t n, wordnum who]
  | rm o mem => Guest.listint [4, s, t, o, Guest.listint mem]
  | halt a => Guest.listint [5, s, t, a]
  | sink => Guest.listint [6, s, t]

/-! ## Query strings and query maps -/

/-- `p(opp.source) == a` (`own`). -/
def ownQuery (p a : Bytes) : Bytes := p ++ (b!"(opp.source) == " ++ a)

/-- `opp(p.source) == a` (`other`). -/
def otherQuery (p a : Bytes) : Bytes := Guest.Canonical.oppQuery p a

/-- `(p(opp.source) == a) and (opp(p.source) == a)` (`jointstr`). -/
def jointQuery (p a : Bytes) : Bytes :=
  b!"(" ++ (ownQuery p a ++ (b!") and (" ++ (otherQuery p a ++ b!")")))

/-- `X_a(s, t) = R(Q(s), Q(t), ā)` for the action identifier `a`. -/
def queryX (R : Formula) (x : Frame) (a : ℕ) : Formula :=
  R.many [name x.1, name x.2, Term.num a]

/-- `Y_a = X_a ∘ τ`. -/
def queryY (R : Formula) (x : Frame) (a : ℕ) : Formula := queryX R x.swap a

/-- `J_a = X_a ∧ Y_a`. -/
def queryJ (R : Formula) (x : Frame) (a : ℕ) : Formula := .and (queryX R x a) (queryY R x a)

/-- The goal that a query string asks at the frame (`eventgoal`): the first menu action whose own,
opponent or joint query by `who` is the string. -/
def eventgoal (R : Formula) (x : Frame) (q who : Bytes) : List Bytes → Option Formula
  | [] => none
  | a :: m =>
    if q = ownQuery who a then some (queryX R x (Installed.aid a))
    else if q = otherQuery who a then some (queryY R x (Installed.aid a))
    else if q = jointQuery who a then some (queryJ R x (Installed.aid a))
    else eventgoal R x q who m

/-! ## Installations -/

/-- An installed checker: a decoder at a frame and the installed return formula `R` (three free
slots: the two source codes and the action identifier). With `singleEnd`, a word has one end at
every frame (the closed-certificate convention). -/
structure Installation where
  /-- The decoder `∂^D(x, w)`. -/
  decode : Frame → Bytes → Option Formula
  /-- The installed return formula `R_D`. -/
  ret : Formula
  /-- Whether a word has the same end at every frame. -/
  singleEnd : Bool
  frame_indep : singleEnd = true → ∀ x y w, decode x w = decode y w

namespace Installation

/-- The decoder at grade `n`: words of at most `n` bytes (`∂_n`). -/
def decodeAt (I : Installation) (n : ℕ) (x : Frame) (w : Bytes) : Option Formula :=
  if w.length ≤ n then I.decode x w else none

/-- The closed checker `S_*` (or its padded variant) with verifier formula `vf`, registry `gs`
and return formula `R`. -/
def closed (vf : Formula) (gs : List Formula) (R : Formula) (pad : Bool := false) :
    Installation where
  decode _ w := Surface.decode w vf gs pad
  ret := R
  singleEnd := true
  frame_indep _ _ _ _ := rfl

/-- The contextual checker `D_loc` (11) over the closed checker. -/
def contextual (vf : Formula) (gs : List Formula) (R : Formula) : Installation where
  decode x w := elaborate w x.1 x.2 vf gs
  ret := R
  singleEnd := false
  frame_indep h := absurd h Bool.false_ne_true

end Installation

end CDEBot.Interpreter
