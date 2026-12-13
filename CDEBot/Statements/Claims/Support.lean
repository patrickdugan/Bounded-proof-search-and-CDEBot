import CDEBot.Statements.Interpreter.Ladder
import CDEBot.Statements.Guest.Canonical
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card

/-!
# Benchmark templates, installation specifications, and search transcripts

The benchmark and coordination results use the following definitions.

* budgets and templates: `ell` (`ℓ(k)`), the action `act m i = a_i`, the default `dflt`, the
  printed opponent `B^{i,T}_k` (`opponent`) and recognized templates;
* the ground-symbol specification in the standard model (`GroundSpec`), the installations, and
  their short-word rejection and soundness properties;
* the logged ladder computation (`Event`, `WE`, `liftedLadder`) and its interpreter transcript
  (`transcript`), used to prove adequacy of the ladder program.
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-! ## Budgets and templates -/

/-- `ℓ(k)`: the binary length of `k`, with `ℓ(0) = 1`. -/
def ell (k : ℕ) : ℕ := max 1 (Nat.size k)

/-- The action `a_i` at position `i` of the menu, counted from `1`. -/
def act (m : List Bytes) (i : ℕ) : Bytes := m.getD (i - 1) []

/-- The default `a_r`, the last action. -/
def dflt (m : List Bytes) : Bytes := m.getLast?.getD []

/-- The template `T` at budget `k`: every guard budget replaced by `k`. -/
def atBudget {G X : Type} (k : ℕ) : Tree G X → Tree G X
  | .leaf a => .leaf a
  | .node _ b U V => .node k b (atBudget k U) (atBudget k V)

/-- The printed opponent `B^{i,T}_k`: identifier `p`, a root that asks for `a_i` and returns
`a_i`, and the fallback template `T` at budget `k`. -/
def opponent (p ai : Bytes) (T : Tree Bytes Bytes) (k : ℕ) : Bytes :=
  print p (.node k ai (.leaf ai) (atBudget k T))

/-- A recognized template for the priority `i < r`: the root prints canonically with identifier
`p` at the menu `m`, and the fallback leaves lie in `A_{>i} = {a_{i+1}, …, a_r}`. -/
structure Recognized (m : List Bytes) (p : Bytes) (i : ℕ) (T : Tree Bytes Bytes) : Prop where
  pos : 1 ≤ i
  lt : i < m.length
  printed : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)
  lower : ∀ a ∈ T.leaves, a ∈ m.drop i

/-- The encounter `L_k` against `t` coordinates at `a`: `Out = ({a}, {a})`. -/
def Coordinates (I : Installation) (m : List Bytes) (s t a : Bytes) : Prop :=
  Out I m s t = ({a}, {a})

/-! ## Standard-model hypotheses -/

/-- The number of slots of each registry entry: its inputs, then its output. -/
def graphArity : List ℕ := [3, 2, 2, 3, 2, 3, 2, 5]

/-- The registry entry `n`, or `⊥` past the end. -/
def graphAt (gs : List Formula) (n : ℕ) : Formula := gs.getD n .falsum

/-- **The ground graphs are correct in ℕ**: entry `n` has at most `graphArity n` free slots and
holds exactly at the graph of the `n`-th ground function (inputs in argument order, then the
value). -/
def GroundSpec (gs : List Formula) : Prop :=
  (∀ n < 8, (graphAt gs n).scope ≤ graphArity.getD n 0) ∧
  (∀ a b v, (graphAt gs 0).Holds (env [a, b, v]) ↔ v = catCode a b) ∧
  (∀ a v, (graphAt gs 1).Holds (env [a, v]) ↔ v = wordnum (decimal a)) ∧
  (∀ a v, (graphAt gs 2).Holds (env [a, v]) ↔ v = (numword a).length) ∧
  (∀ a b v, (graphAt gs 3).Holds (env [a, b, v]) ↔ v = a / b) ∧
  (∀ a v, (graphAt gs 4).Holds (env [a, v]) ↔ v = instcode a a) ∧
  (∀ a b v, (graphAt gs 5).Holds (env [a, b, v]) ↔ v = instcode a b) ∧
  (∀ a v, (graphAt gs 6).Holds (env [a, v]) ↔ v = Guest.betaCode a) ∧
  (∀ a b c e v, (graphAt gs 7).Holds (env [a, b, c, e, v]) ↔
    v = if Guest.goodCode a b c e then 1 else 0)

/-- The two principal installations over one verifier formula, registry and return formula: the
closed checker `S_*` and the contextual checker `D_loc`. -/
def principal (vf : Formula) (gs : List Formula) (R : Formula) : List Installation :=
  [.closed vf gs R, .contextual vf gs R]

/-- The decoder rejects every word of fewer than three bytes. The interpreter skips those trials
without decoding, so adequacy needs this property. -/
def RejectsShort (I : Installation) : Prop := ∀ x w, w.length < 3 → I.decode x w = none

/-- Soundness in ℕ: every decoded end is true. -/
def Sound (I : Installation) : Prop := ∀ x w F, I.decode x w = some F → F.True'

/-! ## Search transcripts -/

/-- The events of a search transcript: a skipped stage, a tested word with its closed target,
frame and Boolean reply, a stage commitment, and the terminal fallback (by action identifier). -/
inductive Event where
  | skip (h : ℕ)
  | test (x : Frame) (goal : Formula) (w : Bytes) (reply : Bool)
  | commit (h : ℕ)
  | fallback (a : ℕ)
  deriving DecidableEq

/-- The writer-exception monad `M^W_A X = W × (A + X)`, with `W` the event lists. -/
abbrev WE (A X : Type) : Type := List Event × (A ⊕ X)

namespace WE

variable {A X Y : Type}

/-- The unit `([], ι_X x)`. -/
def pure (x : X) : WE A X := ([], .inr x)

/-- Bind: a committed action stops with its log; otherwise the logs concatenate. -/
def bind (u : WE A X) (f : X → WE A Y) : WE A Y :=
  match u with
  | (l, .inl a) => (l, .inl a)
  | (l, .inr x) => (l ++ (f x).1, (f x).2)

end WE

/-- The trial events for target `H`, through the accepting rank or exhaustion, and whether
the scan accepted. -/
def scanLog (I : Installation) (x : Frame) (H : Formula) : List Bytes → List Event × Bool
  | [] => ([], false)
  | w :: ws =>
    if I.decode x w = some H then ([.test x H w true], true)
    else (.test x H w false :: (scanLog I x H ws).1, (scanLog I x H ws).2)

/-- The words `w_0, …, w_{N-1}` searched at budget `k`. -/
def searchWords (k : ℕ) : List Bytes :=
  (List.range (Words.searchSize 100 k)).filterMap (Words.rankword k)

/-- The lifted stage `d̃_h` for the action `a = a_h`. -/
def liftedStage (I : Installation) (m : List Bytes) (k h : ℕ) (a : Bytes) (x : Frame) :
    WE Bytes Frame :=
  if a ∈ ret m x.2 then
    let s := scanLog I x (queryJ I.ret x (Installed.aid a)) (searchWords k)
    if s.2 then (s.1 ++ [.commit h], .inl a) else (s.1, .inr x)
  else ([.skip h], .inr x)

/-- The Kleisli lift of the stage composite (5) to `M^W_A`: the lifted stages `d̃_1, …, d̃_{r-1}`
in order, then the fallback `a_r` with its event. -/
def liftedLadder (I : Installation) (m : List Bytes) (k : ℕ) (x : Frame) :
    List Event × Bytes :=
  match (m.dropLast.zipIdx).foldl
      (fun acc ai => acc.bind (liftedStage I m k (ai.2 + 1) ai.1)) (WE.pure x) with
  | (l, .inl a) => (l, a)
  | (l, .inr _) => (l ++ [.fallback (Installed.aid (dflt m))], dflt m)

/-- The events of one interpreter step `c → c'` at search boundaries. -/
def stepEvents (I : Installation) (m : List Bytes) (x : Frame) : Config → Config → List Event
  | .stage i, .stage _ => [.skip (i + 1)]
  | .stage _, .halt a => [.fallback a]
  | .scan q k j y n who, c' =>
    match Words.rankword k j with
    | none => []
    | some w =>
      let ev := Event.test x ((eventgoal I.ret x q who m).getD .falsum) w (decide (c' = y))
      match n with
      | .stage h => if c' = y then [ev, .commit h] else [ev]
      | _ => [ev]
  | _, _ => []

/-- The ordered transcript of a configuration sequence at search boundaries. -/
def transcript (I : Installation) (m : List Bytes) (x : Frame) (z : List Config) :
    List Event :=
  (z.zip z.tail).flatMap fun p => stepEvents I m x p.1 p.2

end CDEBot.Claims
