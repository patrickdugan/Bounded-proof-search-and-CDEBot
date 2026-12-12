import CDEBot.Statements.Interpreter.Ladder
import CDEBot.Statements.Guest.Comb
import Mathlib.Data.Set.Card

/-!
# Definitions used by the statements of Phases 2 and 3 (M6)

The statement file `CDEBot.Statements.Claims` states the numbered items of Phases 2 and 3.
This file holds the definitions those statements need beyond M2–M5:

* budgets and templates: `ell` (`ℓ(k)`), the action `act m i = a_i`, the default `dflt`, the
  printed opponent `B^{i,T}_k` (`opponent`) and recognized templates;
* the standard-model hypotheses of Phase 2 (`GroundSpec`, `StandardModel`) and the two principal
  installations;
* the leaf-support and conservative-support folds of Section 4 (`Tree.graft`, `Tree.supp`,
  `OTree`, `HSet`, `alpha`);
* the writer-exception lift of Appendix E (`Event`, `WE`, `liftedLadder`) and the transcript of an
  interpreter trace (`transcript`);
* evidence wires and their reindexing (Definition 9, Lemma 10);
* the exception set `E_k`, the table algorithm (9) and the least-cutoff search of Corollary 23.
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-! ## Budgets and templates -/

/-- `ℓ(k)`: the binary length of `k`, with `ℓ(0) = 1`. -/
def ell (k : ℕ) : ℕ := max 1 (Nat.size k)

/-- `N_b(k)` for the 100 characters of `string.printable`. -/
abbrev wordCount (k : ℕ) : ℕ := Words.wordCount 100 k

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

/-- The action with identifier `a` on the menu (the inverse of `aid` on a good menu). -/
def actionOf (m : List Bytes) (a : ℕ) : Bytes := (m.find? (Installed.aid · == a)).getD []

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

/-- **The standard-model hypotheses of Phase 2** for the installation `I` with verifier formula
`vf` and registry `gs`: an installed menu, correct ground graphs, and the specifications (16) and
(14) read in ℕ. -/
structure StandardModel (m : List Bytes) (pad : Bool) (vf : Formula) (gs : List Formula)
    (I : Installation) : Prop where
  menu : Installed.menugood m = true
  ground : GroundSpec gs
  verifier : VerifierSpec pad gs vf
  ret : ReturnSpec I m

/-- The two principal installations over one verifier formula, registry and return formula: the
closed checker `S_*` and the contextual checker `D_loc`. -/
def principal (vf : Formula) (gs : List Formula) (R : Formula) : List Installation :=
  [.closed vf gs R, .contextual vf gs R]

/-- The decoder rejects every word of fewer than three bytes. The interpreter skips those trials
without decoding (`transition` in `definitions.py`), so adequacy needs this property. -/
def RejectsShort (I : Installation) : Prop := ∀ x w, w.length < 3 → I.decode x w = none

/-- Soundness in ℕ: every decoded end is true. -/
def Sound (I : Installation) : Prop := ∀ x w F, I.decode x w = some F → F.True'

/-! ## Leaf support and conservative support (Section 4) -/

namespace Tree

variable {G X Y : Type}

/-- The Kleisli extension `T[f]` of `T_G`: graft `f x` at every leaf `x`. -/
def graft : Tree G X → (X → Tree G Y) → Tree G Y
  | .leaf a, f => f a
  | .node d b U V, f => .node d b (graft U f) (graft V f)

/-- The leaf-support fold `supp`: leaves to singletons, guard nodes to binary union. -/
def supp : Tree G X → Set X
  | .leaf a => {a}
  | .node _ _ U V => supp U ∪ supp V

end Tree

/-- The syntax `T^?_G X = μZ (X + 1 + G × Z × Z)` with a budget at each guard: a leaf, an opaque
piece of source, or a guard node. -/
inductive OTree (G X : Type) where
  | leaf (a : X)
  | unknown
  | node (d : ℕ) (b : G) (U V : OTree G X)

namespace OTree

variable {G X Y : Type}

/-- Grafting on `T^?_G`; an opaque node absorbs substitution. -/
def graft : OTree G X → (X → OTree G Y) → OTree G Y
  | leaf a, f => f a
  | unknown, _ => unknown
  | node d b U V, f => node d b (graft U f) (graft V f)

/-- A recognized tree as a tree without opaque nodes. -/
def ofTree : Tree G X → OTree G X
  | .leaf a => leaf a
  | .node d b U V => node d b (ofTree U) (ofTree V)

end OTree

/-- `H(X) = P_f X + {⊤}`: a known set of labels, or `⊤`. -/
inductive HSet (X : Type) where
  | known (U : Set X)
  | top

namespace HSet

variable {X Y : Type}

/-- The unit of `H`: a singleton. -/
def pure (a : X) : HSet X := known {a}

/-- Binary join: union on known sets, with `⊤` absorbing. -/
def join : HSet X → HSet X → HSet X
  | known U, known V => known (U ∪ V)
  | _, _ => top

open Classical in
/-- Substitution in `H`: `⊤[f] = ⊤` and `U[f] = ⋁_{x ∈ U} f(x)`. -/
noncomputable def bind (u : HSet X) (f : X → HSet Y) : HSet Y :=
  match u with
  | top => top
  | known U =>
    if ∀ x ∈ U, ∃ V, f x = known V then known {y | ∃ x ∈ U, ∃ V, f x = known V ∧ y ∈ V}
    else top

/-- Relabelling along `h`: direct image on known sets. -/
def map (h : X → Y) : HSet X → HSet Y
  | known U => known (h '' U)
  | top => top

/-- The concretization `c_X`: `⊤` to the whole carrier, a known set to itself. -/
def conc : HSet X → Set X
  | known U => U
  | top => Set.univ

/-- A value of `H(X)` in the image of `P_f X + {⊤}`: `⊤`, or a finite inhabited known set. -/
def Finite : HSet X → Prop
  | known U => U.Finite ∧ U.Nonempty
  | top => True

end HSet

/-- The conservative-support fold `α : T^?_G ⇒ H`: a leaf to its singleton, an opaque node to
`⊤`, a guard to `∨`. -/
def alpha {G X : Type} : OTree G X → HSet X
  | .leaf a => .pure a
  | .unknown => .top
  | .node _ _ U V => (alpha U).join (alpha V)

/-- `c_A` at the installed menu `A`: `⊤` to `A`, a known set to itself. -/
def concMenu (m : List Bytes) : HSet Bytes → Set Bytes
  | .known U => U
  | .top => {a | a ∈ m}

/-- The source parser into `T^?_G`: the recognized syntax view, or one opaque node for a
whole-body rejection. -/
def parseOpaque (m : List Bytes) (t : Bytes) : OTree Bytes Bytes :=
  match treeview m t with
  | some (_, T) => .ofTree T
  | none => .unknown

/-! ## The writer-exception lift of the stage composite (Appendix E) -/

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

/-- Forgetting the log, `M^W_A ⇒ M_A`. -/
def erase (u : WE A X) : A ⊕ X := u.2

end WE

/-- The trial events of the scan (6) for the target `H` at budget `k`, through the accepting rank
or exhaustion, and whether it accepted. -/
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

/-! ## Evidence wires (Definition 9) -/

/-- A decoder over a base `Γ` of frames: the end printed by a word at a frame, if any. -/
abbrev Decoder (Γ : Type) : Type := Γ → Bytes → Option Formula

/-- **The evidence wire** `Ev^D_n(H)`: the inputs `(x, w)` with `|w| ≤ n` whose end at `x` is
`H(x)`. -/
def Ev {Γ : Type} (D : Decoder Γ) (n : ℕ) (H : Γ → Formula) : Set (Γ × Bytes) :=
  {p | p.2.length ≤ n ∧ D p.1 p.2 = some (H p.1)}

/-- The checker reindexed along `v : Δ → Γ`. -/
def reindex {Γ Δ : Type} (D : Decoder Γ) (v : Δ → Γ) : Decoder Δ := fun d w => D (v d) w

/-- The pullback `v^* S` of a set over `Γ` along `v : Δ → Γ`. -/
def pullback {Γ Δ : Type} (v : Δ → Γ) (S : Set (Γ × Bytes)) : Set (Δ × (Γ × Bytes)) :=
  {q | q.2 ∈ S ∧ v q.1 = q.2.1}

/-- The fibre `Cert_n(H)(x)` of the evidence wire over the frame `x`. -/
def Cert {Γ : Type} (D : Decoder Γ) (n : ℕ) (H : Γ → Formula) (x : Γ) : Set Bytes :=
  {w | (x, w) ∈ Ev D n H}

/-- A **proof transformation** at the frame `x` (Section 3), from the evidence of `H` under `D` to
that of `H'` under `D'`: a monotone grade function `ρ` and maps from the fibre at grade `n` to the
fibre at grade `ρ n` that commute with the grade inclusions. -/
structure ProofTransformation {Γ : Type} (D D' : Decoder Γ) (H H' : Γ → Formula) (x : Γ) where
  ρ : ℕ → ℕ
  mono : Monotone ρ
  map : (n : ℕ) → Cert D n H x → Cert D' (ρ n) H' x
  compat : ∀ n n' (w : Bytes) (h : w ∈ Cert D n H x) (h' : w ∈ Cert D n' H x), n ≤ n' →
    (map n' ⟨w, h'⟩ : Bytes) = map n ⟨w, h⟩

/-! ## Finite support (Section 8) -/

/-- The exception set `E_k = {t : L_k(t) ≠ a_r}` of the installation `I`. -/
def exceptions (I : Installation) (m : List Bytes) (k : ℕ) : Set Bytes :=
  {t | ladderMap I m k (ladder k m, t) ≠ dflt m}

/-- The subterm of `u` at the first occurrence of the free slot `j` in the pattern `t`, under
`depth` binders. -/
def termSlot (j depth : ℕ) : Term → Term → Option Term
  | .var i, u => if i = depth + j then some u else none
  | .succ a, .succ a' | .dec a, .dec a' | .len a, .len a' | .d a, .d a'
  | .beta a, .beta a' => termSlot j depth a a'
  | .add a b, .add a' b' | .mul a b, .mul a' b' | .cat a b, .cat a' b'
  | .quot a b, .quot a' b' | .inst a b, .inst a' b' =>
    termSlot j depth a a' <|> termSlot j depth b b'
  | .good a b c e, .good a' b' c' e' =>
    termSlot j depth a a' <|> termSlot j depth b b' <|> termSlot j depth c c' <|>
      termSlot j depth e e'
  | _, _ => none

/-- `termSlot` on formulas. -/
def formulaSlot (j : ℕ) : ℕ → Formula → Formula → Option Term
  | depth, .eq a b, .eq a' b' | depth, .lt a b, .lt a' b' =>
    termSlot j depth a a' <|> termSlot j depth b b'
  | depth, .imp p q, .imp p' q' | depth, .and p q, .and p' q' | depth, .or p q, .or p' q' =>
    formulaSlot j depth p p' <|> formulaSlot j depth q q'
  | depth, .all p, .all p' | depth, .ex p, .ex p' => formulaSlot j (depth + 1) p p'
  | _, _, _ => none

/-- The partial inverse `u_k` of the joint-query map at the caller `s`: read the partner term at
slot `1` of the first conjunct, decode it, and keep `(t, a)` with `a ∈ A⁻` when `J_a(s, t)`
reproduces the whole sentence. -/
def unquery (R : Formula) (m : List Bytes) (s : Bytes) : Formula → Option (Bytes × Bytes)
  | .and X Y => do
    let T ← formulaSlot 1 0 R X
    let t ← unname T
    let a ← m.dropLast.find? fun a => queryJ R (s, t) (Installed.aid a) == .and X Y
    pure (t, a)
  | _ => none

/-- **The table algorithm** (9): decode every word `0 < |w| ≤ k` with the total end decoder,
apply `u_k`, and discard duplicate rows. The closed decoder ignores the frame. -/
def listing (I : Installation) (m : List Bytes) (k : ℕ) : List (Bytes × Bytes) :=
  ((searchWords k).filterMap fun w =>
    if w = [] then none else (I.decode (ladder k m, []) w).bind (unquery I.ret m (ladder k m)))
    |>.dedup

open Classical in
/-- **The least-cutoff search** of Corollary 23 below the certified upper cutoff `U`:
`max({0} ∪ {j : 1 ≤ j ≤ U, Out(L_j, B_j) ≠ (a, a)})`. Each test runs two terminating programs. -/
noncomputable def kmin (I : Installation) (m : List Bytes) (B : ℕ → Bytes) (a : Bytes)
    (U : ℕ) : ℕ :=
  (((List.range U).map (· + 1)).filter fun j => ¬ Coordinates I m (ladder j m) (B j) a).foldr
    max 0

/-- The sources on which every argument returns: the strategy set `𝒟` of Section 10. -/
def total (I : Installation) (m : List Bytes) : Set Bytes :=
  {s | ∀ t, ∃ a, Returns I m (s, t) a}

end CDEBot.Claims
