import CDEBot.Statements.Interpreter.Ladder

/-!
# Certified response rules and the selector

The selector uses the closed checker for both joint goals and for the proof carried by a
rule word. In the rule end, the target graph computes the selector's individual goal,
whereas the consequent asserts the opponent's return.
-/

namespace CDEBot.Guest.Selector

open Bytes Surface Interpreter

/-- The two actions for which the selector searches. -/
inductive Action where
  | coop
  | defect
  deriving DecidableEq, Repr

def Action.byte : Action → UInt8
  | .coop => 67
  | .defect => 68

def Action.label (a : Action) : Bytes := [a.byte]

def Action.id (a : Action) : ℕ := Installed.aid a.label

def Action.ofByte (b : UInt8) : Option Action :=
  if b = 67 then some .coop else if b = 68 then some .defect else none

/-- Surface terms from the guard signature, with slots `0, 1, 2` for `v, u, x`. -/
def guardTerm : Term → Bool
  | .var i => decide (i < 3)
  | .zero => true
  | .succ t | .dec t | .len t | .d t => guardTerm t
  | .add t u | .mul t u | .cat t u | .quot t u | .inst t u => guardTerm t && guardTerm u
  | .beta _ | .good _ _ _ _ | .param _ => false

/-- A guard is a conjunction of equalities and strict inequalities. -/
def guardShape : Formula → Bool
  | .eq t u | .lt t u => guardTerm t && guardTerm u
  | .and p q => guardShape p && guardShape q
  | _ => false

/-- Interpret a guard in the assignment induced by `∀ x ∀ u ∀ v`. -/
def guardTest (k u v : ℕ) (g : Formula) : Bool :=
  let ρ := env [v, u, k]
  match g with
  | .eq s t => decide (s.value ρ = t.value ρ)
  | .lt s t => decide (s.value ρ < t.value ρ)
  | .and p q => guardTest k u v p && guardTest k u v q
  | _ => false

/-- Guard evaluation agrees with surface truth on the guard grammar. -/
theorem guardTest_iff {k u v : ℕ} {g : Formula} (h : guardShape g = true) :
    guardTest k u v g = true ↔ g.Holds (env [v, u, k]) := by
  induction g with
  | eq s t => simp [guardTest, Formula.Holds]
  | lt s t => simp [guardTest, Formula.Holds]
  | and p q ihp ihq =>
    have hpq : guardShape p = true ∧ guardShape q = true := Bool.and_eq_true_iff.mp h
    simp [guardTest, Formula.Holds, ihp hpq.1, ihq hpq.2]
  | falsum | imp | or | all | ex | param => simp [guardShape] at h

structure Rule where
  action : Action
  guard : Formula
  proof : Bytes
  deriving DecidableEq, Repr

/-- A rule word consists of its action byte and two terminated hexadecimal fields. -/
def Rule.encode (q : Rule) : Bytes :=
  q.action.byte :: (Wire.xfield q.guard.encode ++ Wire.xfield q.proof)

/-- Read the action and both complete hexadecimal fields. -/
def Rule.fields (w : Bytes) : Option (Action × Bytes × Bytes) := do
  let head ← w.head?
  let a ← Action.ofByte head
  let (p, rawGuard) ← Wire.hexField w 1
  let (n, proof) ← Wire.hexField w p
  if n = w.length then some (a, rawGuard, proof) else none

/-- Decode the entire word, rejecting malformed fields, guards, and trailing bytes. -/
def Rule.decode (w : Bytes) : Option Rule := do
  let (a, rawGuard, proof) ← Rule.fields w
  let g ← readFormulaAll rawGuard
  if guardShape g then some ⟨a, g, proof⟩ else none

/-- The selector source has one isolated decimal budget field. -/
def source (k : ℕ) : Bytes := b!"SELECT(" ++ (decimal k ++ b!")")

def readBudget (s : Bytes) : Option ℕ := do
  let rest ← stripPrefix b!"SELECT(" s
  let k ← readCanonical (rest.take (rest.length - 1))
  if s = source k then some k else none

@[simp] theorem readBudget_source (k : ℕ) : readBudget (source k) = some k := by
  have ht : (decimal k ++ b!")").take ((decimal k ++ b!")").length - 1) = decimal k := by
    simp
  simp only [readBudget, source, stripPrefix_append, Option.bind_eq_bind, Option.bind_some,
    ht, readCanonical_decimal, ↓reduceIte]

/-- Arithmetic and certificate data shared by the selector and its opponents. `sourceCode`
recognizes source codes, and `targetGraph` has slots for `(r, u, v, a, e)` in that order. -/
structure Language where
  verifier : Formula
  registry : List Formula
  ret : Formula
  sourceCode : Formula
  targetGraph : Formula

def Language.installation (L : Language) : Installation :=
  .closed L.verifier L.registry L.ret

/-- `A_a(x,u,v)`. Under the two existential binders slots `0,1` are the target code and
the proof word. The outer slots `2,3,4` are `v,u,x`. -/
def Language.individualHit (L : Language) (a : Action) : Formula :=
  .ex (.ex (.and (.lt (.len (.var 1)) (.succ (.var 4)))
    (.and (L.targetGraph.many [Term.num (wordnum L.ret.encode), .var 3, .var 2,
      Term.num a.id, .var 0]) (L.verifier.many [.var 1, .var 0]))))

/-- The exact, closed sentence required of the proof carried by a rule word. -/
def Language.ruleEnd (L : Language) (q : Rule) : Formula :=
  .all (.all (.all (.imp
    (.and (L.sourceCode.many [.var 1]) (.and (L.sourceCode.many [.var 0])
      (.and q.guard (L.individualHit q.action))))
    (L.ret.many [.var 0, .var 1, Term.num q.action.id]))))

def Language.valid (L : Language) (q : Rule) : Bool :=
  guardShape q.guard &&
    decide (Surface.decode q.proof L.verifier L.registry false = some (L.ruleEnd q))

def Language.applies (L : Language) (x : Frame) (k : ℕ) (q : Rule) : Bool :=
  L.valid q && guardTest k (wordnum x.1) (wordnum x.2) q.guard &&
    (search L.installation x k (queryX L.ret x q.action.id)).isSome

/-- Try one rank of the rule search. -/
def Language.ruleAt (L : Language) (x : Frame) (k rank : ℕ) : Option Rule := do
  let w ← Words.rankword k rank
  let q ← Rule.decode w
  if L.applies x k q then some q else none

/-- The first applicable rule in shortlex order, if there is one. -/
def Language.winner (L : Language) (x : Frame) (k : ℕ) : Option Rule :=
  (List.range (Words.searchSize 100 k)).findSome? (L.ruleAt x k)

/-- The prefix through any applicable rule already determines the winner. -/
theorem Language.winner_of_ruleAt {L : Language} {x : Frame} {k rank : ℕ} {q : Rule}
    (hRank : rank < Words.searchSize 100 k) (hRule : L.ruleAt x k rank = some q) :
    ∃ j ≤ rank, ∃ winner, L.ruleAt x k j = some winner ∧ L.winner x k = some winner := by
  let ranks := List.range (rank + 1)
  have hMem : rank ∈ ranks := List.mem_range.mpr (Nat.lt_succ_self _)
  have hSome : (L.ruleAt x k rank).isSome := by rw [hRule]; rfl
  have hFound : (ranks.findSome? (L.ruleAt x k)).isSome :=
    List.findSome?_isSome_iff.mpr ⟨rank, hMem, hSome⟩
  obtain ⟨winner, hWin⟩ := Option.isSome_iff_exists.mp hFound
  have hPrefix : ranks <+: List.range (Words.searchSize 100 k) := by
    refine ⟨(List.range (Words.searchSize 100 k - (rank + 1))).map (rank + 1 + ·), ?_⟩
    rw [← List.range_add, Nat.add_sub_of_le (Nat.succ_le_of_lt hRank)]
  obtain ⟨j, hj, hAt⟩ := List.exists_of_findSome?_eq_some hWin
  exact ⟨j, Nat.le_of_lt_succ (List.mem_range.mp hj), winner, hAt,
    hPrefix.findSome?_eq_some hWin⟩

theorem Language.applies_of_ruleAt {L : Language} {x : Frame} {k rank : ℕ} {q : Rule}
    (h : L.ruleAt x k rank = some q) : L.applies x k q = true := by
  unfold ruleAt at h
  cases hw : Words.rankword k rank with
  | none => simp [hw] at h
  | some w =>
    cases hq : Rule.decode w with
    | none => simp [hw, hq] at h
    | some q' =>
      by_cases ha : L.applies x k q' = true
      · have he : q' = q := by simpa [hw, hq, ha] using h
        exact he ▸ ha
      · simp [hw, hq, ha] at h

/-- The two joint searches share their frame, budget, verifier, and return formula. -/
def Language.jointHit (L : Language) (x : Frame) (k : ℕ) (a : Action) : Bool :=
  (search L.installation x k (queryJ L.ret x a.id)).isSome

/-- Resolve the two joint hits. A rule search is needed only on a double hit. -/
def Language.select (L : Language) (x : Frame) (k : ℕ) : Bytes :=
  match L.jointHit x k .coop, L.jointHit x k .defect with
  | false, false => b!"E"
  | true, false => Action.coop.label
  | false, true => Action.defect.label
  | true, true => ((L.winner x k).map fun q => q.action.label).getD Action.coop.label

/-- Finite selection reduces to the response of each applicable rule in the prefix through
the supplied rank. `Response` can be interpreted at the frame in a model of arithmetic. -/
theorem Language.select_of_ruleAt {L : Language} {x : Frame} {k rank : ℕ} {q : Rule}
    (hRank : rank < Words.searchSize 100 k) (hAt : L.ruleAt x k rank = some q)
    (hHit : L.jointHit x k q.action = true)
    (Response : Action → Prop)
    (hResponse : ∀ j ≤ rank, ∀ r, L.ruleAt x k j = some r → Response r.action)
    (hDet : ∀ a b, Response a → Response b → a = b) :
    L.select x k = q.action.label := by
  obtain ⟨j, hj, r, hr, hWin⟩ := Language.winner_of_ruleAt hRank hAt
  have he := hDet _ _ (hResponse j hj r hr) (hResponse rank le_rfl q hAt)
  cases q with
  | mk action guard proof =>
    cases action with
    | coop => cases hd : L.jointHit x k .defect <;> simp [select, hHit, hd, hWin, he]
    | defect => cases hc : L.jointHit x k .coop <;> simp [select, hHit, hc, hWin, he]

/-- The menu of the three-action selector. -/
def menu : List Bytes := [b!"C", b!"D", b!"E"]

/-- Extend the closed interpreter with the selector print. Its bounded computation is one
transition. All its certificate calls use the return formula of the same language. -/
def Language.step (L : Language) (x : Frame) : Config → Config
  | .init =>
    match readBudget x.1 with
    | some k => .halt (Installed.aid (L.select x k))
    | none => Interpreter.step L.installation menu x .init
  | c => Interpreter.step L.installation menu x c

theorem Language.step_selector (L : Language) (k : ℕ) (t : Bytes) :
    L.step (source k, t) .init = .halt (Installed.aid (L.select (source k, t) k)) := by
  simp [step]

@[simp] theorem Language.step_halt (L : Language) (x : Frame) (a : ℕ) :
    L.step x (.halt a) = .halt a := rfl

/-- Return of a menu action from the extended interpreter, witnessed by an iteration count. -/
def Language.Returns (L : Language) (x : Frame) (a : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ menu.length ∧ ∃ n : ℕ, (L.step x)^[n] .init = .halt a

/-- The standard-model interpretation of the extended return predicate. -/
def Language.ReturnSpec (L : Language) : Prop :=
  L.ret.scope ≤ 3 ∧ ∀ x a,
    L.ret.Holds (env [wordnum x.1, wordnum x.2, a]) ↔ L.Returns x a

theorem Language.returns_unique {L : Language} {x : Frame} {a b : ℕ}
    (ha : L.Returns x a) (hb : L.Returns x b) : a = b := by
  have halt (a : ℕ) (n : ℕ) : (L.step x)^[n] (.halt a) = .halt a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, step_halt]
  have later {a b n j : ℕ} (hle : n ≤ j)
      (hn : (L.step x)^[n] .init = .halt a) (hj : (L.step x)^[j] .init = .halt b) : a = b := by
    obtain ⟨d, rfl⟩ := Nat.le.dest hle
    rw [Nat.add_comm n d, Function.iterate_add_apply, hn, halt] at hj
    exact Config.halt.inj hj
  obtain ⟨_, _, n, hn⟩ := ha
  obtain ⟨_, _, j, hj⟩ := hb
  rcases le_total n j with h | h
  · exact later h hn hj
  · exact (later h hj hn).symm

end CDEBot.Guest.Selector
