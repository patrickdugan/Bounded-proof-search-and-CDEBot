import CDEBot.Statements.Interpreter.Config
import CDEBot.Statements.Guest.Literal

/-!
# The transition (20) and first-return traces (13) (Appendices A and D, M5)

`step I m x` is one transition `Δ_{D,v}` of the interpreter for the installation `I` at the
installed menu `m` and the frame `x = (s, t)` (`transition` in `definitions.py`, on decoded
configurations):

* the initial configuration dispatches to an exactly reprinted ladder over the menu, then to a
  recognized tree (canonical or literal), then to an `RM:` program, else to the sink;
* ladder stage `i` returns the last action at once; otherwise it skips an action outside `Ret(t)`
  and scans for the joint query of the action, continuing at stage `i + 1` on failure;
* tree counter `o` executes instruction `o` of `C_0(T)`: a return halts, a guard scans for its
  query with continuations `o + 1` and the false address;
* a scan tries the word of rank `j` (`(20)`): a word of fewer than three bytes, an unknown query
  or a mismatching end fails the trial; exhaustion takes the failure continuation;
* the register machine runs one instruction; halt and sink are fixed points.

`Trace I m x z a` is the arithmetic trace predicate `Tr_D` of (13) at the semantic level: `z`
starts at the initial configuration, steps without halting, and ends in `halt a`.

## Main results

* `trace_unique`: **first-return traces are unique**: two traces at one frame are equal and
  return the same action.
* `firstReturn_frame_injective`: the map `m : H_D → Γ` forgetting the trace is monic.
* `retCodes_subsingleton`: the computed return set `e(x)` has at most one element.
-/

namespace CDEBot.Interpreter

open Bytes Surface Guest

/-- Write `v` into register `i`, extending the vector with zeros. -/
def writeReg (mem : List ℕ) (i v : ℕ) : List ℕ :=
  (mem ++ List.replicate (i + 1 - mem.length) 0).set i v

/-- **One transition** `Δ_{D,v}` (20) at the frame `x`. -/
def step (I : Installation) (m : List Bytes) (x : Frame) : Config → Config
  | .init =>
    match ladread x.1 with
    | some (_, order) =>
      if order.length = m.length ∧ m.all (· ∈ order) then .stage 0 else initTree
    | none => initTree
  | .stage i =>
    match ladread x.1 with
    | none => .sink
    | some (k, order) =>
      match order[i]? with
      | none => .sink
      | some a =>
        if i + 1 = order.length then .halt (Installed.aid a)
        else if a ∈ ret order x.2 then
          .scan (jointQuery b!"L_k" a) k 0 (.halt (Installed.aid a)) (.stage (i + 1)) b!"L_k"
        else .stage (i + 1)
  | .pc o =>
    match treeview m x.1 with
    | none => .sink
    | some (p, T) =>
      match (compile 0 T)[o]? with
      | none => .sink
      | some (.ret a) => .halt (Installed.aid a)
      | some (.ask d q f) => .scan q d 0 (.pc (o + 1)) (.pc f) p
  | .scan q k j y n who =>
    match Words.rankword k j with
    | none => n
    | some w =>
      if 3 ≤ w.length ∧ (eventgoal I.ret x q who m).isSome ∧
          I.decode x w = eventgoal I.ret x q who m then y
      else .scan q k (j + 1) y n who
  | .rm o mem =>
    match readDecimal (x.1.drop 3) with
    | none => .sink
    | some prog =>
      match (unlist prog)[o]? with
      | none => .sink
      | some code =>
        match RMInstr.decode code with
        | some (.ret i) =>
          if h : 0 < mem.getD i 0 ∧ mem.getD i 0 ≤ m.length then
            .halt (Installed.aid (m[mem.getD i 0 - 1]'(by omega)))
          else .sink
        | some (.jz i j h) =>
          if mem.getD i 0 = 0 then .rm j mem else .rm h (writeReg mem i (mem.getD i 0 - 1))
        | some (.inc i j) => .rm j (writeReg mem i (mem.getD i 0 + 1))
        | none => .sink
  | .halt a => .halt a
  | .sink => .sink
where
  /-- After the ladder test: a recognized tree, else an `RM:` program, else the sink. -/
  initTree : Config :=
    if (treeview m x.1).isSome then .pc 0
    else if (rmProgram x.1).isSome then .rm 0 [wordnum x.1, wordnum x.2]
    else .sink

/-- The step relation of a trace: a non-halting configuration followed by its successor. -/
def Steps (I : Installation) (m : List Bytes) (x : Frame) (c c' : Config) : Prop :=
  ¬c.IsHalt ∧ c' = step I m x c

instance (I : Installation) (m : List Bytes) (x : Frame) :
    DecidableRel (Steps I m x) := fun _ _ => by
  unfold Steps; infer_instance

/-- **First-return traces** (13): `z = [c₀, …, c_m]` with `c₀` initial, `c_m = halt a` for a menu
position `1 ≤ a ≤ r`, and `c_{j+1} = Δ(c_j)` with `c_j` not halting for `j < m`. -/
def Trace (I : Installation) (m : List Bytes) (x : Frame) (z : List Config) (a : ℕ) : Prop :=
  z.head? = some .init ∧ z.getLast? = some (.halt a) ∧ 1 ≤ a ∧ a ≤ m.length ∧
    z.IsChain (Steps I m x)

instance (I : Installation) (m : List Bytes) (x : Frame) (z : List Config) (a : ℕ) :
    Decidable (Trace I m x z a) := by
  unfold Trace; infer_instance

/-- Two step chains from one configuration that both end in a halting configuration coincide. -/
theorem chain_halt_unique {I : Installation} {m : List Bytes} {x : Frame} :
    ∀ {c : Config} {z z' : List Config},
      (c :: z).IsChain (Steps I m x) → (c :: z').IsChain (Steps I m x) →
      ((c :: z).getLast (List.cons_ne_nil _ _)).IsHalt →
      ((c :: z').getLast (List.cons_ne_nil _ _)).IsHalt → z = z'
  | c, [], [], _, _, _, _ => rfl
  | c, [], d' :: z', _, h', hl, _ => by
    rw [List.isChain_cons_cons] at h'
    exact absurd hl h'.1.1
  | c, d :: z, [], h, _, _, hl' => by
    rw [List.isChain_cons_cons] at h
    exact absurd hl' h.1.1
  | c, d :: z, d' :: z', h, h', hl, hl' => by
    rw [List.isChain_cons_cons] at h h'
    have hd : d = d' := h.1.2.trans h'.1.2.symm
    subst hd
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at hl hl'
    rw [chain_halt_unique h.2 h'.2 hl hl']

/-- **Uniqueness of first-return traces**: at one frame there is at most one trace, and it fixes
the returned action. -/
theorem trace_unique {I : Installation} {m : List Bytes} {x : Frame} {z z' : List Config}
    {a a' : ℕ} (h : Trace I m x z a) (h' : Trace I m x z' a') : z = z' ∧ a = a' := by
  obtain ⟨h0, hl, -, -, hc⟩ := h
  obtain ⟨h0', hl', -, -, hc'⟩ := h'
  match z, z', h0, h0' with
  | .init :: z, .init :: z', rfl, rfl =>
    have hlast : ((Config.init :: z).getLast (List.cons_ne_nil _ _)) = .halt a := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl
      exact Option.some.inj hl
    have hlast' : ((Config.init :: z').getLast (List.cons_ne_nil _ _)) = .halt a' := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl'
      exact Option.some.inj hl'
    have hz : z = z' := chain_halt_unique hc hc' (by rw [hlast]; trivial) (by rw [hlast']; trivial)
    subst hz
    refine ⟨rfl, ?_⟩
    rw [hlast] at hlast'
    exact Config.halt.inj hlast'

/-- The computation at `x` returns the action identifier `a`: `R_D(s, t, a) ↔ ∃z Tr_D(s, t, z, a)`
at the semantic level. -/
def Returns (I : Installation) (m : List Bytes) (x : Frame) (a : ℕ) : Prop :=
  ∃ z, Trace I m x z a

/-- The members of `H_D`: a frame, its first-return trace and the returned action. -/
structure FirstReturn (I : Installation) (m : List Bytes) where
  frame : Frame
  trace : List Config
  action : ℕ
  isTrace : Trace I m frame trace action

/-- **The map `m : H_D → Γ` is monic.** -/
theorem firstReturn_frame_injective (I : Installation) (m : List Bytes) :
    Function.Injective (FirstReturn.frame (I := I) (m := m)) := by
  rintro ⟨x, z, a, h⟩ ⟨x', z', a', h'⟩ hx
  simp only at hx
  subst hx
  obtain ⟨rfl, rfl⟩ := trace_unique h h'
  rfl

/-- The computed return set `e(s, t)` as action identifiers. -/
def retCodes (I : Installation) (m : List Bytes) (x : Frame) : Set ℕ := {a | Returns I m x a}

theorem retCodes_subsingleton (I : Installation) (m : List Bytes) (x : Frame) :
    (retCodes I m x).Subsingleton := by
  rintro a ⟨z, h⟩ a' ⟨z', h'⟩
  exact (trace_unique h h').2

/-- `e(s, t) ∈ Part(A)`: the menu actions returned at `x` (Definition 4). -/
def returnSet (I : Installation) (m : List Bytes) (x : Frame) : Set Bytes :=
  {a | a ∈ m ∧ Returns I m x (Installed.aid a)}

/-- The encounter `𝓔(x) = (e(x), e(τx))` (Proposition 6): the outcome pair. -/
def Out (I : Installation) (m : List Bytes) (s t : Bytes) : Set Bytes × Set Bytes :=
  (returnSet I m (s, t), returnSet I m (t, s))

/-- Observational equality `s ≃_D s'` (Definition 4): equal computed return sets against every
argument. -/
def ObsEq (I : Installation) (m : List Bytes) (s s' : Bytes) : Prop :=
  ∀ t, returnSet I m (s, t) = returnSet I m (s', t)

/-- Run at most `fuel` steps from `c`: the returned action identifier, if reached. -/
def run (I : Installation) (m : List Bytes) (x : Frame) : ℕ → Config → Option ℕ
  | _, .halt a => some a
  | 0, _ => none
  | fuel + 1, c => run I m x fuel (step I m x c)

/-- The trace of at most `fuel` steps from `c`, up to the first halt. -/
def traceFrom (I : Installation) (m : List Bytes) (x : Frame) : ℕ → Config → List Config
  | _, .halt a => [.halt a]
  | 0, c => [c]
  | fuel + 1, c => c :: traceFrom I m x fuel (step I m x c)

end CDEBot.Interpreter
