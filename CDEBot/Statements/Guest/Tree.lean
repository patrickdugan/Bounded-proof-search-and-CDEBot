import CDEBot.Statements.Bytes

/-!
# Guarded trees, their line structure, and instruction addresses (M3)

Appendix D works with decorated trees `T` built from `leaf(a)` and `node(d, b, U, V)`, where `d` is
a budget and `b` the label of the guard query; `U` is the true arm and `V` the false arm. They are
the terms of `T_G X = μZ (X + G × Z × Z)` of Section 4, decorated with a budget at each guard.

This file is independent of bytes. It has:

* `Tree G X` with `n(T)` (`Tree.size`), the leaf labels `L(T)` and the guard budgets `B(T)`;
* the body printer `E_j` at the level of classified lines (`ops`): each line is a leaf, a guard or
  an `else` at an indentation level;
* the parser `P_j`, for any classifier of lines (`parseWith`), with parse-after-print (18) and its
  converse (`parseWith_ops`, `eq_of_parseWith`);
* the compiler `C_o` and the address lemma (19) (`compile`, `length_compile`, `LocatedAt.node`).

`Guest/Canonical.lean` instantiates the classifier with the canonical byte lines.
-/

namespace CDEBot.Guest

/-- A decorated guarded tree: `leaf a`, or `node d b U V` with budget `d`, guard label `b`, true arm
`U` and false arm `V`. -/
inductive Tree (G X : Type) where
  | leaf (a : X)
  | node (d : ℕ) (b : G) (U V : Tree G X)
  deriving DecidableEq, Repr

namespace Tree

variable {G X : Type}

/-- `n(T)`: the number of nodes and leaves. -/
def size : Tree G X → ℕ
  | leaf _ => 1
  | node _ _ U V => 1 + U.size + V.size

/-- The leaf labels in preorder; `L(T)` of (10) is their set. -/
def leaves : Tree G X → List X
  | leaf a => [a]
  | node _ _ U V => U.leaves ++ V.leaves

/-- The guard labels in preorder. -/
def guards : Tree G X → List G
  | leaf _ => []
  | node _ b U V => b :: (U.guards ++ V.guards)

/-- The guard budgets in preorder; `B(T)` of (10) is their set. -/
def budgets : Tree G X → List ℕ
  | leaf _ => []
  | node d _ U V => d :: (U.budgets ++ V.budgets)

/-- Relabel the guards. -/
def mapGuards {G' : Type} (f : G → G') : Tree G X → Tree G' X
  | leaf a => leaf a
  | node d b U V => node d (f b) (U.mapGuards f) (V.mapGuards f)

@[simp] theorem leaves_mapGuards {G' : Type} (f : G → G') (T : Tree G X) :
    (T.mapGuards f).leaves = T.leaves := by
  induction T <;> simp_all [mapGuards, leaves]

@[simp] theorem guards_mapGuards {G' : Type} (f : G → G') (T : Tree G X) :
    (T.mapGuards f).guards = T.guards.map f := by
  induction T <;> simp_all [mapGuards, guards]

theorem size_pos (T : Tree G X) : 0 < T.size := by
  cases T <;> simp only [size] <;> omega

end Tree

/-- A classified line at an indentation level: a leaf, a guard with its budget and label, or an
`else`. -/
inductive Op (G X : Type) where
  | leaf (j : ℕ) (a : X)
  | guard (j d : ℕ) (b : G)
  | els (j : ℕ)
  deriving DecidableEq, Repr

variable {G X : Type}

/-- The indentation level of a classified line. -/
def Op.level : Op G X → ℕ
  | .leaf j _ => j
  | .guard j _ _ => j
  | .els j => j

/-- The body printer `E_j` of Appendix D on classified lines:
`E_j(leaf a) = [r_j(a)]` and `E_j(node(d, b, U, V)) = [g_j(d, b)] E_{j+1}(U) [e_j] E_{j+1}(V)`. -/
def ops : ℕ → Tree G X → List (Op G X)
  | j, .leaf a => [.leaf j a]
  | j, .node d b U V => .guard j d b :: (ops (j + 1) U ++ .els j :: ops (j + 1) V)

theorem ops_ne_nil (j : ℕ) (T : Tree G X) : ops j T ≠ [] := by
  cases T <;> simp [ops]

/-- The labels in a classified line of `E_j(T)` are labels of `T`. -/
theorem mem_ops {j : ℕ} {T : Tree G X} {o : Op G X} (h : o ∈ ops j T) :
    (∀ j' a, o = .leaf j' a → a ∈ T.leaves) ∧ (∀ j' d b, o = .guard j' d b → b ∈ T.guards) := by
  induction T generalizing j with
  | leaf a =>
    simp only [ops, List.mem_singleton] at h
    subst h
    simp [Tree.leaves]
  | node d b U V ihU ihV =>
    simp only [ops, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | rfl | h
    · simp [Tree.guards]
    · obtain ⟨h1, h2⟩ := ihU h
      exact ⟨fun j' a e => by simp [Tree.leaves, h1 j' a e],
        fun j' d b e => by simp [Tree.guards, h2 j' d b e]⟩
    · simp
    · obtain ⟨h1, h2⟩ := ihV h
      exact ⟨fun j' a e => by simp [Tree.leaves, h1 j' a e],
        fun j' d b e => by simp [Tree.guards, h2 j' d b e]⟩

/-- The parser `P_j` of Appendix D, for a classifier `cls` of lines. It consumes a first line before
descending and threads the residual suffix through the false arm. The fuel bounds the number of
lines read; `P_j` itself uses the length of its input (`parse`). -/
def parseWith {L : Type} (cls : L → Option (Op G X)) : ℕ → ℕ → List L → Option (Tree G X × List L)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, j, l :: v =>
    match cls l with
    | some (.leaf j' a) => if j' = j then some (.leaf a, v) else none
    | some (.guard j' d b) =>
      if j' = j then
        match parseWith cls fuel (j + 1) v with
        | some (U, e :: v') =>
          match cls e with
          | some (.els j'') =>
            if j'' = j then
              match parseWith cls fuel (j + 1) v' with
              | some (V, v'') => some (.node d b U V, v'')
              | none => none
            else none
          | _ => none
        | _ => none
      else none
    | _ => none

/-- `P_j`: the parser with as much fuel as there are lines. -/
def parse {L : Type} (cls : L → Option (Op G X)) (j : ℕ) (v : List L) :
    Option (Tree G X × List L) :=
  parseWith cls v.length j v

section Parse

variable {L : Type} (cls : L → Option (Op G X)) (render : Op G X → L)

/-- **Parse after print**, for any classifier that recognizes the printed lines of `T`. -/
theorem parseWith_ops (T : Tree G X) (j : ℕ) (v : List L) (fuel : ℕ)
    (hcls : ∀ o ∈ ops j T, cls (render o) = some o) (hfuel : (ops j T).length ≤ fuel) :
    parseWith cls fuel j ((ops j T).map render ++ v) = some (T, v) := by
  induction T generalizing j v fuel with
  | leaf a =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [ops] at hfuel; omega⟩
    have h := hcls (.leaf j a) (by simp [ops])
    simp [ops, parseWith, h]
  | node d b U V ihU ihV =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [ops] at hfuel; omega⟩
    simp only [ops, List.length_cons, List.length_append] at hfuel
    have hg := hcls (.guard j d b) (by simp [ops])
    have he := hcls (.els j) (by simp [ops])
    have hU : ∀ o ∈ ops (j + 1) U, cls (render o) = some o :=
      fun o ho => hcls o (by simp [ops, ho])
    have hV : ∀ o ∈ ops (j + 1) V, cls (render o) = some o :=
      fun o ho => hcls o (by simp [ops, ho])
    have eU := ihU (j + 1) (render (.els j) :: ((ops (j + 1) V).map render ++ v)) fuel hU
      (by omega)
    have eV := ihV (j + 1) v fuel hV (by omega)
    simp only [ops, List.map_cons, List.map_append, List.cons_append, List.append_assoc,
      parseWith, hg, ↓reduceIte, eU, he, eV]

/-- **The converse of parse after print.** If the classifier only accepts the lines it would print,
a successful parse reads a printed tree: `P_j(u) = (T, v)` gives `u = E_j(T) v`. -/
theorem eq_of_parseWith (hinv : ∀ l o, cls l = some o → l = render o) :
    ∀ (fuel j : ℕ) (u : List L) (T : Tree G X) (v : List L),
      parseWith cls fuel j u = some (T, v) → u = (ops j T).map render ++ v := by
  intro fuel
  induction fuel with
  | zero => intro j u T v h; simp [parseWith] at h
  | succ fuel ih =>
    intro j u T v h
    cases u with
    | nil => simp [parseWith] at h
    | cons l u =>
      simp only [parseWith] at h
      split at h
      · rename_i j' a hl
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          subst_vars
          simp [ops, hinv l _ hl]
        · simp at h
      · rename_i j' d b hl
        split at h
        · subst_vars
          split at h
          · rename_i U e v' hU
            split at h
            · rename_i j'' he
              split at h
              · subst_vars
                split at h
                · rename_i V v'' hV
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  rw [ih _ _ _ _ hU, ih _ _ _ _ hV, hinv l _ hl, hinv e _ he]
                  simp [ops]
                · simp at h
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h

/-- `P_j(E_j(T) v) = (T, v)` (18). -/
theorem parse_ops (T : Tree G X) (j : ℕ) (v : List L)
    (hcls : ∀ o ∈ ops j T, cls (render o) = some o) :
    parse cls j ((ops j T).map render ++ v) = some (T, v) :=
  parseWith_ops cls render T j v _ hcls (by simp)

end Parse

/-! ## Instruction addresses -/

/-- A tree instruction: return `a`, or ask the guard `b` at budget `d`, continuing at the next
address on success and at `f` on failure. -/
inductive Instr (G X : Type) where
  | ret (a : X)
  | ask (d : ℕ) (b : G) (f : ℕ)
  deriving DecidableEq, Repr

/-- The compiler `C_o` of (19) at base address `o`:
`C_o(leaf a) = [ret a]` and `C_o(node(d, b, U, V)) = [ask(d, b, f)] C_{o+1}(U) C_f(V)` with
`f = o + 1 + n(U)`. -/
def compile : ℕ → Tree G X → List (Instr G X)
  | _, .leaf a => [.ret a]
  | o, .node d b U V =>
    .ask d b (o + 1 + U.size) :: (compile (o + 1) U ++ compile (o + 1 + U.size) V)

/-- `|C_o(T)| = n(T)`, so the false child begins exactly at `f`. -/
@[simp] theorem length_compile (o : ℕ) (T : Tree G X) : (compile o T).length = T.size := by
  induction T generalizing o with
  | leaf a => rfl
  | node d b U V ihU ihV => simp [compile, Tree.size, ihU, ihV]; omega

/-- `T` is compiled at address `o` of the program `code`. -/
def LocatedAt (code : List (Instr G X)) (o : ℕ) (T : Tree G X) : Prop :=
  compile o T <+: code.drop o

theorem locatedAt_compile (T : Tree G X) : LocatedAt (compile 0 T) 0 T := by
  simp [LocatedAt]

theorem LocatedAt.leaf {code : List (Instr G X)} {o : ℕ} {a : X} (h : LocatedAt code o (.leaf a)) :
    code[o]? = some (.ret a) := by
  obtain ⟨r, hr⟩ := h
  have := congrArg (·[0]?) hr
  simp only [compile, List.cons_append, List.getElem?_cons_zero, List.getElem?_drop,
    Nat.add_zero] at this
  exact this.symm

/-- **The address lemma (19).** At a guard compiled at `o`, the instruction at `o` asks with false
target `f = o + 1 + n(U)`, the true arm is compiled at `o + 1` and the false arm at `f`. -/
theorem LocatedAt.node {code : List (Instr G X)} {o d : ℕ} {b : G} {U V : Tree G X}
    (h : LocatedAt code o (.node d b U V)) :
    code[o]? = some (.ask d b (o + 1 + U.size)) ∧ LocatedAt code (o + 1) U ∧
      LocatedAt code (o + 1 + U.size) V := by
  obtain ⟨r, hr⟩ := h
  simp only [compile, List.cons_append, List.append_assoc] at hr
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (·[0]?) hr
    simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
    exact this.symm
  · refine ⟨compile (o + 1 + U.size) V ++ r, ?_⟩
    have := congrArg (·.drop 1) hr
    simp only [List.drop_succ_cons, List.drop_zero, List.drop_drop] at this
    exact this
  · refine ⟨r, ?_⟩
    have h2 : List.drop (1 + U.size) (List.drop o code) = compile (o + 1 + U.size) V ++ r := by
      rw [← hr, show 1 + U.size = (compile (o + 1) U).length + 1 by simp; omega]
      simp
    rw [List.drop_drop, show o + (1 + U.size) = o + 1 + U.size by omega] at h2
    exact h2.symm

/-- The label of a return instruction. -/
def Instr.retLabel? : Instr G X → Option X
  | .ret a => some a
  | .ask .. => none

/-- The labels of the return instructions of `C_o(T)` are `L(T)`, in order. -/
theorem retLabels_compile (o : ℕ) (T : Tree G X) :
    (compile o T).filterMap Instr.retLabel? = T.leaves := by
  induction T generalizing o with
  | leaf a => rfl
  | node d b U V ihU ihV =>
    rw [compile, List.filterMap_cons_none rfl, List.filterMap_append, ihU, ihV]
    rfl

end CDEBot.Guest
