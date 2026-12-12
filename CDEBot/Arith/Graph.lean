import CDEBot.Arith.Semantics

/-!
# Value graphs and the graph translation in a model (M17b)

Let `o` interpret the eight ground symbols in `M` by the functions whose graphs are the registry
entries (`Realizes o gs`). Then the value graph `D_t(v)` of Appendix B holds exactly at the value
of `t` (`sat_graph`), and the graph translation `F°` is equivalent to `F` (`sat_tr`). The value
graph of a term is assembled by `graphNode` from the graphs of its children; `sat_graphNode`
reads such a node, given the values its children define.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] (o : Ops M)

/-! ## Children and nodes -/

/-- A child graph placed under binders: its value slot reads variable `k`, and its term slots are
moved up by `B`. -/
theorem sat_child (σ : ℕ → M) (g : Formula) (B k : ℕ) :
    sat o σ ((g.shift B 1).instantiate (.var k)) ↔ sat o (cons (σ k) (fun j => σ (j + B))) g := by
  have h : (fun i => if 1 ≤ i then cons (tval o σ (.var k)) σ (i + B)
      else cons (tval o σ (.var k)) σ i) = cons (σ k) (fun j => σ (j + B)) := by
    funext i
    rcases i with _ | i
    · rfl
    · simp only [show 1 ≤ i + 1 from by omega, ↓reduceIte, show i + 1 + B = i + B + 1 by omega,
        cons_succ]
  rw [sat_instantiate, sat_shift, h]

theorem sat_foldr_and {α : Type*} (σ : ℕ → M) (h : α → Formula) (core : Formula) :
    ∀ l : List α, sat o σ (l.foldr (fun p acc => .and (h p) acc) core) ↔
      (∀ p ∈ l, sat o σ (h p)) ∧ sat o σ core
  | [] => by simp
  | p :: l => by simp [sat, sat_foldr_and σ h core l, and_assoc]

theorem envM_reverse_lt {vals : List M} {y : M} {i : ℕ} (hi : i < vals.length) :
    envM (vals.reverse ++ [y]) i = vals[vals.length - 1 - i] := by
  unfold envM
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi),
    List.getElem?_reverse hi]
  simp [List.getElem?_eq_getElem (show vals.length - 1 - i < vals.length by omega)]

theorem envM_reverse_length {vals : List M} {y : M} :
    envM (vals.reverse ++ [y]) vals.length = y := by
  unfold envM
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- **A value-graph node** holds at `y` exactly when its core holds at the children's values
(the innermost witness first) and `y`, provided each child holds exactly at its value. -/
theorem sat_graphNode (ρ : ℕ → M) (y : M) (children : List Formula) (vals : List M)
    (hlen : vals.length = children.length)
    (hchild : ∀ (i : ℕ) (hi : i < children.length) (x : M),
      sat o (cons x ρ) children[i] ↔ x = vals[i]'(hlen ▸ hi))
    (core : Formula) (hcore : core.scope ≤ children.length + 1) :
    sat o (cons y ρ) (graphNode children core) ↔ sat o (envM (vals.reverse ++ [y])) core := by
  unfold graphNode
  dsimp only
  rw [sat_existn, ]
  simp only [sat_foldr_and, sat_child]
  have hmem : ∀ (P : Formula × ℕ → Prop), (∀ p ∈ children.zipIdx, P p) ↔
      ∀ (i : ℕ) (hi : i < children.length), P (children[i], i) := by
    intro P
    constructor
    · intro h i hi
      exact h _ (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
    · rintro h ⟨g, i⟩ hp
      obtain ⟨hi, hg⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
      simp only at hi hg
      subst hg
      exact h i hi
  rw [exists_congr fun σ => and_congr_right fun _ => and_congr_left fun _ => hmem _]
  dsimp only
  have hshift : ∀ σ : ℕ → M, (∀ j, σ (j + children.length) = cons y ρ j) →
      (fun j => σ (j + (children.length + 1))) = ρ := by
    intro σ hσ
    funext j
    rw [show j + (children.length + 1) = (j + 1) + children.length by omega, hσ]
    rfl
  constructor
  · rintro ⟨σ, hσ, hch, hc⟩
    refine (sat_congr o core _ _ fun i hi => ?_).mp hc
    rcases Nat.lt_or_ge i children.length with h | h
    · have := (hchild (children.length - 1 - i) (by omega) _).mp
        (by rw [← hshift σ hσ]; exact hch _ (by omega))
      rw [show children.length - 1 - (children.length - 1 - i) = i by omega] at this
      rw [this, envM_reverse_lt (by omega)]
      congr 1
      omega
    · obtain rfl : i = children.length := by omega
      rw [← hlen, envM_reverse_length, hlen, show children.length = 0 + children.length by omega,
        hσ]
      rfl
  · intro hc
    set σ : ℕ → M := fun j => if j < children.length + 1 then envM (vals.reverse ++ [y]) j
      else ρ (j - (children.length + 1)) with hσdef
    have hσ : ∀ j, σ (j + children.length) = cons y ρ j := by
      intro j
      rcases j with _ | j
      · simp only [hσdef, Nat.zero_add, Nat.lt_add_one, ↓reduceIte, cons_zero]
        rw [← hlen, envM_reverse_length]
      · simp only [hσdef, show ¬ j + 1 + children.length < children.length + 1 by omega,
          ↓reduceIte, cons_succ]
        congr 1
        omega
    refine ⟨σ, hσ, fun i hi => ?_, ?_⟩
    · rw [hshift σ hσ]
      refine (hchild i hi _).mpr ?_
      simp only [hσdef, show children.length - 1 - i < children.length + 1 by omega, ↓reduceIte]
      rw [envM_reverse_lt (by omega)]
      congr 1
      omega
    · refine (sat_congr o core _ _ fun i hi => ?_).mpr hc
      simp only [hσdef, show i < children.length + 1 by omega, ↓reduceIte]

/-! ## The registry -/

/-- **The operations `o` are the functions whose graphs are the registry entries.** -/
structure Realizes (o : Ops M) (gs : List Formula) : Prop where
  scope : ScopeBound gs
  cat : ∀ a b v : M, sat o (envM [a, b, v]) (graphAt gs 0) ↔ v = o.cat a b
  dec : ∀ a v : M, sat o (envM [a, v]) (graphAt gs 1) ↔ v = o.dec a
  len : ∀ a v : M, sat o (envM [a, v]) (graphAt gs 2) ↔ v = o.len a
  quot : ∀ a b v : M, sat o (envM [a, b, v]) (graphAt gs 3) ↔ v = o.quot a b
  d : ∀ a v : M, sat o (envM [a, v]) (graphAt gs 4) ↔ v = o.d a
  inst : ∀ a b v : M, sat o (envM [a, b, v]) (graphAt gs 5) ↔ v = o.inst a b
  beta : ∀ a v : M, sat o (envM [a, v]) (graphAt gs 6) ↔ v = o.beta a
  good : ∀ a b c e v : M, sat o (envM [a, b, c, e, v]) (graphAt gs 7) ↔ v = o.good a b c e

theorem sat_registry {gs : List Formula} (h : ScopeBound gs) (σ : ℕ → M) {n : ℕ} (hn : n < 8)
    {args : List Term} (hlen : args.length = graphArity.getD n 0) :
    sat o σ (registry gs n args) ↔ sat o (envM (args.map (tval o σ))) (graphAt gs n) :=
  sat_many_env o σ args _ (by have := h n hn; unfold graphAt at this; omega)

variable {o}

/-- **The value graph holds exactly at the value of the term.** -/
theorem sat_graph {gs : List Formula} (hR : Realizes o gs) :
    ∀ t : Term, t.noParam = true → ∀ (ρ : ℕ → M) (y : M),
      (sat o (cons y ρ) (graph gs t) ↔ y = tval o ρ t) := by
  intro t
  induction t with
  | var i => intros; exact Iff.rfl
  | zero => intros; exact Iff.rfl
  | param _ => intro h; simp [Term.noParam] at h
  | succ a ih =>
    intro hp ρ y
    rw [graph, sat_graphNode o ρ y _ [tval o ρ a] rfl
      (fun i hi x => by obtain rfl : i = 0 := by simp at hi; omega
                        exact ih hp ρ x) _ (by simp [Formula.scope, Term.scope])]
    simp [envM, sat, tval]
  | add a b iha ihb | mul a b iha ihb =>
    intro hp ρ y
    simp only [Term.noParam, Bool.and_eq_true] at hp
    rw [graph, sat_graphNode o ρ y _ [tval o ρ a, tval o ρ b] rfl
      (fun i hi x => by
        rcases i with _ | _ | i
        · exact iha hp.1 ρ x
        · exact ihb hp.2 ρ x
        · simp at hi) _ (by simp [Formula.scope, Term.scope])]
    simp [envM, sat, tval]
  | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    intro hp ρ y
    simp only [Term.noParam, Bool.and_eq_true] at hp
    rw [graph, sat_graphNode o ρ y _ [tval o ρ a, tval o ρ b] rfl
      (fun i hi x => by
        rcases i with _ | _ | i
        · exact iha hp.1 ρ x
        · exact ihb hp.2 ρ x
        · simp at hi) _
      (scope_registry hR.scope (by decide) rfl (by simp [Term.scope])),
      sat_registry o hR.scope _ (by decide) rfl]
    simp [envM, tval, hR.cat, hR.quot, hR.inst]
  | dec a ih | len a ih | d a ih | beta a ih =>
    intro hp ρ y
    rw [graph, sat_graphNode o ρ y _ [tval o ρ a] rfl
      (fun i hi x => by obtain rfl : i = 0 := by simp at hi; omega
                        exact ih hp ρ x) _
      (scope_registry hR.scope (by decide) rfl (by simp [Term.scope])),
      sat_registry o hR.scope _ (by decide) rfl]
    simp [envM, tval, hR.dec, hR.len, hR.d, hR.beta]
  | good a b c e iha ihb ihc ihe =>
    intro hp ρ y
    simp only [Term.noParam, Bool.and_eq_true] at hp
    rw [graph, sat_graphNode o ρ y _ [tval o ρ a, tval o ρ b, tval o ρ c, tval o ρ e] rfl
      (fun i hi x => by
        rcases i with _ | _ | _ | _ | i
        · exact iha hp.1.1.1 ρ x
        · exact ihb hp.1.1.2 ρ x
        · exact ihc hp.1.2 ρ x
        · exact ihe hp.2 ρ x
        · simp at hi; omega) _
      (scope_registry hR.scope (by decide) rfl (by simp [Term.scope])),
      sat_registry o hR.scope _ (by decide) rfl]
    simp [envM, tval, hR.good]

/-- The graph translation of an atom: the sides take their values. -/
theorem sat_trAtom {gs : List Formula} (hR : Realizes o gs) {a b : Term} (ha : a.noParam = true)
    (hb : b.noParam = true) (core : Formula) (R : M → M → Prop)
    (hcore : ∀ σ : ℕ → M, sat o σ core ↔ R (σ 1) (σ 0)) (ρ : ℕ → M) :
    sat o ρ (Formula.existn 2 (.and (((graph gs a).shift 2 1).instantiate (.var 1))
      (.and (((graph gs b).shift 2 1).instantiate (.var 0)) core))) ↔
      R (tval o ρ a) (tval o ρ b) := by
  rw [sat_existn]
  simp only [sat, sat_child, hcore]
  constructor
  · rintro ⟨σ, hσ, h1, h2, h3⟩
    have e : (fun j => σ (j + 2)) = ρ := funext hσ
    rw [e, sat_graph hR a ha] at h1
    rw [e, sat_graph hR b hb] at h2
    rwa [h1, h2] at h3
  · intro h
    exact ⟨cons (tval o ρ b) (cons (tval o ρ a) ρ), fun j => rfl,
      (sat_graph hR a ha _ _).mpr rfl, (sat_graph hR b hb _ _).mpr rfl, h⟩

/-- **The graph translation preserves truth** when the ground symbols are read by the functions
the registry defines. -/
theorem sat_tr {gs : List Formula} (hR : Realizes o gs) :
    ∀ f : Formula, f.noParam = true → ∀ ρ : ℕ → M, (sat o ρ (tr gs f) ↔ sat o ρ f) := by
  intro f
  induction f with
  | eq a b =>
    intro hf ρ
    simp only [Formula.noParam, Bool.and_eq_true] at hf
    exact sat_trAtom hR hf.1 hf.2 _ (· = ·) (fun _ => Iff.rfl) ρ
  | lt a b =>
    intro hf ρ
    simp only [Formula.noParam, Bool.and_eq_true] at hf
    exact sat_trAtom hR hf.1 hf.2 _ (· < ·) (fun _ => Iff.rfl) ρ
  | falsum => intros; exact Iff.rfl
  | param _ => intro hf; simp [Formula.noParam] at hf
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro hf ρ
    simp only [Formula.noParam, Bool.and_eq_true] at hf
    simp only [tr, sat, ihp hf.1, ihq hf.2]
  | all p ih => intro hf ρ; simp only [tr, sat]; exact forall_congr' fun x => ih hf _
  | ex p ih => intro hf ρ; simp only [tr, sat]; exact exists_congr fun x => ih hf _

end CDEBot.Arith
