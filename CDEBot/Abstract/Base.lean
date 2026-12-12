import CDEBot.Abstract.Semantics

/-!
# Soundness of base certificates (M10)

A base certificate carries an ordinary Hilbert derivation in PA of the lowered graph translation
`(F°)ˡ` of its end. Every line of an accepted payload is valid in ℕ (`lines_valid`): the fourteen
schemes are valid (`scheme_valid`), and modus ponens and generalization preserve validity. With
correct ground graphs the translation `F°` is equivalent to `F` on formulas without template
arguments (`holds_tr`), so the end of an accepted base node is true.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Interpreter CDEBot.Claims

/-- Validity in ℕ: truth at every assignment. -/
def Valid (f : Formula) : Prop := ∀ ρ, f.Holds ρ

theorem frees_eq (v : ℕ) (f : Formula) :
    f.frees v = f.anyVar (fun d q => q == d + v) 0 := by
  unfold Formula.frees
  congr 1
  funext d q
  rw [Nat.add_comm]

theorem holds_update_of_not_frees {p : Formula} {v : ℕ} (h : p.frees v = false) (ρ : ℕ → ℕ)
    (k : ℕ) : p.Holds (Function.update ρ v k) ↔ p.Holds ρ := by
  refine holds_congr p 0 _ _ (fun _ h => absurd h (Nat.not_lt_zero _)) fun i hi => ?_
  have hiv : i ≠ v := by
    rintro rfl
    rw [frees_eq] at h
    simp [h] at hi
  simp [hiv]

/-- **The fourteen schemes are valid in ℕ.** -/
theorem scheme_valid {j : ℕ} {args : List SArg} {e : Formula} (h : scheme j args = some e) :
    Valid e := by
  unfold scheme at h
  split at h
  · obtain rfl := Option.some.inj h
    intro ρ; simp only [Formula.Holds]; tauto
  · obtain rfl := Option.some.inj h
    intro ρ; simp only [Formula.Holds]; tauto
  · obtain rfl := Option.some.inj h
    intro ρ; simp only [Formula.Holds, Formula.neg]; tauto
  · obtain rfl := Option.some.inj h
    intro ρ
    simp only [Formula.Holds, holds_general, holds_subst0]
    exact fun hh => hh _
  · split at h
    · simp at h
    · rename_i hv
      obtain rfl := Option.some.inj h
      intro ρ
      simp only [Formula.Holds, holds_general]
      intro hh hp k
      exact hh k ((holds_update_of_not_frees (Bool.eq_false_iff.mpr hv) ρ k).2 hp)
  · obtain rfl := Option.some.inj h
    intro ρ; simp [Formula.Holds]
  · obtain rfl := Option.some.inj h
    intro ρ
    simp only [Formula.Holds, holds_subst0]
    intro he
    rw [he]
    exact id
  · obtain rfl := Option.some.inj h
    intro ρ; simp [Formula.Holds, Term.value]
  · obtain rfl := Option.some.inj h
    intro ρ; simp [Formula.Holds, Formula.neg, Term.value]
  · obtain rfl := Option.some.inj h
    intro ρ; simp [Formula.Holds, Term.value]
  · obtain rfl := Option.some.inj h
    intro ρ; simp [Formula.Holds, Term.value]; omega
  · obtain rfl := Option.some.inj h
    intro ρ; simp [Formula.Holds, Term.value]
  · obtain rfl := Option.some.inj h
    intro ρ; simp [Formula.Holds, Term.value, Nat.mul_succ]
  · obtain rfl := Option.some.inj h
    intro ρ
    simp only [Formula.Holds, Formula.lconj, Formula.neg, holds_general, holds_subst0,
      Term.value, Function.update_self, Function.update_idem]
    intro hh k
    apply Classical.byContradiction
    intro hk
    apply hh
    intro hz hs
    apply hk
    clear hk hh
    induction k with
    | zero => exact hz
    | succ k ih => exact hs k ih
  · simp at h

theorem mem_of_getLast? {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) : a ∈ l := by
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨ys, rfl⟩ := h
  simp

/-- **Every line of an accepted payload is valid in ℕ.** -/
theorem lines_valid (w : Bytes) : ∀ (fuel : ℕ) (ds : List Decl) (ls : List Formula) (p : ℕ)
    (out : List Formula), Payload.lines w fuel ds ls p = some out → (∀ f ∈ ls, Valid f) →
      ∀ f ∈ out, Valid f := by
  intro fuel
  induction fuel with
  | zero => intro ds ls p out h; simp [Payload.lines] at h
  | succ fuel ih =>
    intro ds ls p out h hls
    simp only [Payload.lines] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact hls
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, _, h⟩ := h
        split at h
        · simp at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨q, sig⟩, _, h⟩ := h
          split at h
          · simp at h
          · simp only [Option.bind_eq_some_iff] at h
            obtain ⟨⟨q', body⟩, _, t, _, h⟩ := h
            exact ih _ _ _ _ h hls
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨q, j⟩, _, ⟨q2, hh⟩, _, ⟨q3, expected⟩, hexp, ⟨q4, e⟩, _, actual, _, h⟩ := h
        split at h
        · rename_i hc
          obtain ⟨rfl, -⟩ := hc
          refine ih _ _ _ _ h ?_
          intro f hf
          rcases List.mem_append.1 hf with hf | hf
          · exact hls f hf
          · rw [List.mem_singleton.1 hf]
            -- the expected line is valid
            split at hexp
            · simp only [Option.bind_eq_some_iff] at hexp
              obtain ⟨sig, _, hexp⟩ := hexp
              split at hexp
              · simp at hexp
              · simp only [Option.pure_def, Option.bind_eq_some_iff] at hexp
                obtain ⟨⟨q5, args⟩, _, e', he', hexp⟩ := hexp
                simp only [Option.some.injEq, Prod.mk.injEq] at hexp
                rw [← hexp.2]
                exact scheme_valid he'
            · split at hexp
              · simp only [Option.bind_eq_some_iff] at hexp
                obtain ⟨li, hli, prem, hprem, hexp⟩ := hexp
                split at hexp
                · rename_i a b
                  split at hexp
                  · rename_i hab
                    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hexp
                    rw [← hexp.2]
                    intro ρ
                    have hi := hls _ (List.mem_of_getElem? hli) ρ
                    have hp := hls _ (List.mem_of_getElem? hprem) ρ
                    subst hab
                    exact hi hp
                  · simp at hexp
                · simp at hexp
              · split at hexp
                · simp only [Option.bind_eq_some_iff] at hexp
                  obtain ⟨l, hl, hexp⟩ := hexp
                  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hexp
                  rw [← hexp.2]
                  intro ρ
                  rw [holds_general]
                  exact fun k => hls _ (List.mem_of_getElem? hl) _
                · simp at hexp
        · simp at h

/-- **Base acceptance proves a valid target.** -/
theorem payload_valid {w : Bytes} {target : Formula} (h : payload w target = true) :
    Valid target := by
  unfold payload at h
  split at h
  · rename_i ls hls
    have hl : ls.getLast? = some target := by simpa using h
    exact lines_valid w _ _ _ _ _ hls (by simp) _ (mem_of_getLast? hl)
  · simp at h

/-! ## The graph translation -/

/-- A term without template arguments. -/
def tNoParam : Term → Prop
  | .var _ | .zero => True
  | .succ t | .dec t | .len t | .d t | .beta t => tNoParam t
  | .add t u | .mul t u | .cat t u | .quot t u | .inst t u => tNoParam t ∧ tNoParam u
  | .good a b c e => tNoParam a ∧ tNoParam b ∧ tNoParam c ∧ tNoParam e
  | .param _ => False

/-- A formula without template arguments. -/
def fNoParam : Formula → Prop
  | .eq a b | .lt a b => tNoParam a ∧ tNoParam b
  | .falsum => True
  | .imp p q | .and p q | .or p q => fNoParam p ∧ fNoParam q
  | .all p | .ex p => fNoParam p
  | .param _ => False

theorem cons_add_lit (k : ℕ) (ρ : ℕ → ℕ) (i n : ℕ) (h : 0 < n) :
    Env.cons k ρ (i + n) = ρ (i + (n - 1)) := by
  rw [cons_pos k ρ (by omega)]
  congr 1
  omega

/-- A child graph inside a value graph: shifted past the witnesses and instantiated at its
witness. -/
theorem holds_child (ρ : ℕ → ℕ) (b j : ℕ) (g : Formula) :
    ((g.shift b 1).instantiate (.var j)).Holds ρ ↔
      g.Holds (Env.cons (ρ j) fun i => ρ (i + b)) := by
  rw [holds_instantiate, holds_shift]
  have e : (fun i => if 1 ≤ i then Env.cons ((Term.var j).value ρ) ρ (i + b)
      else Env.cons ((Term.var j).value ρ) ρ i) = Env.cons (ρ j) fun i => ρ (i + b) := by
    funext i
    rcases i with _ | i
    · simp [Term.value]
    · simp only [Nat.le_add_left, ↓reduceIte, cons_succ]
      rw [show i + 1 + b = i + b + 1 by omega, cons_succ]
  rw [e]

section Registry

variable {gs : List Formula} (hg : GroundSpec gs) (ρ : ℕ → ℕ)
include hg

theorem holds_registry (n : ℕ) (hn : n < 8) (args : List Term)
    (ha : args.length = graphArity.getD n 0) :
    (registry gs n args).Holds ρ ↔ (graphAt gs n).Holds (env (args.map fun t => t.value ρ)) := by
  unfold registry
  exact holds_many_env ρ args _ (by rw [ha]; exact hg.1 n hn)

theorem holds_registry0 (a b c : Term) :
    (registry gs 0 [a, b, c]).Holds ρ ↔ c.value ρ = catCode (a.value ρ) (b.value ρ) := by
  rw [holds_registry hg ρ 0 (by omega) _ rfl]; exact hg.2.1 _ _ _

theorem holds_registry1 (a c : Term) :
    (registry gs 1 [a, c]).Holds ρ ↔ c.value ρ = wordnum (decimal (a.value ρ)) := by
  rw [holds_registry hg ρ 1 (by omega) _ rfl]; exact hg.2.2.1 _ _

theorem holds_registry2 (a c : Term) :
    (registry gs 2 [a, c]).Holds ρ ↔ c.value ρ = (numword (a.value ρ)).length := by
  rw [holds_registry hg ρ 2 (by omega) _ rfl]; exact hg.2.2.2.1 _ _

theorem holds_registry3 (a b c : Term) :
    (registry gs 3 [a, b, c]).Holds ρ ↔ c.value ρ = a.value ρ / b.value ρ := by
  rw [holds_registry hg ρ 3 (by omega) _ rfl]; exact hg.2.2.2.2.1 _ _ _

theorem holds_registry4 (a c : Term) :
    (registry gs 4 [a, c]).Holds ρ ↔ c.value ρ = instcode (a.value ρ) (a.value ρ) := by
  rw [holds_registry hg ρ 4 (by omega) _ rfl]; exact hg.2.2.2.2.2.1 _ _

theorem holds_registry5 (a b c : Term) :
    (registry gs 5 [a, b, c]).Holds ρ ↔ c.value ρ = instcode (a.value ρ) (b.value ρ) := by
  rw [holds_registry hg ρ 5 (by omega) _ rfl]; exact hg.2.2.2.2.2.2.1 _ _ _

theorem holds_registry6 (a c : Term) :
    (registry gs 6 [a, c]).Holds ρ ↔ c.value ρ = Guest.betaCode (a.value ρ) := by
  rw [holds_registry hg ρ 6 (by omega) _ rfl]; exact hg.2.2.2.2.2.2.2.1 _ _

theorem holds_registry7 (a b c e v : Term) :
    (registry gs 7 [a, b, c, e, v]).Holds ρ ↔
      v.value ρ =
        if Guest.goodCode (a.value ρ) (b.value ρ) (c.value ρ) (e.value ρ) then 1 else 0 := by
  rw [holds_registry hg ρ 7 (by omega) _ rfl]; exact hg.2.2.2.2.2.2.2.2 _ _ _ _ _

end Registry

/-- **The value graph is correct**: with correct ground graphs, `D_t(v)` holds exactly when slot
`0` is the value of `t` at the remaining slots. -/
theorem holds_graph {gs : List Formula} (hg : GroundSpec gs) :
    ∀ t : Term, tNoParam t → ∀ ρ : ℕ → ℕ,
      (graph gs t).Holds ρ ↔ ρ 0 = t.value fun i => ρ (i + 1) := by
  intro t ht
  induction t with
  | var i => intro ρ; simp [graph, Formula.Holds, Term.value]
  | zero => intro ρ; simp [graph, Formula.Holds, Term.value]
  | param j => exact absurd ht id
  | succ a ih =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_zero, cons_succ]
    simp [ih ht]
  | add a b iha ihb =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_zero, cons_succ]
    simp [iha ht.1, ihb ht.2]
  | mul a b iha ihb =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_zero, cons_succ]
    simp [iha ht.1, ihb ht.2]
  | cat a b iha ihb =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_zero, cons_succ]
    simp [iha ht.1, ihb ht.2, holds_registry0 hg, Term.value]
  | quot a b iha ihb =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_zero, cons_succ]
    simp [iha ht.1, ihb ht.2, holds_registry3 hg, Term.value]
  | inst a b iha ihb =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_zero, cons_succ]
    simp [iha ht.1, ihb ht.2, holds_registry5 hg, Term.value]
  | dec a ih =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_succ]
    simp [ih ht, holds_registry1 hg, Term.value]
  | len a ih =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_succ]
    simp [ih ht, holds_registry2 hg, Term.value]
  | d a ih =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_succ]
    simp [ih ht, holds_registry4 hg, Term.value]
  | beta a ih =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_succ]
    simp [ih ht, holds_registry6 hg, Term.value]
  | good a b c e iha ihb ihc ihe =>
    intro ρ
    simp only [graph, graphNode, List.length, List.zipIdx, List.foldr, Formula.existn,
      Formula.Holds, holds_child, Term.value, cons_zero, cons_succ]
    simp [iha ht.1, ihb ht.2.1, ihc ht.2.2.1, ihe ht.2.2.2, holds_registry7 hg, Term.value]

/-- **The graph translation is correct**: with correct ground graphs, `F°` is equivalent to `F`
on formulas without template arguments. -/
theorem holds_tr {gs : List Formula} (hg : GroundSpec gs) :
    ∀ f : Formula, fNoParam f → ∀ ρ : ℕ → ℕ, (tr gs f).Holds ρ ↔ f.Holds ρ := by
  intro f hf
  induction f with
  | eq a b =>
    intro ρ
    simp only [tr, Formula.existn, Formula.Holds, holds_child, Term.value, cons_zero, cons_succ,
      holds_graph hg a hf.1, holds_graph hg b hf.2]
    simp
  | lt a b =>
    intro ρ
    simp only [tr, Formula.existn, Formula.Holds, holds_child, Term.value, cons_zero, cons_succ,
      holds_graph hg a hf.1, holds_graph hg b hf.2]
    simp
  | falsum => intro ρ; rfl
  | param j => exact absurd hf id
  | imp p q ihp ihq => intro ρ; simp only [tr, Formula.Holds, ihp hf.1, ihq hf.2]
  | and p q ihp ihq => intro ρ; simp only [tr, Formula.Holds, ihp hf.1, ihq hf.2]
  | or p q ihp ihq => intro ρ; simp only [tr, Formula.Holds, ihp hf.1, ihq hf.2]
  | all p ih => intro ρ; simp only [tr, Formula.Holds, ih hf]
  | ex p ih => intro ρ; simp only [tr, Formula.Holds, ih hf]

/-- **An accepted base node has a true end**: its payload derives the lowered translation. -/
theorem true_of_payload {gs : List Formula} (hg : GroundSpec gs) {pl : Bytes} {F : Formula}
    (hF : fNoParam F) (h : payload pl (Formula.lower (tr gs F)) = true) (ρ : ℕ → ℕ) :
    F.Holds ρ :=
  (holds_tr hg F hF ρ).1 ((holds_lower _ ρ).1 (payload_valid h ρ))

end CDEBot.Abstract
