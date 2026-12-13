import CDEBot.Abstract.Search
import CDEBot.Abstract.Returns

/-!
# Runs of printed trees

Every guard of a printed tree is a bounded scan. A scan takes its success continuation exactly
when some searched word passes its trial (`path_scan_any`). When every test of a canonical print
misses, the run follows the failure branches and returns the failure leaf
(`returnSet_print_exhausted`). A guard of a valid identifier `p` with label `b` asks the goal
`Y_b`, which says that the partner returns `b` against the tree (`eventgoal_opp`).
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

variable {I : Installation} {m : List Bytes} {x : Frame}

/-! ## Scans and guards -/

/-- The test of one trial of a scan. -/
def trial (I : Installation) (m : List Bytes) (x : Frame) (q who w : Bytes) : Bool :=
  decide (3 ≤ w.length ∧ (eventgoal I.ret x q who m).isSome ∧
    I.decode x w = eventgoal I.ret x q who m)

/-- A scan from trial `j` takes its success continuation exactly when some remaining word passes
its trial, and otherwise its failure continuation. -/
theorem path_scan_any {q who : Bytes} {k : ℕ} {y n : Config} :
    ∀ d j, j + d = Words.searchSize 100 k →
      ∃ l, Path I m x (.scan q k j y n who)
        (if ((List.range' j d).filterMap (Words.rankword k)).any (trial I m x q who) then y
          else n) l := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have hw : Words.rankword k j = none :=
      Option.not_isSome_iff_eq_none.1 fun h' => by have := rankword_isSome_iff.1 h'; omega
    exact ⟨_, .step (by simp [Config.IsHalt]) (by simp [Interpreter.step, hw]) (.refl _)⟩
  | succ d ih =>
    intro j hj
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1
      (rankword_isSome_iff.2 (by omega : j < Words.searchSize 100 k))
    simp only [List.range'_succ, List.filterMap_cons, hw, List.any_cons]
    by_cases ht : trial I m x q who w = true
    · simp only [ht, Bool.true_or, ↓reduceIte]
      simp only [trial, decide_eq_true_eq] at ht
      exact ⟨_, .step (by simp [Config.IsHalt])
        (by simp only [Interpreter.step, hw]; exact ite_eq_left_of_eq_true _ _ (eq_true ht))
        (.refl _)⟩
    · simp only [ht, Bool.false_or]
      simp only [trial, decide_eq_true_eq] at ht
      obtain ⟨l, hl⟩ := ih (j + 1) (by omega)
      exact ⟨_, .step (by simp [Config.IsHalt])
        (by simp only [Interpreter.step, hw]; exact ite_eq_right_of_eq_false _ _ (eq_false ht)) hl⟩

theorem filterMap_range'_zero (k : ℕ) :
    (List.range' 0 (Words.searchSize 100 k)).filterMap (Words.rankword k) = searchWords k := by
  rw [← List.range_eq_range']
  rfl

/-- The leaf reached by taking every failed test in a tree. -/
def failureLeaf : Tree Bytes Bytes → Bytes
  | .leaf a => a
  | .node _ _ _ V => failureLeaf V

private theorem path_tree_exhausted {p : Bytes} {T₀ : Tree Bytes Bytes}
    (hv : treeview m x.1 = some (p, T₀)) :
    ∀ (T : Tree Bytes Bytes) (o : ℕ), LocatedAt (compile 0 T₀) o T →
      (∀ (d : ℕ), d ∈ T.budgets → ∀ (b : Bytes), b ∈ T.guards →
        (searchWords d).any (trial I m x b p) = false) →
      ∃ l, Path I m x (.pc o) (.halt (Installed.aid (failureLeaf T))) l
  | .leaf a, o, h, _ => ⟨_, .step (by simp [Config.IsHalt])
      (by rw [step_pc_of_treeview hv, h.leaf]; rfl) (.refl _)⟩
  | .node d b U V, o, h, hMiss => by
    obtain ⟨hc, _, hV⟩ := h.node
    have hs : Interpreter.step I m x (.pc o) =
        .scan b d 0 (.pc (o + 1)) (.pc (o + 1 + U.size)) p := by
      rw [step_pc_of_treeview hv, hc]
    obtain ⟨l, hl⟩ := path_scan_any (I := I) (m := m) (x := x) (q := b) (who := p) (k := d)
      (y := .pc (o + 1)) (n := .pc (o + 1 + U.size)) (Words.searchSize 100 d) 0 (by omega)
    rw [filterMap_range'_zero, hMiss d (by simp [Tree.budgets]) b (by simp [Tree.guards])] at hl
    obtain ⟨_, hLast⟩ := path_tree_exhausted hv V _ hV
      (fun i hi c hc' => hMiss i (by simp [Tree.budgets, hi]) c (by simp [Tree.guards, hc']))
    exact ⟨_, .step (by simp [Config.IsHalt]) hs (hl.trans hLast)⟩

/-- Uniform exhaustion of a canonical print's tests reaches its failure leaf. -/
theorem returnSet_print_exhausted (hm : Installed.menugood m = true) {p : Bytes}
    {T : Tree Bytes Bytes} (hP : Printed p m T) (t : Bytes)
    (hLeaf : failureLeaf (T.mapGuards (oppQuery p)) ∈ m)
    (hMiss : ∀ (d : ℕ), d ∈ (T.mapGuards (oppQuery p)).budgets →
      ∀ (b : Bytes), b ∈ (T.mapGuards (oppQuery p)).guards →
        (searchWords d).any (trial I m (print p T, t) b p) = false) :
    returnSet I m (print p T, t) = {failureLeaf (T.mapGuards (oppQuery p))} := by
  have hv : treeview m (print p T, t).1 = some (p, T.mapGuards (oppQuery p)) := treeview_print hP
  obtain ⟨_, h⟩ := path_tree_exhausted (I := I) hv _ 0 (locatedAt_compile _) hMiss
  exact returnSet_eq_singleton hm hLeaf
    (.step (by simp [Config.IsHalt]) (step_init_of_treeview hv) h)

/-! ## The goal of a guard -/

theorem identPrefix_ownQuery {p : Bytes} (hp : ident p = true) (a : Bytes) :
    identPrefix (ownQuery p a) = p :=
  identPrefix_append hp (by
    simp only [List.cons_append, List.nil_append, List.head?_cons, Option.mem_def,
      Option.some.injEq, forall_eq']
    decide)

theorem identPrefix_oppQuery (p b : Bytes) : identPrefix (oppQuery p b) = b!"opp" := by
  have e : oppQuery p b = b!"opp" ++ (b!"(" ++ (p ++ (b!".source) == " ++ b))) := rfl
  rw [e]
  exact identPrefix_append (by decide) (by
    simp only [List.cons_append, List.nil_append, List.head?_cons, Option.mem_def,
      Option.some.injEq, forall_eq']
    decide)

theorem oppQuery_inj {p a b : Bytes} (h : oppQuery p a = oppQuery p b) : a = b := by
  simpa [oppQuery] using h

/-- A guard of a valid identifier `p` asks the goal `Y_b` of its label. -/
theorem eventgoal_opp (R : Formula) (x : Frame) {p b : Bytes} (hp : ident p = true)
    (hpo : p ≠ b!"opp") : ∀ {l : List Bytes}, b ∈ l →
      eventgoal R x (oppQuery p b) p l = some (queryY R x (Installed.aid b))
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    have h1 : oppQuery p b ≠ ownQuery p a := by
      intro e
      have := congrArg identPrefix e
      rw [identPrefix_oppQuery, identPrefix_ownQuery hp] at this
      exact hpo this.symm
    simp only [eventgoal, h1, ↓reduceIte, otherQuery]
    by_cases hb : oppQuery p b = oppQuery p a
    · simp only [↓reduceIte, oppQuery_inj hb]
    · simp only [hb, ↓reduceIte]
      have : b ≠ a := fun e => hb (e ▸ rfl)
      exact eventgoal_opp R x hp hpo ((List.mem_cons.1 h).resolve_left this)

theorem ne_opp_of_validid {p : Bytes} (hp : validid p m = true) : p ≠ b!"opp" := by
  rintro rfl
  have hr : b!"opp" ∈ reserved := by decide
  simp [validid, hr] at hp

/-! ## Menu positions -/

theorem act_eq {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ m.length) : act m i = m[i - 1] := by
  simp [act, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i - 1 < m.length by omega)]

theorem act_mem {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ m.length) : act m i ∈ m := by
  rw [act_eq hi hil]
  exact List.getElem_mem _

end CDEBot.Abstract
