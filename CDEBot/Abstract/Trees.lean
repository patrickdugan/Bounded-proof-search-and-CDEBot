import CDEBot.Abstract.Protection
import CDEBot.Abstract.Returns

/-!
# Runs of printed trees (M11, M12)

Every guard of a printed tree is a bounded scan, so the run of a printed tree halts at one of its
leaves against every argument (`returns_print`). A guard of identifier `p` with label `b` asks the
goal `Y_b`: by soundness an accepting word certifies that the partner returns `b` against the
tree. On the combs this gives the outcome `(a_r, a_r)` whenever the ladder defaults
(`coordinates_comb`).
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

variable {I : Installation} {m : List Bytes} {x : Frame}

/-! ## Scans and guards -/

/-- The test of one trial of a scan (`transition` in `definitions.py`). -/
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

/-- **The run of a located subtree** halts at one of its leaves. -/
theorem path_tree {p : Bytes} {T₀ : Tree Bytes Bytes} (hv : treeview m x.1 = some (p, T₀)) :
    ∀ (T : Tree Bytes Bytes) (o : ℕ), LocatedAt (compile 0 T₀) o T →
      ∃ a ∈ T.leaves, ∃ l, Path I m x (.pc o) (.halt (Installed.aid a)) l
  | .leaf a, o, h => ⟨a, by simp [Tree.leaves], _, .step (by simp [Config.IsHalt])
      (by rw [step_pc_of_treeview hv, h.leaf]) (.refl _)⟩
  | .node d b U V, o, h => by
    obtain ⟨hc, hU, hV⟩ := h.node
    have hs : Interpreter.step I m x (.pc o) =
        .scan b d 0 (.pc (o + 1)) (.pc (o + 1 + U.size)) p := by
      rw [step_pc_of_treeview hv, hc]
    obtain ⟨l, hl⟩ := path_scan_any (I := I) (m := m) (x := x) (q := b) (who := p) (k := d)
      (y := .pc (o + 1)) (n := .pc (o + 1 + U.size)) (Words.searchSize 100 d) 0 (by omega)
    split at hl
    · obtain ⟨a, ha, l', hl'⟩ := path_tree hv U (o + 1) hU
      exact ⟨a, by simp [Tree.leaves, ha], _, .step (by simp [Config.IsHalt]) hs (hl.trans hl')⟩
    · obtain ⟨a, ha, l', hl'⟩ := path_tree hv V _ hV
      exact ⟨a, by simp [Tree.leaves, ha], _, .step (by simp [Config.IsHalt]) hs (hl.trans hl')⟩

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

/-- **A printed tree returns one of its leaves** against every argument, under every
installation. -/
theorem returns_print (hm : Installed.menugood m = true) {p : Bytes} {T : Tree Bytes Bytes}
    (hP : Printed p m T) (t : Bytes) :
    ∃ a ∈ T.leaves, Returns I m (print p T, t) (Installed.aid a) := by
  have hv : treeview m (print p T, t).1 = some (p, T.mapGuards (oppQuery p)) := treeview_print hP
  obtain ⟨a, ha, l, hl⟩ := path_tree (I := I) hv _ 0 (locatedAt_compile _)
  rw [leaves_mapGuards] at ha
  have ham := hP.labels.1 a ha
  exact ⟨a, ha, Path.returns (.step (by simp [Config.IsHalt]) (step_init_of_treeview hv) hl)
    (Installed.aid_mem_Icc hm ham).1 (Installed.aid_mem_Icc hm ham).2⟩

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

theorem ident_of_validid {p : Bytes} (hp : validid p m = true) : ident p = true := by
  simp only [validid, Bool.and_eq_true] at hp
  exact hp.1.1

/-! ## Menu positions -/

theorem act_eq {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ m.length) : act m i = m[i - 1] := by
  simp [act, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i - 1 < m.length by omega)]

theorem act_mem {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ m.length) : act m i ∈ m := by
  rw [act_eq hi hil]
  exact List.getElem_mem _

theorem act_mem_dropLast {i : ℕ} (hi : 1 ≤ i) (hil : i < m.length) : act m i ∈ m.dropLast := by
  rw [act_eq hi hil.le, ← List.getElem_dropLast (by simp; omega)]
  exact List.getElem_mem _

theorem act_ne_dflt (hm : Installed.menugood m = true) {i : ℕ} (hi : 1 ≤ i) (hil : i < m.length) :
    act m i ≠ dflt m := by
  intro e
  exact not_mem_dropLast_dflt hm (e ▸ act_mem_dropLast hi hil)

/-! ## The combs -/

theorem printed_comb' (hm : Installed.menugood m = true) {i : ℕ} {p : Bytes} (hi : 1 ≤ i)
    (hil : i < m.length) (hp : validid p m = true) (k : ℕ) (u : List Bool) :
    Printed p m (comb k (act m i) (dflt m) u) :=
  printed_comb hp (fun _ ha => Installed.ident_of_menugood hm ha) (act_mem hi hil.le)
    (dflt_mem hm) k u

/-- **The comb against the ladder.** When the ladder defaults against a comb, the comb's root
guard fails (an accepting word would certify that the ladder returns `a_i`), and every fallback
leaf returns `a_r`: the encounter coordinates at `a_r`. -/
theorem coordinates_comb (hm : Installed.menugood m = true) (hsound : Sound I)
    (hR : ReturnSpec I m) (hr : RejectsShort I) {i : ℕ} {p : Bytes} (hi : 1 ≤ i)
    (hil : i < m.length) (hp : validid p m = true) {k : ℕ} {u : List Bool}
    (hd : ladderMap I m k (ladder k m, combText p k (act m i) (dflt m) u) = dflt m) :
    Coordinates I m (ladder k m) (combText p k (act m i) (dflt m) u) (dflt m) := by
  set t := combText p k (act m i) (dflt m) u
  set s := ladder k m
  have hL : returnSet I m (s, t) = {dflt m} := by
    rw [actionAdequacy I m hm hr, hd]
  refine Prod.ext hL ?_
  have hP := printed_comb' hm hi hil hp k u
  have hv : treeview m (t, s).1 = some (p, (comb k (act m i) (dflt m) u).mapGuards (oppQuery p)) :=
    treeview_print hP
  obtain ⟨hc, -, hV⟩ := (locatedAt_compile ((comb k (act m i) (dflt m) u).mapGuards
    (oppQuery p))).node
  have hs : Interpreter.step I m (t, s) (.pc 0) =
      .scan (oppQuery p (act m i)) k 0 (.pc 1) (.pc 2) p := by
    rw [step_pc_of_treeview hv, hc]
    rfl
  obtain ⟨l, hl⟩ := path_scan_any (I := I) (m := m) (x := (t, s)) (q := oppQuery p (act m i))
    (who := p) (k := k) (y := .pc 1) (n := .pc 2) (Words.searchSize 100 k) 0 (by omega)
  have hno : ((List.range' 0 (Words.searchSize 100 k)).filterMap (Words.rankword k)).any
      (trial I m (t, s) (oppQuery p (act m i)) p) = false := by
    rw [filterMap_range'_zero, List.any_eq_false]
    intro w _ hw
    simp only [trial, decide_eq_true_eq] at hw
    obtain ⟨-, -, hdw⟩ := hw
    rw [eventgoal_opp _ _ (ident_of_validid hp) (ne_opp_of_validid hp) (act_mem hi hil.le)] at hdw
    have hY := returns_of_true hR (hsound _ _ _ hdw)
    have : act m i ∈ returnSet I m (s, t) := ⟨act_mem hi hil.le, hY⟩
    rw [hL, Set.mem_singleton_iff] at this
    exact act_ne_dflt hm hi hil this
  rw [hno] at hl
  simp only [Bool.false_eq_true, ↓reduceIte] at hl
  obtain ⟨a, ha, l', hl'⟩ := path_tree (I := I) hv _ _ hV
  rw [leaves_mapGuards] at ha
  have hae : a = dflt m := leaves_combTail k _ _ u a ha
  subst hae
  exact returnSet_eq_singleton hm (dflt_mem hm)
    (.step (by simp [Config.IsHalt]) (step_init_of_treeview hv)
      (.step (by simp [Config.IsHalt]) hs (hl.trans hl')))

end CDEBot.Abstract
