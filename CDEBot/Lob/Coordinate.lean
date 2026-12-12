import CDEBot.Lob.Scan

/-!
# Positive coordination from accepted scans (M14)

Operational facts about the encounters of Phase 3, for any installation that rejects short
words:

* `ladderMap_print`: against the print of a root `node(k, a_i, leaf a_i, V)` whose fallback leaves
  come after position `i` (a recognized opponent, or any text the recognizer `good` accepts), the
  actions `a_h`, `h < i`, are not possible returns, so the ladder commits to `a_i` once the scan
  for `J_{a_i}` succeeds;
* `coordinates_print`, `coordinates_recognized`: if moreover the opponent's root scan for
  `Y_{a_i}` succeeds, the encounter coordinates at `a_i`;
* `returnSet_ladder_perm`: a ladder print in another order of the menu returns its first action
  against a ladder print once the scan for the joint query succeeds;
* `menugood_perm`: installed menus are closed under permutation.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract CDEBot.Interpreter CDEBot.Guest CDEBot.Guest.Canonical

variable {I : Installation} {m : List Bytes}

/-! ## Printed opponents -/

theorem leaves_atBudget (k : ℕ) : ∀ T : Tree Bytes Bytes, (atBudget k T).leaves = T.leaves
  | .leaf _ => rfl
  | .node _ _ U V => by simp [atBudget, Tree.leaves, leaves_atBudget k U, leaves_atBudget k V]

theorem guards_atBudget (k : ℕ) : ∀ T : Tree Bytes Bytes, (atBudget k T).guards = T.guards
  | .leaf _ => rfl
  | .node _ _ U V => by simp [atBudget, Tree.guards, guards_atBudget k U, guards_atBudget k V]

/-- The printed opponent at budget `k` is a canonical print. -/
theorem printed_opponent {p ai : Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 ai (.leaf ai) T)) (k : ℕ) :
    Printed p m (.node k ai (.leaf ai) (atBudget k T)) := by
  refine ⟨h.validid, h.ident_menu, ?_⟩
  have := h.labels
  simp only [LabelsIn, Tree.leaves, Tree.guards, leaves_atBudget, guards_atBudget] at this ⊢
  exact this

theorem opponent_eq_print (p ai : Bytes) (T : Tree Bytes Bytes) (k : ℕ) :
    opponent p ai T k = print p (.node k ai (.leaf ai) (atBudget k T)) := rfl

/-! ## The ladder against a printed root at priority `i` -/

/-- The benchmark root and the first eligible ladder search have the same action.
The fallback may return the root action or an action later in the menu. -/
structure FirstEligible (m : List Bytes) (p : Bytes) (i : ℕ) (T : Tree Bytes Bytes) : Prop where
  pos : 1 ≤ i
  lt : i < m.length
  printed : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)
  noEarlier : ∀ a ∈ m.take (i - 1), a ∉ T.leaves

private theorem noEarlier_of_lower (hm : Installed.menugood m = true) {i : ℕ}
    {T : Tree Bytes Bytes} (hi : 1 ≤ i) (hlow : ∀ a ∈ T.leaves, a ∈ m.drop i) :
    ∀ a ∈ m.take (i - 1), a ∉ T.leaves := by
  intro a ha hLeaf
  have hDrop := hlow a hLeaf
  rw [show i = i - 1 + 1 by omega, ← List.drop_drop] at hDrop
  exact List.disjoint_take_drop (Installed.nodup_of_menugood hm) le_rfl ha
    (List.mem_of_mem_drop hDrop)

theorem FirstEligible.ofRecognized (hm : Installed.menugood m = true) {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (h : Recognized m p i T) : FirstEligible m p i T :=
  ⟨h.pos, h.lt, h.printed, noEarlier_of_lower hm h.pos h.lower⟩

/-- One-based position of the first action that appears among the benchmark's return labels.
The root itself is a return label, so a nondefault root bounds the result. -/
def firstEligibleIndex (m : List Bytes) (a : Bytes) (T : Tree Bytes Bytes) : ℕ :=
  m.findIdx (fun b => decide (b = a ∨ b ∈ T.leaves)) + 1

theorem firstEligibleIndex_spec {a : Bytes} {T : Tree Bytes Bytes}
    (ha : a ∈ m) :
    let h := firstEligibleIndex m a T - 1
    ∃ hlt : h < m.length, (m[h] = a ∨ m[h] ∈ T.leaves) ∧
      ∀ j : ℕ, (hj : j < h) → m[j] ≠ a ∧ m[j] ∉ T.leaves := by
  let eligible := fun b => decide (b = a ∨ b ∈ T.leaves)
  have hFound : m.findIdx eligible < m.length := by
    apply List.findIdx_lt_length.mpr
    exact ⟨a, ha, by simp [eligible]⟩
  dsimp only [firstEligibleIndex]
  simp only [Nat.add_sub_cancel]
  obtain ⟨h, hEarlier⟩ := (List.findIdx_eq hFound).mp rfl
  exact ⟨hFound, by simpa [eligible] using h,
    fun j hj => by simpa [eligible] using hEarlier j hj⟩

theorem firstEligibleIndex_le {i : ℕ} {T : Tree Bytes Bytes}
    (hi : 1 ≤ i) (hil : i < m.length) : firstEligibleIndex m (act m i) T ≤ i := by
  let eligible : Bytes → Bool := fun b => decide (b = act m i ∨ b ∈ T.leaves)
  have hAt : i - 1 < m.length := by omega
  have hYes : eligible m[i - 1] = true := by
    rw [← act_eq hi hil.le]
    simp [eligible]
  have hLe : m.findIdx eligible ≤ i - 1 := by
    apply Nat.le_of_not_gt
    intro h
    exact Bool.noConfusion ((List.not_of_lt_findIdx (p := eligible) h).symm.trans hYes)
  change m.findIdx eligible + 1 ≤ i
  omega

/-- The first eligible index is the root position exactly when no fallback leaf
precedes that position. -/
theorem firstEligibleIndex_eq_root {i : ℕ} {T : Tree Bytes Bytes}
    (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length) :
    firstEligibleIndex m (act m i) T = i ↔ ∀ a ∈ m.take (i - 1), a ∉ T.leaves := by
  let eligible : Bytes → Bool := fun b => decide (b = act m i ∨ b ∈ T.leaves)
  have hAt : i - 1 < m.length := by omega
  have hYes : eligible m[i - 1] = true := by
    rw [← act_eq hi hil.le]
    simp [eligible]
  have hPos : m.findIdx eligible + 1 = i ↔ m.findIdx eligible = i - 1 := by omega
  change m.findIdx eligible + 1 = i ↔ _
  rw [hPos, List.findIdx_eq hAt]
  constructor
  · rintro ⟨_, hPrev⟩ b hb hLeaf
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hb
    have hj' : j < i - 1 := by simp at hj; omega
    rw [List.getElem_take] at he
    have h := hPrev j hj'
    rw [he] at h
    simp [eligible, hLeaf] at h
  · intro hPrev
    refine ⟨hYes, fun j hj => ?_⟩
    have hj' : j < (m.take (i - 1)).length := by simp; omega
    have hmem : m[j] ∈ m.take (i - 1) := by
      simpa only [List.getElem_take] using List.getElem_mem hj'
    have hne : m[j] ≠ act m i := by
      intro he
      rw [act_eq hi hil.le] at he
      have hIndex := (Installed.nodup_of_menugood hm).getElem_inj.mp he
      omega
    simp [eligible, hne, hPrev _ hmem]

section Print

variable {p : Bytes} {i k : ℕ} {V : Tree Bytes Bytes}

/-- The actions before `a_i` are not possible returns of the print of `node(k, a_i, leaf a_i, V)`
when no leaf of `V` is earlier than the root action. -/
theorem not_mem_ret_print_of_noEarlier (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hEarly : ∀ a ∈ m.take (i - 1), a ∉ V.leaves) {b : Bytes} (hb : b ∈ m.take (i - 1)) :
    b ∉ ret m (print p (.node k (act m i) (.leaf (act m i)) V)) := by
  have hnd := Installed.nodup_of_menugood hm
  rw [mem_ret_root hP]
  rintro ⟨-, hb' | hb'⟩
  · subst hb'
    have h1 : act m i ∈ m.drop (i - 1) := by
      rw [act_eq hi hil.le, List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp⟩
    exact List.disjoint_take_drop hnd le_rfl hb h1
  · exact hEarly b hb hb'

/-- Earlier actions are absent from the return labels of a strict-suffix benchmark. -/
theorem not_mem_ret_print (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hlow : ∀ a ∈ V.leaves, a ∈ m.drop i) {b : Bytes} (hb : b ∈ m.take (i - 1)) :
    b ∉ ret m (print p (.node k (act m i) (.leaf (act m i)) V)) :=
  not_mem_ret_print_of_noEarlier hm hi hil hP (noEarlier_of_lower hm hi hlow) hb

/-- **The ladder commits to `a_i`** against such a print once the joint scan succeeds. -/
theorem ladderMap_print_of_noEarlier (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hEarly : ∀ a ∈ m.take (i - 1), a ∉ V.leaves)
    (hJ : (search I (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) k
      (queryJ I.ret (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V))
        (Installed.aid (act m i)))).isSome) :
    ladderMap I m k (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) = act m i := by
  have hsplit : m.dropLast = m.take (i - 1) ++ act m i :: m.dropLast.drop i := by
    have h1 : m.dropLast.take (i - 1) = m.take (i - 1) := by
      rw [List.dropLast_eq_take, List.take_take]; congr 1; simp; omega
    have h2 : m.dropLast.drop (i - 1) = act m i :: m.dropLast.drop i := by
      rw [act_eq hi hil.le, List.drop_eq_getElem_cons (by simp; omega), List.getElem_dropLast]
      congr 1
      rw [show i - 1 + 1 = i by omega]
    rw [← h1, ← h2, List.take_append_drop]
  have hret : act m i ∈ ret m (print p (.node k (act m i) (.leaf (act m i)) V)) := by
    rw [mem_ret_root hP]
    exact ⟨act_mem hi hil.le, Or.inl rfl⟩
  rw [ladderMap_eq, hsplit, List.find?_append,
    List.find?_eq_none.2 (fun b hb => by simp [not_mem_ret_print_of_noEarlier hm hi hil hP hEarly hb])]
  simp [hret, hJ]

/-- **Coordination at `a_i`** against such a print: the ladder's joint scan and the print's root
scan both succeed. -/
theorem coordinates_print_of_noEarlier (hm : Installed.menugood m = true) (hr : RejectsShort I) (hi : 1 ≤ i)
    (hil : i < m.length) (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hEarly : ∀ a ∈ m.take (i - 1), a ∉ V.leaves)
    (hJ : (search I (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) k
      (queryJ I.ret (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V))
        (Installed.aid (act m i)))).isSome)
    (hY : (search I (print p (.node k (act m i) (.leaf (act m i)) V), ladder k m) k
      (queryY I.ret (print p (.node k (act m i) (.leaf (act m i)) V), ladder k m)
        (Installed.aid (act m i)))).isSome) :
    Coordinates I m (ladder k m) (print p (.node k (act m i) (.leaf (act m i)) V)) (act m i) := by
  have hai := act_mem hi hil.le
  set t := print p (.node k (act m i) (.leaf (act m i)) V) with ht
  set s := ladder k m
  have hL : returnSet I m (s, t) = {act m i} := by
    rw [actionAdequacy I m hm hr, ladderMap_print_of_noEarlier hm hi hil hP hEarly hJ]
  refine Prod.ext hL ?_
  have hv : treeview m (t, s).1 = some (p,
      (Guest.Tree.node k (act m i) (.leaf (act m i)) V).mapGuards (oppQuery p)) :=
    treeview_print hP
  obtain ⟨hc, hU, -⟩ := (locatedAt_compile
    ((Guest.Tree.node k (act m i) (.leaf (act m i)) V).mapGuards (oppQuery p))).node
  have hs : Interpreter.step I m (t, s) (.pc 0) =
      .scan (oppQuery p (act m i)) k 0 (.pc 1) (.pc 2) p := by
    rw [step_pc_of_treeview hv, hc]
    rfl
  obtain ⟨l, hl⟩ := path_scan_any (I := I) (m := m) (x := (t, s)) (q := oppQuery p (act m i))
    (who := p) (k := k) (y := .pc 1) (n := .pc 2) (Words.searchSize 100 k) 0 (by omega)
  have hyes : ((List.range' 0 (Words.searchSize 100 k)).filterMap (Words.rankword k)).any
      (trial I m (t, s) (oppQuery p (act m i)) p) = true := by
    rw [filterMap_range'_zero, List.any_eq_true]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hY
    have hd := search_spec hw
    refine ⟨w, search_mem hw, ?_⟩
    simp only [trial, decide_eq_true_eq]
    rw [eventgoal_opp _ _ hP.ident (ne_opp_of_validid hP.validid) hai]
    refine ⟨?_, rfl, hd⟩
    by_contra h3
    rw [hr _ _ (by omega)] at hd
    cases hd
  rw [hyes] at hl
  simp only [↓reduceIte] at hl
  exact returnSet_eq_singleton hm hai
    (.step (by simp [Config.IsHalt]) (step_init_of_treeview hv)
      (.step (by simp [Config.IsHalt]) hs (hl.trans
        (.step (by simp [Config.IsHalt]) (by rw [step_pc_of_treeview hv, hU.leaf]) (.refl _)))))

/-- The strict-suffix instance of `ladderMap_print_of_noEarlier`. -/
theorem ladderMap_print (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hlow : ∀ a ∈ V.leaves, a ∈ m.drop i)
    (hJ : (search I (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) k
      (queryJ I.ret (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V))
        (Installed.aid (act m i)))).isSome) :
    ladderMap I m k (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) = act m i :=
  ladderMap_print_of_noEarlier hm hi hil hP (noEarlier_of_lower hm hi hlow) hJ

/-- The strict-suffix instance of `coordinates_print_of_noEarlier`. -/
theorem coordinates_print (hm : Installed.menugood m = true) (hr : RejectsShort I) (hi : 1 ≤ i)
    (hil : i < m.length) (hP : Printed p m (.node k (act m i) (.leaf (act m i)) V))
    (hlow : ∀ a ∈ V.leaves, a ∈ m.drop i)
    (hJ : (search I (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V)) k
      (queryJ I.ret (ladder k m, print p (.node k (act m i) (.leaf (act m i)) V))
        (Installed.aid (act m i)))).isSome)
    (hY : (search I (print p (.node k (act m i) (.leaf (act m i)) V), ladder k m) k
      (queryY I.ret (print p (.node k (act m i) (.leaf (act m i)) V), ladder k m)
        (Installed.aid (act m i)))).isSome) :
    Coordinates I m (ladder k m) (print p (.node k (act m i) (.leaf (act m i)) V)) (act m i) :=
  coordinates_print_of_noEarlier hm hr hi hil hP (noEarlier_of_lower hm hi hlow) hJ hY

end Print

/-! ## The ladder against a recognized opponent -/

/-- **The ladder commits to `a_i`** against a recognized opponent once the joint scan succeeds. -/
theorem ladderMap_recognized (hm : Installed.menugood m = true) {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (hR : Recognized m p i T) {k : ℕ}
    (hJ : (search I (ladder k m, opponent p (act m i) T k) k
      (queryJ I.ret (ladder k m, opponent p (act m i) T k) (Installed.aid (act m i)))).isSome) :
    ladderMap I m k (ladder k m, opponent p (act m i) T k) = act m i :=
  ladderMap_print hm hR.pos hR.lt (printed_opponent hR.printed k)
    (by rw [leaves_atBudget]; exact hR.lower) hJ

/-- **Coordination at `a_i`** against a recognized opponent: the ladder's joint scan and the
opponent's root scan both succeed. -/
theorem coordinates_recognized (hm : Installed.menugood m = true) (hr : RejectsShort I)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (hR : Recognized m p i T) {k : ℕ}
    (hJ : (search I (ladder k m, opponent p (act m i) T k) k
      (queryJ I.ret (ladder k m, opponent p (act m i) T k) (Installed.aid (act m i)))).isSome)
    (hY : (search I (opponent p (act m i) T k, ladder k m) k
      (queryY I.ret (opponent p (act m i) T k, ladder k m) (Installed.aid (act m i)))).isSome) :
    Coordinates I m (ladder k m) (opponent p (act m i) T k) (act m i) :=
  coordinates_print hm hr hR.pos hR.lt (printed_opponent hR.printed k)
    (by rw [leaves_atBudget]; exact hR.lower) hJ hY

/-- A matching first search gives coordination even when a fallback leaf returns the
root action. -/
theorem coordinates_firstEligible (hm : Installed.menugood m = true) (hr : RejectsShort I)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (hR : FirstEligible m p i T) {k : ℕ}
    (hJ : (search I (ladder k m, opponent p (act m i) T k) k
      (queryJ I.ret (ladder k m, opponent p (act m i) T k) (Installed.aid (act m i)))).isSome)
    (hY : (search I (opponent p (act m i) T k, ladder k m) k
      (queryY I.ret (opponent p (act m i) T k, ladder k m) (Installed.aid (act m i)))).isSome) :
    Coordinates I m (ladder k m) (opponent p (act m i) T k) (act m i) :=
  coordinates_print_of_noEarlier hm hr hR.pos hR.lt (printed_opponent hR.printed k)
    (by rw [leaves_atBudget]; exact hR.noEarlier) hJ hY

/-! ## Ladders in other orders -/

/-- **Installed menus are closed under permutation.** -/
theorem menugood_perm {m₁ : List Bytes} (h : m₁.Perm m) (hm : Installed.menugood m = true) :
    Installed.menugood m₁ = true := by
  simp only [Installed.menugood, decide_eq_true_eq] at hm ⊢
  obtain ⟨hne, hnd, hc⟩ := hm
  refine ⟨fun e => hne (List.Perm.eq_nil (e ▸ h).symm), h.nodup_iff.2 hnd, ?_⟩
  rw [h.length_eq]
  rcases hc with ⟨hl, hb⟩ | hb
  · exact Or.inl ⟨hl, fun a ha => hb a (h.mem_iff.1 ha)⟩
  · exact Or.inr fun a ha => hb a (h.mem_iff.1 ha)

/-- **A ladder print returns its first action** against a ladder print, at the interpreter of
the menu `m`, once the scan for its joint query succeeds. -/
theorem returnSet_ladder_perm (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length)
    (hr : RejectsShort I) {m₁ m₂ : List Bytes} (h₁ : m₁.Perm m) (h₂ : m₂.Perm m) {a : Bytes}
    (ha : m₁.head? = some a) {k : ℕ}
    (hJ : (search I (ladder k m₁, ladder k m₂) k
      (queryJ I.ret (ladder k m₁, ladder k m₂) (Installed.aid a))).isSome) :
    returnSet I m (ladder k m₁, ladder k m₂) = {a} := by
  have hm₁ := menugood_perm h₁ hm
  have hm₂ := menugood_perm h₂ hm
  have hlad := ladread_ladder hm₁ k
  have ha₁ : a ∈ m₁ := List.mem_of_mem_head? ha
  have ham : a ∈ m := h₁.mem_iff.1 ha₁
  have hl₁ : m₁.length = m.length := h₁.length_eq
  set x : Frame := (ladder k m₁, ladder k m₂)
  have hret : a ∈ ret m₁ x.2 := by
    rw [ret_ladder (fun b hb => Installed.ident_of_menugood hm₂ hb)]
    exact ha₁
  have h0 : Interpreter.step I m x .init = .stage 0 := by
    have hall : m.all (· ∈ m₁) = true := List.all_eq_true.2 fun b hb => by
      simpa using h₁.mem_iff.2 hb
    simp only [Interpreter.step, x, hlad, hl₁, hall, and_self, ↓reduceIte]
  have hs : Interpreter.step I m x (.stage 0) =
      .scan (jointQuery b!"L_k" a) k 0 (.halt (Installed.aid a)) (.stage 1) b!"L_k" := by
    have h0a : m₁[0]? = some a := by rw [List.head?_eq_getElem?] at ha; exact ha
    simp only [Interpreter.step, x, hlad, h0a, show ¬ (0 + 1 = m₁.length) by omega, ↓reduceIte,
      hret]
  obtain ⟨l, hl⟩ := path_scan_any (I := I) (m := m) (x := x) (q := jointQuery b!"L_k" a)
    (who := b!"L_k") (k := k) (y := .halt (Installed.aid a)) (n := .stage 1)
    (Words.searchSize 100 k) 0 (by omega)
  have hyes : ((List.range' 0 (Words.searchSize 100 k)).filterMap (Words.rankword k)).any
      (trial I m x (jointQuery b!"L_k" a) b!"L_k") = true := by
    rw [filterMap_range'_zero, List.any_eq_true]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hJ
    have hd := search_spec hw
    refine ⟨w, search_mem hw, ?_⟩
    simp only [trial, decide_eq_true_eq]
    rw [eventgoal_joint _ _ ham]
    refine ⟨?_, rfl, hd⟩
    by_contra h3
    rw [hr _ _ (by omega)] at hd
    cases hd
  rw [hyes] at hl
  simp only [↓reduceIte] at hl
  exact returnSet_eq_singleton hm ham
    (.step (by simp [Config.IsHalt]) h0 (.step (by simp [Config.IsHalt]) hs hl))

end CDEBot.Lob
