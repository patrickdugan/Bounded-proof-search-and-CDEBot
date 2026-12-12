import CDEBot.Abstract.Trees

/-!
# Two designer incentives (M12)

Proposition 31 on the menu `C, D, E` with Critch, Dennis and Russell's payoffs. Beyond a common
cutoff for the two benchmark outcomes `Out(L_k, DU_k) = (C, C)` and `Out(L_k, EU_k) = (D, D)`:

* the ladder and the printed trees are total (`ladder_total`, `print_total`);
* a guard returns its label only when the partner returns that label against it
  (`guard_returns`, by soundness), and the ladder's nondefault returns are mirrored by the partner
  (Theorem 2(1)); so `(L_k, DU_k)` is a pure Nash profile, the column designer profits from
  replacing `EU_k` by `DU_k`, the constant-`E` row program also earns `2` against `DU_k`, and the
  row plays a best response at `(L_k, EU_k)`.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

variable {I : Installation} {m : List Bytes}

/-! ## The first action -/

theorem actionOf_aid (hm : Installed.menugood m = true) {b : Bytes} (hb : b ∈ m) :
    actionOf m (Installed.aid b) = b := by
  unfold actionOf
  cases hf : m.find? (Installed.aid · == Installed.aid b) with
  | none => exact absurd (List.find?_eq_none.1 hf b hb) (by simp)
  | some a =>
    have := List.find?_some hf
    simp only [beq_iff_eq] at this
    rw [Option.getD_some]
    exact Installed.aid_injOn hm (List.mem_of_find?_eq_some hf) hb this

theorem firstAction_eq (hm : Installed.menugood m = true) {s t b : Bytes} (hb : b ∈ m)
    (h : Returns I m (s, t) (Installed.aid b)) : firstAction I m s t = b := by
  have he : ∃ a, Returns I m (s, t) a := ⟨_, h⟩
  unfold firstAction
  simp only [he, ↓reduceDIte]
  obtain ⟨z, hz⟩ := Classical.choose_spec he
  obtain ⟨z', hz'⟩ := h
  rw [(trace_unique hz hz').2, actionOf_aid hm hb]

theorem returns_of_coordinates {s t a : Bytes} (h : Coordinates I m s t a) :
    a ∈ m ∧ Returns I m (s, t) (Installed.aid a) ∧ Returns I m (t, s) (Installed.aid a) := by
  have h1 : a ∈ returnSet I m (s, t) := by
    rw [show returnSet I m (s, t) = {a} from congrArg Prod.fst h]
    rfl
  have h2 : a ∈ returnSet I m (t, s) := by
    rw [show returnSet I m (t, s) = {a} from congrArg Prod.snd h]
    rfl
  exact ⟨h1.1, h1.2, h2.2⟩

/-! ## Totality -/

theorem ladder_total (hm : Installed.menugood m = true) (hr : RejectsShort I) (k : ℕ) :
    ladder k m ∈ total I m := by
  intro t
  have h := path_ladder (I := I) hm hr k t
  rw [liftedLadder_snd] at h
  have hb := ladderMap_mem (I := I) hm k (ladder k m, t)
  exact ⟨_, h.returns (Installed.aid_mem_Icc hm hb).1 (Installed.aid_mem_Icc hm hb).2⟩

theorem print_total (hm : Installed.menugood m = true) {p : Bytes} {T : Tree Bytes Bytes}
    (hP : Printed p m T) : print p T ∈ total I m := fun t =>
  let ⟨_, _, h⟩ := returns_print (I := I) hm hP t
  ⟨_, h⟩

/-! ## A guard returns its label only against a partner returning it -/

theorem guard_returns (hm : Installed.menugood m = true) (hsound : Sound I) (hR : ReturnSpec I m)
    {q b c : Bytes} {k : ℕ} (hP : Printed q m (.node k b (.leaf b) (.leaf c))) (v : Bytes) :
    (Returns I m (print q (.node k b (.leaf b) (.leaf c)), v) (Installed.aid b) ∧
      Returns I m (v, print q (.node k b (.leaf b) (.leaf c))) (Installed.aid b)) ∨
    Returns I m (print q (.node k b (.leaf b) (.leaf c)), v) (Installed.aid c) := by
  set T : Tree Bytes Bytes := .node k b (.leaf b) (.leaf c)
  set x : Frame := (print q T, v)
  have hv : treeview m x.1 = some (q, T.mapGuards (oppQuery q)) := treeview_print hP
  have hb : b ∈ m := hP.labels.1 b (by simp [T, Tree.leaves])
  have hc : c ∈ m := hP.labels.1 c (by simp [T, Tree.leaves])
  have hs0 : Interpreter.step I m x (.pc 0) = .scan (oppQuery q b) k 0 (.pc 1) (.pc 2) q := by
    rw [step_pc_of_treeview hv]
    rfl
  have hs1 : Interpreter.step I m x (.pc 1) = .halt (Installed.aid b) := by
    rw [step_pc_of_treeview hv]
    rfl
  have hs2 : Interpreter.step I m x (.pc 2) = .halt (Installed.aid c) := by
    rw [step_pc_of_treeview hv]
    rfl
  have hinit := step_init_of_treeview (I := I) hv
  obtain ⟨l, hl⟩ := path_scan_any (I := I) (m := m) (x := x) (q := oppQuery q b) (who := q)
    (k := k) (y := .pc 1) (n := .pc 2) (Words.searchSize 100 k) 0 (by omega)
  cases hany : ((List.range' 0 (Words.searchSize 100 k)).filterMap (Words.rankword k)).any
      (trial I m x (oppQuery q b) q) with
  | true =>
    rw [hany] at hl
    simp only [↓reduceIte] at hl
    left
    refine ⟨Path.returns (.step (by simp [Config.IsHalt]) hinit (.step (by simp [Config.IsHalt])
      hs0 (hl.trans (.step (by simp [Config.IsHalt]) hs1 (.refl _)))))
      (Installed.aid_mem_Icc hm hb).1 (Installed.aid_mem_Icc hm hb).2, ?_⟩
    obtain ⟨w, -, hw⟩ := List.any_eq_true.1 hany
    simp only [trial, decide_eq_true_eq] at hw
    obtain ⟨-, -, hdw⟩ := hw
    rw [eventgoal_opp _ _ hP.ident (ne_opp_of_validid hP.validid) hb] at hdw
    exact returns_of_true hR (hsound _ _ _ hdw)
  | false =>
    rw [hany] at hl
    simp only [Bool.false_eq_true, ↓reduceIte] at hl
    right
    exact Path.returns (.step (by simp [Config.IsHalt]) hinit (.step (by simp [Config.IsHalt])
      hs0 (hl.trans (.step (by simp [Config.IsHalt]) hs2 (.refl _)))))
      (Installed.aid_mem_Icc hm hc).1 (Installed.aid_mem_Icc hm hc).2

/-! ## The payoffs -/

theorem pureNash_iff (u : Bytes × Bytes → ℝ × ℝ) (s t : total I m) :
    PureNash I m u s t ↔
      (∀ v : total I m, (u (playE I m (v, t))).1 ≤ (u (playE I m (s, t))).1) ∧
      (∀ v : total I m, (u (playE I m (s, v))).2 ≤ (u (playE I m (s, t))).2) := by
  simp only [PureNash, designerGame, profile, OpenGame.seq, OpenGame.tensor, OpenGame.decision,
    OpenGame.lift, OpenGame.payoff, OpenGame.unitor, and_true, true_and]

theorem cdr_CC : cdrPayoff (b!"C", b!"C") = (2, 2) := by simp [cdrPayoff]

theorem cdr_DD : cdrPayoff (b!"D", b!"D") = (1, 1) := by simp [cdrPayoff]

theorem cdr_ED : cdrPayoff (b!"E", b!"D") = (2, -1) := by simp [cdrPayoff]

theorem cdr_snd_D (a : Bytes) : (cdrPayoff (a, b!"D")).1 ≤ 2 := by
  unfold cdrPayoff
  split_ifs <;> norm_num <;> simp_all (config := {decide := true})

theorem cdr_snd_E (a : Bytes) : (cdrPayoff (a, b!"E")).1 ≤ 1 := by
  unfold cdrPayoff
  split_ifs <;> norm_num <;> simp_all (config := {decide := true})

theorem cdr_fst_E (a : Bytes) : (cdrPayoff (b!"E", a)).2 ≤ 2 := by
  unfold cdrPayoff
  split_ifs <;> norm_num <;> simp_all (config := {decide := true})

/-- **Proposition 31** (two different designer incentives). -/
@[headline] theorem designerIncentives : DesignerIncentives := by
  intro vf R gs pd pe pc m I hI hs hpd hpe hpc du eu K hK k hk
  have hm := hs.menu
  have hsound := sound_principal hI hs.ground hs.verifier
  have hr := rejectsShort_principal hI
  have hR := hs.ret
  have hidm : ∀ a ∈ m, ident a = true := fun a ha => Installed.ident_of_menugood hm ha
  have hC : b!"C" ∈ m := by simp [m]
  have hD : b!"D" ∈ m := by simp [m]
  have hE : b!"E" ∈ m := by simp [m]
  have hPd : Printed pd m (.node k b!"C" (.leaf b!"C") (.leaf b!"D")) :=
    ⟨hpd, hidm, by simp [Tree.leaves, m], by
      simp only [Tree.guards, List.append_nil, List.mem_singleton, forall_eq]
      exact ⟨hC, by decide⟩⟩
  have hPe : Printed pe m (.node k b!"D" (.leaf b!"D") (.leaf b!"E")) :=
    ⟨hpe, hidm, by simp [Tree.leaves, m], by
      simp only [Tree.guards, List.append_nil, List.mem_singleton, forall_eq]
      exact ⟨hD, by decide⟩⟩
  have hPc : Printed pc m (.leaf b!"E") := ⟨hpc, hidm, by simp [Tree.leaves, m], by
    simp [Tree.guards]⟩
  have hl := ladder_total (I := I) hm hr k
  have hd : du k ∈ total I m := print_total hm hPd
  have he : eu k ∈ total I m := print_total hm hPe
  have hc : print pc (.leaf b!"E") ∈ total I m := print_total hm hPc
  obtain ⟨hcd, hce⟩ := hK k hk
  obtain ⟨-, hLd, hdL⟩ := returns_of_coordinates hcd
  obtain ⟨-, hLe, heL⟩ := returns_of_coordinates hce
  have pLd : playE I m (⟨_, hl⟩, ⟨_, hd⟩) = (b!"C", b!"C") :=
    Prod.ext (firstAction_eq hm hC hLd) (firstAction_eq hm hC hdL)
  have pLe : playE I m (⟨_, hl⟩, ⟨_, he⟩) = (b!"D", b!"D") :=
    Prod.ext (firstAction_eq hm hD hLe) (firstAction_eq hm hD heL)
  refine ⟨hl, hd, he, hc, ?_, ⟨⟨_, hd⟩, ?_⟩, ?_, ?_⟩
  · rw [pureNash_iff, pLd, cdr_CC]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · change (cdrPayoff (firstAction I m v.1 (du k), firstAction I m (du k) v.1)).1 ≤ 2
      rcases guard_returns hm hsound hR hPd v.1 with ⟨h1, h2⟩ | h3
      · rw [firstAction_eq hm hC h1, firstAction_eq hm hC h2, cdr_CC]
      · rw [firstAction_eq hm hD h3]
        exact cdr_snd_D _
    · change (cdrPayoff (firstAction I m (ladder k m) v.1,
        firstAction I m v.1 (ladder k m))).2 ≤ 2
      obtain ⟨a, hreturn⟩ := hl v.1
      have hmap := actionAdequacy I m hm hr k v.1
      have ha : ladderMap I m k (ladder k m, v.1) ∈ returnSet I m (ladder k m, v.1) := by
        rw [hmap]
        rfl
      rw [firstAction_eq hm ha.1 ha.2]
      have hmem : ladderMap I m k (ladder k m, v.1) ∈ m := ha.1
      simp only [m, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h
      · have hdl : ladderMap I m k (ladder k m, v.1) ∈ m.dropLast := by rw [h]; simp [m]
        have := theorem2_1 m vf R gs I hI hs k v.1 _ hdl ha
        rw [firstAction_eq hm this.1 this.2, h, cdr_CC]
      · have hdl : ladderMap I m k (ladder k m, v.1) ∈ m.dropLast := by rw [h]; simp [m]
        have := theorem2_1 m vf R gs I hI hs k v.1 _ hdl ha
        rw [firstAction_eq hm this.1 this.2, h, cdr_DD]
        norm_num
      · rw [h]
        exact cdr_fst_E _
  · rw [pLe, pLd, cdr_DD, cdr_CC]
    norm_num
  · rw [pLd, cdr_CC]
    change (cdrPayoff (firstAction I m (print pc (.leaf b!"E")) (du k),
      firstAction I m (du k) (print pc (.leaf b!"E")))).1 = 2
    obtain ⟨a, ha, hret⟩ := returns_print (I := I) hm hPc (du k)
    simp only [Tree.leaves, List.mem_singleton] at ha
    subst ha
    rw [firstAction_eq hm hE hret]
    rcases guard_returns hm hsound hR hPd (print pc (.leaf b!"E")) with ⟨-, h2⟩ | h3
    · obtain ⟨z, hz⟩ := h2
      obtain ⟨z', hz'⟩ := hret
      have := (trace_unique hz hz').2
      exact absurd this (by decide)
    · rw [firstAction_eq hm hD h3, cdr_ED]
  · rw [pLe, cdr_DD]
    intro v
    change (cdrPayoff (firstAction I m v.1 (eu k), firstAction I m (eu k) v.1)).1 ≤ 1
    rcases guard_returns hm hsound hR hPe v.1 with ⟨h1, h2⟩ | h3
    · rw [firstAction_eq hm hD h1, firstAction_eq hm hD h2, cdr_DD]
    · rw [firstAction_eq hm hE h3]
      exact cdr_snd_E _

end CDEBot.Abstract
