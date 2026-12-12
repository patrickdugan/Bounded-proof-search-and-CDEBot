import CDEBot.Abstract.Run
import CDEBot.Abstract.Support
import CDEBot.Meta.Headline

/-!
# Return-label analysis (M7)

The return-label box `Ret` of Section 4 for a fixed printed tree:

* `retSoundness` (equation (3)): a computation of a source returns only labels in `Ret` of that
  source, for every source, including opaque and partial ones;
* `sourceInspection` (Proposition 7): on a menu of at least two actions, two observationally equal
  sources can have different `Ret`, so `Ret` is not an observational invariant;
* `conservativeSupport` (Proposition 13): `H` is a monad, `α` is a monad morphism into it with
  finite values, the concretization of `α` on the parsed source is `Ret`, and the concretization
  is laxly natural (Section 4.2).

The leaf-support half (Proposition 11, equation (2)) is in `CDEBot.Abstract.Support`.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

variable {I : Installation} {m : List Bytes} {x : Frame}

/-! ## Soundness of `Ret` -/

/-- The configurations of a tree run: initial, a counter, a guard scan between counters, a return
of a leaf label, or the sink. -/
def TreeInv (T : Tree Bytes Bytes) : Config → Prop
  | .init => True
  | .pc _ => True
  | .scan _ _ _ (.pc _) (.pc _) _ => True
  | .halt a => ∃ b ∈ T.leaves, a = Installed.aid b
  | .sink => True
  | _ => False

theorem mem_leaves_of_compile {T : Tree Bytes Bytes} {o : ℕ} {a : Bytes}
    (h : getElem? (compile 0 T) o = some (.ret a)) : a ∈ T.leaves := by
  rw [← retLabels_compile 0 T, List.mem_filterMap]
  exact ⟨.ret a, List.mem_of_getElem? h, rfl⟩

theorem treeInv_step {p : Bytes} {T : Tree Bytes Bytes} (h : treeview m x.1 = some (p, T))
    (c : Config) (hc : TreeInv T c) (hn : ¬c.IsHalt) :
    TreeInv T (Interpreter.step I m x c) := by
  cases c with
  | init => rw [step_init_of_treeview h]; trivial
  | stage i => simp [TreeInv] at hc
  | pc o =>
    rw [step_pc_of_treeview h]
    cases hi : getElem? (compile 0 T) o with
    | none => trivial
    | some ins =>
      cases ins with
      | ret a => exact ⟨a, mem_leaves_of_compile hi, rfl⟩
      | ask d q f => trivial
  | scan q k j y n who =>
    cases y <;> cases n <;> try (simp [TreeInv] at hc; done)
    simp only [Interpreter.step]
    split
    · trivial
    · split <;> trivial
  | rm o mem => simp [TreeInv] at hc
  | halt a => exact absurd trivial hn
  | sink => trivial

/-- **Soundness of `Ret` (3).** A computation of the source `t` returns only labels in `Ret(t)`,
for every source: recognized trees return their leaf labels, and `Ret` admits the whole menu on
opaque sources (ladders, register machines, unparsed text). -/
@[headline] theorem retSoundness : RetSoundness := by
  intro I m hm t z a ha
  obtain ⟨ham, tr, htr⟩ := ha
  change a ∈ ret m t
  cases hv : treeview m t with
  | none => rw [ret_of_treeview_none hv]; exact ham
  | some pT =>
    obtain ⟨p, T⟩ := pT
    obtain ⟨b, hb, he⟩ := halt_of_trace (TreeInv T)
      (fun c hc hn => treeInv_step (x := (t, z)) hv c hc hn) htr trivial
    rw [Installed.aid_injOn hm ham (leaves_treeview hv b hb) he]
    exact (mem_ret_of_treeview hv b).2 hb

/-! ## `Ret` inspects the source -/

/-- The program name `P` is valid at every good menu. -/
theorem validid_P (hm : Installed.menugood m = true) : validid b!"P" m = true := by
  have hP : b!"P" ∉ m := by
    intro hmem
    simp only [Installed.menugood, decide_eq_true_eq] at hm
    rcases hm.2.2 with ⟨-, hb⟩ | hn
    · have := List.mem_of_mem_take (hb _ hmem)
      revert this
      decide
    · have := (hn _ hmem).1
      revert this
      decide
  have h0 : validid b!"P" [] = true := by decide
  simp only [validid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h0 ⊢
  exact ⟨h0.1, hP⟩

/-- A one-leaf print returns its leaf at every frame. -/
theorem path_leaf {p : Bytes} {a : Bytes} (hP : Printed p m (.leaf a)) (t : Bytes) :
    ∃ l, Path I m (print p (.leaf a), t) .init (.halt (Installed.aid a)) l := by
  have hv : treeview m (print p (.leaf a)) = some (p, .leaf a) := treeview_print hP
  have hv' : treeview m (print p (.leaf a), t).1 = some (p, .leaf a) := hv
  exact ⟨_, .step (by simp [Config.IsHalt]) (step_init_of_treeview hv')
    (.step (by simp [Config.IsHalt]) (by rw [step_pc_of_treeview hv']; rfl) (.refl _))⟩

/-- A root guard at budget zero never accepts: the only word searched is empty, and a trial word
needs three bytes. The print returns the false arm at every frame and every installation. -/
theorem path_guard_zero {p a₁ a₂ : Bytes} (hP : Printed p m (.node 0 a₁ (.leaf a₁) (.leaf a₂)))
    (t : Bytes) :
    ∃ l, Path I m (print p (.node 0 a₁ (.leaf a₁) (.leaf a₂)), t) .init
      (.halt (Installed.aid a₂)) l := by
  have hv : treeview m (print p (.node 0 a₁ (.leaf a₁) (.leaf a₂)), t).1 =
      some (p, .node 0 (oppQuery p a₁) (.leaf a₁) (.leaf a₂)) := treeview_print hP
  have h00 : Words.rankword 0 0 = some [] := rfl
  have h01 : Words.rankword 0 1 = none := rfl
  set x : Frame := (print p (.node 0 a₁ (.leaf a₁) (.leaf a₂)), t)
  set q := oppQuery p a₁
  have hs1 : Interpreter.step I m x (.pc 0) = .scan q 0 0 (.pc 1) (.pc 2) p := by
    rw [step_pc_of_treeview hv]; rfl
  have hs2 : Interpreter.step I m x (.scan q 0 0 (.pc 1) (.pc 2) p) =
      .scan q 0 1 (.pc 1) (.pc 2) p := by
    simp [Interpreter.step, h00]
  have hs3 : Interpreter.step I m x (.scan q 0 1 (.pc 1) (.pc 2) p) = .pc 2 := by
    simp [Interpreter.step, h01]
  have hs4 : Interpreter.step I m x (.pc 2) = .halt (Installed.aid a₂) := by
    rw [step_pc_of_treeview hv]; rfl
  exact ⟨_, .step (by simp [Config.IsHalt]) (step_init_of_treeview hv)
    (.step (by simp [Config.IsHalt]) hs1 (.step (by simp [Config.IsHalt]) hs2
    (.step (by simp [Config.IsHalt]) hs3 (.step (by simp [Config.IsHalt]) hs4 (.refl _)))))⟩

/-- **Proposition 7 (`Ret` inspects the source).** On a menu of at least two actions, the print of
`node(0, a₁, leaf a₁, leaf a₂)` and the print of `leaf a₂` are observationally equal (both return
`a₂` against every argument, under every installation), but their return-label boxes differ. -/
@[headline] theorem sourceInspection : SourceInspection := by
  intro I m hm h2
  have hnd := Installed.nodup_of_menugood hm
  obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ : ∃ a₁ a₂, a₁ ∈ m ∧ a₂ ∈ m ∧ a₁ ≠ a₂ :=
    ⟨m[0], m[1], List.getElem_mem _, List.getElem_mem _, fun h => by
      have := hnd.getElem_inj_iff.1 h; omega⟩
  have hid : ∀ a ∈ m, ident a = true := fun a ha => Installed.ident_of_menugood hm ha
  have hP₁ : Printed b!"P" m (.node 0 a₁ (.leaf a₁) (.leaf a₂)) :=
    ⟨validid_P hm, hid, by simp [Tree.leaves, ha₁, ha₂], by simp [Tree.guards, ha₁, hid a₁ ha₁]⟩
  have hP₂ : Printed b!"P" m (.leaf a₂) :=
    ⟨validid_P hm, hid, by simp [Tree.leaves, ha₂], by simp [Tree.guards]⟩
  refine ⟨print b!"P" (.node 0 a₁ (.leaf a₁) (.leaf a₂)), print b!"P" (.leaf a₂), fun t => ?_, ?_⟩
  · obtain ⟨l₁, h₁⟩ := path_guard_zero (I := I) hP₁ t
    obtain ⟨l₂, h₂⟩ := path_leaf (I := I) hP₂ t
    rw [returnSet_eq_singleton hm ha₂ h₁, returnSet_eq_singleton hm ha₂ h₂]
  · intro he
    have h1 : a₁ ∈ ret m (print b!"P" (.node 0 a₁ (.leaf a₁) (.leaf a₂))) := by
      rw [ret_print hP₁]
      simp [Tree.leaves, ha₁]
    rw [he, ret_print hP₂] at h1
    simp only [Tree.leaves, List.mem_filter, List.mem_singleton, decide_eq_true_eq] at h1
    exact hne h1.2

/-! ## Conservative support -/

/-- The concretization of `α` on the parsed source is `Ret`. -/
theorem concMenu_alpha_parseOpaque (m : List Bytes) (t : Bytes) :
    concMenu m (alpha (parseOpaque m t)) = {a | a ∈ ret m t} := by
  unfold parseOpaque
  cases hv : treeview m t with
  | none => simp [alpha, concMenu, ret_of_treeview_none hv]
  | some pT =>
    obtain ⟨p, T⟩ := pT
    simp only [alpha_ofTree, concMenu]
    ext a
    exact (mem_ret_of_treeview hv a).symm

/-- **Proposition 13 (conservative support).** -/
@[headline] theorem conservativeSupport : ConservativeSupport :=
  ⟨fun _ _ a f => pure_bind a f, fun _ u => bind_pure u, fun _ _ _ u f g => bind_assoc u f g,
    fun _ _ _ T f => alpha_graft T f, fun _ _ T => alpha_finite T,
    fun m t _ => concMenu_alpha_parseOpaque m t, fun _ _ h u => image_conc_subset h u⟩

end CDEBot.Abstract
