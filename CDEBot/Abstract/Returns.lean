import CDEBot.Abstract.Run
import CDEBot.Statements
import CDEBot.Meta.Headline

/-!
# Return-label analysis

The return labels `Ret` of Definition 1.3:

* `retSoundness`: a computation of a source returns only labels in `Ret` of that source, for
  every source, including opaque and partial ones. The proof of Lemma 1.5 uses this fact;
* `path_leaf`: a one-leaf print returns its leaf at every frame.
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

/-- **Soundness of `Ret`.** A computation of the source `t` returns only labels in `Ret(t)`,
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

/-! ## One-leaf prints -/

/-- A one-leaf print returns its leaf at every frame. -/
theorem path_leaf {p : Bytes} {a : Bytes} (hP : Printed p m (.leaf a)) (t : Bytes) :
    ∃ l, Path I m (print p (.leaf a), t) .init (.halt (Installed.aid a)) l := by
  have hv : treeview m (print p (.leaf a)) = some (p, .leaf a) := treeview_print hP
  have hv' : treeview m (print p (.leaf a), t).1 = some (p, .leaf a) := hv
  exact ⟨_, .step (by simp [Config.IsHalt]) (step_init_of_treeview hv')
    (.step (by simp [Config.IsHalt]) (by rw [step_pc_of_treeview hv']; rfl) (.refl _))⟩

end CDEBot.Abstract
