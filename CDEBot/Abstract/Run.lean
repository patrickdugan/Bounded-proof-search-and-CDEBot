import CDEBot.Abstract.Parse

/-!
# Runs of the interpreter (M7, M8)

Tools for computing first-return traces of the transition (20) and their transcripts:

* `Path I m x c c' l`: from `c` the interpreter reaches `c'` by non-halting steps whose search
  events are `l`; `Path.trace` turns a path from the initial configuration to a halt into a trace
  (13) with transcript `l`, and `Path.transcript_eq` shows every trace has that transcript;
* `halt_of_trace`: an invariant of the transition holds at the halting configuration of every
  trace;
* `returnSet_eq_singleton`: a path to `halt (aid b)` fixes the computed return set as `{b}`.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Guest CDEBot.Interpreter CDEBot.Claims

variable {I : Installation} {m : List Bytes} {x : Frame}

/-- From `c` the interpreter reaches `c'` by non-halting steps whose events are `l`. -/
inductive Path (I : Installation) (m : List Bytes) (x : Frame) :
    Config → Config → List Event → Prop
  | refl (c : Config) : Path I m x c c []
  | cons {c c' : Config} {l : List Event} : ¬c.IsHalt → Path I m x (Interpreter.step I m x c) c' l →
      Path I m x c c' (stepEvents I m x c (Interpreter.step I m x c) ++ l)

namespace Path

/-- One step, with its successor and events named. -/
theorem cons' {c c' c'' : Config} {l l' : List Event} (hc : ¬c.IsHalt)
    (hs : Interpreter.step I m x c = c') (h : Path I m x c' c'' l)
    (hl : l' = stepEvents I m x c c' ++ l) : Path I m x c c'' l' := by
  subst hs hl
  exact .cons hc h

/-- One step with its successor named; the events are those of the step. -/
theorem step {c c' c'' : Config} {l : List Event} (hc : ¬c.IsHalt)
    (hs : Interpreter.step I m x c = c') (h : Path I m x c' c'' l) :
    Path I m x c c'' (stepEvents I m x c c' ++ l) :=
  cons' hc hs h rfl

theorem trans {c₁ c₂ c₃ : Config} {l₁ l₂ : List Event} (h₁ : Path I m x c₁ c₂ l₁)
    (h₂ : Path I m x c₂ c₃ l₂) : Path I m x c₁ c₃ (l₁ ++ l₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | cons hc _ ih => rw [List.append_assoc]; exact .cons hc (ih h₂)

theorem transcript_cons_cons (c d : Config) (z : List Config) :
    transcript I m x (c :: d :: z) = stepEvents I m x c d ++ transcript I m x (d :: z) := by
  simp [transcript]

/-- A path is a step chain with the path's events as its transcript. -/
theorem chain {c c' : Config} {l : List Event} (h : Path I m x c c' l) :
    ∃ z, (c :: z).IsChain (Steps I m x) ∧ (c :: z).getLast (List.cons_ne_nil _ _) = c' ∧
      transcript I m x (c :: z) = l := by
  induction h with
  | refl c => exact ⟨[], List.isChain_singleton _, rfl, by simp [transcript]⟩
  | @cons c c' l hc _ ih =>
    obtain ⟨z, hz, hl, ht⟩ := ih
    refine ⟨Interpreter.step I m x c :: z, List.isChain_cons_cons.2 ⟨⟨hc, rfl⟩, hz⟩, ?_, ?_⟩
    · rw [List.getLast_cons (List.cons_ne_nil _ _)]
      exact hl
    · rw [transcript_cons_cons, ht]

/-- A path from the initial configuration to `halt a` is a first-return trace. -/
theorem trace {a : ℕ} {l : List Event} (h : Path I m x .init (.halt a) l) (h1 : 1 ≤ a)
    (h2 : a ≤ m.length) : ∃ z, Trace I m x z a ∧ transcript I m x z = l := by
  obtain ⟨z, hz, hl, ht⟩ := h.chain
  refine ⟨.init :: z, ⟨rfl, ?_, h1, h2, hz⟩, ht⟩
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hl]

theorem returns {a : ℕ} {l : List Event} (h : Path I m x .init (.halt a) l) (h1 : 1 ≤ a)
    (h2 : a ≤ m.length) : Returns I m x a :=
  let ⟨z, hz, _⟩ := h.trace h1 h2
  ⟨z, hz⟩

/-- Every trace at the frame has the transcript of the path. -/
theorem transcript_eq {a a' : ℕ} {l : List Event} {z : List Config}
    (h : Path I m x .init (.halt a) l) (h1 : 1 ≤ a) (h2 : a ≤ m.length)
    (hz : Trace I m x z a') : transcript I m x z = l := by
  obtain ⟨z₀, hz₀, ht⟩ := h.trace h1 h2
  rw [(trace_unique hz hz₀).1, ht]

end Path

/-- An invariant of the transition holds at the end of every step chain from a configuration
where it holds. -/
theorem last_of_chain (P : Config → Prop)
    (hP : ∀ c, P c → ¬c.IsHalt → P (Interpreter.step I m x c)) :
    ∀ (z : List Config) (c : Config), (c :: z).IsChain (Steps I m x) → P c →
      P ((c :: z).getLast (List.cons_ne_nil _ _))
  | [], _, _, hc => hc
  | d :: z, c, h, hc => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    refine last_of_chain P hP z d h.2 ?_
    rw [h.1.2]
    exact hP c hc h.1.1

/-- **An invariant holds at the returned configuration** of every first-return trace. -/
theorem halt_of_trace (P : Config → Prop)
    (hP : ∀ c, P c → ¬c.IsHalt → P (Interpreter.step I m x c)) {z : List Config} {a : ℕ}
    (h : Trace I m x z a) (h0 : P .init) : P (.halt a) := by
  obtain ⟨h0', hl, -, -, hc⟩ := h
  match z, h0' with
  | .init :: z, rfl =>
    have := last_of_chain P hP z .init hc h0
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl
    rwa [Option.some.inj hl] at this

/-- A path to `halt (aid b)` for a menu action `b` fixes the computed return set. -/
theorem returnSet_eq_singleton (hm : Installed.menugood m = true) {b : Bytes} (hb : b ∈ m)
    {l : List Event} (h : Path I m x .init (.halt (Installed.aid b)) l) :
    returnSet I m x = {b} := by
  have hr := h.returns (Installed.aid_mem_Icc hm hb).1 (Installed.aid_mem_Icc hm hb).2
  ext a
  simp only [returnSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, hra⟩
    exact Installed.aid_injOn hm ha hb (retCodes_subsingleton I m x hra hr)
  · rintro rfl
    exact ⟨hb, hr⟩

/-! ## Trees -/

/-- A recognized source is not an exact ladder print. -/
theorem ladread_eq_none_of_treeview {t p : Bytes} {T : Tree Bytes Bytes}
    (h : treeview m t = some (p, T)) : ladread t = none := by
  cases hl : ladread t with
  | none => rfl
  | some r =>
    obtain ⟨z, mm⟩ := r
    obtain ⟨hm, he⟩ := ladread_sound hl
    rw [← he, treeview_ladder (fun a ha => Installed.ident_of_menugood hm ha)] at h
    cases h

theorem step_init_of_treeview {p : Bytes} {T : Tree Bytes Bytes}
    (h : treeview m x.1 = some (p, T)) : Interpreter.step I m x .init = .pc 0 := by
  simp [Interpreter.step, ladread_eq_none_of_treeview h, Interpreter.step.initTree, h]

theorem step_pc_of_treeview {p : Bytes} {T : Tree Bytes Bytes}
    (h : treeview m x.1 = some (p, T)) (o : ℕ) :
    Interpreter.step I m x (.pc o) =
      match getElem? (compile 0 T) o with
      | none => .sink
      | some (.ret a) => .halt (Installed.aid a)
      | some (.ask d q f) => .scan q d 0 (.pc (o + 1)) (.pc f) p := by
  simp only [Interpreter.step, h]
  rcases getElem? (compile 0 T) o with _ | _ | _ <;> rfl

end CDEBot.Abstract
