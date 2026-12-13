import CDEBot.Abstract.Run
import Mathlib.Logic.Function.Iterate

/-!
# A return witnessed by a step count

The first-return trace has a terminal configuration at its number of transitions. Conversely,
a run at a given count can be stopped at the first halt since a halt is absorbing.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Interpreter

variable {I : Installation} {m : List Bytes} {x : Frame}

private theorem iterate_of_chain (c : Config) (z : List Config)
    (h : (c :: z).IsChain (Steps I m x)) :
    (step I m x)^[z.length] c = (c :: z).getLast (List.cons_ne_nil _ _) := by
  induction z generalizing c with
  | nil => rfl
  | cons d z ih =>
    obtain ⟨⟨_, hd⟩, hz⟩ := List.isChain_cons_cons.mp h
    rw [List.length_cons, Function.iterate_succ_apply, ← hd, ih d hz,
      List.getLast_cons (List.cons_ne_nil _ _)]

private theorem path_of_iterate (a : ℕ) (n : ℕ) (c : Config)
    (h : (step I m x)^[n] c = .halt a) : ∃ l, Abstract.Path I m x c (.halt a) l := by
  induction n generalizing c with
  | zero =>
    change c = .halt a at h
    subst c
    exact ⟨[], .refl _⟩
  | succ n ih =>
    by_cases hc : c.IsHalt
    · obtain ⟨b, rfl⟩ : ∃ b, c = .halt b := by cases c <;> simp_all [Config.IsHalt]
      have hsame : ∀ k, (step I m x)^[k] (.halt b) = .halt b := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => rw [Function.iterate_succ_apply, show step I m x (.halt b) = .halt b from
            rfl, hk]
      rw [hsame] at h
      cases h
      exact ⟨[], .refl _⟩
    · rw [Function.iterate_succ_apply] at h
      obtain ⟨l, hl⟩ := ih _ h
      exact ⟨_, .cons hc hl⟩

/-- A first-return trace exists exactly when some iteration halts with an in-range identifier. -/
@[headline] theorem returns_iff_iterate (I : Installation) (m : List Bytes) (x : Frame) (a : ℕ) :
    Returns I m x a ↔
      1 ≤ a ∧ a ≤ m.length ∧ ∃ n, (step I m x)^[n] .init = .halt a := by
  constructor
  · rintro ⟨z, h0, he, ha, hm, hc⟩
    match z, h0 with
    | .init :: z, rfl =>
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at he
      exact ⟨ha, hm, z.length, (iterate_of_chain _ z hc).trans (Option.some.inj he)⟩
  · rintro ⟨ha, hm, n, hn⟩
    obtain ⟨_, hp⟩ := path_of_iterate a n .init hn
    exact hp.returns ha hm

end CDEBot.Arith
