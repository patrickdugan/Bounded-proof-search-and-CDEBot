import Mathlib

/-! CDE-02 candidate formalization; standalone, independent of upstream declarations.
    Run with the pinned toolchain: lake env lean research/cde-02/CoalitionSafety.lean.
    A fresh Lean run is required before treating this file as kernel-verified. -/

namespace CDE02

variable {α : Type*} [DecidableEq α]

def MinimalUnsafe (safe : Finset α → Prop) (h : Finset α) : Prop :=
  ¬ safe h ∧ ∀ t : Finset α, t ⊆ h → t.card < h.card → safe t

def Local (safe : Finset α → Prop) (r : ℕ) (s : Finset α) : Prop :=
  ∀ t : Finset α, t ⊆ s → t.card ≤ r → safe t

theorem minimal_exists (safe : Finset α → Prop) :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n → ¬ safe s →
      ∃ h : Finset α, h ⊆ s ∧ MinimalUnsafe safe h := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hn hs
    by_cases hex : ∃ t : Finset α, t ⊆ s ∧ t.card < s.card ∧ ¬ safe t
    · obtain ⟨t, hts, hlt, ht⟩ := hex
      have hlt' : t.card < n := hn ▸ hlt
      obtain ⟨h, hht, hm⟩ := ih t.card hlt' t rfl ht
      exact ⟨h, fun _ hx => hts (hht hx), hm⟩
    · refine ⟨s, fun _ hx => hx, hs, ?_⟩
      intro t hts hlt
      by_contra ht
      exact hex ⟨t, hts, hlt, ht⟩

theorem locality_exact (safe : Finset α → Prop) (r : ℕ)
    (down : ∀ s t : Finset α, t ⊆ s → safe s → safe t) :
    (∀ s : Finset α, Local safe r s ↔ safe s) ↔
      (∀ h : Finset α, MinimalUnsafe safe h → h.card ≤ r) := by
  constructor
  · intro hex h hm
    by_contra hnr
    have hlt : r < h.card := Nat.lt_of_not_ge hnr
    have hl : Local safe r h := by
      intro t hts htr
      exact hm.2 t hts (lt_of_le_of_lt htr hlt)
    exact hm.1 ((hex h).mp hl)
  · intro hr s
    constructor
    · intro hl
      by_contra hs
      obtain ⟨h, hsub, hm⟩ := minimal_exists safe s.card s rfl hs
      exact hm.1 (hl h hsub (hr h hm))
    · intro hs t ht _
      exact down s t ht hs

/-- An exact monitor on observations exists iff safety is constant on each fiber. -/
theorem observation_exact {S O : Type*} (observe : S → O) (safe : S → Prop) :
    (∃ guard : O → Prop, ∀ s, guard (observe s) ↔ safe s) ↔
      (∀ s t, observe s = observe t → (safe s ↔ safe t)) := by
  constructor
  · rintro ⟨g, hg⟩ s t h
    calc
      safe s ↔ g (observe s) := (hg s).symm
      _ ↔ g (observe t) := by rw [h]
      _ ↔ safe t := hg t
  · intro hf
    refine ⟨fun o => ∃ s, observe s = o ∧ safe s, ?_⟩
    intro s
    constructor
    · rintro ⟨t, ht, hs⟩
      exact (hf t s ht).mp hs
    · intro hs
      exact ⟨s, rfl, hs⟩

section Atomic
variable {S E : Type*} (safe : S → Prop) [DecidablePred safe] (next : S → E → S)

def guarded (s : S) (e : E) : S :=
  if safe (next s e) then next s e else s

theorem guarded_safe (s : S) (e : E) (hs : safe s) :
    safe (guarded safe next s e) := by
  unfold guarded
  split
  · assumption
  · exact hs

theorem atomic_sequence_safe (events : List E) (s : S) (hs : safe s) :
    safe (events.foldl (guarded safe next) s) := by
  induction events generalizing s with
  | nil => exact hs
  | cons e rest ih =>
    exact ih (guarded safe next s e) (guarded_safe safe next s e hs)

end Atomic
end CDE02
