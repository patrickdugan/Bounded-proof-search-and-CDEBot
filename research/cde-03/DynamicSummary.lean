import Mathlib

/-! CDE-03 candidate Lean specification of dynamic oversight representations.
No fresh kernel replay has been performed. See REPORT.md for scope. -/

namespace CDE03

universe u v w z
structure Machine (S : Type u) (A : Type v) (B : Type w) where
  next : S → A → S
  emit : S → A → B

variable {S : Type u} {A : Type v} {B : Type w}

def trace (M : Machine S A B) (s : S) : List A → List B
  | [] => []
  | a :: as => M.emit s a :: trace M (M.next s a) as

def Equivalent (M : Machine S A B) (s t : S) : Prop :=
  ∀ as : List A, trace M s as = trace M t as

theorem equivalent_emit (M : Machine S A B) {s t : S}
    (h : Equivalent M s t) (a : A) : M.emit s a = M.emit t a := by
  have h' := h [a]
  simpa [trace] using h'

theorem equivalent_next (M : Machine S A B) {s t : S}
    (h : Equivalent M s t) (a : A) : Equivalent M (M.next s a) (M.next t a) := by
  intro as
  have h' := h (a :: as)
  change M.emit s a :: trace M (M.next s a) as =
    M.emit t a :: trace M (M.next t a) as at h'
  exact (List.cons.inj h').2

theorem equivalent_of_relation (M : Machine S A B) (R : S → S → Prop)
    (hout : ∀ s t a, R s t → M.emit s a = M.emit t a)
    (hnext : ∀ s t a, R s t → R (M.next s a) (M.next t a))
    {s t : S} (h : R s t) : Equivalent M s t := by
  intro as
  induction as generalizing s t with
  | nil => rfl
  | cons a as ih =>
    simp only [trace]
    rw [hout s t a h, ih (hnext s t a h)]

variable {Q : Type z}

structure Simulation (M : Machine S A B) (N : Machine Q A B) where
  encode : S → Q
  emit_eq : ∀ s a, N.emit (encode s) a = M.emit s a
  next_eq : ∀ s a, N.next (encode s) a = encode (M.next s a)

theorem simulation_trace {M : Machine S A B} {N : Machine Q A B}
    (f : Simulation M N) (s : S) (as : List A) :
    trace N (f.encode s) as = trace M s as := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [trace, f.emit_eq, f.next_eq]
    rw [ih]

theorem representation_refines {M : Machine S A B} {N : Machine Q A B}
    (f : Simulation M N) {s t : S} (h : f.encode s = f.encode t) :
    Equivalent M s t := by
  intro as
  calc
    trace M s as = trace N (f.encode s) as := (simulation_trace f s as).symm
    _ = trace N (f.encode t) as := by rw [h]
    _ = trace M t as := simulation_trace f t as

def residual (M : Machine S A B) (s : S) : List A → List B := trace M s

theorem residual_eq_iff (M : Machine S A B) (s t : S) :
    residual M s = residual M t ↔ Equivalent M s t := by
  constructor
  · intro h as
    exact congrFun h as
  · intro h
    funext as
    exact h as

/-- If a family of states is pairwise distinguishable, every exact simulation is
injective on that family. This is the state-count lower-bound bridge. -/
theorem distinguishable_injective {I : Type*} {M : Machine S A B}
    {N : Machine Q A B} (f : Simulation M N) (select : I → S)
    (h : ∀ i j, i ≠ j → ¬ Equivalent M (select i) (select j)) :
    Function.Injective (fun i => f.encode (select i)) := by
  intro i j he
  by_contra hn
  exact h i j hn (representation_refines f he)

#print axioms representation_refines
#print axioms distinguishable_injective

end CDE03
