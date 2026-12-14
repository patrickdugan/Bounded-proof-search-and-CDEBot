import Mathlib

/-! CDE-06 candidate formalization. These statements concern integer difference
constraints, not the upstream PA checker. Fresh kernel replay is required. -/

namespace CDE06

universe u
variable {V : Type u}

inductive BoundedWalk (edge : V → V → ℤ → Prop) : V → V → ℤ → Prop where
  | nil (s : V) : BoundedWalk edge s s 0
  | step {s v t : V} {w c : ℤ} :
      edge s v w → BoundedWalk edge v t c → BoundedWalk edge s t (w + c)

def Feasible (edge : V → V → ℤ → Prop) (z : V → ℤ) : Prop :=
  ∀ {s t : V} {w : ℤ}, edge s t w → z t - z s ≤ w

theorem telescoping {edge : V → V → ℤ → Prop} {z : V → ℤ}
    (hz : Feasible edge z) {s t : V} {c : ℤ}
    (walk : BoundedWalk edge s t c) : z t - z s ≤ c := by
  induction walk with
  | nil s => omega
  | step he tail ih =>
    have h := hz he
    omega

/-- A path proof may be reused with new trusted offset bounds. -/
theorem request_bound {edge : V → V → ℤ → Prop} {z d : V → ℤ}
    (hz : Feasible edge z) {s t : V} {c lo hi delta cap : ℤ}
    (walk : BoundedWalk edge s t c)
    (hlo : lo ≤ d s) (hhi : d t ≤ hi)
    (hcap : c + hi - lo + delta ≤ cap) :
    (z t + d t) - (z s + d s) + delta ≤ cap := by
  have h := telescoping hz walk
  omega

/-- Exactness when a feasible potential attains the path cost, and an admissible
offset vector attains the two independent extrema. Existence of a shortest
path/potential is a separate graph theorem. -/
theorem attainable_bound {edge : V → V → ℤ → Prop} {s t : V}
    {c lo hi delta : ℤ} (walk : BoundedWalk edge s t c)
    (zstar dstar : V → ℤ) (hzstar : Feasible edge zstar)
    (hdist : zstar t - zstar s = c)
    (hlo : dstar s = lo) (hhi : dstar t = hi) :
    (∀ z d : V → ℤ, Feasible edge z → lo ≤ d s → d t ≤ hi →
      (z t + d t) - (z s + d s) + delta ≤ c + hi - lo + delta) ∧
    ∃ z d : V → ℤ, Feasible edge z ∧ lo ≤ d s ∧ d t ≤ hi ∧
      (z t + d t) - (z s + d s) + delta = c + hi - lo + delta := by
  constructor
  · intro z d hz hl hh
    exact request_bound hz walk hl hh (by omega)
  · refine ⟨zstar, dstar, hzstar, by omega, by omega, ?_⟩
    omega

#print axioms telescoping
#print axioms request_bound
#print axioms attainable_bound

end CDE06
