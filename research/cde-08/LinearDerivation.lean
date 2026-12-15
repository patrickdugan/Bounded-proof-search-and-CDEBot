import Mathlib

/-! CDE-08 candidate proof-calculus interpretation. No fresh kernel replay.
The rules have rational semantics; the JS transcript verifier and parsing are
not formalized here. Integer wire numerators embed into the rationals. -/

open scoped BigOperators
namespace CDE08

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def Holds (x a : J → ℚ) (r : ℚ) : Prop :=
  (∑ j, a j * x j) ≤ r

theorem holds_scale {x a : J → ℚ} {r p : ℚ}
    (hp : 0 ≤ p) (ha : Holds x a r) :
    Holds x (fun j => p * a j) (p * r) := by
  unfold Holds at *
  calc
    (∑ j, (p * a j) * x j) = p * (∑ j, a j * x j) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ p * r := mul_le_mul_of_nonneg_left ha hp

theorem holds_add {x a d : J → ℚ} {r s : ℚ}
    (ha : Holds x a r) (hd : Holds x d s) :
    Holds x (fun j => a j + d j) (r + s) := by
  unfold Holds at *
  calc
    (∑ j, (a j + d j) * x j) =
        (∑ j, a j * x j) + (∑ j, d j * x j) := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ r + s := add_le_add ha hd

/-- The linear derivation language over trusted row inequalities and
nonnegative variables. Every proof tree uses finitely many primitive rules. -/
inductive Derives (A : I → J → ℚ) (b : I → ℚ) :
    (J → ℚ) → ℚ → Prop where
  | row (i : I) : Derives A b (A i) (b i)
  | nonneg (j : J) :
      Derives A b (fun k => if k = j then -1 else 0) 0
  | zero : Derives A b (fun _ => 0) 0
  | scale {a : J → ℚ} {r : ℚ} (p : ℚ) :
      0 ≤ p → Derives A b a r →
      Derives A b (fun j => p * a j) (p * r)
  | add {a d : J → ℚ} {r s : ℚ} :
      Derives A b a r → Derives A b d s →
      Derives A b (fun j => a j + d j) (r + s)
  | weaken {a : J → ℚ} {r s : ℚ} :
      Derives A b a r → r ≤ s → Derives A b a s

theorem derives_sound {A : I → J → ℚ} {b : I → ℚ}
    {x a : J → ℚ} {r : ℚ}
    (hx : ∀ j, 0 ≤ x j)
    (hrows : ∀ i, Holds x (A i) (b i))
    (d : Derives A b a r) : Holds x a r := by
  induction d with
  | row i => exact hrows i
  | nonneg j =>
    unfold Holds
    simpa [ite_mul] using (neg_nonpos.mpr (hx j))
  | zero => simp [Holds]
  | scale p hp _ ih => exact holds_scale hp ih
  | add _ _ ih₁ ih₂ => exact holds_add ih₁ ih₂
  | weaken _ hr ih => exact le_trans ih hr

/-- The final interpreter checks the scaled coefficients and cap against
the exact requested goal. Positive denominator cancellation is sound. -/
theorem scaled_goal {A : I → J → ℚ} {b : I → ℚ}
    {x c : J → ℚ} {cap D : ℚ}
    (hx : ∀ j, 0 ≤ x j)
    (hrows : ∀ i, Holds x (A i) (b i))
    (hD : 0 < D)
    (d : Derives A b (fun j => D * c j) (D * cap)) :
    Holds x c cap := by
  have h := derives_sound hx hrows d
  unfold Holds at h ⊢
  have hh : D * (∑ j, c j * x j) ≤ D * cap := by
    simpa only [Finset.mul_sum, mul_assoc] using h
  exact (mul_le_mul_left hD).mp hh

#print axioms holds_scale
#print axioms holds_add
#print axioms derives_sound
#print axioms scaled_goal
end CDE08
