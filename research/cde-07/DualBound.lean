import Mathlib

/-! CDE-07 candidate formalization of the exact rational dual implication.
This is a standalone paper-proof transcription. Fresh Lean replay required.
It does not formalize the floating simplex, wire format, or checker implementation. -/

open scoped BigOperators
namespace CDE07

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Signed coefficients are allowed. Nonnegative primal variables permit
coordinatewise dual domination; free variables instead require equality or
an explicit encoding into nonnegative variables. -/
theorem dual_bound
    (A : I → J → ℚ) (b λ : I → ℚ) (c x : J → ℚ)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ i, 0 ≤ λ i)
    (hrow : ∀ i, (∑ j, A i j * x j) ≤ b i)
    (hcover : ∀ j, c j ≤ ∑ i, λ i * A i j) :
    (∑ j, c j * x j) ≤ ∑ i, λ i * b i := by
  calc
    (∑ j, c j * x j) ≤ ∑ j, (∑ i, λ i * A i j) * x j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcover j) (hx j)
    _ = ∑ j, ∑ i, λ i * (A i j * x j) := by
      simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ j, λ i * (A i j * x j) := Finset.sum_comm
    _ = ∑ i, λ i * (∑ j, A i j * x j) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ i, λ i * b i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hl i)

/-- Matching exact primal and dual objective values certify an optimum
without relying on the correctness of the solver that discovered them. -/
theorem attained_dual_bound
    (A : I → J → ℚ) (b λ : I → ℚ) (c xstar : J → ℚ)
    (hxstar : ∀ j, 0 ≤ xstar j)
    (hl : ∀ i, 0 ≤ λ i)
    (hstar : ∀ i, (∑ j, A i j * xstar j) ≤ b i)
    (hcover : ∀ j, c j ≤ ∑ i, λ i * A i j)
    (hgap : (∑ j, c j * xstar j) = ∑ i, λ i * b i) :
    (∀ j, 0 ≤ xstar j) ∧
    (∀ i, (∑ j, A i j * xstar j) ≤ b i) ∧
    (∀ x : J → ℚ, (∀ j, 0 ≤ x j) →
      (∀ i, (∑ j, A i j * x j) ≤ b i) →
      (∑ j, c j * x j) ≤ ∑ j, c j * xstar j) := by
  refine ⟨hxstar, hstar, ?_⟩
  intro x hx hr
  rw [hgap]
  exact dual_bound A b λ c x hx hl hr hcover

#print axioms dual_bound
#print axioms attained_dual_bound
end CDE07
