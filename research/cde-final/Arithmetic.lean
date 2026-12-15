import CDEBot.Meta
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The support type may be empty. A row outside it carries multiplier zero.
   All statements concern mathematical values, independent of the proof printer. -/
namespace CDEFinal
variable {I J : Type} [Fintype I] [Fintype J]

def dot (a x : J → ℚ) : ℚ := ∑ j, a j * x j

theorem dual (A : I → J → ℚ) (b p : I → ℚ) (c x : J → ℚ) (cap : ℚ)
    (hx : ∀ j, 0 ≤ x j) (hp : ∀ i, 0 ≤ p i)
    (rows : ∀ i, dot (A i) x ≤ b i)
    (cols : ∀ j, c j ≤ ∑ i, p i * A i j) (cost : dot p b ≤ cap) :
    dot c x ≤ cap := by
  calc
    dot c x ≤ ∑ j, (∑ i, p i * A i j) * x j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (cols j) (hx j)
    _ = ∑ i, p i * dot (A i) x := by
      simp only [dot, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ dot p b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rows i) (hp i)
    _ ≤ cap := cost

theorem clearWeights (p : I → ℕ) (a : I → ℚ) (d : ℕ) :
    dot (fun i => (p i : ℚ) / d) a = dot (fun i => (p i : ℚ)) a / d := by
  simp only [dot, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem integerWitness (A : I → J → ℚ) (b : I → ℚ) (p : I → ℕ)
    (c x : J → ℚ) (cap : ℚ) (d : ℕ) (hd : 0 < d)
    (hx : ∀ j, 0 ≤ x j) (rows : ∀ i, dot (A i) x ≤ b i)
    (cols : ∀ j, c j * d ≤ ∑ i, (p i : ℚ) * A i j)
    (cost : dot (fun i => (p i : ℚ)) b ≤ cap * d) : dot c x ≤ cap := by
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  apply dual A b (fun i => (p i : ℚ) / d) c x cap hx
    (fun i => div_nonneg (Nat.cast_nonneg _) pos.le) rows
  · intro j
    change c j ≤ dot (fun i => (p i : ℚ) / d) (fun i => A i j)
    rw [clearWeights, le_div_iff₀ pos]
    exact cols j
  · rw [clearWeights, div_le_iff₀ pos]
    exact cost

theorem signed (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega

/-- Put negative terms on the other side, including the signed right hand side. -/
theorem splitRow (a : J → ℤ) (b : ℤ) (x : J → ℕ) :
    (∑ j, a j * (x j : ℤ)) ≤ b ↔
    (∑ j, (a j).toNat * x j) + (-b).toNat ≤
      (∑ j, (-(a j)).toNat * x j) + b.toNat := by
  have h : (∑ j, a j * (x j : ℤ)) =
      (↑(∑ j, (a j).toNat * x j) : ℤ) - ↑(∑ j, (-(a j)).toNat * x j) := by
    simp only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, ← sub_mul, signed]
  rw [h]
  omega

theorem slack (l r : ℕ) : l < r + 1 ↔ ∃ w, l + w = r := by
  constructor
  · intro h
    exact ⟨r - l, by omega⟩
  · rintro ⟨w, hw⟩
    omega

theorem weighted (p l r w : I → ℕ) (h : ∀ i, l i + w i = r i) :
    (∑ i, p i * l i) + (∑ i, p i * w i) = ∑ i, p i * r i := by
  simp only [← Finset.sum_add_distrib, ← mul_add, h]

theorem cancel (x y d : ℕ) (hd : 0 < d) (h : d * x ≤ d * y) : x ≤ y :=
  Nat.le_of_mul_le_mul_left h hd

/-- Value invariant after signed polynomial normalization. Surplus u includes
    both the column excess evaluated at x and the unused constant budget. -/
theorem combine (p l r : I → ℕ) (d a b u : ℕ) (hd : 0 < d)
    (rows : ∀ i, l i < r i + 1)
    (identity : (∑ i, p i * l i) + d * b = (∑ i, p i * r i) + d * a + u) :
    ∃ w : I → ℕ, (∀ i, l i + w i = r i) ∧
      d * a + (∑ i, p i * w i) + u = d * b ∧ a < b + 1 := by
  let w := fun i => r i - l i
  have hw : ∀ i, l i + w i = r i := fun i => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (rows i))
  have he := weighted p l r w hw
  exact ⟨w, hw, by omega, Nat.lt_succ_iff.mpr (cancel a b d hd (by omega))⟩

/-- A column can be the constant coordinate (x = 1). Then the coverage
    inequality for that column says exactly that weighted cost is within cap.
    The row and goal equalities specify the signed L−R evaluation contract. -/
theorem slackFromCover (A : I → J → ℤ) (c : J → ℤ) (x : J → ℕ)
    (p l r : I → ℕ) (d a b : ℕ) (hd : 0 < d)
    (rows : ∀ i, l i < r i + 1)
    (evalRow : ∀ i, (l i : ℤ) - r i = ∑ j, A i j * x j)
    (evalGoal : (a : ℤ) - b = ∑ j, c j * x j)
    (cover : ∀ j, (d : ℤ) * c j ≤ ∑ i, (p i : ℤ) * A i j) :
    ∃ (u : ℕ) (w : I → ℕ), (∀ i, l i + w i = r i) ∧
      d * a + (∑ i, p i * w i) + u = d * b ∧ a < b + 1 := by
  have h : (d : ℤ) * (a - (b : ℤ)) ≤ ∑ i, (p i : ℤ) * (l i - (r i : ℤ)) := by
    simp only [evalGoal, evalRow, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => (p i : ℤ) * (A i j * x j))]
    refine Finset.sum_le_sum fun j _ => ?_
    simpa only [Finset.sum_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right (cover j) (Int.natCast_nonneg (x j))
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  have bound : (∑ i, p i * r i) + d * a ≤ (∑ i, p i * l i) + d * b := by
    have hz : (∑ i, (p i : ℤ) * r i) + d * (a : ℤ) ≤
        (∑ i, (p i : ℤ) * l i) + d * (b : ℤ) := by omega
    exact_mod_cast hz
  exact ⟨_, combine p l r d a b _ hd rows (Nat.add_sub_of_le bound).symm⟩

/-- One denominator works for every coordinate of a finite nonnegative vector. -/
theorem commonDen (x : J → ℚ) (hx : ∀ j, 0 ≤ x j) :
    ∃ (q : ℕ) (n : J → ℕ), 0 < q ∧ ∀ j, x j = (n j : ℚ) / q := by
  classical
  let q := ∏ j, (x j).den
  have hq : 0 < q := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (x j).den_pos.ne')
  have h : ∀ j, ∃ n : ℕ, x j = (n : ℚ) / q := by
    intro j
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ j)
    refine ⟨(x j).num.toNat * k, ?_⟩
    rw [eq_div_iff (by exact_mod_cast hq.ne' : (q : ℚ) ≠ 0)]
    have hn : 0 ≤ (x j).num := Rat.num_nonneg.mpr (hx j)
    have hd : x j * ((x j).den : ℚ) = (x j).num :=
      (eq_div_iff (by exact_mod_cast (x j).den_pos.ne')).mp (x j).num_div_den.symm
    change q = _ at hk
    rw [hk, Nat.cast_mul, ← mul_assoc, hd, Nat.cast_mul,
      ← Int.cast_natCast (R := ℚ) (x j).num.toNat, Int.toNat_of_nonneg hn]
  exact ⟨q, fun j => Classical.choose (h j), hq, fun j => Classical.choose_spec (h j)⟩

theorem homogenize (a : J → ℚ) (b : ℚ) (n : J → ℕ) (q : ℕ) (hq : 0 < q) :
    dot a (fun j => (n j : ℚ) / q) ≤ b ↔
    dot a (fun j => (n j : ℚ)) ≤ b * q := by
  have h : dot a (fun j => (n j : ℚ) / q) = dot a (fun j => (n j : ℚ)) / q := by
    simp only [dot, div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  rw [h, div_le_iff₀ (by exact_mod_cast hq : (0 : ℚ) < q)]

omit [Fintype I] in
/-- The positive-denominator homogeneous theorem suffices on every rational input. -/
theorem transfer (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) (cap : ℚ)
    (hom : ∀ (n : J → ℕ) (q : ℕ), 0 < q →
      (∀ i, dot (A i) (fun j => (n j : ℚ)) ≤ b i * q) →
      dot c (fun j => (n j : ℚ)) ≤ cap * q)
    (x : J → ℚ) (hx : ∀ j, 0 ≤ x j) (rows : ∀ i, dot (A i) x ≤ b i) :
    dot c x ≤ cap := by
  obtain ⟨q,n,hq,he⟩ := commonDen x hx
  rw [funext he] at rows ⊢
  exact (homogenize c cap n q hq).mpr (hom n q hq fun i =>
    (homogenize (A i) (b i) n q hq).mp (rows i))

#audit_axioms dual
#audit_axioms clearWeights
#audit_axioms integerWitness
#audit_axioms signed
#audit_axioms splitRow
#audit_axioms slack
#audit_axioms weighted
#audit_axioms cancel
#audit_axioms combine
#audit_axioms slackFromCover
#audit_axioms commonDen
#audit_axioms homogenize
#audit_axioms transfer
end CDEFinal
