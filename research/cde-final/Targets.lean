import CDEBot.Statements.Surface.Checker
import CDEBot.Statements.Surface.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order

/- Independent specification of the four ends. A numeral in a target here is
   unary. Using Term.num (binary Horner syntax) would give a different goal. -/
open CDEBot CDEBot.Surface
namespace CDEFinal

def unary : ℕ → Term
  | 0 => .zero
  | n+1 => .succ (unary n)

def leF (a b : Term) : Formula := .lt a (.succ b)

def cancelGoal : Formula :=
  let k := Term.succ (.var 2)
  .all (.all (.all (.imp (leF (.mul k (.var 0)) (.mul k (.var 1)))
    (leF (.var 0) (.var 1)))))

def rowsGoal (b c : Term) : Formula :=
  let x := Term.var 0
  let y := Term.var 1
  .all (.all (.imp (leF (.add (.mul (unary 2) x) y) b)
    (.imp (leF (.add x (.mul (unary 2) y)) b) (leF (.add x y) c))))

def naturalGoal := rowsGoal (unary 5) (unary 4)
def homogeneousGoal := Formula.all <|
  rowsGoal (.mul (unary 5) (.var 2)) (.mul (unary 4) (.var 2))
def mpGoal := leF (.add (unary 1) (unary 2)) (unary 4)

theorem printed :
    cancelGoal.encode = b!"6663142010.00.242010.01.100.201." ∧
    naturalGoal.encode = b!"66313422100.01.222222131300.422101.22222211300.01.222221" ∧
    homogeneousGoal.encode =
      b!"666313422100.01.24222221010.31300.422101.24222221010.1300.01.2422221010." ∧
    mpGoal.encode = b!"1321221222221" := by
  decide +kernel

theorem cancelTrue : cancelGoal.True' := by
  change ∀ k y x : ℕ, (k+1)*x < (k+1)*y+1 → x < y+1
  intro k y x h
  exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left (Nat.lt_succ_iff.mp h) (Nat.succ_pos k))

theorem homogeneousMeaning : homogeneousGoal.True' ↔
    ∀ q y x : ℕ, 2*x+y ≤ 5*q → x+2*y ≤ 5*q → x+y ≤ 4*q := by
  change (∀ q y x : ℕ, 2*x+y < 5*q+1 → x+2*y < 5*q+1 → x+y < 4*q+1) ↔ _
  simp only [Nat.lt_succ_iff]

theorem homogeneousTrue : homogeneousGoal.True' := by
  apply homogeneousMeaning.mpr
  intro q y x h₁ h₂
  omega

theorem naturalTrue : naturalGoal.True' := by
  change ∀ y x : ℕ, 2*x+y < 5+1 → x+2*y < 5+1 → x+y < 4+1
  intro y x
  simpa only [Nat.lt_succ_iff, Nat.mul_one] using homogeneousMeaning.mp homogeneousTrue 1 y x

theorem mpTrue : mpGoal.True' := by
  change (1:ℕ) + 2 < 4 + 1
  decide

/-- Specialize the semantic reading of the printed homogeneous theorem
    at any common denominator. Keep the non-strict inequality at 4. -/
theorem fractionalRat (q y x : ℕ) (hq : 0 < q)
    (h₁ : 2 * ((x : ℚ) / q) + (y : ℚ) / q ≤ 5)
    (h₂ : (x : ℚ) / q + 2 * ((y : ℚ) / q) ≤ 5) :
    (x : ℚ) / q + (y : ℚ) / q ≤ 4 := by
  have pos : (0 : ℚ) < q := by exact_mod_cast hq
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ pos] at h₁ h₂
  rw [← add_div, div_le_iff₀ pos]
  have h := homogeneousMeaning.mp homogeneousTrue q y x (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  exact_mod_cast h

theorem registryIndependent (gs : List Formula) :
    tr gs naturalGoal = tr [] naturalGoal ∧ tr gs cancelGoal = tr [] cancelGoal ∧
    tr gs homogeneousGoal = tr [] homogeneousGoal ∧ tr gs mpGoal = tr [] mpGoal :=
  ⟨rfl,rfl,rfl,rfl⟩

#audit_axioms printed
#audit_axioms cancelTrue
#audit_axioms homogeneousMeaning
#audit_axioms homogeneousTrue
#audit_axioms naturalTrue
#audit_axioms mpTrue
#audit_axioms fractionalRat
#audit_axioms registryIndependent
end CDEFinal
