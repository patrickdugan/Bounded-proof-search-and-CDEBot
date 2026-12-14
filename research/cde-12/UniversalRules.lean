import CDEBot.Install.GroundCertificate

/-! CDE-12 candidate PA rule library and fractional fixture.
These are existential certificate theorems, not an executable extractor.
Fresh compilation in the pinned Lean toolchain is required. -/

namespace CDE12

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CDEBot.Install.GroundCertificate (verifier universalCertificate)

def leF (a b : Term) : Formula := .imp (.lt b a) .falsum

def addBody : Formula :=
  .imp (leF (.var 0) (.var 1))
    (.imp (leF (.var 2) (.var 3))
      (leF (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))))

def scaleBody : Formula :=
  .imp (leF (.var 0) (.var 1))
    (leF (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))

def cancelBody : Formula :=
  .imp (leF (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
    (leF (.var 0) (.var 1))

def transBody : Formula :=
  .imp (leF (.var 0) (.var 1))
    (.imp (leF (.var 1) (.var 2)) (leF (.var 0) (.var 2)))

theorem addCertificate :
    ∃ w, decode w verifier gsC false = some (foralln 4 addBody) := by
  refine universalCertificate (F := addBody) (arity := 4) (by decide) (by decide) ?_
  intro M _ _ ρ
  simp only [addBody, leF, sat, tval]
  intro h₁ h₂
  exact not_lt_of_ge (add_le_add (le_of_not_gt h₁) (le_of_not_gt h₂))

theorem scaleCertificate :
    ∃ w, decode w verifier gsC false = some (foralln 3 scaleBody) := by
  refine universalCertificate (F := scaleBody) (arity := 3) (by decide) (by decide) ?_
  intro M _ _ ρ
  simp only [scaleBody, leF, sat, tval]
  intro h
  exact not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt h) zero_le)

theorem cancelCertificate :
    ∃ w, decode w verifier gsC false = some (foralln 3 cancelBody) := by
  refine universalCertificate (F := cancelBody) (arity := 3) (by decide) (by decide) ?_
  intro M _ _ ρ
  simp only [cancelBody, leF, sat, tval]
  intro h hbad
  exact h (add_lt_add_right hbad _)

theorem transCertificate :
    ∃ w, decode w verifier gsC false = some (foralln 3 transBody) := by
  refine universalCertificate (F := transBody) (arity := 3) (by decide) (by decide) ?_
  intro M _ _ ρ
  simp only [transBody, leF, sat, tval]
  intro h₁ h₂
  exact not_lt_of_ge (le_trans (le_of_not_gt h₁) (le_of_not_gt h₂))

/-- Actual two-variable goal for the fractional sparse-dual fixture:
    2x+y≤5 and x+2y≤5 imply x+y≤4, over PA's natural domain. -/
def fractionalBody : Formula :=
  .imp (leF (.add (.mul (Term.num 2) (.var 0)) (.var 1)) (Term.num 5))
    (.imp (leF (.add (.var 0) (.mul (Term.num 2) (.var 1))) (Term.num 5))
      (leF (.add (.var 0) (.var 1)) (Term.num 4)))

theorem fractionalCertificate :
    ∃ w, decode w verifier gsC false = some (foralln 2 fractionalBody) := by
  refine universalCertificate (F := fractionalBody) (arity := 2) (by decide) (by decide) ?_
  intro M _ _ ρ
  simp only [fractionalBody, leF, sat, tval, tval_num]
  intro h₁ h₂ hbad
  have h₁' : (2 : M) * ρ 0 + ρ 1 ≤ 5 := le_of_not_gt h₁
  have h₂' : ρ 0 + (2 : M) * ρ 1 ≤ 5 := le_of_not_gt h₂
  have hs : (3 : M) * (ρ 0 + ρ 1) ≤ 10 := calc
    (3 : M) * (ρ 0 + ρ 1) = (2 * ρ 0 + ρ 1) + (ρ 0 + 2 * ρ 1) := by ring
    _ ≤ 5 + 5 := add_le_add h₁' h₂'
    _ = 10 := by norm_num
  have ht : (3 : M) * 4 < 3 * (ρ 0 + ρ 1) :=
    mul_lt_mul_of_pos_left hbad (by norm_num)
  have hbound : (10 : M) ≤ 3 * 4 := by norm_num
  exact (not_lt_of_ge (le_trans hs hbound)) ht

#print axioms addCertificate
#print axioms scaleCertificate
#print axioms cancelCertificate
#print axioms transCertificate
#print axioms fractionalCertificate

end CDE12
