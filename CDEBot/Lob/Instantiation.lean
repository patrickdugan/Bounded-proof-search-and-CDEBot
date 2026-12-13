import CDEBot.Lob.Dovetail
import CDEBot.Statements.Claims.Calculus

/-!
# Instantiation as substitution

`Formula.instantiate_eq_many`: instantiating a formula at a term is the simultaneous substitution
of the one-element list holding that term.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

/-! ## Instantiation -/

/-- Instantiation is the substitution of a one-element list. -/
theorem Formula.instantiate_eq_many (f : Formula) (t : Term) : f.instantiate t = f.many [t] := by
  unfold Formula.instantiate Formula.subst Formula.many
  congr 1
  funext n q
  simp only [Formula.substVar, Formula.manyVar]
  rcases lt_trichotomy q n with h | rfl | h
  · simp [h]
  · simp
  · have h3 : [t][q - n]? = none := by simp; omega
    simp [show ¬ q < n by omega, show q ≠ n by omega, h3, h]

end CDEBot.Lob
