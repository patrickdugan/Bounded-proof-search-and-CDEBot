import CDEBot.Arith.NameRun

/-!
# Closed names of opponent templates

As with the ladder template, the opponent name has a single free budget slot. Its value and the
code printed when that slot is filled agree with the installed source printer and naming program.
-/

namespace CDEBot.Arith

open CDEBot.Abstract (opponentBlocks tmpl opponentBlocks_ok)
open CDEBot.Bytes CDEBot.Guest CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open InstProg (numcodeM tPrintM)

/-- The opponent's name as a term in the budget slot. -/
def opponentName (p a : Bytes) (T : Tree Bytes Bytes) : Term :=
  (tmpl (Term.num 1) [] (opponentBlocks p a T)).plug [.inl (.var 0)]

theorem opponentName_shape (p a : Bytes) (T : Tree Bytes Bytes) :
    (opponentName p a T).noParam = true ∧ (opponentName p a T).scope ≤ 1 :=
  templateName_shape (opponentBlocks p a T)

/-- Through the registry, the name reads the text of its model-valued budget instance. -/
@[headline] theorem opponentName_value {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (p a : Bytes) (T : Tree Bytes Bytes) (ρ : ℕ → V) :
    tval (provOps V gsC) ρ (opponentName p a T) =
      (templatePrintP (opponentBlocks p a T)).eval ![ρ 0] :=
  templateName_print (opponentBlocks p a T) ρ

/-- The particular closed term read by the interpreter is the numeral instance of the name. -/
theorem opponentName_code {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (p a : Bytes) (T : Tree Bytes Bytes) (k : V) :
    NameProg.nameM ((templatePrintP (opponentBlocks p a T)).eval ![k]) =
      tPrintM [some (numcodeM k)] 0 (opponentName p a T) := by
  rw [NameProg.nameM_template k _ (opponentBlocks_ok p a T), templateInstance_print]
  rfl

end CDEBot.Arith
