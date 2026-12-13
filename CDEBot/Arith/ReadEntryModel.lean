import CDEBot.Arith.EntryModel
import CDEBot.Arith.IterationModel
import CDEBot.Arith.NameProg
import CDEBot.Arith.PrintModel
import CDEBot.Arith.ReadProg
import CDEBot.Arith.StackModel

/-!
# Installed expression-table entries for model syntax

The reader finds variables and ordinary constructor blocks in arbitrary word windows. Its
argument loop retains their endpoints, including when numerals or source names have
nonstandard length.
-/

namespace CDEBot.Arith.ReadProg

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open SubstProg (nthM)
open WireProg
open InstProg (eval_cast₁)
open TableProg (tableM sizeM)
open InstProg (eval_ifEq eval_ltP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private instance readerTable_definable :
    𝚺ᴬ₁-Function₂ (tableM stepP sizeP : V → V → V) :=
  (Fn.defined₂ (TableProg.tableP stepP sizeP) (fun _ _ => rfl)).to_definable

end CDEBot.Arith.ReadProg
