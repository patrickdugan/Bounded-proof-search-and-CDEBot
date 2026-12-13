import CDEBot.Arith.ParseProg
import CDEBot.Arith.StackModel
import CDEBot.Arith.Registry

/-!
# Recognizer consequences at arbitrary model inputs

Success of the installed `good` program exposes both the installed canonical parse and the tests
of its first two rows and its fallback. The input word and the stack may have model length.
-/

namespace CDEBot.Arith.GoodProg

open CDEBot.Bytes CDEBot.Claims CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC
open InstProg (eval_cast₁ eval_cast₂ wordTestP)
open MenuProg (wordsCode)
open TextProg (lenLP)
open SubstProg (dropM nthM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open Classical in
/-- The word test accepts precisely the word codes in any model. -/
theorem wordTestP_model (t : V) : wordTestP.eval ![t] = (if IsWord t then t else 0) := by
  classical
  by_cases ht : IsWord t
  · simp [wordTestP, ht, wcat_one_right ht]
  · simp [wordTestP, wcat, ht]

end CDEBot.Arith.GoodProg
