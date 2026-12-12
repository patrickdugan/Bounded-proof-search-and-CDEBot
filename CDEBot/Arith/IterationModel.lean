import CDEBot.Arith.LadderProg
import CDEBot.Arith.WordModel

/-!
# Iterating a unary transition at model counts
-/

namespace CDEBot.Arith.LadderProg

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Iterate a unary transition for a model count. -/
noncomputable def iterateM (step : Fn 1) (n s : V) : V := (iterateP step).eval ![n, s]

instance iterateM_definable (step : Fn 1) :
    𝚺ᴬ₁-Function₂ (iterateM step : V → V → V) :=
  (Fn.defined₂ (iterateP step) (fun _ _ => rfl)).to_definable

@[simp] theorem iterateM_zero (step : Fn 1) (s : V) : iterateM step 0 s = s := by
  simp [iterateM, iterateP]

theorem iterateM_succ (step : Fn 1) (n s : V) :
    iterateM step (n + 1) s = step.eval ![iterateM step n s] := by
  simp [iterateM, iterateP]

theorem iterateM_head (step : Fn 1) (n s : V) :
    iterateM step (n + 1) s = iterateM step n (step.eval ![s]) := by
  induction n using ISigma1.sigma1_succ_induction
  · have hdef : 𝚺ᴬ₁-Function₁ (fun x : V => step.eval ![x]) :=
      (Fn.defined₁ step fun _ => rfl).to_definable
    definability
  case zero =>
    simpa only [zero_add, iterateM_zero] using iterateM_succ step (0 : V) s
  case succ n ih => rw [iterateM_succ, ih, iterateM_succ]

theorem iterateM_add (step : Fn 1) (i j s : V) :
    iterateM step (i + j) s = iterateM step j (iterateM step i s) := by
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih => rw [← add_assoc, iterateM_succ, iterateM_succ, ih]

/-- An absorbing state stays fixed for every count in the model. -/
theorem iterateM_fixed (step : Fn 1) {s : V} (h : step.eval ![s] = s) (n : V) :
    iterateM step n s = s := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih => rw [iterateM_succ, ih, h]

end CDEBot.Arith.LadderProg
