import CDEBot.Arith.StackModel
import CDEBot.Arith.TableTransport

/-!
# Reversing an instruction stack in arithmetic models

The compiler accumulates instructions in reverse order. The reversal recovers the compiled
instruction sequence at arbitrary model budgets.
-/

namespace CDEBot.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open SubstProg (dropM nthM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def revGM (j s : V) : V := ReadProg.revG.eval ![j, s]

private instance revGM_definable : 𝚺ᴬ₁-Function₂ (revGM : V → V → V) :=
  (Fn.defined₂ ReadProg.revG fun _ _ => rfl).to_definable

private theorem revGM_succ (j s : V) :
    revGM (j + 1) s = pair (π₂ (π₁ (revGM j s) - 1))
      (pair (π₁ (π₁ (revGM j s) - 1)) (π₂ (revGM j s)) + 1) := by
  simp [revGM, ReadProg.revG, ReadProg.pushP]

private theorem revGM_pending (rows acc : V) :
    ∀ j, π₁ (revGM j (pair rows acc)) = dropM j rows := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [revGM, ReadProg.revG]
  case succ j ih => rw [revGM_succ, pi₁_pair, ih, SubstProg.dropM_succ]

private theorem revGM_inserted (rows acc : V) :
    ∀ j i, i < j → nthM i (π₂ (revGM j (pair rows acc))) = nthM (j - 1 - i) rows := by
  intro j
  induction j using ISigma1.pi1_succ_induction
  · definability
  case zero => intro i hi; exact False.elim (not_lt_of_ge zero_le hi)
  case succ j ih =>
    intro i hi
    rw [revGM_succ, pi₂_pair, revGM_pending]
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp [SubstProg.nthM_eq]
    · have hij : i < j := lt_of_add_lt_add_right hi
      rw [SubstProg.nthM_push_succ, ih i hij, add_tsub_cancel_right,
        show i + 1 = 1 + i by rw [add_comm], ← tsub_tsub]

/-- A position in the reversed stack corresponds to the same distance from the other end. -/
theorem nthM_revP (rows : V) {n i : V} (hi : i < n) :
    nthM i (ReadProg.revP.eval ![n, rows]) = nthM (n - 1 - i) rows :=
  revGM_inserted rows 0 n i hi

private theorem revGM_stackM (rows acc : List V) (j : ℕ) (hj : j ≤ rows.length) :
    revGM (j : V) (pair (stackM rows) (stackM acc)) =
      pair (stackM (rows.drop j)) (stackM ((rows.take j).reverse ++ acc)) := by
  induction j with
  | zero => simp [revGM, ReadProg.revG]
  | succ j ih =>
    have hlt : j < rows.length := by omega
    rw [Nat.cast_succ, revGM_succ, ih (by omega), List.drop_eq_getElem_cons hlt,
      List.take_succ_eq_append_getElem hlt]
    simp only [stackM_cons, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
      List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]

/-- A finite stack of model values reverses in the same order as its Lean list. -/
theorem revP_stackM (rows : List V) :
    ReadProg.revP.eval ![(rows.length : V), stackM rows] = stackM rows.reverse := by
  have h := revGM_stackM rows [] rows.length le_rfl
  simp only [stackM_nil, List.take_length, List.append_nil] at h
  change π₂ (revGM (rows.length : V) (pair (stackM rows) 0)) = _
  rw [h, pi₂_pair]

end CDEBot.Arith
