import CDEBot.Arith.MenuProg
import CDEBot.Arith.TableModel

/-!
# Finite lists with entries in a model (M22a)

A fixed source template has a standard number of lines and instructions. The entries of its
parser stack can contain nonstandard budgets. These equations keep the list structure separate
from the values of those entries.
-/

namespace CDEBot.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open SubstProg (dropM nthM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The stack code of a finite list of model values, with the first value at the top. -/
noncomputable def stackM : List V → V
  | [] => 0
  | a :: as => pair a (stackM as) + 1

@[simp] theorem stackM_nil : stackM ([] : List V) = 0 := rfl

@[simp] theorem stackM_cons (a : V) (as : List V) :
    stackM (a :: as) = pair a (stackM as) + 1 := rfl

@[simp] theorem stackM_eq_zero {xs : List V} : stackM xs = 0 ↔ xs = [] := by
  cases xs <;> simp

theorem dropM_stackM (j : ℕ) (xs : List V) : dropM (j : V) (stackM xs) = stackM (xs.drop j) := by
  induction j generalizing xs with
  | zero => simp
  | succ j ih =>
    cases xs with
    | nil => simp
    | cons a as =>
      rw [Nat.cast_succ, add_comm, SubstProg.dropM_add, stackM_cons, SubstProg.dropM_push, ih,
        List.drop_succ_cons]

theorem nthM_stackM (j : ℕ) (xs : List V) : nthM (j : V) (stackM xs) = xs.getD j 0 := by
  rw [SubstProg.nthM_eq, dropM_stackM]
  have e : (xs.drop j).head? = xs[j]? := by
    simp [List.head?_eq_getElem?, List.getElem?_drop]
  rw [List.getD_eq_getElem?_getD, ← e]
  cases xs.drop j <;> simp [SubstProg.pi₁_zero_model]

private theorem dropM_stackM_eq_zero (j : V) (xs : List V) :
    dropM j (stackM xs) = 0 ↔ (xs.length : V) ≤ j := by
  by_cases h : (xs.length : V) ≤ j
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h
    simp [SubstProg.dropM_add, dropM_stackM]
  · obtain ⟨n, rfl⟩ := eq_nat_of_lt_nat (lt_of_not_ge h)
    rw [dropM_stackM, stackM_eq_zero, List.drop_eq_nil_iff]
    exact_mod_cast Iff.rfl

/-- Count the nonempty suffixes visited in `j` length steps. -/
noncomputable def lengthStepsM (j s : V) : V := TextProg.lenLG.eval ![j, s]

instance lengthStepsM_definable : 𝚺ᴬ₁-Function₂ (lengthStepsM : V → V → V) :=
  (Fn.defined₂ TextProg.lenLG (fun _ _ => rfl)).to_definable

theorem lengthStepsM_succ (j s : V) :
    lengthStepsM (j + 1) s = lengthStepsM j s + if dropM j s = 0 then 0 else 1 := by
  by_cases h : dropM j s = 0
  all_goals simp [lengthStepsM, TextProg.lenLG, dropM] at h ⊢
  all_goals simp [h]

private theorem lengthStepsM_stackM (xs : List V) :
    ∀ j, lengthStepsM j (stackM xs) = min j (xs.length : V) := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [lengthStepsM, TextProg.lenLG]
  case succ j ih =>
    rw [lengthStepsM_succ, ih]
    by_cases h : j < (xs.length : V)
    · rw [ite_eq_right (mt (dropM_stackM_eq_zero j xs).mp (not_le.mpr h)),
        min_eq_left h.le, min_eq_left (succ_le_iff_lt.mpr h)]
    · have h' := le_of_not_gt h
      rw [ite_eq_left ((dropM_stackM_eq_zero j xs).mpr h'), min_eq_right h', add_zero,
        min_eq_right (h'.trans (le_add_of_nonneg_right zero_le))]

theorem lenLP_stackM (xs : List V) : TextProg.lenLP.eval ![stackM xs] = (xs.length : V) := by
  have hb : (xs.length : V) ≤ stackM xs := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simpa only [List.length_cons, Nat.cast_succ, stackM_cons] using
        add_le_add_left (ih.trans (le_pair_right a (stackM as))) 1
  change lengthStepsM (stackM xs) (stackM xs) = _
  rw [lengthStepsM_stackM, min_eq_right hb]

theorem stackM_cast (xs : List ℕ) :
    (InstProg.encL xs : V) = stackM (xs.map fun i : ℕ => (i : V)) := by
  induction xs with
  | nil => simp [InstProg.encL]
  | cons a as ih =>
    have hp := InstProg.eval_cast₂ (V := V) (Fn.pr (.var 0) (.var 1)) a (InstProg.encL as)
    simp only [Fn.eval_pr, Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    simp only [InstProg.encL, List.map_cons, stackM_cons, Nat.cast_add, Nat.cast_one, hp, ih]

/-- The pairing code agrees with the standard pairing on two literal values. -/
theorem pair_model_cast (a b : ℕ) : ((pair a b : ℕ) : V) = pair (a : V) (b : V) := by
  simpa using InstProg.eval_cast₂ (V := V) (Fn.pr (.var 0) (.var 1)) a b

theorem tabulateP_cast (get : Fn 2) (n : ℕ) (x : V) :
    (MenuProg.tabulateP get).eval ![(n : V), x] =
      stackM ((List.range n).map fun i : ℕ => get.eval ![(i : V), x]) := by
  let step : Fn 3 := .call₂ get (.var 0) (.snd (.var 2))
  let size : Fn 1 := .fst (.var 0)
  let data := pair (n : V) x
  have hs : TableProg.sizeM size data = (n : V) := by simp [TableProg.sizeM, size, data]
  have hstep (i : V) : TableProg.stepM step i 0 data = get.eval ![i, x] := by
    simp [TableProg.stepM, step, data]
  have hrow : ∀ j : ℕ, j ≤ n →
      TableProg.rowGM step size (j : V) 0 data =
        stackM ((List.range' (n - j) j).map fun i : ℕ => get.eval ![(i : V), x]) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Nat.cast_succ, TableProg.rowGM_succ, hs, hstep, ih (by omega)]
      have hidx : (n : V) - 1 - (j : V) = ((n - (j + 1) : ℕ) : V) := by
        rw [show (n : V) = ((n - (j + 1) : ℕ) : V) + (j : V) + 1 by
          exact_mod_cast (show n = n - (j + 1) + j + 1 by omega),
          add_tsub_cancel_right, add_tsub_cancel_right]
      rw [hidx, List.range'_succ, List.map_cons, stackM_cons]
      rw [show n - (j + 1) + 1 = n - j by omega]
  change TableProg.rowM step size 0 data = _
  rw [TableProg.rowM_eq, hs, hrow n le_rfl, Nat.sub_self, ← List.range_eq_range']

theorem takeLP_stackM (xs : List V) (n : ℕ) :
    MenuProg.takeLP.eval ![(n : V), stackM xs] = stackM (xs.take n) := by
  have e : (if (if (n : V) < (xs.length : V) then 1 else 0 : V) = 0
      then (xs.length : V) else (n : V)) = (min n xs.length : ℕ) := by
    by_cases h : n < xs.length
    · have h' : (n : V) < (xs.length : V) := by exact_mod_cast h
      simp [h', min_eq_left h.le]
    · have h' : ¬ (n : V) < (xs.length : V) := by exact_mod_cast h
      simp [h', min_eq_right (le_of_not_gt h)]
  simp only [MenuProg.takeLP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_ite, InstProg.eval_ltP,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_stackM, e, tabulateP_cast]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h' : i < xs.length := by simp only [List.length_take] at hj; omega
    have hn : SubstProg.nthP.eval ![(i : V), stackM xs] = xs[i] := by
      change nthM (i : V) (stackM xs) = xs[i]
      rw [nthM_stackM]
      simp [List.getD_eq_getElem?_getD, h']
    simp [hn]

/-- Test each entry of a finite stack of model values against its remaining tail. -/
theorem allTailP_stackM {α : Type} (code : α → V) (test : Fn 3)
    (pred : α → List α → Bool) (p : V)
    (h : ∀ a l, test.eval ![code a, stackM (l.map code), p] = (InstProg.b2n (pred a l) : V))
    (l : List α) :
    (MenuProg.allTailP test).eval ![stackM (l.map code), p] =
      (InstProg.b2n (MenuProg.allTail pred l) : V) := by
  have hb : ∀ j : ℕ, j ≤ l.length →
      (MenuProg.allTailG test).eval ![(j : V), stackM (l.map code), p] =
        (InstProg.b2n (MenuProg.allTail pred (l.drop (l.length - j))) : V) := by
    intro j
    induction j with
    | zero => simp [MenuProg.allTailG, MenuProg.allTail]
    | succ j ih =>
      intro hj
      let i := l.length - 1 - j
      have hi : i < l.length := by dsimp [i]; omega
      have hidx : (l.length : V) - 1 - (j : V) = (i : V) := by
        have e : (l.length : V) = (i : V) + (j : V) + 1 := by
          exact_mod_cast (show l.length = i + j + 1 by dsimp [i]; omega)
        rw [e, add_tsub_cancel_right, add_tsub_cancel_right]
      have hd : dropM (i : V) (stackM (l.map code)) =
          pair (code l[i]) (stackM ((l.drop (i + 1)).map code)) + 1 := by
        rw [dropM_stackM, ← List.map_drop, List.drop_eq_getElem_cons hi, List.map_cons, stackM_cons]
      have hs : (MenuProg.allTailG test).eval ![((j + 1 : ℕ) : V), stackM (l.map code), p] =
          (InstProg.b2n (pred l[i] (l.drop (i + 1))) : V) *
            (MenuProg.allTailG test).eval ![(j : V), stackM (l.map code), p] := by
        simp only [Nat.cast_succ, MenuProg.allTailG, Fn.eval_prec_succ, Fn.eval_mul,
          Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_call₂, Fn.eval_call₁,
          Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, lenLP_stackM, List.length_map,
          hidx]
        change test.eval ![π₁ (dropM (i : V) (stackM (l.map code)) - 1),
          π₂ (dropM (i : V) (stackM (l.map code)) - 1), p] * _ = _
        rw [hd, add_tsub_cancel_right, pi₁_pair, pi₂_pair, h]
      rw [hs, ih (by omega), show l.length - (j + 1) = i by dsimp [i]; omega,
        List.drop_eq_getElem_cons hi, MenuProg.allTail, MenuProg.b2n_and, Nat.cast_mul,
        show l.length - j = i + 1 by dsimp [i]; omega]
  simp only [MenuProg.allTailP, Fn.eval_call₃, Fn.eval_var, Fn.eval_call₁, Matrix.cons_val_zero,
    Matrix.cons_val_one, lenLP_stackM, List.length_map, hb l.length le_rfl, Nat.sub_self,
    List.drop_zero]

end CDEBot.Arith
