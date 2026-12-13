import CDEBot.Arith.FiniteStack

/-!
# Internal stack lengths and suffix tests

Unlike a fixed template's stack, the stack of an arbitrary recognized opponent can have
nonstandard length. Dropping entries strictly decreases its code until it reaches zero.
-/

namespace CDEBot.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open SubstProg (dropM dropM_add dropM_succ dropM_nil pi₂_zero_model nthM nthM_eq)
open TextProg (lenLP lenLG)
open MenuProg (allTailP allTailG)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Read a lookup evaluation as the named model operation. -/
theorem nthP_eval_eq_nthM (i s : V) : SubstProg.nthP.eval ![i, s] = nthM i s := rfl

theorem dropM_eq_nil_of_le (s : V) {j : V} (h : s ≤ j) : dropM j s = 0 := by
  have hb : ∀ i : V, dropM i s ≠ 0 → dropM i s + i ≤ s := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ i ih =>
      intro hn
      have hi : dropM i s ≠ 0 := by
        intro hi
        rw [dropM_succ, hi, zero_tsub, pi₂_zero_model] at hn
        exact hn rfl
      have h : π₂ (dropM i s - 1) + 1 ≤ dropM i s := by
        calc
          π₂ (dropM i s - 1) + 1 ≤ (dropM i s - 1) + 1 :=
            add_le_add_left (pi₂_le_self (dropM i s - 1)) 1
          _ = dropM i s := tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hi))
      rw [dropM_succ, show i + 1 = 1 + i by rw [add_comm], ← add_assoc]
      exact (add_le_add_left h i).trans (ih hi)
  by_contra hn
  have hh := hb j hn
  exact (not_lt_of_ge h) ((lt_add_of_pos_left j (pos_iff_ne_zero.mpr hn)).trans_le hh)

/-- The length program returns the first index where the stack is exhausted. -/
theorem lenLP_le_iff_dropM_eq_zero (s j : V) : lenLP.eval ![s] ≤ j ↔ dropM j s = 0 := by
  obtain ⟨l, hl, hmin⟩ := InductionOnHierarchy.least_number 𝚺 1
    (P := fun l : V => dropM l s = 0) (by definability) (dropM_eq_nil_of_le s le_rfl)
  have hdrop (i : V) : dropM i s = 0 ↔ l ≤ i := by
    constructor
    · exact fun hz => le_of_not_gt (fun hi => hmin i hi hz)
    · intro hi
      obtain ⟨u, rfl⟩ := le_iff_exists_add.mp hi
      rw [dropM_add, hl, dropM_nil]
  have hlen : ∀ i : V, lengthStepsM i s = min i l := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp [lengthStepsM, lenLG]
    case succ i ih =>
      rw [lengthStepsM_succ, ih]
      by_cases hi : i < l
      · rw [ite_eq_right (mt (hdrop i).mp (not_le.mpr hi)), min_eq_left hi.le,
          min_eq_left (succ_le_iff_lt.mpr hi)]
      · have h := le_of_not_gt hi
        rw [ite_eq_left ((hdrop i).mpr h), min_eq_right h, add_zero,
          min_eq_right (h.trans (le_add_of_nonneg_right zero_le))]
  have hls : l ≤ s := (hdrop s).mp (dropM_eq_nil_of_le s le_rfl)
  change lengthStepsM s s ≤ j ↔ _
  rw [hlen, min_eq_right hls, hdrop]

/-- Taking a suffix subtracts its start position from the internal length. -/
theorem lenLP_dropM (s i : V) : lenLP.eval ![dropM i s] = lenLP.eval ![s] - i := by
  apply le_antisymm
  · apply (lenLP_le_iff_dropM_eq_zero _ _).mpr
    rw [← dropM_add]
    apply (lenLP_le_iff_dropM_eq_zero _ _).mp
    exact le_add_tsub
  · have h := (lenLP_le_iff_dropM_eq_zero (dropM i s) _).mp le_rfl
    rw [← dropM_add, ← lenLP_le_iff_dropM_eq_zero] at h
    exact tsub_le_iff_right.mpr (by rwa [add_comm])

/-- Push adds one entry to the internal length. -/
theorem lenLP_push (a s : V) : lenLP.eval ![pair a s + 1] = lenLP.eval ![s] + 1 := by
  have hpos : 0 < lenLP.eval ![pair a s + 1] := by
    apply lt_of_not_ge
    intro h
    have e := (lenLP_le_iff_dropM_eq_zero _ _).mp h
    simp at e
  have he := lenLP_dropM (pair a s + 1) 1
  rw [SubstProg.dropM_push] at he
  rw [he, tsub_add_cancel_of_le (pos_iff_one_le.mp hpos)]

/-- A tabulated row has one entry for each position. -/
theorem lenLP_tabulateP (get : Fn 2) (n x : V) :
    lenLP.eval ![(MenuProg.tabulateP get).eval ![n, x]] = n := by
  let step : Fn 3 := .call₂ get (.var 0) (.snd (.var 2))
  let size : Fn 1 := .fst (.var 0)
  have hlen (j : V) :
      lenLP.eval ![TableProg.rowGM step size j 0 (pair n x)] = j := by
    change lengthStepsM (TableProg.rowGM step size j 0 (pair n x))
      (TableProg.rowGM step size j 0 (pair n x)) = _
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp [lengthStepsM, lenLG]
    case succ j ih =>
      change lenLP.eval ![TableProg.rowGM step size (j + 1) 0 (pair n x)] = _
      change lenLP.eval ![TableProg.rowGM step size j 0 (pair n x)] = _ at ih
      rw [TableProg.rowGM_succ, lenLP_push, ih]
  change lenLP.eval ![TableProg.rowM step size 0 (pair n x)] = _
  rw [TableProg.rowM_eq]
  simpa [TableProg.sizeM, size] using hlen n

/-- At an in-range index the tabulator returns the requested entry. -/
theorem nthM_tabulateP (get : Fn 2) {n x i : V} (hi : i < n) :
    nthM i ((MenuProg.tabulateP get).eval ![n, x]) = get.eval ![i, x] := by
  let step : Fn 3 := .call₂ get (.var 0) (.snd (.var 2))
  let size : Fn 1 := .fst (.var 0)
  have h : i < TableProg.sizeM size (pair n x) := by simpa [TableProg.sizeM, size] using hi
  change nthM i (TableProg.rowM step size 0 (pair n x)) = _
  rw [TableProg.nthM_rowM_lt step size h]
  simp [TableProg.stepM, step]

end CDEBot.Arith
