import CDEBot.Arith.IterationModel
import CDEBot.Arith.RankProg

/-!
# Shortlex length classes at model ranks (M22b and M22c)

The locator subtracts each earlier class once and keeps the first class containing the rank.
The scan has a word at every rank below the end of its budget's last length class.
-/

namespace CDEBot.Arith.RankProg

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open LadderProg (iterateM iterateM_zero iterateM_succ iterateM_add)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The number of words having length `l`. -/
noncomputable def powerM (l : V) : V := pow100P.eval ![l]

instance powerM_definable : 𝚺ᴬ₁-Function₁ (powerM : V → V) :=
  (Fn.defined₁ pow100P fun _ => rfl).to_definable

@[simp] theorem powerM_zero : powerM (0 : V) = 1 := by simp [powerM, pow100P]

theorem powerM_succ (l : V) : powerM (l + 1) = powerM l * 100 := by simp [powerM, pow100P]

/-- Count the nonempty words of length at most the input budget. -/
def countP : Fn 1 := .prec .zero
  (.add (.var 0) (.call₁ pow100P (.add (.var 1) .one)))

/-- The number of nonempty words of length at most `l`. -/
noncomputable def wordCountM (l : V) : V := countP.eval ![l]

instance wordCountM_definable : 𝚺ᴬ₁-Function₁ (wordCountM : V → V) :=
  (Fn.defined₁ countP fun _ => rfl).to_definable

@[simp] theorem wordCountM_zero : wordCountM (0 : V) = 0 := by simp [wordCountM, countP]

theorem wordCountM_succ (l : V) : wordCountM (l + 1) = wordCountM l + powerM (l + 1) := by
  simp [wordCountM, countP, powerM]

theorem wordCountM_mono : Monotone (wordCountM : V → V) := by
  intro i j h
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    rw [← add_assoc, wordCountM_succ]
    exact (ih (le_add_of_nonneg_right zero_le)).trans (le_add_of_nonneg_right zero_le)

private theorem locateStepM (a l j : V) :
    locateStepP.eval ![pair a (pair l j)] = if a = 0 then
      if j < powerM l then pair (pair l j + 1) (pair l j)
      else pair 0 (pair (l + 1) (j - powerM l))
    else pair a (pair l j) := by
  have he : pow100P.eval ![l] = powerM l := rfl
  by_cases h : j < powerM l <;> simp [locateStepP, he, h]

private theorem locateM_skips (d r : V) (hd : wordCountM d ≤ r) :
    ∀ i ≤ d, iterateM locateStepP i (pair 0 (pair 1 r)) =
      pair 0 (pair (i + 1) (r - wordCountM i)) := by
  intro i
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp
  case succ i ih =>
    intro hi
    have hic := (wordCountM_mono hi).trans hd
    have hle : powerM (i + 1) ≤ r - wordCountM i := by
      obtain ⟨z, hz⟩ := le_iff_exists_add.mp hic
      rw [hz, wordCountM_succ, add_assoc, add_tsub_cancel_left]
      exact le_add_of_nonneg_right zero_le
    rw [iterateM_succ, ih ((lt_add_one i).le.trans hi), locateStepM, ite_eq_left rfl,
      ite_eq_right (not_lt.mpr hle), wordCountM_succ, tsub_tsub]

private theorem locateM_fixed {a l j : V} (ha : a ≠ 0) :
    ∀ n, iterateM locateStepP n (pair a (pair l j)) = pair a (pair l j) := by
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => rw [iterateM_succ, ih, locateStepM, ite_eq_right ha]

/-- The locator recovers the class and local rank, for any budget that includes the class. -/
theorem locateP_at_class {k d j : V} (hk : d + 1 ≤ k) (hj : j < powerM (d + 1)) :
    locateP.eval ![k, (1 : V), wordCountM d + j] = pair (d + 1) j + 1 := by
  let r := wordCountM d + j
  let initial := pair 0 (pair 1 r)
  have hd : wordCountM d ≤ r := le_add_of_nonneg_right zero_le
  have hskip := locateM_skips d r hd d le_rfl
  change iterateM locateStepP d initial = _ at hskip
  have hsub : r - wordCountM d = j := by simp [r]
  obtain ⟨n, hn⟩ := le_iff_exists_add.mp hk
  change π₁ (iterateM locateStepP k initial) = _
  have hNZ : pair (d + 1) j + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  rw [hn, iterateM_add, iterateM_succ, hskip, hsub, locateStepM, ite_eq_left rfl,
    ite_eq_left hj, locateM_fixed hNZ, pi₁_pair]

/-- `rankwordP` prints the digits of the recovered local rank. -/
theorem rankwordP_at_class {k d j : V} (hk : d + 1 ≤ k) (hj : j < powerM (d + 1)) :
    rankwordP.eval ![k, wordCountM d + j] = rankDigitsP.eval ![d + 1, j] + 1 := by
  have h₀ : k ≠ 0 := ne_of_gt ((zero_le.trans_lt (lt_add_of_pos_right d one_pos)).trans_le hk)
  have hNZ (v : V) : v + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [rankwordP, h₀, locateP_at_class hk hj, hNZ]

/-- An in-range rank lies in a positive length class within the budget. -/
theorem rankClass {k j : V} (hj : j < wordCountM k) :
    ∃ d u, d + 1 ≤ k ∧ u < powerM (d + 1) ∧ j = wordCountM d + u := by
  have hpos : k ≠ 0 := by intro h; simp [h] at hj
  obtain ⟨n, rfl⟩ := (zero_or_succ k).resolve_left hpos
  obtain ⟨d, hd, hmin⟩ := InductionOnHierarchy.least_number 𝚺 1
    (P := fun d : V => j < wordCountM (d + 1)) (by definability) hj
  have hd' : d ≤ n := le_of_not_gt fun h => hmin n h hj
  have hlow : wordCountM d ≤ j := by
    rcases zero_or_succ d with rfl | ⟨e, rfl⟩
    · simp
    · exact le_of_not_gt (hmin e (lt_add_one e))
  obtain ⟨u, h⟩ := le_iff_exists_add.mp hlow
  have hu : u < powerM (d + 1) := by
    rw [wordCountM_succ, h] at hd
    exact lt_of_add_lt_add_left hd
  exact ⟨d, u, add_le_add_left hd' 1, hu, h⟩

/-- There is no missing word before the end of a positive-budget shortlex scan. -/
theorem rankwordP_live {k j : V} (hj : j < wordCountM k) : rankwordP.eval ![k, j] ≠ 0 := by
  obtain ⟨d, u, hd, hu, rfl⟩ := rankClass hj
  rw [rankwordP_at_class hd hu]
  exact ne_of_gt (lt_of_lt_of_le one_pos le_add_self)

/-- At a positive budget, ranks at or beyond the word count have no word. -/
theorem rankwordP_dead {k j : V} (hk : k ≠ 0) (hj : wordCountM k ≤ j) :
    rankwordP.eval ![k, j] = 0 := by
  have hskip := locateM_skips k j hj k le_rfl
  have h : locateP.eval ![k, (1 : V), j] = 0 := by
    change π₁ (iterateM locateStepP k (pair 0 (pair 1 j))) = 0
    rw [hskip, pi₁_pair]
  simp [rankwordP, hk, h]

end CDEBot.Arith.RankProg
