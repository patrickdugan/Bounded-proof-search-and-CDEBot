import CDEBot.Arith.CertWordModel
import CDEBot.Arith.RankWordModel

/-!
# Bounded closed-certificate search in models of arithmetic

The rank loop records the first successful trial plus one. Zero means the supplied prefix
was exhausted. Both the selector and the register benchmarks need this search with a budget
that ranges over the model.
-/

namespace CDEBot.Arith.BoundedSearch

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC (wlen)
open RankProg (rankwordP countP wordCountM)
open InstProg (ifEq ltP)

/-- Scan `n` ranks with fixed trial data. A successful trial returns a nonzero flag. -/
def firstRankP (trial : Fn 2) : Fn 2 :=
  .prec .zero <| .ite (.var 0) (.var 0)
    (.ite (.call₂ trial (.var 1) (.var 2)) (.add (.var 1) .one) .zero)

/-- Try one certificate rank. The fixed data are `⟪k, ⟪v, e⟫⟫`. -/
noncomputable def trialP (gs : ℕ) : Fn 2 :=
  let data : Fn 2 := .var 1
  let k := data.fst
  let rankWord := Fn.call₂ rankwordP k (.var 0)
  let word := rankWord.sub .one
  .ite rankWord (.ite (ltP (.len word) (k.add .one))
    (ifEq (.call₃ (CertProg.checkCP false gs) data.snd.fst word data.snd.snd) 1 .one .zero)
    .zero) .zero

/-- Search for end code `e` under verifier code `v` and budget `k`.
The empty word cannot pass the closed checker, so the zero budget uses the empty prefix. -/
noncomputable def scanP (gs : ℕ) : Fn 3 :=
  .call₂ (firstRankP (trialP gs)) (.call₁ countP (.var 0)) (.pr (.var 0) (.pr (.var 1) (.var 2)))

section Model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def firstRankM (trial : Fn 2) (count data : M) : M :=
  (firstRankP trial).eval ![count, data]

instance firstRankM_definable (trial : Fn 2) : 𝚺ᴬ₁-Function₂ (firstRankM trial : M → M → M) :=
  (Fn.defined₂ (firstRankP trial) fun _ _ => rfl).to_definable

private noncomputable def trialM (trial : Fn 2) (rank data : M) : M := trial.eval ![rank, data]

private instance trialM_definable (trial : Fn 2) : 𝚺ᴬ₁-Function₂ (trialM trial : M → M → M) :=
  (Fn.defined₂ trial fun _ _ => rfl).to_definable

theorem firstRankP_succ (trial : Fn 2) (n data : M) :
    (firstRankP trial).eval ![n + 1, data] =
      if (firstRankP trial).eval ![n, data] ≠ 0 then (firstRankP trial).eval ![n, data]
      else if trial.eval ![n, data] ≠ 0 then n + 1 else 0 := by
  by_cases h : (firstRankP trial).eval ![n, data] = 0 <;>
    by_cases ht : trial.eval ![n, data] = 0 <;>
    simp only [firstRankP, Fn.eval_prec_succ, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var,
      Fn.eval_add, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h ht ⊢ <;> simp [h, ht]

/-- An arbitrary model prefix succeeds exactly when one of its trials succeeds. -/
theorem firstRankP_hit (trial : Fn 2) (data : M) : ∀ n : M,
    (firstRankP trial).eval ![n, data] ≠ 0 ↔ ∃ j < n, trial.eval ![j, data] ≠ 0 := by
  change ∀ n : M, firstRankM trial n data ≠ 0 ↔ ∃ j < n, trialM trial j data ≠ 0
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [firstRankM, firstRankP]
  case succ n ih =>
    unfold firstRankM trialM at ih ⊢
    rw [firstRankP_succ]
    by_cases h : (firstRankP trial).eval ![n, data] ≠ 0
    · obtain ⟨j, hj, ht⟩ := ih.mp h
      simp [h, show ∃ j < n + 1, trial.eval ![j, data] ≠ 0 from
        ⟨j, hj.trans_le (lt_add_one n).le, ht⟩]
    have hnone : ¬∃ j < n, trial.eval ![j, data] ≠ 0 := fun h' => h (ih.mpr h')
    by_cases ht : trial.eval ![n, data] ≠ 0
    · have hpos : n + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
      simp [h, ht, hpos, show ∃ j < n + 1, trial.eval ![j, data] ≠ 0 from
        ⟨n, lt_add_one n, ht⟩]
    · have hm : ¬∃ j < n + 1, trial.eval ![j, data] ≠ 0 := by
        rintro ⟨j, hj, htr⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hj' | rfl
        · exact hnone ⟨j, hj', htr⟩
        · exact ht htr
      simp [h, ht, hm]

/-- Extending a prefix preserves its first successful rank once one has been found. -/
theorem firstRankM_stable (trial : Fn 2) (data n : M) (h : firstRankM trial n data ≠ 0) :
    ∀ d : M, firstRankM trial (n + d) data = firstRankM trial n data := by
  intro d
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ d ih =>
    rw [← add_assoc]
    change (firstRankP trial).eval ![n + d + 1, data] = _
    rw [firstRankP_succ]
    change (if firstRankM trial (n + d) data ≠ 0 then firstRankM trial (n + d) data
      else if trialM trial (n + d) data ≠ 0 then n + d + 1 else 0) = _
    simp [ih, h]

/-- At the first accepting rank, every preceding trial has failed. -/
theorem firstRankM_first (trial : Fn 2) (data count bound : M) (hb : bound < count)
    (h : trial.eval ![bound, data] ≠ 0) :
    ∃ j ≤ bound, firstRankM trial count data = j + 1 ∧ trial.eval ![j, data] ≠ 0 ∧
      ∀ i < j, trial.eval ![i, data] = 0 := by
  obtain ⟨j, hj, hmin⟩ := InductionOnHierarchy.least_number 𝚺 1
    (P := fun j : M => trialM trial j data ≠ 0) (by definability) h
  have hle : j ≤ bound := le_of_not_gt fun hlt => hmin bound hlt h
  have hzero : firstRankM trial j data = 0 := by
    by_contra hn
    obtain ⟨i, hi, ht⟩ := (firstRankP_hit trial data j).mp hn
    exact hmin i hi ht
  have hfirst : firstRankM trial (j + 1) data = j + 1 := by
    unfold firstRankM at hzero ⊢
    rw [firstRankP_succ]
    simp [hzero, show trial.eval ![j, data] ≠ 0 from hj]
  have hpos : firstRankM trial (j + 1) data ≠ 0 := by
    rw [hfirst]
    exact ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr (hle.trans_lt hb))
  refine ⟨j, hle, by rw [hd, firstRankM_stable trial data _ hpos, hfirst], hj, ?_⟩
  intro i hi
  by_contra hn
  exact hmin i hi hn

/-- The winning rank is an accepting rank in the prefix through any known accepting trial. -/
theorem firstRankM_through (trial : Fn 2) (data count bound : M) (hb : bound < count)
    (h : trial.eval ![bound, data] ≠ 0) :
    ∃ j ≤ bound, firstRankM trial count data = j + 1 ∧ trial.eval ![j, data] ≠ 0 := by
  obtain ⟨j, hj, hr, ht, _⟩ := firstRankM_first trial data count bound hb h
  exact ⟨j, hj, hr, ht⟩

/-- When the known accepting trial has a standard rank, every possible winner belongs
to a single fixed finite prefix, even at a nonstandard search budget. -/
theorem firstRankM_through_nat (trial : Fn 2) (data count : M) (bound : ℕ)
    (hb : (bound : M) < count) (h : trial.eval ![(bound : M), data] ≠ 0) :
    ∃ j : ℕ, j ≤ bound ∧ firstRankM trial count data = (j : M) + 1 ∧
      trial.eval ![(j : M), data] ≠ 0 := by
  obtain ⟨j, hj, he, ha⟩ := firstRankM_through trial data count (bound : M) hb h
  have hs : j < ((bound + 1 : ℕ) : M) := by
    rw [Nat.cast_succ]
    exact hj.trans_lt (lt_add_one _)
  obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat hs
  exact ⟨i, Nat.cast_le.mp hj, he, ha⟩

theorem trialP_hit {gs : ℕ} {k v e j : M} :
    (trialP gs).eval ![j, pair k (pair v e)] ≠ 0 ↔
      ∃ w, rankwordP.eval ![k, j] = w + 1 ∧ wlen w ≤ k ∧
        (CertProg.checkCP false gs).eval ![v, w, e] = 1 := by
  have hNZ (w : M) : w + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  rcases zero_or_succ (rankwordP.eval ![k, j]) with hr | ⟨w, hr⟩
  · simp [trialP, hr, fun w => (hNZ w).symm]
  · have hn := hNZ w
    simp only [trialP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      pi₁_pair, pi₂_pair, hr, hn, ↓reduceIte, InstProg.eval_ltP, Fn.eval_len,
      Fn.eval_add, Fn.eval_one, Fn.eval_sub, add_tsub_cancel_right, lt_succ_iff_le,
      InstProg.eval_ifEq, Fn.eval_call₃, Fn.eval_zero, Nat.cast_one, add_left_inj]
    by_cases hl : wlen w ≤ k <;>
      by_cases hc : (CertProg.checkCP false gs).eval ![v, w, e] = 1 <;>
      simp [hl, hc]

/-- The bounded scan in any model succeeds exactly when the closed verifier accepts a word
at the required end and within the supplied budget. -/
theorem scanP_hit (gs : ℕ) (k v e : M) :
    (scanP gs).eval ![k, v, e] ≠ 0 ↔
      ∃ w, wlen w ≤ k ∧ (CertProg.checkCP false gs).eval ![v, w, e] = 1 := by
  change (firstRankP (trialP gs)).eval ![wordCountM k, pair k (pair v e)] ≠ 0 ↔ _
  rw [firstRankP_hit]
  constructor
  · rintro ⟨j, _, hj⟩
    obtain ⟨w, _, hl, hc⟩ := trialP_hit.mp hj
    exact ⟨w, hl, hc⟩
  · rintro ⟨w, hl, hc⟩
    obtain ⟨hw, hp, hb⟩ := CertProg.checkCP_printable hc
    have hpos : 0 < wlen w := (by norm_num : (0 : M) < 3).trans_le hp
    obtain ⟨j, hj, he⟩ := RankProg.rankwordP_bounded_of_printable hw hpos hl hb
    exact ⟨j, hj, trialP_hit.mpr ⟨w, he, hl, hc⟩⟩

end Model

end CDEBot.Arith.BoundedSearch
