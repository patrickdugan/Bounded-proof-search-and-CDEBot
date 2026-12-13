import CDEBot.Install.Benchmarks
import CDEBot.Install.SharedReturn

/-!
# The fallback-tree family: the cutoff depends on the template

The explicit family `B_{n,k}` in Section 3's cutoff lower bound: one cooperation test, then `n`
defection tests, then the leaf `E` (`fallbackBenchmark`).

* `fallbackBenchmark_goal_length`: every target tested by either player has at least
  `(n + 1) ℓ(k)` bytes;
* `fallbackBenchmark_tail`: for each fixed `n` both players return `C` above a cutoff;
* `fallbackBenchmark_diagonal`: at `n = k ≥ 1` every search misses and both players return `E`;
* `fallbackBenchmark_no_uniform_cutoff`: no single cutoff serves the whole family.
-/

namespace CDEBot.Install

open CDEBot.Abstract
open CDEBot.Arith (gsC)
open CDEBot.Bytes CDEBot.Claims CDEBot.Guest
  CDEBot.Guest.Canonical CDEBot.Interpreter CDEBot.Surface

/-- On failure the fallback tries defection again, and eventually returns encroachment. -/
def defectFallback : ℕ → Tree Bytes Bytes
  | 0 => .leaf b!"E"
  | n + 1 => .node 0 b!"D" (.leaf b!"D") (defectFallback n)

/-- The benchmark with one cooperation test and `n` defection tests. -/
def fallbackBenchmark (n k : ℕ) : Bytes := opponent b!"B" b!"C" (defectFallback n) k

private theorem fallback_leaves (n : ℕ) :
    ∀ a ∈ (defectFallback n).leaves, a ∈ cdeMenu := by
  induction n with
  | zero => simp [defectFallback, Tree.leaves, cdeMenu]
  | succ n ih =>
    intro a ha
    simp only [defectFallback, Tree.leaves, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · decide
    · exact ih a ha

private theorem fallback_guards (n : ℕ) :
    ∀ a ∈ (defectFallback n).guards, a = b!"D" := by
  induction n with
  | zero => simp [defectFallback, Tree.guards]
  | succ n ih => simpa [defectFallback, Tree.guards] using ih

private theorem fallback_first (n : ℕ) :
    Lob.FirstEligible cdeMenu b!"B" 1 (defectFallback n) := by
  refine ⟨by decide, by decide, ?_, by simp⟩
  have hC : act cdeMenu 1 = b!"C" := by decide
  rw [hC]
  refine ⟨by decide, fun a => Installed.ident_of_menugood (by decide), ?_, ?_⟩
  · intro a ha
    simp only [Tree.leaves, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · decide
    · exact fallback_leaves n a ha
  · intro a ha
    simp only [Tree.guards, List.nil_append, List.mem_cons] at ha
    rcases ha with rfl | ha
    · decide
    · rw [fallback_guards n a ha]
      decide

private theorem fallback_fields (p : Bytes) (n j : ℕ) :
    Lob.budgetFields ((ops j (defectFallback n)).map (lineBlock p)) = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [defectFallback, ops, Lob.budgetFields, lineBlock, ih, Nat.add_comm]

/-- The name of the benchmark contains one binary numeral for each printed guard. -/
@[headline] theorem fallbackBenchmark_name_length (n k : ℕ) :
    (n + 1) * ell k ≤ (name (fallbackBenchmark n k)).encode.length := by
  rw [fallbackBenchmark, opponent_eq]
  simpa [opponentBlocks, ops, Lob.budgetFields, lineBlock, fallback_fields, Nat.add_comm] using
    Lob.budgetFields_name_le (opponentBlocks b!"B" b!"C" (defectFallback n))
      (opponentBlocks_ok _ _ _) k

/-- Both searched goals contain the full benchmark name. -/
@[headline] theorem fallbackBenchmark_goal_length (n k a : ℕ) :
    let R := (dShared cdeMenu).ret
    let x := (ladder k cdeMenu, fallbackBenchmark n k)
    (n + 1) * ell k ≤ (queryJ R x a).encode.length ∧
      (n + 1) * ell k ≤ (queryY R x.swap a).encode.length := by
  let R := (dShared cdeMenu).ret
  let x : Frame := (ladder k cdeMenu, fallbackBenchmark n k)
  have hFree := (Arith.SelectorReturn.retFormula_frees gsC cdeMenu).2
  have hName := encode_many_ge (args := [name x.1, name x.2, Term.num a]) (j := 1)
    (fun l => Lob.Term.name_shift x.2 l 0) rfl hFree
  change (name x.2).encode.length ≤ (queryX R x a).encode.length at hName
  have hLen := (fallbackBenchmark_name_length n k).trans hName
  change (n + 1) * ell k ≤ (queryJ R x a).encode.length ∧ _
  refine ⟨?_, hLen⟩
  simp only [queryJ, Formula.encode, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem fallback_budget (p : Bytes) (n k : ℕ) :
    let T := (atBudget k (defectFallback n)).mapGuards (oppQuery p)
    failureLeaf T = b!"E" ∧ (∀ d ∈ T.budgets, d = k) ∧
      (∀ b ∈ T.guards, b = oppQuery p b!"D") := by
  induction n with
  | zero => simp [defectFallback, atBudget, Tree.mapGuards, failureLeaf, Tree.budgets, Tree.guards]
  | succ n ih =>
    simpa [defectFallback, atBudget, Tree.mapGuards, failureLeaf, Tree.budgets, Tree.guards] using ih

/-- Section 3's explicit diagonal has no successful search at any positive budget. -/
@[headline] theorem fallbackBenchmark_diagonal (k : ℕ) (hk : 0 < k) :
    Coordinates (dShared cdeMenu).closedI cdeMenu (ladder k cdeMenu)
      (fallbackBenchmark k k) b!"E" := by
  let I := (dShared cdeMenu).closedI
  let x : Frame := (ladder k cdeMenu, fallbackBenchmark k k)
  have hm : Installed.menugood cdeMenu = true := by decide
  have hGrow : k < (k + 1) * ell k := by
    have h := Nat.mul_le_mul_left (k + 1) (two_pow_ell_le hk).2
    rw [Nat.mul_one] at h
    omega
  have hNo (y : Frame) (H : Formula) (hH : (k + 1) * ell k ≤ H.encode.length)
      (w : Bytes) (hw : w ∈ searchWords k) : I.decode y w ≠ some H := by
    intro hd
    have h₁ := length_of_decode hd
    have h₂ := length_le_of_mem_searchWords hw
    omega
  have hL (a : Bytes) : search I x k (queryJ I.ret x (Installed.aid a)) = none := by
    apply List.find?_eq_none.mpr
    intro w hw
    simp only [decide_eq_true_eq]
    change I.decode x w ≠ some (queryJ (dShared cdeMenu).ret x (Installed.aid a))
    exact hNo x _ (fallbackBenchmark_goal_length k k (Installed.aid a)).1 w hw
  apply Prod.ext
  · change returnSet I cdeMenu x = {b!"E"}
    have hAdeq : returnSet I cdeMenu x = {ladderMap I cdeMenu k x} :=
      actionAdequacy I cdeMenu hm (rejectsShort_closed _ _ _ _) k (fallbackBenchmark k k)
    rw [hAdeq, ladderMap_eq]
    have h : (cdeMenu.dropLast.find? fun _ => false) = none :=
      List.find?_eq_none.mpr (by simp)
    simp only [hL, Option.isSome_none, Bool.and_false, h, Option.getD_none]
    rfl
  · change returnSet I cdeMenu x.swap = {b!"E"}
    have hC : act cdeMenu 1 = b!"C" := by decide
    have hP := Lob.printed_opponent (fallback_first k).printed k
    rw [hC] at hP
    have hB := fallback_budget b!"B" k k
    refine (returnSet_print_exhausted (I := I) hm hP (ladder k cdeMenu)
      (by simpa [Tree.mapGuards, failureLeaf, hB.1, cdeMenu]) ?_).trans ?_
    · intro d hd q hq
      have hd' : d = k := by
        simp only [Tree.mapGuards, Tree.budgets, List.nil_append, List.mem_cons] at hd
        exact hd.elim id (hB.2.1 d)
      have hq' : q = oppQuery b!"B" b!"C" ∨ q = oppQuery b!"B" b!"D" := by
        simp only [Tree.mapGuards, Tree.guards, List.nil_append, List.mem_cons] at hq
        exact hq.imp id (hB.2.2 q)
      subst d
      apply List.any_eq_false.mpr
      intro w hw
      have trial_miss (a : Bytes) (ha : a ∈ cdeMenu) :
          trial I cdeMenu x.swap (oppQuery b!"B" a) b!"B" w = false := by
        have hGoal := eventgoal_opp I.ret x.swap (by decide : ident b!"B" = true)
          (by decide : b!"B" ≠ b!"opp") ha
        have hne : I.decode x.swap w ≠ some (queryY I.ret x.swap (Installed.aid a)) :=
          hNo x.swap _ (fallbackBenchmark_goal_length k k (Installed.aid a)).2 w hw
        simp [trial, hGoal, hne]
      rcases hq' with rfl | rfl
      · exact Bool.eq_false_iff.mp (trial_miss b!"C" (by decide))
      · exact Bool.eq_false_iff.mp (trial_miss b!"D" (by decide))
    · simp [Tree.mapGuards, failureLeaf, hB.1]

/-- For each fixed fallback tree, the cooperation tests hit above a cutoff. -/
@[headline] theorem fallbackBenchmark_tail (n : ℕ) :
    ∃ K, ∀ k, K < k → Coordinates (dShared cdeMenu).closedI cdeMenu (ladder k cdeMenu)
      (fallbackBenchmark n k) b!"C" := by
  obtain ⟨K, _, _, _, hK⟩ := firstEligible_tail_shared (by decide) (fallback_first n)
  have hC : act cdeMenu 1 = b!"C" := by decide
  exact ⟨K, fun k hk => by
    simpa only [templateFrame, hC, fallbackBenchmark] using (hK k hk).1⟩

/-- A single cutoff cannot serve all the printed fallback trees in the family. -/
@[headline] theorem fallbackBenchmark_no_uniform_cutoff :
    ¬ ∃ K, ∀ n k, K < k → Coordinates (dShared cdeMenu).closedI cdeMenu (ladder k cdeMenu)
      (fallbackBenchmark n k) b!"C" := by
  rintro ⟨K, hK⟩
  have h₁ := hK (K + 1) (K + 1) (by omega)
  have h₂ := fallbackBenchmark_diagonal (K + 1) (by omega)
  have h := congrArg Prod.fst (h₁.symm.trans h₂)
  exact (by decide : b!"C" ≠ b!"E") (Set.singleton_injective h)

end CDEBot.Install
