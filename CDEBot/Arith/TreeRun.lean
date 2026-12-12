import CDEBot.Arith.CompileRootModel
import CDEBot.Arith.ScanModel

/-!
# Execution of closed benchmark trees

Each guard reaches a bounded scan, and either scan continuation leads to a smaller
compiled subtree. The leaf reached by this execution supplies the return action.
-/

namespace CDEBot.Arith.RunProg

open CDEBot.Bytes CDEBot.Surface
open CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open MenuProg (wordsCode aidP)
open StepProg (Mode stepP initP initTreeP treeP treeInstrP)
open SubstProg (nthM dropM nthM_eq dropM_succ)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

set_option maxHeartbeats 500000 in
-- Reducing the two length-independent stack projections uses more than the default budget.
private theorem rows_first_two {rows guard leaf : V} (hg : nthM 0 rows = guard)
    (hl : nthM 1 rows = leaf) (h : leaf ≠ 0) :
    rows = pair guard (pair leaf (dropM 2 rows) + 1) + 1 := by
  have hrest : dropM 1 rows ≠ 0 := by
    intro he
    rw [nthM_eq, he, zero_tsub, SubstProg.pi₁_zero_model] at hl
    exact h hl.symm
  have hn : rows ≠ 0 := by
    intro e
    exact hrest (by rw [e, SubstProg.dropM_nil])
  have hd : dropM 1 rows = π₂ (rows - 1) := by
    simpa only [zero_add, SubstProg.dropM_zero] using dropM_succ (0 : V) rows
  have hd' : dropM 2 rows = π₂ (dropM 1 rows - 1) := by
    simpa only [one_add_one_eq_two] using dropM_succ (1 : V) rows
  have hg' : π₁ (rows - 1) = guard := by
    simpa only [nthM_eq, SubstProg.dropM_zero] using hg
  have hl' : π₁ (dropM 1 rows - 1) = leaf := by
    simpa only [nthM_eq] using hl
  calc
    rows = pair guard (dropM 1 rows) + 1 := by
      simpa only [← hd, hg'] using CertProg.eq_pair_of_ne_zero hn
    _ = _ := by
      have he : dropM 1 rows = pair leaf (dropM 2 rows) + 1 := by
        simpa only [← hd', hl'] using CertProg.eq_pair_of_ne_zero hrest
      rw [he]

/-- For a source that reads as a tree, the two leading rows fix the scan and its positive
continuation in any interpreter mode. -/
theorem iterM_tree_entry (mode : Mode) (vf r : Formula) (gs : List Formula) (m : List Bytes)
    (s t who rows k q : V) (a : Bytes)
    (hL : LadderProg.ladreadP.eval ![s] = 0)
    (hview : LiteralProg.treeviewP.eval ![(wordsCode m : V), s] = pair who rows + 1)
    (hguard : nthM 0 rows = pair 1 (pair 1 (pair k q)))
    (hleaf : nthM 1 rows = pair 0 (pair 2 (wordnum a : V))) :
    let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
    ∃ fail, iterM mode 2 ctx (pair 0 0) = scanConfig q k 0 (pair 2 1) (pair 2 fail) who ∧
      stepM mode ctx (pair 2 1) = pair 5 (Installed.aid a : V) := by
  let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
  have hn (z : V) : z + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hl : pair (0 : V) (pair 2 (wordnum a : V)) ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num : (0 : V) < 2)
      ((le_pair_left 2 (wordnum a : V)).trans (le_pair_right 0 _)))
  have he := CompileProg.compileP_positive k q (wordnum a : V) (dropM 2 rows)
  dsimp only at he
  rw [← rows_first_two hguard hleaf hl] at he
  obtain ⟨fail, h₀, h₁⟩ := he
  have hinit : stepM mode ctx (pair 0 0) = pair 2 0 := by
    simp [stepM, stepP, ctx, returnDataM, initP, initTreeP, hL, hview, hn, StepProg.pcC]
  have htree (j : V) : stepM mode ctx (pair 2 j) =
      treeInstrP.eval ![j, who, nthM j (CompileProg.compileP.eval ![(0 : V), rows])] := by
    simp [stepM, stepP, ctx, returnDataM, treeP, hview, hn, CompileProg.fetchP,
      nthP_eval_eq_nthM]
  have ha : aidP.eval ![(wordnum a : V)] = (Installed.aid a : V) := by
    rw [← InstProg.eval_cast₁, MenuProg.aidP_nat]
  refine ⟨fail, ?_, ?_⟩
  · conv_lhs => rw [show (2 : V) = (0 + 1) + 1 by norm_num]
    rw [iterM_succ, iterM_succ, iterM_zero, hinit, htree, h₀]
    simp [treeInstrP, StepProg.scanC, StepProg.pcC, scanConfig, hn]
  · rw [htree, h₁]
    simp [treeInstrP, StepProg.haltC, hn, ha]

/-- A single-test tree halts at the positive leaf on acceptance and the fallback
leaf on exhaustion. The two continuations share the same test and budget. -/
theorem iterM_tree_two_leaves (mode : Mode) (vf r : Formula) (gs : List Formula) (m : List Bytes)
    (s t who k q : V) (a b : Bytes)
    (hL : LadderProg.ladreadP.eval ![s] = 0)
    (hview : LiteralProg.treeviewP.eval ![(wordsCode m : V), s] =
      pair who (stackM [pair 1 (pair 1 (pair k q)), pair 0 (pair 2 (wordnum a : V)),
        pair 2 1, pair 0 (pair 2 (wordnum b : V))]) + 1) :
    let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
    iterM mode 2 ctx (pair 0 0) = scanConfig q k 0 (pair 2 1) (pair 2 2) who ∧
      stepM mode ctx (pair 2 1) = pair 5 (Installed.aid a : V) ∧
      stepM mode ctx (pair 2 2) = pair 5 (Installed.aid b : V) := by
  let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
  let rows := stackM [pair 1 (pair 1 (pair k q)), pair 0 (pair 2 (wordnum a : V)),
    pair 2 1, pair 0 (pair 2 (wordnum b : V))]
  have hn (z : V) : z + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hinit : stepM mode ctx (pair 0 0) = pair 2 0 := by
    simp [stepM, stepP, ctx, returnDataM, initP, initTreeP, hL, hview, hn, StepProg.pcC]
  have htree (j : V) : stepM mode ctx (pair 2 j) =
      treeInstrP.eval ![j, who, nthM j (CompileProg.compileP.eval ![(0 : V), rows])] := by
    simp [stepM, stepP, ctx, returnDataM, treeP, hview, hn, CompileProg.fetchP,
      nthP_eval_eq_nthM, rows]
  obtain ⟨h₀, h₁, h₂⟩ := CompileProg.compileP_two_leaves k q a b
  change nthM 0 (CompileProg.compileP.eval ![(0 : V), rows]) = _ at h₀
  change nthM 1 (CompileProg.compileP.eval ![(0 : V), rows]) = _ at h₁
  change nthM 2 (CompileProg.compileP.eval ![(0 : V), rows]) = _ at h₂
  have ha (c : Bytes) : aidP.eval ![(wordnum c : V)] = (Installed.aid c : V) := by
    rw [← InstProg.eval_cast₁, MenuProg.aidP_nat]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [show (2 : V) = (0 + 1) + 1 by norm_num]
    rw [iterM_succ, iterM_succ, iterM_zero, hinit, htree, h₀]
    simp [treeInstrP, StepProg.scanC, StepProg.pcC, scanConfig, hn]
  · rw [htree, h₁]
    simp [treeInstrP, StepProg.haltC, hn, ha]
  · rw [htree, h₂]
    simp [treeInstrP, StepProg.haltC, hn, ha]

/-- A parsed tree starts at its first instruction and fetches the compiled row at each address. -/
theorem model_tree_instructions (mode : Mode) (vf r : Formula) (gs : List Formula)
    (m : List Bytes) (s t who : V) (T : Tree Bytes Bytes) (budget : ℕ → V)
    (hL : LadderProg.ladreadP.eval ![s] = 0)
    (hview : LiteralProg.treeviewP.eval ![(wordsCode m : V), s] =
      pair who (stackM ((ops 1 T).map (ParseProg.opCodeM budget))) + 1) :
    let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
    stepM mode ctx (pair 0 0) = pair 2 0 ∧
      ∀ (i : ℕ) (c : Instr Bytes Bytes), getElem? (compile 0 T) i = some c →
        stepM mode ctx (pair 2 (i : V)) =
          treeInstrP.eval ![(i : V), who, CompileProg.instrCodeM budget c] := by
  let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
  let rows := stackM ((ops 1 T).map (ParseProg.opCodeM budget))
  have hn (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  constructor
  · simp [stepM, stepP, ctx, returnDataM, initP, initTreeP, hL, hview, hn, StepProg.pcC]
  · intro i c hc
    have hcode := CompileProg.compileP_model budget 0 1 T
    rw [Nat.cast_zero] at hcode
    have hfetch : nthM (i : V) (CompileProg.compileP.eval ![0, rows]) =
        CompileProg.instrCodeM budget c := by
      change nthM (i : V)
        (CompileProg.compileP.eval ![0, stackM ((ops 1 T).map (ParseProg.opCodeM budget))]) = _
      rw [hcode, nthM_stackM]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, hc]
    simp [stepM, stepP, ctx, returnDataM, treeP, hview, hn, CompileProg.fetchP,
      nthP_eval_eq_nthM, rows, hfetch]

theorem tree_instruction_ret (budget : ℕ → V) (o who : V) (a : Bytes) :
    treeInstrP.eval ![o, who, CompileProg.instrCodeM budget (.ret a)] =
      pair 5 (Installed.aid a : V) := by
  have ha : aidP.eval ![(wordnum a : V)] = (Installed.aid a : V) := by
    rw [← InstProg.eval_cast₁, MenuProg.aidP_nat]
  have hn (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [treeInstrP, CompileProg.instrCodeM, StepProg.haltC, ha, hn]

theorem tree_instruction_ask (budget : ℕ → V) (who : V) (o d f : ℕ) (q : Bytes) :
    treeInstrP.eval ![(o : V), who, CompileProg.instrCodeM budget (.ask d q f)] =
      scanConfig (wordnum q : V) (budget d) 0 (pair 2 ((o + 1 : ℕ) : V)) (pair 2 (f : V)) who := by
  have hn (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [treeInstrP, CompileProg.instrCodeM, StepProg.scanC, StepProg.pcC, scanConfig, hn,
    Nat.cast_succ]

/-- Any compiled subtree with well-formed closed search goals halts at one of its leaves.
Each guard's exhaustion and success continuations are interpreted at model budgets. -/
theorem iterM_closedTree {ctx who : V} {gs : ℕ} {vf : Formula}
    {code : List (Instr Bytes Bytes)} (budget : ℕ → V)
    (hstep : ∀ (i : ℕ) (c : Instr Bytes Bytes), code[i]? = some c →
      stepM .closed ctx (pair 2 (i : V)) =
        treeInstrP.eval ![(i : V), who, CompileProg.instrCodeM budget c])
    (hV : vf.noParam = true) (hScope : vf.scope ≤ 2)
    (hData : π₂(π₁ ctx) = pair (wordnum vf.encode : V) (gs : V))
    (T : Tree Bytes Bytes) (o : ℕ) (hloc : LocatedAt code o T)
    (goal : Bytes → V) (hWord : ∀ q ∈ T.guards, TrialC.IsWord (goal q))
    (hGoal : ∀ q ∈ T.guards,
      GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair (wordnum q : V) who] = goal q + 1) :
    ∃ a ∈ T.leaves, ∃ n,
      iterM .closed n ctx (pair 2 (o : V)) = pair 5 (Installed.aid a : V) := by
  induction T generalizing o with
  | leaf a =>
    refine ⟨a, by simp [Tree.leaves], 0 + 1, ?_⟩
    rw [iterM_succ, iterM_zero, hstep o _ hloc.leaf, tree_instruction_ret]
  | node d q P Q ihP ihQ =>
    obtain ⟨hfetch, hp, hq⟩ := hloc.node
    let f := o + 1 + P.size
    let yes := pair (2 : V) ((o + 1 : ℕ) : V)
    let no := pair (2 : V) (f : V)
    have hEntry : iterM .closed (0 + 1) ctx (pair 2 (o : V)) =
        scanConfig (wordnum q : V) (budget d) 0 yes no who := by
      rw [iterM_succ, iterM_zero, hstep o _ hfetch, tree_instruction_ask]
    have hmem : q ∈ (Guest.Tree.node d q P Q).guards := by simp [Guest.Tree.guards]
    rcases iterM_closedScan (budget d) ctx (wordnum q : V) yes no who (goal q) hV hScope
        (hWord q hmem) hData (hGoal q hmem) with
      ⟨j, _, _, _, _, _, _, hscan⟩ | ⟨_, j, hscan⟩
    · have hguard (b : Bytes) (hb : b ∈ P.guards) : b ∈ (Guest.Tree.node d q P Q).guards :=
        List.mem_cons_of_mem _ (List.mem_append_left _ hb)
      obtain ⟨a, ha, n, hn⟩ := ihP (o + 1) hp
        (fun b hb => hWord b (hguard b hb)) (fun b hb => hGoal b (hguard b hb))
      refine ⟨a, List.mem_append_left _ ha, 0 + 1 + (j + 1) + n, ?_⟩
      rw [iterM_add, iterM_add, hEntry, hscan]
      exact hn
    · have hguard (b : Bytes) (hb : b ∈ Q.guards) : b ∈ (Guest.Tree.node d q P Q).guards :=
        List.mem_cons_of_mem _ (List.mem_append_right _ hb)
      obtain ⟨a, ha, n, hn⟩ := ihQ f hq
        (fun b hb => hWord b (hguard b hb)) (fun b hb => hGoal b (hguard b hb))
      refine ⟨a, List.mem_append_right _ ha, 0 + 1 + j + n, ?_⟩
      rw [iterM_add, iterM_add, hEntry, hscan]
      exact hn

end CDEBot.Arith.RunProg
