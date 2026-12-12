import CDEBot.Arith.LadderRun
import CDEBot.Arith.TreeRun
import CDEBot.Arith.JointPrintModel
import CDEBot.Arith.ReturnFunctional
import CDEBot.Arith.TemplateRange
import CDEBot.Install.ClosedCertificate
import CDEBot.Lob.Coordinate

/-!
# The bounded premise for recognized opponents

The first rank with the joint end takes the ladder's enabled branch. Specializing the projection
of the joint end gives an accepted root certificate for the opposite orientation.
-/

namespace CDEBot.Install

open CDEBot.Abstract (act_eq act_mem opponentBlocks)
open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Guest
open CDEBot.Guest.Canonical CDEBot.Interpreter CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (atM checkCP)
open LadderProg (ladderP)
open MenuProg (memP wordsCode)
open RunProg (scanConfig iterM iterM_add iterM_succ)
open TrialA (Fn)
open TrialC (IsWord wlen)

private theorem opponent_ladder_entry {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (vf r : Formula) (gs : List Formula) {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (h : Lob.FirstEligible m p i T) (k : M) :
    let a := act m i
    let s := ladderP.eval ![k, (wordsCode m : M)]
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    let ctx := returnDataM vf gs m (wordnum r.encode : M) s t
    iterM .closed ((↑(i - 1 : ℕ) : M) + 2) ctx (pair 0 0) =
      scanConfig (wordnum (jointQuery b!"L_k" a) : M) k 0
        (pair 5 (Installed.aid a : M)) (pair 1 ((↑(i - 1 : ℕ) : M) + 1)) (wordnum b!"L_k" : M) := by
  let a := act m i
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  have ha : a ∈ m := act_mem h.pos h.lt.le
  have hr : LiteralProg.retP.eval ![(wordsCode m : M), t] =
      (wordsCode (opponentRange m a T) : M) := by
    simpa only [opponentRangeP, Fn.eval_call₂, Fn.eval_num, Fn.eval_var, Matrix.cons_val_zero, t]
      using opponentRangeP_model h.printed k
  have hmemb (c : Bytes) :
      memP.eval ![(wordnum c : M), LiteralProg.retP.eval ![(wordsCode m : M), t]] ≠ 0 ↔
        c ∈ m ∧ (c = a ∨ c ∈ T.leaves) := by
    have he : c ∈ opponentRange m a T ↔ c ∈ m ∧ (c = a ∨ c ∈ T.leaves) := by
      simp [opponentRange]
    rw [← he, hr, ← InstProg.eval_cast₂, MenuProg.memP_words]
    by_cases hc : c ∈ opponentRange m a T <;> simp [hc]
  have hpos := h.pos
  have hlt := h.lt
  have hidx : i - 1 + 1 < m.length := by omega
  have hg : m[i - 1] = a := (act_eq hpos hlt.le).symm
  have hskip (j : ℕ) (hj : j < i - 1) :
      memP.eval ![(wordnum m[j] : M), LiteralProg.retP.eval ![(wordsCode m : M), t]] = 0 := by
    have hj' : j < (m.take (i - 1)).length := by simp; omega
    have hmem : m[j] ∈ m.take (i - 1) := by
      simpa only [List.getElem_take] using List.getElem_mem hj'
    have hne := (earlier_action hm hpos hlt hmem).1
    by_contra hn
    rcases ((hmemb _).mp hn).2 with he | he
    · exact hne he
    · exact h.noEarlier _ hmem he
  have henabled :
      memP.eval ![(wordnum m[i - 1] : M), LiteralProg.retP.eval ![(wordsCode m : M), t]] ≠ 0 := by
    rw [hg]
    exact (hmemb _).mpr ⟨ha, Or.inl rfl⟩
  simpa only [hg] using RunProg.iterM_ladder_entry .closed vf r gs m m (List.Perm.refl m) hm
    k t (i - 1) hidx hskip henabled

private theorem opponent_tree_entry {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (vf r : Formula) (gs : List Formula) {m : List Bytes} {p a : Bytes}
    {T : Tree Bytes Bytes} (h : Printed p m (.node 0 a (.leaf a) T)) (k : M) :
    let s := ladderP.eval ![k, (wordsCode m : M)]
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    let ctx := returnDataM vf gs m (wordnum r.encode : M) t s
    let who := (wordnum p : M)
    let q := (wordnum (oppQuery p a) : M)
    ∃ fail, iterM .closed 2 ctx (pair 0 0) = scanConfig q k 0 (pair 2 1) (pair 2 fail) who ∧
      RunProg.stepM .closed ctx (pair 2 1) = pair 5 (Installed.aid a : M) := by
  let s := ladderP.eval ![k, (wordsCode m : M)]
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  let qR := (wordnum (oppQuery p a) : M)
  let root := (Guest.Tree.node 0 a (.leaf a) T).mapGuards (oppQuery p)
  let rows := stackM ((ops 1 root).map (ParseProg.opCodeM (fun _ => k)))
  have hg₀ : SubstProg.nthM 0 rows = pair 1 (pair 1 (pair k qR)) := by
    simp [rows, root, Guest.Tree.mapGuards, ops, ParseProg.opCodeM, qR]
  have hg₁ : SubstProg.nthM 1 rows = pair 0 (pair 2 (wordnum a : M)) := by
    have hpush (x y tail : M) : SubstProg.nthM 1 (pair x (pair y tail + 1) + 1) = y := by
      simpa only [zero_add, SubstProg.nthM_push_zero] using
        SubstProg.nthM_push_succ x (pair y tail + 1) (0 : M)
    simp [rows, root, Guest.Tree.mapGuards, ops, ParseProg.opCodeM, hpush]
  exact RunProg.iterM_tree_entry .closed vf r gs m t s (wordnum p : M) rows
    k qR a (ladreadP_opponent h k) (treeviewP_opponent h k) hg₀ hg₁

/-- An individual hit witnesses a root return for the supplied query code. -/
theorem benchmark_root_trace_of_hit {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true)
    {p a : Bytes} {T : Tree Bytes Bytes} (h : Printed p m (.node 0 a (.leaf a) T))
    (R : Formula) (hR : R.noParam = true) (hScope : R.scope ≤ 3) (k w : M) (hw : wlen w ≤ k)
    (hc : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
      atM (R.many [ladderName m, opponentName p a T, Term.num (Installed.aid a)]) k] = 1) :
    let s := ladderP.eval ![k, (wordsCode m : M)]
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    ∃ n, (RunProg.trCP .closed).eval ![returnDataM (dC m).vf gsC m (wordnum R.encode : M) t s,
      n, (Installed.aid a : M)] = 1 := by
  let d := { dC m with ret := R }
  let u := Installed.aid a
  let U := ladderName m
  let W := opponentName p a T
  let s := ladderP.eval ![k, (wordsCode m : M)]
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  let code := (wordnum d.ret.encode : M)
  let ctx := returnDataM d.vf gsC m code t s
  let q := (wordnum (oppQuery p a) : M)
  let who := (wordnum p : M)
  let goal := atM (d.ret.many [U, W, Term.num u]) k
  have ha : a ∈ m := (h.labels.2 a (by simp [Tree.guards])).1
  obtain ⟨fail, hEntry, hHalt⟩ := opponent_tree_entry d.vf d.ret gsC h k
  have hGoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] = goal + 1 := by
    have hEvent := GoalProg.eventgoalP_opponent h.ident (Abstract.ne_opp_of_validid h.validid)
      ha code t s
    have hCode := (query_codes_at_budget d.ret ((Lob.Formula.noParam_iff _).mp hR)
      hScope m p a T k).1
    change GoalProg.queryXP.eval ![code, pair s t, (u : M)] = goal at hCode
    rw [← hCode]
    simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair, q, who] using hEvent
  obtain ⟨n, hn⟩ := RunProg.iterM_closedScan_of_check ctx q k (pair 2 1)
    (pair 2 fail) who w goal (TrProg.gsCode gsC) (by simp [ctx, returnDataM]) hw hGoal
    (by simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair, goal, d, U, W, u] using hc)
  have hRun : iterM .closed ((2 + n) + 1) ctx (pair 0 0) = pair 5 (u : M) := by
    rw [iterM_succ, iterM_add, hEntry, hn]
    exact hHalt
  obtain ⟨hpos, hle⟩ := Installed.aid_mem_Icc hm ha
  exact ⟨_, RunProg.trCP_of_halt .closed d.vf R gsC m t s _ (u : M)
    (templatePrintP_word _ _) (by dsimp only [s]; rw [ladderP_template]; exact templatePrintP_word _ _)
    (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle) hRun⟩

/-- Return at the fixed tree's root action is equivalent to an accepting ordinary count
when the supplied predicate has the ordinary return equation on that source. -/
theorem benchmark_root_trace_iff_return {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (m : List Bytes) (p a : Bytes) (T : Tree Bytes Bytes) (k : M) (R : Formula)
    (hScope : R.scope ≤ 3)
    (hRet : let s := ladderP.eval ![k, (wordsCode m : M)]
      let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
      sat (provOps M gsC) (envM [t, s, (Installed.aid a : M)]) R ↔
      ∃ n, (RunProg.trCP .closed).eval ![returnDataM (dC m).vf gsC m (wordnum R.encode : M) t s,
        n, (Installed.aid a : M)] = 1) :
    sat (provOps M gsC) (cons k (fun _ => 0))
        (R.many [opponentName p a T, ladderName m, Term.num (Installed.aid a)]) ↔
    let s := ladderP.eval ![k, (wordsCode m : M)]
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    ∃ n, (RunProg.trCP .closed).eval ![returnDataM (dC m).vf gsC m (wordnum R.encode : M) t s,
      n, (Installed.aid a : M)] = 1 := by
  rw [sat_many_env _ _ _ _ hScope]
  simp only [List.map_cons, List.map_nil, opponentName_value, ladderName_value, tval_num, cons_zero]
  exact hRet

/-- A benchmark root hit supplies the right-hand return, for any first eligible action
on the left. -/
theorem benchmark_root_return_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T))
    (k w : M) (hw : wlen w ≤ k)
    (hc : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
      atM ((dC m).ret.many [ladderName m, opponentName p (act m i) T,
        Term.num (Installed.aid (act m i))]) k] = 1) :
    sat (provOps M gsC) (cons k (fun _ => 0))
      ((dC m).ret.many [opponentName p (act m i) T, ladderName m,
        Term.num (Installed.aid (act m i))]) := by
  have hScope := retFormula_scope .closed (dC m).vf gsC m
  apply (benchmark_root_trace_iff_return m p (act m i) T k (dC m).ret hScope
    ((retIff graphProvider_gsC M .closed (dC m).vf m).iff_ _)).mpr
  exact benchmark_root_trace_of_hit hm h (dC m).ret
    (retFormula_noParam .closed (dC m).vf gsC m) hScope k w hw hc

/-- When the fallback tree has no root-action leaf, a root return requires
an accepted individual certificate within the model budget. -/
theorem benchmark_root_hit_of_trace {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true)
    {p a : Bytes} {T : Tree Bytes Bytes} (h : Printed p m (.node 0 a (.leaf a) T))
    (haT : a ∉ T.leaves) (k : M) (R : Formula) (hR : R.noParam = true) (hScope : R.scope ≤ 3)
    (hRet : let s := ladderP.eval ![k, (wordsCode m : M)]
      let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
      ∃ n, (RunProg.trCP .closed).eval ![returnDataM (dC m).vf gsC m (wordnum R.encode : M) t s,
        n, (Installed.aid a : M)] = 1) :
    ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dC m).vf.encode : M), w,
        atM (R.many [ladderName m, opponentName p a T, Term.num (Installed.aid a)]) k] = 1 := by
  let d := { dC m with ret := R }
  let u := Installed.aid a
  let U := ladderName m
  let W := opponentName p a T
  let s := ladderP.eval ![k, (wordsCode m : M)]
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  let code := (wordnum d.ret.encode : M)
  let ctx := returnDataM d.vf gsC m code t s
  let who := (wordnum p : M)
  let target (b : Bytes) := atM (d.ret.many [U, W, Term.num (Installed.aid b)]) k
  let event (q : Bytes) := GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair (wordnum q : M) who]
  let root := (Guest.Tree.node 0 a (.leaf a) T).mapGuards (oppQuery p)
  let budget : ℕ → M := fun _ => k
  have ha : a ∈ m := h.labels.1 a (by simp [Tree.leaves])
  have hData : π₂(π₁ ctx) = pair (wordnum d.vf.encode : M) (TrProg.gsCode gsC : M) := by
    simp [ctx, returnDataM]
  obtain ⟨hInit, hStep⟩ := RunProg.model_tree_instructions .closed d.vf d.ret gsC m t s who root budget
    (ladreadP_opponent h k) (treeviewP_opponent h k)
  have hEvent (b : Bytes) (hb : b ∈ m) : event (oppQuery p b) = target b + 1 := by
    have hCode := (query_codes_at_budget_action d.ret ((Lob.Formula.noParam_iff _).mp hR)
      hScope m p a T (Installed.aid b) k).1
    change GoalProg.queryXP.eval ![code, pair s t, (Installed.aid b : M)] = target b at hCode
    rw [← hCode]
    simpa only [event, ctx, returnDataM, pi₁_pair, pi₂_pair, who] using
      GoalProg.eventgoalP_opponent h.ident (Abstract.ne_opp_of_validid h.validid) hb code t s
  have hRoot : LocatedAt (compile 0 root) 0
      (.node 0 (oppQuery p a) (.leaf a) (T.mapGuards (oppQuery p))) := locatedAt_compile root
  obtain ⟨hFetch, _, hFalse⟩ := hRoot.node
  let yes := pair (2 : M) 1
  let no := pair (2 : M) 2
  let q := (wordnum (oppQuery p a) : M)
  have hStep₀ : RunProg.stepM .closed ctx (pair 2 0) = scanConfig q k 0 yes no who := by
    have hs := (hStep 0 _ hFetch).trans
      (RunProg.tree_instruction_ask budget who 0 0 (0 + 1 + (Tree.leaf a : Tree Bytes Bytes).size)
        (oppQuery p a))
    simpa only [ctx, Tree.size, budget, Nat.zero_add, Nat.cast_one, one_add_one_eq_two,
      Nat.cast_zero, Nat.cast_ofNat, yes, no, q] using hs
  have hEntry : iterM .closed ((0 + 1) + 1) ctx (pair 0 0) = scanConfig q k 0 yes no who := by
    rw [iterM_succ, iterM_succ, RunProg.iterM_zero, hInit, hStep₀]
  rcases RunProg.iterM_closedScan k ctx q yes no who (target a)
      (Verifier.verifier_noParam false gsC) (Verifier.verifier_scope false gsC)
      (CertProg.isWord_atM _ _) hData (hEvent a ha) with
    ⟨_, _, w, _, hw, hCheck, _, _⟩ | ⟨_, n, hn⟩
  · exact ⟨w, hw, hCheck⟩
  · have fallbackGoal (q' : Bytes) (hq : q' ∈ (T.mapGuards (oppQuery p)).guards) :
        IsWord (event q' - 1) ∧ event q' = (event q' - 1) + 1 := by
      rw [Tree.guards_mapGuards] at hq
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      have hbM : b ∈ m := (h.labels.2 b (by simp [Tree.guards, hb])).1
      rw [hEvent b hbM, add_tsub_cancel_right]
      exact ⟨CertProg.isWord_atM _ _, rfl⟩
    obtain ⟨b, hb, l, hl⟩ := RunProg.iterM_closedTree budget hStep
      (Verifier.verifier_noParam false gsC) (Verifier.verifier_scope false gsC) hData
      (T.mapGuards (oppQuery p)) (0 + 1 + (Tree.leaf a : Tree Bytes Bytes).size) hFalse
      (fun q' => event q' - 1) (fun q' hq => (fallbackGoal q' hq).1)
      (fun q' hq => (fallbackGoal q' hq).2)
    have hHalt : iterM .closed (((0 + 1) + 1) + n + l) ctx (pair 0 0) =
        pair 5 (Installed.aid b : M) := by
      rw [iterM_add, iterM_add, hEntry, hn]
      simpa only [Tree.size, Nat.zero_add, one_add_one_eq_two, Nat.cast_ofNat, no] using hl
    obtain ⟨j, hj⟩ := hRet
    have hCount : (RunProg.trCP .closed).eval ![ctx, j, (u : M)] = 1 := hj
    have hEq := Nat.cast_inj.mp (RunProg.halt_unique .closed (halt_of_count .closed hCount) hHalt)
    rw [Tree.leaves_mapGuards] at hb
    have hbM : b ∈ m := h.labels.1 b (by simp [Tree.leaves, hb])
    exact False.elim (haT ((Installed.aid_injOn hm ha hbM hEq).symm ▸ hb))

/-- When the fallback tree has no root-action leaf, a root return requires
an accepted individual certificate within the model budget. -/
theorem benchmark_root_check_of_no_leaf {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true)
    {p a : Bytes} {T : Tree Bytes Bytes} (h : Printed p m (.node 0 a (.leaf a) T))
    (haT : a ∉ T.leaves) (k : M)
    (hRet : sat (provOps M gsC) (cons k (fun _ => 0))
      ((dC m).ret.many [opponentName p a T, ladderName m, Term.num (Installed.aid a)])) :
    ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dC m).vf.encode : M), w,
        atM ((dC m).ret.many [ladderName m, opponentName p a T, Term.num (Installed.aid a)]) k] = 1 :=
  let hScope := retFormula_scope .closed (dC m).vf gsC m
  benchmark_root_hit_of_trace hm h haT k (dC m).ret (retFormula_noParam .closed (dC m).vf gsC m)
    hScope ((benchmark_root_trace_iff_return m p a T k (dC m).ret hScope
      ((retIff graphProvider_gsC M .closed (dC m).vf m).iff_ _)).mp hRet)

/-- A distinct single-leaf fallback is the simplest root-hit converse. -/
theorem benchmark_root_check_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true)
    {p a b : Bytes} (h : Printed p m (.node 0 a (.leaf a) (.leaf b)))
    (hab : a ≠ b) (k : M)
    (hRet : sat (provOps M gsC) (cons k (fun _ => 0))
      ((dC m).ret.many [opponentName p a (.leaf b), ladderName m, Term.num (Installed.aid a)])) :
    ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dC m).vf.encode : M), w,
        atM ((dC m).ret.many [ladderName m, opponentName p a (.leaf b),
          Term.num (Installed.aid a)]) k] = 1 :=
  benchmark_root_check_of_no_leaf hm h (by simpa [Tree.leaves] using hab) k hRet

/-- A closed return equation at a ladder and benchmark frame gives the exact first-search table. -/
theorem benchmark_first_search_model_of {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (hi : 1 ≤ i) (hil : i < m.length)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)) (k : M)
    (R : Formula) (hR : R.noParam = true) (hS : R.scope ≤ 3)
    (hRet : let a := act m i
      let u := Installed.aid (act m (Lob.firstEligibleIndex m a T))
      let s := ladderP.eval ![k, (wordsCode m : M)]
      let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
      sat (provOps M gsC) (envM [s, t, (u : M)]) R ↔
        ∃ n, (RunProg.trCP .closed).eval
          ![returnDataM (dC m).vf gsC m (wordnum R.encode : M) s t, n, (u : M)] = 1) :
    let d := { dC m with ret := R }
    let a := act m i
    let b := act m (Lob.firstEligibleIndex m a T)
    let U := ladderName m
    let W := opponentName p a T
    sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many [U, W, Term.num (Installed.aid b)]) ↔
      ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, atM (jointTemplate d.ret U W (Installed.aid b)) k] = 1 := by
  let d := { dC m with ret := R }
  let a := act m i
  let least := Lob.firstEligibleIndex m a T
  let j := least - 1
  let b := act m least
  let U := ladderName m
  let W := opponentName p a T
  let u := Installed.aid b
  let args := [U, W, Term.num u]
  let s := ladderP.eval ![k, (wordsCode m : M)]
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  let code := (wordnum d.ret.encode : M)
  let ctx := returnDataM d.vf gsC m code s t
  let goal (c : Bytes) := atM (jointTemplate d.ret U W (Installed.aid c)) k
  have ha : a ∈ m := act_mem hi hil.le
  have hLeast : least ≤ i := Lob.firstEligibleIndex_le hi hil
  have hPos : 1 ≤ least := Nat.le_add_left _ _
  have hBound : j + 1 < m.length := by omega
  have hb : b ∈ m := act_mem hPos (hLeast.trans hil.le)
  have hB : m[j] = b := (act_eq hPos (hLeast.trans hil.le)).symm
  obtain ⟨_, hEligible, hEarlier⟩ := Lob.firstEligibleIndex_spec (T := T) ha
  have hRange : LiteralProg.retP.eval ![(wordsCode m : M), t] =
      (wordsCode (opponentRange m a T) : M) := by
    simpa only [opponentRangeP, Fn.eval_call₂, Fn.eval_num, Fn.eval_var, Matrix.cons_val_zero, t]
      using opponentRangeP_model h k
  have hMem (c : Bytes) :
      memP.eval ![(wordnum c : M), LiteralProg.retP.eval ![(wordsCode m : M), t]] ≠ 0 ↔
      c ∈ m ∧ (c = a ∨ c ∈ T.leaves) := by
    have hE : c ∈ opponentRange m a T ↔ c ∈ m ∧ (c = a ∨ c ∈ T.leaves) := by
      simp [opponentRange]
    rw [← hE, hRange, ← InstProg.eval_cast₂, MenuProg.memP_words]
    by_cases hc : c ∈ opponentRange m a T <;> simp [hc]
  have hSkip (l : ℕ) (hl : l < j) :
      memP.eval ![(wordnum m[l] : M), LiteralProg.retP.eval ![(wordsCode m : M), t]] = 0 := by
    by_contra hn
    exact ((hMem _).mp hn).2.elim (hEarlier l hl).1 (hEarlier l hl).2
  have hEnabled : memP.eval ![(wordnum m[j] : M),
      LiteralProg.retP.eval ![(wordsCode m : M), t]] ≠ 0 :=
    (hMem _).mpr ⟨List.getElem_mem (by omega), hEligible⟩
  have hGoal (c : Bytes) (hc : c ∈ m) :
      GoalProg.eventgoalP.eval ![pair code (pair s t), (wordsCode m : M),
        pair (wordnum (jointQuery b!"L_k" c) : M) (wordnum b!"L_k" : M)] = goal c + 1 := by
    rw [GoalProg.eventgoalP_joint_ladder hc]
    exact congrArg (· + 1) (query_codes_at_budget_action d.ret
      ((Lob.Formula.noParam_iff _).mp hR) hS m p a T (Installed.aid c) k).2
  have hScan := RunProg.iterM_closedLadder_first d.vf d.ret gsC m m (List.Perm.refl m) hm
    (Verifier.verifier_noParam false gsC) (Verifier.verifier_scope false gsC) k t goal
    (fun _ _ => CertProg.isWord_atM _ _) hGoal j hBound hSkip hEnabled
  change sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many args) ↔
    ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum d.vf.encode : M), w, goal b] = 1
  rw [sat_many_env _ _ _ _ hS]
  simp only [args, U, W, List.map_cons, List.map_nil, ladderName_value, opponentName_value,
    tval_num, cons_zero]
  change sat (provOps M gsC) (envM [s, t, (u : M)]) R ↔ _
  dsimp only at hRet
  rw [hRet]
  constructor
  · rintro ⟨n, hn⟩
    have hHalt : iterM .closed n ctx (pair 0 0) = pair 5 (Installed.aid b : M) :=
      halt_of_count .closed hn
    rw [← hB] at hHalt ⊢
    exact hScan.mp ⟨n, hHalt⟩
  · intro hWord
    rw [← hB] at hWord
    obtain ⟨n, hn⟩ := hScan.mpr hWord
    rw [hB] at hn
    obtain ⟨hpos, hle⟩ := Installed.aid_mem_Icc hm hb
    exact ⟨n, RunProg.trCP_of_halt .closed d.vf d.ret gsC m s t n (u : M)
      (by dsimp only [s]; rw [ladderP_template]; exact templatePrintP_word _ _)
      (templatePrintP_word _ _) (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle) hn⟩

/-- A ladder returns its first eligible action against a printed benchmark exactly when the joint
scan for that action succeeds. Its action may be a fallback leaf of the tree. -/
theorem benchmark_first_search_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (hi : 1 ≤ i) (hil : i < m.length)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)) (k : M) :
    let d := dC m
    let a := act m i
    let b := act m (Lob.firstEligibleIndex m a T)
    let U := ladderName m
    let W := opponentName p a T
    sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many [U, W, Term.num (Installed.aid b)]) ↔
      ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, atM (jointTemplate d.ret U W (Installed.aid b)) k] = 1 :=
  benchmark_first_search_model_of hm hi hil h k (dC m).ret
    (retFormula_noParam .closed (dC m).vf gsC m) (retFormula_scope .closed (dC m).vf gsC m)
    ((retIff graphProvider_gsC M .closed (dC m).vf m).iff_ _)

/-- Bounded certificates for the two selected goals put both returns in the model of the
supplied ordinary return equation. -/
theorem firstEligible_return_of_checks_of {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true) {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}
    (h : Lob.FirstEligible m p i T) (k w v : M) (hw : wlen w ≤ k) (hv : wlen v ≤ k)
    (R : Formula) (hParam : R.noParam = true) (hscope : R.scope ≤ 3)
    (hRet : let a := act m i
      let s := ladderP.eval ![k, (wordsCode m : M)]
      let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
      let u := (Installed.aid a : M)
      ∀ (f g : M) (_ : (f = s ∧ g = t) ∨ (f = t ∧ g = s)),
        sat (provOps M gsC) (envM [f, g, u]) R ↔
          ∃ n, (RunProg.trCP .closed).eval ![returnDataM (dC m).vf gsC m (wordnum R.encode : M) f g,
            n, u] = 1)
    (hW : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
      atM (jointTemplate R (ladderName m) (opponentName p (act m i) T)
        (Installed.aid (act m i))) k] = 1)
    (hV : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), v,
      atM (R.many [ladderName m, opponentName p (act m i) T,
        Term.num (Installed.aid (act m i))]) k] = 1) :
    let a := act m i
    let U := ladderName m
    let W := opponentName p a T
    let b := Term.num (Installed.aid a)
    let ρ := cons k (fun _ => 0)
    sat (provOps M gsC) ρ (R.many [U, W, b]) ∧
      sat (provOps M gsC) ρ (R.many [W, U, b]) := by
  let d := { dC m with ret := R }
  let a := act m i
  let u := Installed.aid a
  let U := ladderName m
  let W := opponentName p a T
  let b := Term.num u
  let P := jointTemplate d.ret U W u
  let Q := d.ret.many [U, W, b]
  let s := ladderP.eval ![k, (wordsCode m : M)]
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  let rc := (wordnum d.ret.encode : M)
  let ctxL := returnDataM d.vf gsC m rc s t
  let ctxR := returnDataM d.vf gsC m rc t s
  let halt := pair (5 : M) (u : M)
  let qL := (wordnum (jointQuery b!"L_k" a) : M)
  let qR := (wordnum (oppQuery p a) : M)
  let pL := (wordnum b!"L_k" : M)
  let pR := (wordnum p : M)
  have ha : a ∈ m := act_mem h.pos h.lt.le
  have hL := opponent_ladder_entry d.vf d.ret gsC hm h k
  obtain ⟨fail, hR, hhalt⟩ := opponent_tree_entry d.vf d.ret gsC h.printed k
  have hparam := (Lob.Formula.noParam_iff _).mp hParam
  have ⟨hX, hJ⟩ := query_codes_at_budget d.ret hparam hscope m p a T k
  have hgoL : GoalProg.eventgoalP.eval ![π₂ ctxL, π₁(π₁ ctxL), pair qL pL] =
      atM P k + 1 := by
    have hl := GoalProg.eventgoalP_joint_ladder ha rc s t
    calc
      _ = GoalProg.queryJP.eval ![rc, pair s t, (Installed.aid a : M)] + 1 := by
        simpa only [ctxL, returnDataM, pi₁_pair, pi₂_pair, qL, pL] using hl
      _ = _ := congrArg (· + 1) hJ
  have hp : p ≠ b!"opp" := by
    intro e
    have hf := h.printed.validid
    rw [e] at hf
    simp [validid, show b!"opp" ∈ reserved by decide] at hf
  have hgoR : GoalProg.eventgoalP.eval ![π₂ ctxR, π₁(π₁ ctxR), pair qR pR] =
      atM Q k + 1 := by
    have hl := GoalProg.eventgoalP_opponent h.printed.ident hp ha rc t s
    calc
      _ = GoalProg.queryXP.eval ![rc, pair s t, (Installed.aid a : M)] + 1 := by
        simpa only [ctxR, returnDataM, pi₁_pair, pi₂_pair, qR, pR] using hl
      _ = _ := congrArg (· + 1) hX
  obtain ⟨n, hn⟩ := RunProg.iterM_closedScan_of_check ctxL qL k halt
    (pair 1 ((↑(i - 1 : ℕ) : M) + 1)) pL w (atM P k) (TrProg.gsCode gsC)
    (by simp [ctxL, returnDataM]) hw hgoL
    (by simpa only [ctxL, returnDataM, pi₁_pair, pi₂_pair, P] using hW)
  obtain ⟨j, hj⟩ := RunProg.iterM_closedScan_of_check ctxR qR k (pair 2 1)
    (pair 2 fail) pR v (atM Q k) (TrProg.gsCode gsC) (by simp [ctxR, returnDataM]) hv hgoR
    (by simpa only [ctxR, returnDataM, pi₁_pair, pi₂_pair, Q, b, u] using hV)
  have htL : iterM .closed (((↑(i - 1 : ℕ) : M) + 2) + n) ctxL (pair 0 0) = halt := by
    rw [iterM_add, hL, hn]
  have htR : iterM .closed ((2 + j) + 1) ctxR (pair 0 0) = halt := by
    rw [iterM_succ, iterM_add, hR, hj]
    exact hhalt
  have hs : IsWord s := by
    dsimp only [s]
    rw [ladderP_template]
    exact templatePrintP_word _ _
  have ht : IsWord t := templatePrintP_word _ _
  obtain ⟨ha₁, ha₂⟩ := Installed.aid_mem_Icc hm ha
  have ha₁' : (0 : M) < (u : M) := Nat.cast_pos.mpr ha₁
  have ha₂' : (u : M) ≤ (m.length : M) := Nat.cast_le.mpr ha₂
  constructor
  · rw [sat_many_env _ _ _ _ hscope]
    simp only [List.map_cons, List.map_nil, ladderName_value, opponentName_value, tval_num, cons_zero]
    exact (hRet s t (Or.inl ⟨rfl, rfl⟩)).mpr ⟨_,
      RunProg.trCP_of_halt .closed d.vf R gsC m s t _ (u : M) hs ht ha₁' ha₂' htL⟩
  · rw [sat_many_env _ _ _ _ hscope]
    simp only [List.map_cons, List.map_nil, ladderName_value, opponentName_value, tval_num, cons_zero]
    exact (hRet t s (Or.inr ⟨rfl, rfl⟩)).mpr ⟨_,
      RunProg.trCP_of_halt .closed d.vf R gsC m t s _ (u : M) ht hs ha₁' ha₂' htR⟩

/-- Bounded certificates for the two selected goals put both closed returns in the model. -/
theorem firstEligible_return_of_checks {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true) {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}
    (h : Lob.FirstEligible m p i T) (k w v : M) (hw : wlen w ≤ k) (hv : wlen v ≤ k)
    (hW : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
      atM (jointTemplate (dC m).ret (ladderName m) (opponentName p (act m i) T)
        (Installed.aid (act m i))) k] = 1)
    (hV : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), v,
      atM ((dC m).ret.many [ladderName m, opponentName p (act m i) T,
        Term.num (Installed.aid (act m i))]) k] = 1) :
    let a := act m i
    let U := ladderName m
    let W := opponentName p a T
    let b := Term.num (Installed.aid a)
    let ρ := cons k (fun _ => 0)
    sat (provOps M gsC) ρ ((dC m).ret.many [U, W, b]) ∧
      sat (provOps M gsC) ρ ((dC m).ret.many [W, U, b]) :=
  firstEligible_return_of_checks_of hm h k w v hw hv (dC m).ret
    (retFormula_noParam .closed (dC m).vf gsC m) (retFormula_scope .closed (dC m).vf gsC m)
    (fun f g _ => (retIff graphProvider_gsC M .closed (dC m).vf m).iff_
      (envM [f, g, (Installed.aid (act m i) : M)])) hW hV

/-- The two scan traces for a strict-suffix benchmark. -/
theorem opponent_return_of_checks {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} (hm : Installed.menugood m = true) {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}
    (h : Recognized m p i T) (k w v : M) (hw : wlen w ≤ k) (hv : wlen v ≤ k)
    (hW : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
      atM (jointTemplate (dC m).ret (ladderName m) (opponentName p (act m i) T)
        (Installed.aid (act m i))) k] = 1)
    (hV : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), v,
      atM ((dC m).ret.many [ladderName m, opponentName p (act m i) T,
        Term.num (Installed.aid (act m i))]) k] = 1) :
    let a := act m i
    let U := ladderName m
    let W := opponentName p a T
    let b := Term.num (Installed.aid a)
    let ρ := cons k (fun _ => 0)
    sat (provOps M gsC) ρ ((dC m).ret.many [U, W, b]) ∧
      sat (provOps M gsC) ρ ((dC m).ret.many [W, U, b]) :=
  firstEligible_return_of_checks hm (Lob.FirstEligible.ofRecognized hm h) k w v hw hv hW hV

private theorem joint_left_taut (Q Y : Formula) : PropTaut (.imp (.and Q Y) Q) := by
  intro v
  simp only [propVal]
  cases propVal v Q <;> cases propVal v Y <;> rfl

private theorem closedTail_of_checks (m : List Bytes) (P Q : Formula)
    (hPs : P.scope ≤ 1) (hQs : Q.scope ≤ 1) (hPp : P.noParam = true) (hQp : Q.noParam = true)
    (himp : PropTaut (.imp P Q))
    (hret : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w v : M,
      wlen w ≤ k → wlen v ≤ k →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w, atM P k] = 1 →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), v, atM Q k] = 1 →
      sat (provOps M gsC) (cons k (fun _ => 0)) P) :
    ∃ K, paThm (tr gsC (tailForm K (.imp (boxHalf (dC m).vf P) P))) := by
  let d := dC m
  obtain ⟨K, hword⟩ := closed_transform_model (P := P) (Q := Q) m
    (Nat.max_le.mpr ⟨hPs, hQs⟩) (Bool.and_eq_true_iff.mpr ⟨hPp, hQp⟩) himp
  refine ⟨K, ?_⟩
  have hboxp : (boxHalf d.vf P).noParam = true := Lob.boxDiv_noParam
    (Verifier.verifier_noParam false gsC) P 2
  have hboxs : (boxHalf d.vf P).scope ≤ 1 := Lob.boxDiv_scope
    (Verifier.verifier_scope false gsC) P 2
  have hnp : (Formula.imp (boxHalf d.vf P) P).noParam = true :=
    Bool.and_eq_true_iff.mpr ⟨hboxp, hPp⟩
  have hns : (Formula.imp (boxHalf d.vf P) P).scope ≤ 1 := Nat.max_le.mpr ⟨hboxs, hPs⟩
  apply paThm_tr_of_sat graphProvider_gsC (Lob.tailForm_noParam hnp K) (Lob.tailForm_scope hns K)
  intro M _ _
  simp only [tailForm, sat, tval_num]
  intro k hk hbBox
  obtain ⟨w, hbnd, hchk⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hPp 2 k (fun _ => 0)).mp hbBox
  obtain ⟨v, hv, hchk'⟩ := hword M k w hk hbnd hchk
  exact hret M k w v (hbnd.trans (model_half_le k)) hv hchk hchk'

private theorem premise8_of_paTail (d : LobData) (hpa : d.prov = paProv) (R : Formula)
    (x : ℕ → Frame) (a : Bytes) (P : Formula) (K : ℕ)
    (hUniform : Uniform P (fun k => queryJ R (x k) (Installed.aid a)))
    (hTail : paThm (tr d.gs (tailForm K (.imp (boxHalf d.vf P) P)))) :
    Premise8 d R x a :=
  ⟨P, K, hUniform, (thm_iff hpa).mpr hTail⟩

private theorem opponent_formula_bounds (R : Formula) (hR : R.noParam = true)
    (hRs : R.scope ≤ 3) (m : List Bytes) (p a : Bytes) (T : Tree Bytes Bytes) :
    let U := ladderName m
    let W := opponentName p a T
    let u := Installed.aid a
    let Q := R.many [U, W, Term.num u]
    (jointTemplate R U W u).noParam = true ∧ Q.noParam = true ∧ Q.scope ≤ 1 := by
  let U := ladderName m
  let W := opponentName p a T
  let u := Installed.aid a
  let Q := R.many [U, W, Term.num u]
  let Y := R.many [W, U, Term.num u]
  have hU : U.noParam = true ∧ U.scope ≤ 1 := ladderName_shape m
  have hW : W.noParam = true ∧ W.scope ≤ 1 := opponentName_shape p a T
  have hQp : Q.noParam = true := Lob.Formula.noParam_many hR (by simp [hU.1, hW.1])
  have hYp : Y.noParam = true := Lob.Formula.noParam_many hR (by simp [hU.1, hW.1])
  have hQs : Q.scope ≤ 1 := Lob.Formula.scope_many_le hRs (by simp [hU.2, hW.2, Term.scope_num])
  exact ⟨Bool.and_eq_true_iff.mpr ⟨hQp, hYp⟩, hQp, hQs⟩

private theorem sat_joint_template {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (R : Formula) (U W : Term) (u : ℕ) (k : M) :
    sat (provOps M gsC) (cons k (fun _ => 0)) (jointTemplate R U W u) ↔
      sat (provOps M gsC) (cons k (fun _ => 0)) (R.many [U, W, Term.num u]) ∧
      sat (provOps M gsC) (cons k (fun _ => 0)) (R.many [W, U, Term.num u]) :=
  Iff.rfl

/-- The half-budget premise follows from the two verified scans for the supplied return code. -/
theorem firstEligible_closedPremise_of {m : List Bytes} {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}
    (R : Formula) (hR : R.noParam = true) (hRs : R.scope ≤ 3)
    (hReturns : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w v : M,
      let a := act m i
      let U := ladderName m
      let W := opponentName p a T
      let b := Term.num (Installed.aid a)
      let ρ := cons k (fun _ => 0)
      wlen w ≤ k → wlen v ≤ k →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
        atM (jointTemplate R U W (Installed.aid a)) k] = 1 →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), v,
        atM (R.many [U, W, b]) k] = 1 →
      sat (provOps M gsC) ρ (R.many [U, W, b]) ∧ sat (provOps M gsC) ρ (R.many [W, U, b])) :
    Premise8 { dC m with ret := R } R (templateFrame m p (act m i) T) (act m i) := by
  let d := { dC m with ret := R }
  let a := act m i
  let U := ladderName m
  let W := opponentName p a T
  let u := Installed.aid a
  let Q := d.ret.many [U, W, Term.num u]
  let Y := d.ret.many [W, U, Term.num u]
  let P := jointTemplate d.ret U W u
  have hP := opponentJoint_uniform hRs m p a T
  obtain ⟨hPp, hQp, hQs⟩ := opponent_formula_bounds d.ret hR hRs m p a T
  obtain ⟨K, hK⟩ := closedTail_of_checks m P Q hP.1 hQs hPp hQp (joint_left_taut Q Y) (by
    intro M _ _ k w v hw hv hChk hProj
    exact (sat_joint_template d.ret U W u k).mpr
      (hReturns M k w v hw hv hChk hProj))
  exact premise8_of_paTail d rfl d.ret (templateFrame m p a T) a P K hP hK

/-- The half-budget premise for a benchmark whose root matches the ladder's first search. -/
theorem firstEligible_closedPremise {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (h : Lob.FirstEligible m p i T) :
    Premise8 (dC m) (dC m).ret (templateFrame m p (act m i) T) (act m i) :=
  firstEligible_closedPremise_of (m := m) (p := p) (i := i) (T := T) (dC m).ret
    (retFormula_noParam .closed (dC m).vf gsC m) (retFormula_scope .closed (dC m).vf gsC m)
    (fun _ _ _ k w v hw hv hW hV => firstEligible_return_of_checks hm h k w v hw hv hW hV)

/-- Lemma 16 for the concrete closed interpretation, including both model return traces. -/
@[headline] theorem lemma16_dC {m : List Bytes} (hm : Installed.menugood m = true) :
    Lemma16 (dC m) m := by
  intro p i T h
  exact firstEligible_closedPremise hm (Lob.FirstEligible.ofRecognized hm h)

end CDEBot.Install
