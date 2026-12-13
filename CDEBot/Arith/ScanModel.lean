import CDEBot.Arith.CertWordModel
import CDEBot.Arith.BoundedSearch
import CDEBot.Arith.EntryModel
import CDEBot.Arith.Return

/-!
# First successful rank in an interpreter scan

Once an accepting rank is available, the scan reaches its success continuation at the least
accepting rank. The equations refer to the same transition and count checker as `retFormula`.
-/

namespace CDEBot.Arith.RunProg

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CDEBot.Bytes CDEBot.Surface
open TrialA (Fn)
open StepProg (Mode stepP scanP)
open TrialC (IsWord wlen)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A scan configuration with a model budget and rank. -/
noncomputable def scanConfig (q k j yes no who : V) : V :=
  pair 3 (pair q (pair k (pair j (pair yes (pair no who)))))

instance stepM_definable (mode : Mode) : 𝚺ᴬ₁-Function₂ (stepM mode : V → V → V) :=
  (Fn.defined₂ (stepP mode) fun _ _ => rfl).to_definable

/-- A rank with a scan word either succeeds at the target or advances to the next rank. -/
theorem stepM_scan_live (mode : Mode) (ctx q k j yes no who : V)
    (h : RankProg.rankwordP.eval ![k, j] ≠ 0) :
    stepM mode ctx (scanConfig q k j yes no who) = yes ∨
      stepM mode ctx (scanConfig q k j yes no who) = scanConfig q k (j + 1) yes no who := by
  let w := RankProg.rankwordP.eval ![k, j] - 1
  let g := GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who]
  by_cases hl : (3 : V) ≤ wlen w
  · by_cases hg : g = 0
    · simp [stepM, stepP, scanConfig, scanP, StepProg.scanC, h, w, g, hl.not_gt, hg]
    · by_cases hd : mode.decodeP.eval ![w, π₂(π₁ ctx), π₂(π₂ ctx)] = g <;>
        simp [stepM, stepP, scanConfig, scanP, StepProg.scanC, h, w, g, hl.not_gt, hg, hd]
  · simp [stepM, stepP, scanConfig, scanP, StepProg.scanC, h, w, lt_of_not_ge hl]

/-- At a supplied rank the scan succeeds when the installed decoder gives the requested end. -/
theorem stepM_scan_accept (mode : Mode) (ctx q k j yes no who w goal : V)
    (hRank : RankProg.rankwordP.eval ![k, j] = w + 1) (hLen : (3 : V) ≤ wlen w)
    (hGoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] = goal + 1)
    (hDecode : mode.decodeP.eval ![w, π₂(π₁ ctx), π₂(π₂ ctx)] = goal + 1) :
    stepM mode ctx (scanConfig q k j yes no who) = yes := by
  have hNZ (a : V) : a + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [stepM, stepP, scanConfig, scanP, hRank, hLen.not_gt, hGoal, hDecode, hNZ]

/-- A verifier-accepted certificate decodes to the same end at any closed frame. -/
theorem closedDecode_of_check (gs : ℕ) (v w goal frame : V)
    (h : (CertProg.checkCP false gs).eval ![v, w, goal] = 1) :
    Mode.closed.decodeP.eval ![w, pair v (gs : V), frame] = goal + 1 := by
  obtain ⟨-, he⟩ := CertProg.input_leaf h
  have ht : SubstProg.nthP.eval ![0, (CertProg.tabC false).eval
      ![wlen w + 1, pair w (pair v (gs : V))]] = pair (wlen w) goal + 1 := he
  change (CertProg.decodeCP false).eval ![pair w (pair v (gs : V))] = _
  simp [CertProg.decodeCP, ht]

/-- The first accepting rank yields a step count that reaches the success continuation. -/
theorem iterM_firstAccept (mode : Mode) (ctx q k yes no who r : V)
    (hLive : ∀ i ≤ r, RankProg.rankwordP.eval ![k, i] ≠ 0)
    (hAccept : stepM mode ctx (scanConfig q k r yes no who) = yes) :
    ∃ j ≤ r, iterM mode (j + 1) ctx (scanConfig q k 0 yes no who) = yes := by
  obtain ⟨j, hj, hmin⟩ := InductionOnHierarchy.least_number 𝚺 1
    (P := fun i : V => stepM mode ctx (scanConfig q k i yes no who) = yes)
    (by unfold scanConfig; definability) hAccept
  have hjr : j ≤ r := le_of_not_gt (fun h => hmin r h hAccept)
  have hcount : ∀ i ≤ j,
      iterM mode i ctx (scanConfig q k 0 yes no who) = scanConfig q k i yes no who := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · unfold scanConfig; definability
    case zero => intro _; simp
    case succ i ih =>
      intro hi
      have hlt := succ_le_iff_lt.mp hi
      rw [iterM_succ, ih hlt.le]
      exact (stepM_scan_live mode ctx q k i yes no who (hLive i (hlt.le.trans hjr))).resolve_left
        (hmin i hlt)
  exact ⟨j, hjr, by rw [iterM_succ, hcount j le_rfl, hj]⟩

/-- A printable word that fits the budget and decodes to the goal makes the scan reach its
success continuation. -/
theorem iterM_scan_of_word (mode : Mode) (ctx q k yes no who w goal : V)
    (hw : IsWord w) (hLen : 3 ≤ wlen w) (hBudget : wlen w ≤ k)
    (hBytes : ∀ i < wlen w, 32 ≤ TrialC.byteM w i ∧ TrialC.byteM w i ≤ 126)
    (hGoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] = goal + 1)
    (hDecode : mode.decodeP.eval ![w, π₂(π₁ ctx), π₂(π₂ ctx)] = goal + 1) :
    ∃ n, iterM mode n ctx (scanConfig q k 0 yes no who) = yes := by
  have hpos : 0 < wlen w := lt_of_lt_of_le (by norm_num) hLen
  obtain ⟨r, hr, hlive⟩ := RankProg.rankwordP_of_printable hw hpos hBudget hBytes
  have ha := stepM_scan_accept mode ctx q k r yes no who w goal hr hLen hGoal hDecode
  obtain ⟨j, -, hj⟩ := iterM_firstAccept mode ctx q k yes no who r hlive ha
  exact ⟨j + 1, hj⟩

/-- A closed certificate checked at the scan's goal and within its budget makes the scan
take the success continuation. -/
theorem iterM_closedScan_of_check (ctx q k yes no who w goal : V) (gs : ℕ)
    (hgs : π₂(π₂(π₁ ctx)) = (gs : V)) (hBudget : wlen w ≤ k)
    (hGoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] = goal + 1)
    (hCheck : (CertProg.checkCP false gs).eval ![π₁(π₂(π₁ ctx)), w, goal] = 1) :
    ∃ n, iterM .closed n ctx (scanConfig q k 0 yes no who) = yes := by
  obtain ⟨hw, hlen, hbyte⟩ := CertProg.checkCP_printable hCheck
  apply iterM_scan_of_word .closed ctx q k yes no who w goal hw hlen hBudget hbyte hGoal
  have he : pair (π₁(π₂(π₁ ctx))) (gs : V) = π₂(π₁ ctx) := by
    rw [← hgs, pair_unpair]
  simpa only [he] using closedDecode_of_check gs _ w goal (π₂(π₂ ctx)) hCheck

/-- A rank without a word ends the scan at its failure continuation. -/
theorem stepM_scan_dead (mode : Mode) (ctx q k j yes no who : V)
    (h : RankProg.rankwordP.eval ![k, j] = 0) :
    stepM mode ctx (scanConfig q k j yes no who) = no := by
  simp [stepM, stepP, scanConfig, scanP, StepProg.scanC, h]

private theorem stepM_closedScan_reject {gs : ℕ} {vf : Formula} {ctx q k j yes no who goal w : V}
    (hV : vf.noParam = true) (hScope : vf.scope ≤ 2) (hWord : IsWord w) (hEnd : IsWord goal)
    (hData : π₂(π₁ ctx) = pair (wordnum vf.encode : V) (gs : V))
    (hGoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] = goal + 1)
    (hRank : RankProg.rankwordP.eval ![k, j] = w + 1)
    (hReject : (CertProg.checkCP false gs).eval ![(wordnum vf.encode : V), w, goal] ≠ 1) :
    stepM .closed ctx (scanConfig q k j yes no who) = scanConfig q k (j + 1) yes no who := by
  have hDecode : Mode.closed.decodeP.eval ![w, π₂(π₁ ctx), π₂(π₂ ctx)] ≠ goal + 1 := by
    intro h
    rw [hData] at h
    exact hReject (CertProg.accept_of_entry hV hScope hWord hEnd (CertProg.decodeCP_eq_succ h))
  have hNZ (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  by_cases hShort : wlen w < 3 <;>
    simp [stepM, stepP, scanConfig, scanP, StepProg.scanC, hRank, hGoal, hNZ, hShort, hDecode]

open BoundedSearch (firstRankM_first firstRankP_hit trialP trialP_hit)
open RankProg (wordCountM rankwordP_word rankwordP_dead rankwordP_bounded_of_printable)

/-- A scan of the closed checker follows its rejecting prefix and then takes its first
accepting continuation with a checked witness, or takes the exhaustion continuation. The
budget and end code range over the arithmetic model. -/
@[headline] theorem iterM_closedScan {gs : ℕ} {vf : Formula} (k ctx q yes no who goal : V)
    (hV : vf.noParam = true) (hScope : vf.scope ≤ 2) (hEnd : IsWord goal)
    (hData : π₂(π₁ ctx) = pair (wordnum vf.encode : V) (gs : V))
    (hGoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] = goal + 1) :
    (∃ j < wordCountM k, ∃ w, RankProg.rankwordP.eval ![k, j] = w + 1 ∧ wlen w ≤ k ∧
      (CertProg.checkCP false gs).eval ![(wordnum vf.encode : V), w, goal] = 1 ∧
      (∀ i ≤ j, iterM .closed i ctx (scanConfig q k 0 yes no who) = scanConfig q k i yes no who) ∧
      iterM .closed (j + 1) ctx (scanConfig q k 0 yes no who) = yes) ∨
    ((¬ ∃ w, wlen w ≤ k ∧ (CertProg.checkCP false gs).eval ![(wordnum vf.encode : V), w, goal] = 1) ∧
      ∃ n, iterM .closed n ctx (scanConfig q k 0 yes no who) = no) := by
  let data := pair k (pair (wordnum vf.encode : V) goal)
  have scanPrefix (j : V) (hj : j ≤ wordCountM k) (hMiss : ∀ i < j, (trialP gs).eval ![i, data] = 0) :
      ∀ i ≤ j, iterM .closed i ctx (scanConfig q k 0 yes no who) = scanConfig q k i yes no who := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · unfold scanConfig; definability
    case zero => intro _; simp
    case succ i ih =>
      intro hi
      have hlt := succ_le_iff_lt.mp hi
      obtain ⟨w, hr, hw, hl⟩ := rankwordP_word (hlt.trans_le hj)
      have hReject : (CertProg.checkCP false gs).eval ![(wordnum vf.encode : V), w, goal] ≠ 1 := by
        intro h
        exact (trialP_hit.mpr ⟨w, hr, hl, h⟩) (hMiss i hlt)
      rw [iterM_succ, ih hlt.le, stepM_closedScan_reject hV hScope hw hEnd hData hGoal hr hReject]
  by_cases hHit : ∃ w, wlen w ≤ k ∧
      (CertProg.checkCP false gs).eval ![(wordnum vf.encode : V), w, goal] = 1
  · obtain ⟨w, hBudget, hw⟩ := hHit
    obtain ⟨hwWord, hwLen, hwBytes⟩ := CertProg.checkCP_printable hw
    obtain ⟨r, hr, hrank⟩ := rankwordP_bounded_of_printable hwWord
      ((by norm_num : (0 : V) < 3).trans_le hwLen) hBudget hwBytes
    obtain ⟨j, hj, _, hTrial, hMiss⟩ := firstRankM_first (trialP gs) data _ r hr
      (trialP_hit.mpr ⟨w, hrank, hBudget, hw⟩)
    obtain ⟨word, hRank, hLen, hCheck⟩ := trialP_hit.mp hTrial
    have hPrefix := scanPrefix j (hj.trans_lt hr).le hMiss
    refine Or.inl ⟨j, hj.trans_lt hr, word, hRank, hLen, hCheck, hPrefix, ?_⟩
    rw [iterM_succ, hPrefix j le_rfl]
    apply stepM_scan_accept .closed ctx q k j yes no who word goal hRank
      (CertProg.checkCP_printable hCheck).2.1 hGoal
    rw [hData]
    exact closedDecode_of_check gs _ word goal (π₂(π₂ ctx)) hCheck
  · refine Or.inr ⟨hHit, ?_⟩
    by_cases hk : k = 0
    · subst k
      have hRank : RankProg.rankwordP.eval ![(0 : V), 0] = 1 + 1 := by
        simp [RankProg.rankwordP]
        norm_num
      have hDead : RankProg.rankwordP.eval ![(0 : V), 1] = 0 := by simp [RankProg.rankwordP]
      have hNext : stepM .closed ctx (scanConfig q 0 0 yes no who) = scanConfig q 0 1 yes no who := by
        simp [stepM, stepP, scanConfig, scanP, StepProg.scanC, hRank, TrialC.wlen_one,
          add_tsub_cancel_right, show ¬ (3 : V) ≤ 0 by norm_num]
      refine ⟨0 + 1 + 1, ?_⟩
      rw [iterM_succ, iterM_succ, iterM_zero, hNext, stepM_scan_dead _ _ _ _ _ _ _ _ hDead]
    · have hPrefix := scanPrefix (wordCountM k) le_rfl (fun j _ => by
        by_contra h
        obtain ⟨w, _, hw, hCheck⟩ := trialP_hit.mp h
        exact hHit ⟨w, hw, hCheck⟩)
      refine ⟨wordCountM k + 1, ?_⟩
      rw [iterM_succ, hPrefix _ le_rfl, stepM_scan_dead _ _ _ _ _ _ _ _ (rankwordP_dead hk le_rfl)]

/-- A halt with an admissible action identifier certifies the model run. -/
theorem trCP_of_halt (mode : Mode) (vf r : Formula) (gs : List Formula) (m : List Bytes)
    (s t n a : V) (hs : IsWord s) (ht : IsWord t) (ha : 0 < a) (hm : a ≤ (m.length : V))
    (h : iterM mode n (returnDataM vf gs m (wordnum r.encode : V) s t) (pair 0 0) = pair 5 a) :
    (trCP mode).eval ![returnDataM vf gs m (wordnum r.encode : V) s t, n, a] = 1 := by
  have hlen : TextProg.lenLP.eval ![(MenuProg.wordsCode m : V)] = (m.length : V) := by
    rw [← InstProg.eval_cast₁]
    simp [MenuProg.wordsCode, TextProg.lenLP_nat]
  have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos (TrialC.one_le_of_isWord hs))
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos (TrialC.one_le_of_isWord ht))
  have h' : (iterP mode).eval ![n, returnDataM vf gs m (wordnum r.encode : V) s t, pair 0 0] =
      pair 5 a := h
  unfold returnDataM at h'
  simp [trCP, returnDataM, hlen, hm.not_gt, ne_of_gt ha, initC, h', InstProg.wordTestP,
    TrialC.wcat_one_right hs, TrialC.wcat_one_right ht, hs0, ht0]

end CDEBot.Arith.RunProg
