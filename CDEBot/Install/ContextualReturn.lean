import CDEBot.Arith.ContextualDecoder
import CDEBot.Arith.GoalQueryModel
import CDEBot.Arith.GoodEntry
import CDEBot.Install.ContextualPremise
import CDEBot.Install.OpponentReturn

/-!
# Contextual returns and the concrete installation (M22b)

The first accepting ranks for the two prefixed certificates produce the counted returns in
the concrete PA model. The resulting premise completes Lemma 25 and the installation.
-/

namespace CDEBot.Install

open CDEBot.Abstract (act_mem)
open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Interpreter
open CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC (IsWord wlen)
open CertProg (atM checkCP)
open MenuProg (wordsCode)
open LadderProg (ladderP)
open RunProg (iterM iterM_add iterM_succ scanConfig trCP)

private theorem contextual_return_traces {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (d : LobData) (hR : d.retLoc.noParam = true) (hRs : d.retLoc.scope ≤ 3)
    {m : List Bytes} (hm : Installed.menugood m = true)
    {i : ℕ} (hi : 1 ≤ i) (hil : i < m.length) (k t w : V) (hk : (7 : V) < k)
    (hwlen : wlen w ≤ k / 2)
    (hc : (checkCP false (TrProg.gsCode d.gs)).eval ![(wordnum d.vf.encode : V), w,
      atM (contextualTemplate d m i) k] = 1)
    (hg : GoodProg.goodP.eval ![(Installed.menucode m : V), (i : V), k, t] = 1) :
    let s := ladderP.eval ![k, (wordsCode m : V)]
    let r := (wordnum d.retLoc.encode : V)
    let u := (Installed.aid (act m i) : V)
    (∃ n, (trCP .contextual).eval ![returnDataM d.vf d.gs m r s t, n, u] = 1) ∧
      (∃ n, (trCP .contextual).eval ![returnDataM d.vf d.gs m r t s, n, u] = 1) := by
  let a := act m i
  let u := (Installed.aid a : V)
  let s := ladderP.eval ![k, (wordsCode m : V)]
  let r := (wordnum d.retLoc.encode : V)
  let ctxL := returnDataM d.vf d.gs m r s t
  let ctxR := returnDataM d.vf d.gs m r t s
  let who := (wordnum b!"L_k" : V)
  let qL := (wordnum (jointQuery b!"L_k" a) : V)
  let halt := pair 5 u
  let J := GoalProg.queryJP.eval ![r, pair s t, u]
  let X := GoalProg.queryXP.eval ![r, pair s t, u]
  obtain ⟨g⟩ := GoodProg.goodP_rows hm hi hil k t hg
  let qR := LiteralProg.oppQueryP.eval ![g.id, (wordnum a : V)]
  have hact : a ∈ m := act_mem hi hil.le
  have hL := RunProg.iterM_good_ladder_entry d.vf d.retLoc d.gs hm hi hil g
  obtain ⟨fail, hRentry, hHalt⟩ := RunProg.iterM_good_tree_entry d.vf d.retLoc d.gs (s := s) g
  have hGoalL : GoalProg.eventgoalP.eval ![π₂ ctxL, π₁(π₁ ctxL), pair qL who] = J + 1 := by
    simpa only [ctxL, returnDataM, pi₁_pair, pi₂_pair, J, u, qL, who] using
      GoalProg.eventgoalP_joint_ladder hact r s t
  have hGoalR : GoalProg.eventgoalP.eval ![π₂ ctxR, π₁(π₁ ctxR), pair qR g.id] = X + 1 := by
    simpa only [ctxR, returnDataM, pi₁_pair, pi₂_pair, X, u, qR] using
      GoalProg.eventgoalP_oppQuery_model hact g.validid r t s
  obtain ⟨hw, hwmin, hbytes⟩ := CertProg.checkCP_printable hc
  obtain ⟨hD, hP⟩ := contextualWords_decode d m i k t w hR hRs hw g.source hg hc
  let da := ElabProg.contextualWord b!"da" w
  let pds := ElabProg.contextualWord b!"pds" w
  obtain ⟨hwL, hminL, hbL, hbytesL⟩ := ElabProg.contextualWord_scan b!"da" (by decide)
    (by decide) hk hw hwmin hwlen hbytes
  obtain ⟨hwR, hminR, hbR, hbytesR⟩ := ElabProg.contextualWord_scan b!"pds" (by decide)
    (by decide) hk hw hwmin hwlen hbytes
  have hDecodeL : StepProg.Mode.contextual.decodeP.eval ![da, π₂(π₁ ctxL), π₂(π₂ ctxL)] =
      J + 1 := by
    simpa only [StepProg.Mode.decodeP, ctxL, returnDataM, pi₁_pair, pi₂_pair, da, J, r, a, u, s]
      using hD
  have hDecodeR : StepProg.Mode.contextual.decodeP.eval ![pds, π₂(π₁ ctxR), π₂(π₂ ctxR)] =
      X + 1 := by
    simpa only [StepProg.Mode.decodeP, ctxR, returnDataM, pi₁_pair, pi₂_pair, pds, X, r, a, u, s]
      using hP
  obtain ⟨n, hn⟩ := RunProg.iterM_scan_of_word .contextual ctxL qL k halt (pair 1 (i : V))
    who da J hwL hminL hbL hbytesL hGoalL hDecodeL
  obtain ⟨j, hj⟩ := RunProg.iterM_scan_of_word .contextual ctxR qR k (pair 2 1) (pair 2 fail)
    g.id pds X hwR hminR hbR hbytesR hGoalR hDecodeR
  have hTraceL : iterM .contextual (((↑(i - 1 : ℕ) : V) + 2) + n) ctxL (pair 0 0) = halt := by
    rw [iterM_add, hL, hn]
  have hTraceR : iterM .contextual ((2 + j) + 1) ctxR (pair 0 0) = halt := by
    rw [iterM_succ, iterM_add, hRentry, hj]
    exact hHalt
  have hsw : IsWord s := by
    dsimp only [s]
    rw [ladderP_template]
    exact templatePrintP_word _ _
  obtain ⟨ha₀, ha₁⟩ := Installed.aid_mem_Icc hm hact
  have hu₀ : 0 < u := Nat.cast_pos.mpr ha₀
  have hu₁ : u ≤ (m.length : V) := Nat.cast_le.mpr ha₁
  exact ⟨⟨_, RunProg.trCP_of_halt .contextual d.vf d.retLoc d.gs m s t _ u hsw g.source
      hu₀ hu₁ hTraceL⟩,
    ⟨_, RunProg.trCP_of_halt .contextual d.vf d.retLoc d.gs m t s _ u g.source hsw
      hu₀ hu₁ hTraceR⟩⟩

/-- Lemma 25 for the concrete contextual interpretation at every non-default priority. -/
@[headline] theorem lemma25_dC {m : List Bytes} (hm : Installed.menugood m = true) :
    Lemma25 (dC m) m := by
  intro i hi hil
  apply contextualPremise_dC_of_traces
  intro M _ _ k t w hk hw hc hg
  exact contextual_return_traces (dC m) (retFormula_noParam .contextual (dC m).vf gsC m)
    (retFormula_scope .contextual (dC m).vf gsC m) hm hi hil k t w hk hw hc hg

/-- Every installed menu has the concrete PA interpretation with both bounded premises. -/
@[headline] theorem concreteExists : ConcreteExists := by
  intro m hm
  exact ⟨dC m, concreteInstallation_of hm (lemma16_dC hm) (lemma25_dC hm)⟩

end CDEBot.Install
