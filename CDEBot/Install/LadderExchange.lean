import CDEBot.Arith.JointPrintModel
import CDEBot.Arith.LadderOpaque
import CDEBot.Arith.LadderRun
import CDEBot.Arith.ReturnFunctional
import CDEBot.Install.ClosedCertificate
import CDEBot.Lob.Coordinate

/-!
# The bounded premise for ladder pairs

The common first action is enabled at each ladder. The input joint certificate supplies the
first scan, and a word obtained by conjunction exchange supplies the reversed scan.
-/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Guest
open CDEBot.Interpreter CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (atM checkCP)
open RunProg (scanConfig iterM iterM_add trCP)
open MenuProg (memP wordsCode)
open LadderProg (ladderP)
open Verifier (verifier verifier_noParam verifier_scope)
open TrialA (Fn)
open TrialC (IsWord wlen)

/-- At every model budget a ladder encounter produces a return. Each nondefault
return supplies a checked word for its literal joint goal. -/
theorem ladder_outcome_model_of {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m l r : List Bytes} (hm : Installed.menugood m = true) (hl : l.Perm m) (hr : r.Perm m)
    (k : M) (R : Formula) (hR : R.noParam = true) (hRs : R.scope ≤ 3)
    (hRet : let s := ladderP.eval ![k, (wordsCode l : M)]
      let t := ladderP.eval ![k, (wordsCode r : M)]
      ∀ a : M, (∃ n, (trCP .closed).eval
        ![returnDataM (dC m).vf gsC m (wordnum R.encode : M) s t, n, a] = 1) →
        sat (provOps M gsC) (envM [s, t, a]) R) :
    let d := { dC m with ret := R }
    let U := ladderName l
    let W := ladderName r
    ∃ a ∈ m, sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many [U, W, Term.num (Installed.aid a)]) ∧
      (a ≠ dflt l → ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, atM (jointTemplate d.ret U W (Installed.aid a)) k] = 1) := by
  let d := { dC m with ret := R }
  let U := ladderName l
  let W := ladderName r
  let s := ladderP.eval ![k, (wordsCode l : M)]
  let t := ladderP.eval ![k, (wordsCode r : M)]
  let rc := (wordnum d.ret.encode : M)
  let goal (a : Bytes) := atM (jointTemplate d.ret U W (Installed.aid a)) k
  have hlm := Lob.menugood_perm hl hm
  have hnn : l ≠ [] := Installed.ne_nil_of_menugood hlm
  have hGoal (a : Bytes) (ha : a ∈ l) :
      GoalProg.eventgoalP.eval ![pair rc (pair s t), (wordsCode m : M),
        pair (wordnum (jointQuery b!"L_k" a) : M) (wordnum b!"L_k" : M)] = goal a + 1 := by
    rw [GoalProg.eventgoalP_joint_ladder (hl.mem_iff.mp ha)]
    exact congrArg (· + 1) (ladderJoint_code d.ret ((Lob.Formula.noParam_iff _).mp hR)
      hRs l r (Installed.aid a) k)
  obtain ⟨j, hj, hCheck, n, hn⟩ := RunProg.iterM_closedLadder d.vf d.ret gsC m l hlm hl hnn
    (verifier_noParam false gsC) (verifier_scope false gsC) k t goal (fun _ _ => CertProg.isWord_atM _ _)
    hGoal
  let a := l[j]
  have ha : a ∈ m := hl.mem_iff.mp (List.getElem_mem hj)
  obtain ⟨hPos, hSize⟩ := Installed.aid_mem_Icc hm ha
  have hs : IsWord s := by dsimp only [s]; rw [ladderP_template]; exact templatePrintP_word _ _
  have ht : IsWord t := by dsimp only [t]; rw [ladderP_template]; exact templatePrintP_word _ _
  refine ⟨a, ha, ?_, ?_⟩
  · rw [sat_many_env _ _ _ _ hRs]
    simp only [List.map_cons, List.map_nil, ladderName_value, tval_num, cons_zero]
    exact hRet (Installed.aid a : M) ⟨n,
      RunProg.trCP_of_halt .closed d.vf R gsC m s t n _ hs ht
        (Nat.cast_pos.mpr hPos) (Nat.cast_le.mpr hSize) hn⟩
  intro hNot
  apply hCheck
  by_contra hBound
  have hj' : j = l.length - 1 := by omega
  exact hNot (by simp [a, dflt, List.getLast?_eq_some_getLast hnn, List.getLast_eq_getElem, hj'])

/-- Model outcomes for two ladders using the ordinary installation. -/
theorem ladder_outcome_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m l r : List Bytes} (hm : Installed.menugood m = true) (hl : l.Perm m) (hr : r.Perm m)
    (k : M) :
    let d := dC m
    let U := ladderName l
    let W := ladderName r
    ∃ a ∈ m, sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many [U, W, Term.num (Installed.aid a)]) ∧
      (a ≠ dflt l → ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, atM (jointTemplate d.ret U W (Installed.aid a)) k] = 1) :=
  ladder_outcome_model_of hm hl hr k (dC m).ret (retFormula_noParam .closed (dC m).vf gsC m)
    (retFormula_scope .closed (dC m).vf gsC m)
    (fun a h => ((retIff graphProvider_gsC M .closed (dC m).vf m).iff_
      (envM [ladderP.eval ![k, (wordsCode l : M)], ladderP.eval ![k, (wordsCode r : M)], a])).mpr h)

/-- A closed return equation for the two ladder sources gives the exact first-search table. -/
theorem ladder_first_search_model_of {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m l r : List Bytes} {a : Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m) (ha : l.head? = some a)
    (k : M) (R : Formula) (hR : R.noParam = true) (hsR : R.scope ≤ 3)
    (hRet : let s := ladderP.eval ![k, (wordsCode l : M)]
      let t := ladderP.eval ![k, (wordsCode r : M)]
      sat (provOps M gsC) (envM [s, t, (Installed.aid a : M)]) R ↔
        ∃ n, (trCP .closed).eval ![returnDataM (dC m).vf gsC m (wordnum R.encode : M) s t,
          n, (Installed.aid a : M)] = 1) :
    let d := { dC m with ret := R }
    let X := d.ret.many [ladderName l, ladderName r, Term.num (Installed.aid a)]
    let P := jointTemplate d.ret (ladderName l) (ladderName r) (Installed.aid a)
    sat (provOps M gsC) (cons k (fun _ => 0)) X ↔
      ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, atM P k] = 1 := by
  let d := { dC m with ret := R }
  let s := ladderP.eval ![k, (wordsCode l : M)]
  let t := ladderP.eval ![k, (wordsCode r : M)]
  let code := (wordnum d.ret.encode : M)
  let args := [ladderName l, ladderName r, Term.num (Installed.aid a)]
  let ctx := returnDataM d.vf gsC m code s t
  let goal (b : Bytes) :=
    atM (jointTemplate d.ret (ladderName l) (ladderName r) (Installed.aid b)) k
  have hlm := Lob.menugood_perm hl hm
  have hrm := Lob.menugood_perm hr hm
  have hal := List.mem_of_mem_head? ha
  have hlen : 1 < l.length := by rw [hl.length_eq]; omega
  have h0 : l[0] = a := by
    cases l with
    | nil => simp at hlen
    | cons b bs => exact Option.some.inj ha
  have hret : LiteralProg.retP.eval ![(wordsCode l : M), t] = (wordsCode l : M) := by
    simpa only [ladderRangeP, Fn.eval_call₂, Fn.eval_num, Fn.eval_var, Matrix.cons_val_zero, t]
      using ladderRangeP_model l hrm k
  have hEnabled : memP.eval ![(wordnum l[0] : M),
      LiteralProg.retP.eval ![(wordsCode l : M), t]] ≠ 0 := by
    rw [h0, hret, ← InstProg.eval_cast₂, MenuProg.memP_words]
    simp [hal]
  have hGoal (b : Bytes) (hb : b ∈ l) :
      GoalProg.eventgoalP.eval ![pair code (pair s t), (wordsCode m : M),
        pair (wordnum (jointQuery b!"L_k" b) : M) (wordnum b!"L_k" : M)] = goal b + 1 := by
    rw [GoalProg.eventgoalP_joint_ladder (hl.mem_iff.mp hb)]
    exact congrArg (· + 1) (ladderJoint_code d.ret ((Lob.Formula.noParam_iff _).mp hR)
      hsR l r (Installed.aid b) k)
  have hf := RunProg.iterM_closedLadder_first d.vf d.ret gsC m l hl hlm
    (verifier_noParam false gsC) (verifier_scope false gsC) k t goal
    (fun b _ => CertProg.isWord_atM _ _) hGoal 0 (by simpa using hlen)
    (fun j hj => (Nat.not_lt_zero j hj).elim) hEnabled
  change (sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many args)) ↔
    ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum d.vf.encode : M), w, goal a] = 1
  rw [sat_many_env _ _ _ _ hsR]
  simp only [args, List.map_cons, List.map_nil, ladderName_value, tval_num, cons_zero]
  change sat (provOps M gsC) (envM [s, t, (Installed.aid a : M)]) R ↔ _
  dsimp only at hRet
  rw [hRet]
  have hf' : (∃ n, iterM .closed n ctx (pair 0 0) = pair 5 (Installed.aid a : M)) ↔
      ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, goal a] = 1 := by
    simpa only [ctx, h0] using hf
  rw [← hf']
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, halt_of_count .closed hn⟩
  · rintro ⟨n, hn⟩
    have hs : IsWord s := by
      dsimp only [s]
      rw [ladderP_template]
      exact templatePrintP_word _ _
    have ht : IsWord t := by
      dsimp only [t]
      rw [ladderP_template]
      exact templatePrintP_word _ _
    obtain ⟨hpos, hle⟩ := Installed.aid_mem_Icc hm (hl.mem_iff.mp hal)
    exact ⟨n, RunProg.trCP_of_halt .closed d.vf d.ret gsC m s t n _ hs ht
      (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle) hn⟩

/-- For either ordering, the first action is returned exactly when its full-budget
joint search accepts under the ordinary installation. -/
theorem ladder_first_search_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m l r : List Bytes} {a : Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m) (ha : l.head? = some a) (k : M) :
    let d := dC m
    let X := d.ret.many [ladderName l, ladderName r, Term.num (Installed.aid a)]
    let P := jointTemplate d.ret (ladderName l) (ladderName r) (Installed.aid a)
    sat (provOps M gsC) (cons k (fun _ => 0)) X ↔
      ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, atM P k] = 1 :=
  ladder_first_search_model_of hm hm2 hl hr ha k (dC m).ret
    (retFormula_noParam .closed (dC m).vf gsC m) (retFormula_scope .closed (dC m).vf gsC m)
    ((retIff graphProvider_gsC M .closed (dC m).vf m).iff_ _)

private theorem ladderHalt_of_check {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m l r : List Bytes} {a : Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m) (ha : l.head? = some a) (k w : M)
    (hBudget : wlen w ≤ k)
    (hCheck : (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dC m).vf.encode : M), w,
        atM (jointTemplate (dC m).ret (ladderName l) (ladderName r) (Installed.aid a)) k] = 1) :
    ∃ n, (trCP .closed).eval ![returnDataM (dC m).vf gsC m
      (wordnum (dC m).ret.encode : M) (ladderP.eval ![k, (wordsCode l : M)])
      (ladderP.eval ![k, (wordsCode r : M)]), n, (Installed.aid a : M)] = 1 := by
  let d := dC m
  let s := ladderP.eval ![k, (wordsCode l : M)]
  let t := ladderP.eval ![k, (wordsCode r : M)]
  let ctx := returnDataM d.vf gsC m (wordnum d.ret.encode : M) s t
  let q := (wordnum (jointQuery b!"L_k" a) : M)
  let who := (wordnum b!"L_k" : M)
  let i := (Installed.aid a : M)
  let P := jointTemplate d.ret (ladderName l) (ladderName r) (Installed.aid a)
  have hlm := Lob.menugood_perm hl hm
  have hrm := Lob.menugood_perm hr hm
  have hal := List.mem_of_mem_head? ha
  have ham := hl.mem_iff.mp hal
  have hlen : 1 < l.length := by rw [hl.length_eq]; omega
  have h0 : l[0] = a := by
    cases l with
    | nil => simp at hlen
    | cons b bs => exact Option.some.inj ha
  have hret : LiteralProg.retP.eval ![(wordsCode l : M), t] = (wordsCode l : M) := by
    simpa only [ladderRangeP, Fn.eval_call₂, Fn.eval_num, Fn.eval_var, Matrix.cons_val_zero, t]
      using ladderRangeP_model l hrm k
  have henabled : memP.eval ![(wordnum l[0] : M),
      LiteralProg.retP.eval ![(wordsCode l : M), t]] ≠ 0 := by
    rw [h0, hret, ← InstProg.eval_cast₂, MenuProg.memP_words]
    simp [hal]
  have hentry : iterM .closed 2 ctx (pair 0 0) = scanConfig q k 0 (pair 5 i) (pair 1 1) who := by
    have he := RunProg.iterM_ladder_entry .closed d.vf d.ret gsC m l hl hlm k t 0
      (by simpa using hlen)
      (fun j hj => (Nat.not_lt_zero j hj).elim) henabled
    simpa only [ctx, q, who, i, s, h0, Nat.cast_zero, zero_add] using he
  have hR : d.ret.noParam = true := retFormula_noParam .closed d.vf gsC m
  have hsR : d.ret.scope ≤ 3 := retFormula_scope .closed d.vf gsC m
  have hgoal : GoalProg.eventgoalP.eval ![π₂ ctx, π₁(π₁ ctx), pair q who] =
      atM P k + 1 := by
    have hsel := GoalProg.eventgoalP_joint_ladder ham (wordnum d.ret.encode : M) s t
    have he := ladderJoint_code d.ret ((Lob.Formula.noParam_iff _).mp hR)
      hsR l r (Installed.aid a) k
    change GoalProg.queryJP.eval ![(wordnum d.ret.encode : M), pair s t, i] = atM P k at he
    simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair, q, who, he, i] using hsel
  have hc : (checkCP false (TrProg.gsCode gsC)).eval
      ![π₁(π₂(π₁ ctx)), w, atM P k] = 1 := by
    simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair, d, P] using hCheck
  obtain ⟨n, hn⟩ := RunProg.iterM_closedScan_of_check ctx q k (pair 5 i) (pair 1 1) who w
    (atM P k) (TrProg.gsCode gsC) (by simp [ctx, returnDataM]) hBudget hgoal hc
  have h2 : iterM .closed (2 + n) ctx (pair 0 0) = pair 5 i := by
    rw [iterM_add, hentry, hn]
  have hs : IsWord s := by
    dsimp only [s]
    rw [ladderP_template]
    exact templatePrintP_word _ _
  have ht : IsWord t := by
    dsimp only [t]
    rw [ladderP_template]
    exact templatePrintP_word _ _
  obtain ⟨hpos, hle⟩ := Installed.aid_mem_Icc hm ham
  have hi₀ : (0 : M) < (Installed.aid a : M) := Nat.cast_pos.mpr hpos
  have hi₁ : (Installed.aid a : M) ≤ (m.length : M) := Nat.cast_le.mpr hle
  exact ⟨2 + n, RunProg.trCP_of_halt .closed d.vf d.ret gsC m s t _ i hs ht
    hi₀ hi₁ h2⟩

private theorem sat_ladderReturn_of_check {M : Type} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m l r : List Bytes} {a : Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m) (ha : l.head? = some a) (k w : M)
    (hBudget : wlen w ≤ k)
    (hCheck : (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dC m).vf.encode : M), w,
        atM (jointTemplate (dC m).ret (ladderName l) (ladderName r) (Installed.aid a)) k] = 1) :
    sat (provOps M gsC) (cons k (fun _ => 0))
      ((dC m).ret.many [ladderName l, ladderName r, Term.num (Installed.aid a)]) := by
  let d := dC m
  let args := [ladderName l, ladderName r, Term.num (Installed.aid a)]
  have hs : d.ret.scope ≤ args.length := retFormula_scope .closed d.vf gsC m
  change sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many args)
  rw [sat_many_env _ _ _ _ hs]
  change sat (provOps M gsC) _ (retFormula .closed d.vf gsC m)
  rw [(retIff graphProvider_gsC M .closed d.vf m).iff_]
  simp only [args, List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
    ladderName_value, tval_num, cons_zero]
  exact ladderHalt_of_check hm hm2 hl hr ha k w hBudget hCheck

/-- The half-budget premise for two orderings with the same first action, using the
first-search equivalence for the supplied return code. -/
theorem ladderExchange_of {m : List Bytes} (R : Formula) (hR : R.noParam = true)
    (hRs : R.scope ≤ 3)
    (hSearch : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ {l r : List Bytes} {a : Bytes}, l.Perm m → r.Perm m → l.head? = some a →
      ∀ k w : M, wlen w ≤ k →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
        atM (jointTemplate R (ladderName l) (ladderName r) (Installed.aid a)) k] = 1 →
      sat (provOps M gsC) (cons k (fun _ => 0))
        (R.many [ladderName l, ladderName r, Term.num (Installed.aid a)])) :
    LadderExchangePremise { dC m with ret := R } m := by
  intro l r a hl hr ha hb
  let d := { dC m with ret := R }
  let U := ladderName l
  let W := ladderName r
  let i := Installed.aid a
  let X := d.ret.many [U, W, Term.num i]
  let Y := d.ret.many [W, U, Term.num i]
  let P := Formula.and X Y
  let Q := Formula.and Y X
  have hU : U.noParam = true ∧ U.scope ≤ 1 := ladderName_shape l
  have hW : W.noParam = true ∧ W.scope ≤ 1 := ladderName_shape r
  have hXs : X.scope ≤ 1 := Lob.Formula.scope_many_le hRs (by simp [hU.2, hW.2, Term.scope_num])
  have hYs : Y.scope ≤ 1 := Lob.Formula.scope_many_le hRs (by simp [hU.2, hW.2, Term.scope_num])
  have hXp : X.noParam = true := Lob.Formula.noParam_many hR (by simp [hU.1, hW.1])
  have hYp : Y.noParam = true := Lob.Formula.noParam_many hR (by simp [hU.1, hW.1])
  have hPs : P.scope ≤ 1 := Nat.max_le.mpr ⟨hXs, hYs⟩
  have hQs : Q.scope ≤ 1 := Nat.max_le.mpr ⟨hYs, hXs⟩
  have hPp : P.noParam = true := by simp [P, Formula.noParam, hXp, hYp]
  have hQp : Q.noParam = true := by simp [Q, Formula.noParam, hXp, hYp]
  have hlogic : PropTaut (.imp P Q) := by
    intro v
    simp only [P, Q, propVal]
    cases propVal v X <;> cases propVal v Y <;> rfl
  obtain ⟨K, hword⟩ := closed_transform_model (P := P) (Q := Q) m
    (Nat.max_le.mpr ⟨hPs, hQs⟩) (Bool.and_eq_true_iff.mpr ⟨hPp, hQp⟩) hlogic
  refine ⟨P, K, ladderJoint_uniform hRs l r a, (thm_iff rfl).mpr ?_⟩
  have hvp := verifier_noParam false gsC
  have hvs := verifier_scope false gsC
  have hboxp : (boxHalf d.vf P).noParam = true := Lob.boxDiv_noParam hvp P 2
  have hboxs : (boxHalf d.vf P).scope ≤ 1 := Lob.boxDiv_scope hvs P 2
  have hnp : (Formula.imp (boxHalf d.vf P) P).noParam = true :=
    Bool.and_eq_true_iff.mpr ⟨hboxp, hPp⟩
  have hns : (Formula.imp (boxHalf d.vf P) P).scope ≤ 1 := Nat.max_le.mpr ⟨hboxs, hPs⟩
  apply paThm_tr_of_sat graphProvider_gsC (Lob.tailForm_noParam hnp K) (Lob.tailForm_scope hns K)
  intro M _ _
  simp only [tailForm, sat, tval_num]
  intro k hk hbBox
  obtain ⟨w, hbnd, hchk⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hPp 2 k (fun _ => 0)).mp hbBox
  obtain ⟨w', hbnd', hchk'⟩ := hword M k w hk hbnd hchk
  have hw : wlen w ≤ k := hbnd.trans (model_half_le k)
  exact ⟨hSearch M hl hr ha k w hw hchk, hSearch M hr hl hb k w' hbnd' hchk'⟩

/-- The premise (8) for two orderings with the same first action, using the installed closed
checker. -/
@[headline] theorem ladderExchange_dC {m : List Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) : LadderExchangePremise (dC m) m := by
  apply ladderExchange_of (dC m).ret (retFormula_noParam .closed (dC m).vf gsC m)
    (retFormula_scope .closed (dC m).vf gsC m)
  intro M _ _ l r a hl hr ha k w hw hchk
  exact sat_ladderReturn_of_check hm hm2 hl hr ha k w hw hchk

end CDEBot.Install
