import CDEBot.Arith.SelectorReturn
import CDEBot.Arith.ScanExecution
import CDEBot.Arith.LadderModel

/-! The selector's arithmetic execution agrees with its executable searches and returns. -/

namespace CDEBot.Arith.SelectorReturn

open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Guest.Selector
  CDEBot.Interpreter CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

theorem readBudgetP_nat (s : Bytes) :
    readBudgetP.eval ![wordnum s] = WireProg.optN (readBudget s) := by
  have hPrint := TextProg.stripPrefixP_nat b!"SELECT(" s
  cases hs : stripPrefix b!"SELECT(" s with
  | none =>
    simp only [readBudgetP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
      InstProg.eval_wordC_nat, hPrint, hs, WireProg.optB, ↓reduceIte, Fn.eval_zero,
      readBudget, Option.bind_eq_bind, Option.bind_none, WireProg.optN]
  | some rest =>
    have hr := eq_of_stripPrefix hs
    have hArith : readBudgetP.eval ![wordnum s] =
        if InstProg.byteP.eval ![wordnum rest, rest.length - 1] = 41 then
          WireProg.optN (readCanonical (rest.take (rest.length - 1))) else 0 := by
      have hn : wordnum rest + 1 ≠ 0 := by omega
      simp only [readBudgetP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_call₁, Fn.eval_var,
        Fn.eval_len, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero,
        InstProg.eval_wordC_nat, InstProg.eval_ifEq_nat, hPrint, hs, WireProg.optB, hn, ↓reduceIte,
        TrialC.fsub_nat, Nat.add_sub_cancel, TrialC.wlen_wordnum, WireProg.byteAt,
        WireProg.sliceP_nat, List.drop_zero, Nat.sub_zero, DecProg.canonP_nat]
    rw [hArith]
    cases rest using List.reverseRecOn with
    | nil => simp [readBudget, hs, readCanonical, readDecimal, WireProg.optN, InstProg.byteP]
    | append_singleton digits b =>
      have hlast : digits.length < (digits ++ [b]).length := by simp
      have hbyte : InstProg.byteP.eval ![wordnum (digits ++ [b]), digits.length] = b.toNat := by
        simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] using
          InstProg.byteP_nat (digits ++ [b]) hlast
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.take_append_of_le_length le_rfl, List.take_length, hbyte]
      unfold readBudget
      rw [hs]
      simp only [Option.bind_eq_bind, Option.bind_some, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, List.take_append_of_le_length le_rfl, List.take_length]
      cases hd : readCanonical digits with
      | none => simp [WireProg.optN]
      | some k =>
        have hs' : s = source k ↔ b.toNat = 41 := by
          rw [hr, source, ← decimal_of_readCanonical hd, List.append_cancel_left_eq,
            List.append_cancel_left_eq]
          simpa only [List.cons.injEq, and_true, show (41 : UInt8).toNat = 41 by decide] using
            (UInt8.toNat_inj : b.toNat = (41 : UInt8).toNat ↔ b = 41).symm
        by_cases h : b.toNat = 41 <;> simp [WireProg.optN, hs', h]

/-- Every model uses the same validity decision for the exact proof of a fixed, well-formed rule. -/
theorem ruleCertificate_in_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (gs : List Formula) (r : Formula) (hr : r.scope ≤ 3) (q : Rule)
    (hShape : guardShape q.guard = true) :
    (CertProg.checkCP false (TrProg.gsCode gs)).eval
      ![(wordnum (Verifier.verifier false gs).encode : M), (wordnum q.proof : M),
        (SelectorLanguage.ruleEndP gs q.action).eval ![(wordnum r.encode : M),
          (wordnum q.guard.encode : M)]] = 1 ↔ (SelectorLanguage.language gs r).valid q = true := by
  rw [← InstProg.eval_cast₂, SelectorLanguage.ruleEndP_nat gs r hr q]
  rw [LadderProg.eval_cast₃ (V := M)]
  have hOne (n : ℕ) : (n : M) = 1 ↔ n = 1 := by
    simpa only [Nat.cast_one] using
      (Nat.cast_inj : (n : M) = ((1 : ℕ) : M) ↔ n = 1)
  rw [hOne]
  simp only [Language.valid, hShape, Bool.true_and, decide_eq_true_eq]
  exact BoundedSearch.check_literal_word_iff (gs := gs) q.proof
    ((SelectorLanguage.language gs r).ruleEnd q)

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- At a fixed, well-formed candidate the arithmetic trial accepts exactly when its
guard test succeeds, the rule certificate is valid, and the individual search hits. -/
theorem fixed_rule_trial_model (gs : List Formula) (r : Formula) (hr : r.scope ≤ 3)
    (j k u v : M) (w : Bytes) (q : Rule)
    (hFields : Rule.fields w = some (q.action, q.guard.encode, q.proof))
    (hWord : RankProg.rankwordP.eval ![k, j] = (wordnum w : M) + 1)
    (hShape : guardShape q.guard = true) :
    let vf := (wordnum (Verifier.verifier false gs).encode : M)
    let code := (wordnum r.encode : M)
    let out := (SelectorLanguage.ruleTrialP gs).eval ![j, pair k (pair code (pair vf (pair u v)))]
    let guard := SelectorGuard.testP.eval ![(wordnum q.guard.encode : M), pair v (pair u k)]
    let target := SelectorLanguage.targetP.eval ![code, u, v, (q.action.id : M)]
    (out ≠ 0 ↔ guard ≠ 0 ∧ (SelectorLanguage.language gs r).valid q = true ∧
      ∃ p, TrialC.wlen p ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gs)).eval
        ![vf, p, target] = 1) ∧ (out ≠ 0 → out = (q.action.id : M)) := by
  let vf := (wordnum (Verifier.verifier false gs).encode : M)
  let code := (wordnum r.encode : M)
  let guard := SelectorGuard.testP.eval ![(wordnum q.guard.encode : M), pair v (pair u k)]
  let accepted := (CertProg.checkCP false (TrProg.gsCode gs)).eval
    ![vf, (wordnum q.proof : M), (SelectorLanguage.ruleEndP gs q.action).eval
      ![code, (wordnum q.guard.encode : M)]]
  let target := GoalProg.queryXP.eval ![code, pair u v, (q.action.id : M)]
  let hit := (BoundedSearch.scanP (TrProg.gsCode gs)).eval ![k, vf, target]
  have hAction : (q.action.id : M) ≠ 0 := by
    have hPos : 0 < q.action.id := by cases q.action <;> decide
    exact ne_of_gt (Nat.cast_pos.mpr hPos)
  have hTrial := SelectorLanguage.ruleTrialP_fields gs j k code vf u v w q.guard.encode q.proof
    q.action hFields hWord
  change _ = (if guard = 0 then 0 else if accepted = 1 then
    if hit = 0 then 0 else (q.action.id : M) else 0) at hTrial
  have hCheck : accepted = 1 ↔ (SelectorLanguage.language gs r).valid q = true :=
    ruleCertificate_in_model gs r hr q hShape
  have hTarget : SelectorLanguage.targetP.eval ![code, u, v, (q.action.id : M)] = target := by
    simp only [SelectorLanguage.targetP, Fn.eval_call₃, Fn.eval_pr, Fn.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, target]
  dsimp only
  rw [hTrial, hTarget, ← hCheck, ← BoundedSearch.scanP_hit (TrProg.gsCode gs) k vf target]
  change (_ ↔ guard ≠ 0 ∧ accepted = 1 ∧ hit ≠ 0) ∧ _
  by_cases hg : guard = 0 <;> by_cases hc : accepted = 1 <;> by_cases hh : hit = 0 <;>
    simp only [hg, hc, hh, ↓reduceIte, hAction, ne_eq, not_true_eq_false, not_false_eq_true,
      and_false, and_true, iff_self, false_implies, implies_true]

/-- An active fixed candidate certifies the opponent's response once the guard parser
and evaluator have been verified at the input assignment. -/
theorem fixed_trial_response {gs : List Formula} (hP : GraphProvider gs)
    (hC : Verifier.ConcreteOps gs) (j k u v : M) (hu : TrialC.IsWord u) (hv : TrialC.IsWord v)
    (w : Bytes) (hWord : RankProg.rankwordP.eval ![k, j] = (wordnum w : M) + 1)
    (hGuard : ∀ raw : Bytes,
      SelectorGuard.testP.eval ![(wordnum raw : M), pair v (pair u k)] ≠ 0 →
      ∃ g, guardShape g = true ∧ g.encode = raw ∧
        sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0)))) g) :
    let out := (SelectorLanguage.ruleTrialP gs).eval ![j, pair k
      (pair (wordnum (retFormula gs).encode : M)
        (pair (wordnum (Verifier.verifier false gs).encode : M) (pair u v)))]
    out ≠ 0 → sat (provOps M gs) (envM [v, u, out]) (retFormula gs) := by
  let r := retFormula gs
  let code := (wordnum r.encode : M)
  let vf := (wordnum (Verifier.verifier false gs).encode : M)
  let out := (SelectorLanguage.ruleTrialP gs).eval ![j, pair k (pair code (pair vf (pair u v)))]
  change out ≠ 0 → sat (provOps M gs) (envM [v, u, out]) r
  intro hActive
  rcases hFields : Rule.fields w with _ | ⟨a, raw, p⟩
  · have hZero := SelectorLanguage.ruleTrialP_invalid_fields gs j k code vf u v w hFields hWord
    exact (hActive hZero).elim
  have hGuardHit : SelectorGuard.testP.eval ![(wordnum raw : M), pair v (pair u k)] ≠ 0 := by
    intro hZero
    have hTrial := SelectorLanguage.ruleTrialP_fields gs j k code vf u v w raw p a hFields hWord
    exact hActive (by simpa only [hZero, ↓reduceIte] using hTrial)
  obtain ⟨g, hShape, rfl, hTruth⟩ := hGuard raw hGuardHit
  let q : Rule := ⟨a, g, p⟩
  have hTrial := fixed_rule_trial_model gs r (retFormula_scope gs) j k u v w q hFields hWord hShape
  obtain ⟨_, hValid, z, hLength, hCheck⟩ := hTrial.1.mp hActive
  have hAction : out = (q.action.id : M) := hTrial.2 hActive
  rw [hAction]
  exact SelectorLanguage.response_of_model_check hP hC (retFormula_scope gs)
    hValid k u v z hu hv hTruth hLength hCheck

end Model

private theorem jointHit_iff {gs : List Formula} (x : Frame) (k : ℕ) (a : Action) :
    (BoundedSearch.scanP (TrProg.gsCode gs)).eval
        ![k, wordnum (Verifier.verifier false gs).encode, GoalProg.queryJP.eval
          ![wordnum (retFormula gs).encode, pair (wordnum x.1) (wordnum x.2), a.id]] ≠ 0 ↔
      (language gs).jointHit x k a = true := by
  rw [GoalProg.queryJP_nat _ (retFormula_noParam gs) x]
  exact BoundedSearch.scanP_iff_search gs _ _ x k

private theorem joint_no_double {gs : List Formula} (hP : GraphProvider gs) (x : Frame) (k : ℕ)
    (hc : (language gs).jointHit x k .coop = true)
    (hd : (language gs).jointHit x k .defect = true) : False := by
  obtain ⟨wc, hwc⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨wd, hwd⟩ := Option.isSome_iff_exists.mp hd
  exact no_double_joint_words hP x wc wd
    (Abstract.search_spec hwc) (Abstract.search_spec hwd)

/-- Over the naturals the executable and arithmetic selectors choose the same action. -/
theorem selectorP_nat {gs : List Formula} (hP : GraphProvider gs) (x : Frame) (k : ℕ) :
    (SelectorLanguage.certifiedSelectorP gs).eval
        ![k, wordnum (retFormula gs).encode, pair (wordnum (Verifier.verifier false gs).encode)
          (pair (wordnum x.1) (wordnum x.2))] = Installed.aid ((language gs).select x k) := by
  let hit (a : Action) := (BoundedSearch.scanP (TrProg.gsCode gs)).eval
    ![k, wordnum (Verifier.verifier false gs).encode, GoalProg.queryJP.eval
      ![wordnum (retFormula gs).encode, pair (wordnum x.1) (wordnum x.2), a.id]]
  let data := pair k (pair (wordnum (retFormula gs).encode)
    (pair (wordnum (Verifier.verifier false gs).encode) (pair (wordnum x.1) (wordnum x.2))))
  have hEval := SelectorLanguage.selectorP_model (TrProg.gsCode gs)
    (SelectorLanguage.ruleTrialP gs) k (wordnum (retFormula gs).encode)
    (wordnum (Verifier.verifier false gs).encode) (wordnum x.1) (wordnum x.2)
  change _ = _ at hEval
  unfold SelectorLanguage.certifiedSelectorP
  rw [hEval]
  simp only [TrialC.fcast_nat]
  change (if hit .coop = 0 then
      if hit .defect = 0 then Installed.aid b!"E" else Action.defect.id
      else if hit .defect = 0 then Action.coop.id else
        (SelectorLanguage.winnerActionP (SelectorLanguage.ruleTrialP gs)).eval
          ![RankProg.wordCountM k, data]) =
      Installed.aid ((language gs).select x k)
  have hn (a : Action) (h : (language gs).jointHit x k a = false) : hit a = 0 := by
    by_contra hb
    have := (jointHit_iff x k a).mp hb
    simp [h] at this
  cases hc : (language gs).jointHit x k .coop <;> cases hd : (language gs).jointHit x k .defect
  · simp only [Language.select, hc, hd, hn .coop hc, hn .defect hd, ↓reduceIte]
  · have hD : hit .defect ≠ 0 := (jointHit_iff x k .defect).mpr hd
    simp only [Language.select, hc, hd, hn .coop hc, hD, ↓reduceIte, Action.id]
  · have hC : hit .coop ≠ 0 := (jointHit_iff x k .coop).mpr hc
    simp only [Language.select, hc, hd, hn .defect hd, hC, ↓reduceIte, Action.id]
  · exact (joint_no_double hP x k hc hd).elim

private theorem selector_action_in_menu {gs : List Formula} (hP : GraphProvider gs)
    (x : Frame) (k : ℕ) :
    let a := Installed.aid ((language gs).select x k)
    0 < a ∧ a < 4 := by
  cases hc : (language gs).jointHit x k .coop <;> cases hd : (language gs).jointHit x k .defect
  · simp only [Language.select, hc, hd]; decide
  · simp only [Language.select, hc, hd]; decide
  · simp only [Language.select, hc, hd]; decide
  · exact (joint_no_double hP x k hc hd).elim

private theorem selector_holds {gs : List Formula} (hP : GraphProvider gs) (t : Bytes) (k : ℕ) :
    let x := (source k, t)
    (retFormula gs).Holds (envM [wordnum x.1, wordnum t,
      Installed.aid ((language gs).select x k)]) := by
  let x := (source k, t)
  let a := Installed.aid ((language gs).select x k)
  have hs : sourceM (k : ℕ) = wordnum (source k) := by
    simpa only [TrialC.fcast_nat] using (sourceM_cast (M := ℕ) k)
  have ht := TrialC.isWord_nat_iff.mpr ⟨t, rfl⟩
  apply (holds_iff_model hP (wordnum x.1) (wordnum t) a).mpr
  have hEval := selectorP_nat hP x k
  have hp := return_of_selector_action (M := ℕ) hP k (wordnum t) ht a
    (selector_action_in_menu hP x k)
  simpa only [hs, TrialC.fcast_nat] using hp (by simpa only [hs, TrialC.fcast_nat] using hEval)

/-- The selector and ordinary branches interpret one fixed-point code in the standard model. -/
@[headline] theorem returnSpec {gs : List Formula} (hP : GraphProvider gs) :
    (language gs).ReturnSpec := by
  let L := language gs
  refine ⟨retFormula_scope gs, ?_⟩
  intro x a
  change (retFormula gs).Holds (envM [wordnum x.1, wordnum x.2, a]) ↔ L.Returns x a
  cases hRead : readBudget x.1 with
  | none =>
    let data := RunProg.rawRunData (Verifier.verifier false gs) gs menu
      (wordnum (retFormula gs).encode) (wordnum x.1) (wordnum x.2)
    have hOrd : readBudgetP.eval ![wordnum x.1] = 0 := by
      rw [readBudgetP_nat, hRead]; rfl
    have hTrace (n : ℕ) : (traceP gs).eval ![data, n, a] =
        (RunProg.trCP .closed).eval ![data, n, a] := ordinary_trace_nat gs _ _ n a hOrd
    have hStep : L.step x = Interpreter.step L.installation menu x := by
      funext c
      cases c <;> simp [Language.step, hRead]
    have hData : returnDataM (Verifier.verifier false gs) gs menu
        (wordnum (retFormula gs).encode) (wordnum x.1) (wordnum x.2) = data := by
      simp only [returnDataM, data, RunProg.rawRunData, ElabProg.checkData, TrialC.fcast_nat]
    rw [holds_retFormula, hData]
    simp only [hTrace, Language.Returns, hStep]
    have hBase (n : ℕ) := RunProg.trCP_nat .closed menu x (Verifier.verifier false gs)
      (retFormula gs) gs (retFormula_noParam gs) n a
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨ha, hm, h⟩ := (hBase n).mp hn
      exact ⟨ha, hm, n, h⟩
    · rintro ⟨ha, hm, n, hn⟩
      exact ⟨n, (hBase n).mpr ⟨ha, hm, hn⟩⟩
  | some k =>
    have hx : x.1 = source k := by
      unfold readBudget at hRead
      cases hp : stripPrefix b!"SELECT(" x.1 with
      | none => simp [hp] at hRead
      | some rest =>
        simp only [hp, Option.bind_eq_bind, Option.bind_some] at hRead
        cases hk : readCanonical (rest.take (rest.length - 1)) with
        | none => simp [hk] at hRead
        | some j =>
          by_cases hj : x.1 = source j
          · have he : j = k := by simpa [hk, hj] using hRead
            exact he ▸ hj
          · simp [hk, hj] at hRead
    rcases x with ⟨s, t⟩
    change s = source k at hx
    subst s
    let x : Frame := (source k, t)
    let b := Installed.aid (L.select x k)
    obtain ⟨hb₁, hb₂⟩ := selector_action_in_menu hP x k
    have hReturn : L.Returns x b := ⟨hb₁, Nat.lt_succ_iff.mp hb₂, 1, by
      simpa only [Function.iterate_one] using L.step_selector k t⟩
    have hHolds : (retFormula gs).Holds (envM [wordnum x.1, wordnum x.2, b]) :=
      selector_holds hP t k
    constructor
    · intro h
      have hEq := ret_functional_model hP
        (ρ := envM [wordnum x.1, wordnum x.2, a]) (σ := envM [wordnum x.1, wordnum x.2, b]) rfl rfl
        ((holds_iff_model hP _ _ a).mp h) ((holds_iff_model hP _ _ b).mp hHolds)
      have hab : a = b := hEq
      simpa only [hab] using hReturn
    · intro h
      have hab := Language.returns_unique h hReturn
      simpa only [hab] using hHolds

end CDEBot.Arith.SelectorReturn
