import CDEBot.Arith.SelectorExecution

/-! Finite selection for the selector installed over PA. -/

namespace CDEBot.Arith.SelectorReturn

open CDEBot.Bytes CDEBot.Claims CDEBot.Guest.Selector CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

private theorem rule_rank (q : Rule) :
    ∃ j < RankProg.wordCountM q.encode.length,
      Words.rankword q.encode.length j = some q.encode := by
  have hp : 0 < q.encode.length := by simp [Rule.encode]
  have hm := Lob.mem_searchWords hp q.encode_printable hp le_rfl
  simp only [Claims.searchWords, List.mem_filterMap, List.mem_range, Words.searchSize,
    hp.ne', ↓reduceIte] at hm
  rw [BoundedSearch.wordCountM_nat]
  exact hm

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem fixed_rank_word (n j : ℕ) (hj : j < RankProg.wordCountM n) (k : M)
    (hk : (n : M) ≤ k) : ∃ w : Bytes, RankProg.rankwordP.eval ![k, (j : M)] = (wordnum w : M) + 1 := by
  have hLive := RankProg.rankwordP_live (V := ℕ) hj
  obtain ⟨_, hRank⟩ := SelectorLanguage.fixed_rank_in_model n j hj k hk
  rw [RankProg.rankwordP_nat] at hLive hRank
  cases hWord : Words.rankword n j with
  | none => exact (hLive (by simp [hWord, WireProg.optB])).elim
  | some w => exact ⟨w, by simpa only [hWord, WireProg.optB, Nat.cast_add, Nat.cast_one] using hRank⟩

/-- A fixed valid rule supplies the selector's action at every model budget where it fits,
its guard holds, and its two required searches hit. -/
@[headline] theorem finite_selection_model (q : Rule) (hValid : (language gsC).valid q = true)
    (k v : M) (hv : TrialC.IsWord v) (hk : (q.encode.length : M) ≤ k)
    (hJoint : (BoundedSearch.scanP (TrProg.gsCode gsC)).eval
      ![k, (wordnum (Verifier.verifier false gsC).encode : M),
        GoalProg.queryJP.eval ![(wordnum (retFormula gsC).encode : M), pair (sourceM k) v,
          (q.action.id : M)]] ≠ 0)
    (hGuard : sat (provOps M gsC) (cons v (cons (sourceM k) (cons k (fun _ => 0)))) q.guard)
    (hIndividual : sat (provOps M gsC) (cons v (cons (sourceM k) (cons k (fun _ => 0))))
      ((language gsC).individualHit q.action)) :
    sat (provOps M gsC) (envM [sourceM k, v, (q.action.id : M)]) (retFormula gsC) := by
  let u := sourceM k
  let vf := (wordnum (Verifier.verifier false gsC).encode : M)
  let r := (wordnum (retFormula gsC).encode : M)
  let data := pair k (pair r (pair vf (pair u v)))
  have hu : TrialC.IsWord u := TrialC.isWord_wcat (TrialC.isWord_cast (V := M) _).1
    (TrialC.isWord_wcat (decimal_word k).1 (TrialC.isWord_cast (V := M) _).1)
  have hShape : guardShape q.guard = true := (Bool.and_eq_true_iff.mp hValid).1
  obtain ⟨b, hb, hbWord⟩ := rule_rank q
  obtain ⟨hbModel, hbEval⟩ := SelectorLanguage.fixed_rank_in_model q.encode.length b hb k hk
  have hWord : RankProg.rankwordP.eval ![k, (b : M)] = (wordnum q.encode : M) + 1 := by
    simpa only [RankProg.rankwordP_nat, hbWord, WireProg.optB, Nat.cast_add, Nat.cast_one] using hbEval
  have hTrial := fixed_rule_trial_model gsC (retFormula gsC) (retFormula_scope gsC)
    (b : M) k u v q.encode q (Rule.fields_encode q) hWord hShape
  have hGuardTest := (SelectorGuard.testP_iff_encoded k u v q.guard.encode).mpr
    ⟨q.guard, hShape, rfl, hGuard⟩
  have hChecked := (SelectorLanguage.sat_individualHit_iff graphProvider_gsC concreteOps_gsC
    (retFormula gsC) q.action k u v).mp hIndividual
  have hRule : (SelectorLanguage.ruleTrialP gsC).eval ![(b : M), data] = (q.action.id : M) :=
    hTrial.2 (hTrial.1.mpr ⟨hGuardTest, hValid, hChecked⟩)
  apply return_of_selector_value graphProvider_gsC k v hv q.action
  apply finite_selection_of_prefix graphProvider_gsC k u v q.action b hbModel hJoint hRule
  intro j hj
  obtain ⟨w, hRank⟩ := fixed_rank_word q.encode.length j (hj.trans_lt hb) k hk
  exact fixed_trial_response graphProvider_gsC concreteOps_gsC (j : M) k u v hu hv w hRank
    (fun raw => (SelectorGuard.testP_iff_encoded k u v raw).mp)

/-- Bounded words for the literal joint target and the selector's individual target
give both returns at an applicable fixed rule. -/
theorem finite_selection_returns_of_checks (q : Rule) (hValid : (language gsC).valid q = true)
    (k v joint individual : M) (hv : TrialC.IsWord v) (hk : (q.encode.length : M) ≤ k)
    (hGuard : sat (provOps M gsC) (cons v (cons (sourceM k) (cons k (fun _ => 0)))) q.guard)
    (hjL : TrialC.wlen joint ≤ k) (hiL : TrialC.wlen individual ≤ k)
    (hJoint : (CertProg.checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (Verifier.verifier false gsC).encode : M), joint,
        GoalProg.queryJP.eval ![(wordnum (retFormula gsC).encode : M), pair (sourceM k) v,
          (q.action.id : M)]] = 1)
    (hIndividual : (CertProg.checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (Verifier.verifier false gsC).encode : M), individual,
        SelectorLanguage.targetP.eval ![(wordnum (retFormula gsC).encode : M), sourceM k, v,
          (q.action.id : M)]] = 1) :
    sat (provOps M gsC) (envM [sourceM k, v, (q.action.id : M)]) (retFormula gsC) ∧
      sat (provOps M gsC) (envM [v, sourceM k, (q.action.id : M)]) (retFormula gsC) := by
  let u := sourceM k
  let vf := (wordnum (Verifier.verifier false gsC).encode : M)
  let code := (wordnum (retFormula gsC).encode : M)
  let goal := GoalProg.queryJP.eval ![code, pair u v, (q.action.id : M)]
  have hu : TrialC.IsWord u := TrialC.isWord_wcat (TrialC.isWord_cast (V := M) _).1
    (TrialC.isWord_wcat (decimal_word k).1 (TrialC.isWord_cast (V := M) _).1)
  have hScan := (BoundedSearch.scanP_hit (TrProg.gsCode gsC) k vf goal).mpr ⟨joint, hjL, hJoint⟩
  have hHit := (SelectorLanguage.sat_individualHit_iff graphProvider_gsC concreteOps_gsC
    (retFormula gsC) q.action k u v).mpr ⟨individual, hiL, hIndividual⟩
  exact ⟨finite_selection_model q hValid k v hv hk hScan hGuard hHit,
    SelectorLanguage.response_of_model_check graphProvider_gsC concreteOps_gsC (retFormula_scope gsC)
      hValid k u v individual hu hv hGuard hiL hIndividual⟩

end Model

private def selectorSourceAt (k : Term) : Term :=
  .cat (name b!"SELECT(") (.cat (.dec k) (name b!")"))

private theorem selectorSourceAt_value {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (ρ : ℕ → M) (k : Term) :
    tval (provOps M gsC) ρ (selectorSourceAt k) = sourceM (tval (provOps M gsC) ρ k) := by
  simp only [selectorSourceAt, sourceM, tval, provOps_gsC_cat, provOps_gsC_dec]
  rw [tval_ground graphProvider_gsC _ (Lob.Term.scope_name _) (Lob.Term.noParam_name _),
    tval_ground graphProvider_gsC _ (Lob.Term.scope_name _) (Lob.Term.noParam_name _)]
  simp only [teval, Abstract.value_name]

private noncomputable def jointScanP (gs r vf : ℕ) (a : Action) : Fn 3 :=
  .call₃ (BoundedSearch.scanP gs) (.var 2) (.num vf)
    (.call₃ GoalProg.queryJP (.num r)
      (.pr (.var 1) (.var 0)) (.num a.id))

private def positiveGraph (f : Fn 3) : Formula :=
  .ex (.and ((graphOf f.graph).many [.var 1, .var 2, .var 3, .var 0])
    (.lt .zero (.var 0)))

private theorem sat_positiveGraph {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (o : Ops M) (f : Fn 3) (v u k : M) (rest : ℕ → M) :
    sat o (cons v (cons u (cons k rest))) (positiveGraph f) ↔ f.eval ![v, u, k] ≠ 0 := by
  let ρ := cons v (cons u (cons k rest))
  have hValue (z : M) : sat o (cons z ρ)
      ((graphOf f.graph).many [.var 1, .var 2, .var 3, .var 0]) ↔ z = f.eval ![v, u, k] := by
    rw [sat_many_env _ _ _ _ (graphOf_props f.graph).2.2]
    change sat o (envM ([v, u, k] ++ [z])) (graphOf f.graph) ↔ _
    rw [sat_graphOf_env _ _ _ rfl, Fn.graph_iff]
    have hInputs : (fun i : Fin 3 => [v, u, k].getD i 0) = ![v, u, k] := by
      funext i
      fin_cases i <;> rfl
    change (z = f.eval (fun i : Fin 3 => [v, u, k].getD i 0)) ↔ z = f.eval ![v, u, k]
    rw [hInputs]
  change (∃ z, sat o (cons z ρ)
    ((graphOf f.graph).many [.var 1, .var 2, .var 3, .var 0]) ∧ 0 < z) ↔ _
  simp only [hValue, exists_eq_left, pos_iff_ne_zero]

/-- A joint hit with slots `v,u,x`, using the return code installed for the selector. -/
noncomputable def jointHitFormula (a : Action) : Formula :=
  positiveGraph (jointScanP (TrProg.gsCode gsC) (wordnum (retFormula gsC).encode)
    (wordnum (Verifier.verifier false gsC).encode) a)

private theorem sat_jointScan {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (o : Ops M) (gs r vf : ℕ) (a : Action) (k u v : M) :
    sat o (cons v (cons u (cons k (fun _ => 0)))) (positiveGraph (jointScanP gs r vf a)) ↔
      (BoundedSearch.scanP gs).eval
        ![k, (vf : M), GoalProg.queryJP.eval ![(r : M), pair u v, (a.id : M)]] ≠ 0 := by
  rw [sat_positiveGraph]
  simp only [jointScanP, Fn.eval_call₃, Fn.eval_pr, Fn.eval_num, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

theorem sat_jointHitFormula {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (a : Action) (k u v : M) :
    sat (provOps M gsC) (cons v (cons u (cons k (fun _ => 0)))) (jointHitFormula a) ↔
      (BoundedSearch.scanP (TrProg.gsCode gsC)).eval
        ![k, (wordnum (Verifier.verifier false gsC).encode : M),
          GoalProg.queryJP.eval ![(wordnum (retFormula gsC).encode : M), pair u v, (a.id : M)]] ≠ 0 :=
  sat_jointScan (provOps M gsC) (TrProg.gsCode gsC) (wordnum (retFormula gsC).encode)
    (wordnum (Verifier.verifier false gsC).encode) a k u v

theorem guard_scope {g : Formula} (h : guardShape g = true) : g.scope ≤ 3 := by
  have hTerm : ∀ t : Term, guardTerm t = true → t.scope ≤ 3 := by
    intro t
    induction t <;> simp_all [guardTerm, Term.scope, Bool.and_eq_true]
  induction g <;> simp_all [guardShape, Formula.scope, Bool.and_eq_true]

private theorem positiveGraph_shape (f : Fn 3) :
    (positiveGraph f).noParam = true ∧ (positiveGraph f).scope ≤ 3 := by
  obtain ⟨_, hN, hS⟩ := graphOf_props f.graph
  have hScope : ((graphOf f.graph).many [.var 1, .var 2, .var 3, .var 0]).scope ≤ 4 :=
    Lob.Formula.scope_many_le hS (by simp [Term.scope])
  have hNoParam : ((graphOf f.graph).many [.var 1, .var 2, .var 3, .var 0]).noParam = true :=
    Lob.Formula.noParam_many hN (by simp [Term.noParam])
  refine ⟨by simp [positiveGraph, Formula.noParam, Term.noParam, hNoParam], ?_⟩
  simp only [positiveGraph, Formula.scope, Term.scope]
  omega

private theorem jointHit_shape (a : Action) :
    (jointHitFormula a).noParam = true ∧ (jointHitFormula a).scope ≤ 3 := positiveGraph_shape _

private theorem unary_positive_shape (f : Fn 1) :
    let p := Formula.ex (.and ((graphOf f.graph).many [.var 1, .var 0]) (.lt .zero (.var 0)))
    p.noParam = true ∧ p.scope ≤ 1 := by
  obtain ⟨_, hN, hS⟩ := graphOf_props f.graph
  have hScope : ((graphOf f.graph).many [.var 1, .var 0]).scope ≤ 2 :=
    Lob.Formula.scope_many_le hS (by simp [Term.scope])
  have hNoParam : ((graphOf f.graph).many [.var 1, .var 0]).noParam = true :=
    Lob.Formula.noParam_many hN (by simp [Term.noParam])
  refine ⟨by simp [Formula.noParam, Term.noParam, hNoParam], ?_⟩
  simp only [Formula.scope, Term.scope]
  omega

theorem sourcePredicate_shape : SelectorLanguage.sourcePredicate.noParam = true ∧
    SelectorLanguage.sourcePredicate.scope ≤ 1 := unary_positive_shape InstProg.wordTestP

theorem individualHit_shape_of (L : Guest.Selector.Language) (a : Action)
    (hTN : L.targetGraph.noParam = true) (hTS : L.targetGraph.scope ≤ 5)
    (hVN : L.verifier.noParam = true) (hVS : L.verifier.scope ≤ 2) :
    (L.individualHit a).noParam = true ∧ (L.individualHit a).scope ≤ 3 := by
  let vf := L.verifier
  let T := L.targetGraph
  let args := [Term.num (wordnum L.ret.encode), .var 3, .var 2, Term.num a.id, .var 0]
  have hN : (T.many args).noParam = true := Lob.Formula.noParam_many hTN (by simp [args, Term.noParam])
  have hS : (T.many args).scope ≤ 4 := Lob.Formula.scope_many_le hTS (by simp [args, Term.scope])
  have hvN : (vf.many [.var 1, .var 0]).noParam = true :=
    Lob.Formula.noParam_many hVN (by simp [Term.noParam])
  have hvS : (vf.many [.var 1, .var 0]).scope ≤ 2 :=
    Lob.Formula.scope_many_le hVS (by simp [Term.scope])
  change (Formula.ex (Formula.ex (.and (.lt (.len (.var 1)) (.succ (.var 4)))
    (.and (T.many args) (vf.many [.var 1, .var 0]))))).noParam = true ∧ _
  refine ⟨by simp [Formula.noParam, Term.noParam, hN, hvN], ?_⟩
  change (max 5 (max (T.many args).scope (vf.many [.var 1, .var 0]).scope)) - 1 - 1 ≤ 3
  omega

theorem individualHit_shape (a : Action) :
    ((language gsC).individualHit a).noParam = true ∧ ((language gsC).individualHit a).scope ≤ 3 :=
  individualHit_shape_of (language gsC) a (graphOf_props SelectorLanguage.targetP.graph).2.1
    (graphOf_props SelectorLanguage.targetP.graph).2.2 (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC)

private def selectionImp (source : Term) (len a : ℕ)
    (word joint guard individual ret : Formula) : Formula :=
  .imp (.and (.eq (.var 1) source)
    (.and word (.and (.lt (Term.num len) (.succ (.var 2)))
      (.and joint (.and guard individual)))))
    (ret.many [.var 1, .var 0, Term.num a])

private theorem sat_selectionImp {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (o : Ops M) (source : Term) (len a : ℕ) (word joint guard individual ret : Formula)
    (hRet : ret.scope ≤ 3) (k u v : M) :
    let ρ := cons v (cons u (cons k (fun _ => 0)))
    sat o ρ (selectionImp source len a word joint guard individual ret) ↔
      (u = tval o ρ source ∧ sat o ρ word ∧ (len : M) ≤ k ∧ sat o ρ joint ∧
        sat o ρ guard ∧ sat o ρ individual → sat o (envM [u, v, (a : M)]) ret) := by
  let ρ := cons v (cons u (cons k (fun _ => (0 : M))))
  have hArgs : [Term.var 1, .var 0, Term.num a].map (tval o ρ) = [u, v, (a : M)] := by
    change [u, v, tval o ρ (Term.num a)] = _
    rw [tval_num]
  have hOut := sat_many_env o ρ [.var 1, .var 0, Term.num a] ret hRet
  rw [hArgs] at hOut
  change ((u = tval o ρ source ∧ sat o ρ word ∧ tval o ρ (Term.num len) < k + 1 ∧
    sat o ρ joint ∧ sat o ρ guard ∧ sat o ρ individual) →
      sat o ρ (ret.many [.var 1, .var 0, Term.num a])) ↔ _
  rw [tval_num, lt_succ_iff_le, hOut]

/-- The finite-selection implication in slots for the partner, selector, and budget. -/
noncomputable def finiteSelectionBody (q : Rule) : Formula :=
  selectionImp (selectorSourceAt (.var 2)) q.encode.length q.action.id
    SelectorLanguage.sourcePredicate (jointHitFormula q.action) q.guard
    ((language gsC).individualHit q.action) (retFormula gsC)

/-- The object-language form of finite selection, universally closed in the budget and frame. -/
@[headline] theorem finite_selection_pa (q : Rule) (hValid : (language gsC).valid q = true) :
    paThm (tr gsC (foralln 3 (finiteSelectionBody q))) := by
  have hGuard := (Bool.and_eq_true_iff.mp hValid).1
  obtain ⟨hJN, hJS⟩ := jointHit_shape q.action
  obtain ⟨hIN, hIS⟩ := individualHit_shape q.action
  obtain ⟨hWN, hWS⟩ := sourcePredicate_shape
  have hSN : (selectorSourceAt (.var 2)).noParam = true := by
    simp [selectorSourceAt, Term.noParam, Lob.Term.noParam_name]
  have hSS : (selectorSourceAt (.var 2)).scope = 3 := by
    simp [selectorSourceAt, Term.scope, Lob.Term.scope_name]
  let args : List Term := [.var 1, .var 0, Term.num q.action.id]
  have hRN : ((retFormula gsC).many args).noParam = true :=
    Lob.Formula.noParam_many (retFormula_noParam gsC) (by simp [args, Term.noParam])
  have hRS : ((retFormula gsC).many args).scope ≤ 3 :=
    Lob.Formula.scope_many_le (retFormula_scope gsC) (by simp [args, Term.scope])
  have hN : (finiteSelectionBody q).noParam = true := by
    simp only [finiteSelectionBody, selectionImp, Formula.noParam, Term.noParam, hSN, hJN, hIN, hWN,
      guardShape_noParam hGuard, Lob.Term.noParam_num, hRN, args, Bool.and_self]
  have hS : (finiteSelectionBody q).scope ≤ 3 := by
    have hGS := guard_scope hGuard
    unfold finiteSelectionBody selectionImp
    simp only [Formula.scope, Term.scope, Term.scope_num, hSS, max_le_iff, args] at hRS ⊢
    omega
  refine paThm_tr_of_sat graphProvider_gsC ?_ ?_ ?_
  · exact hN
  · change (finiteSelectionBody q).scope - 1 - 1 - 1 = 0
    omega
  intro M _ _ k u v
  let ρ := cons v (cons u (cons k (fun _ => (0 : M))))
  let σ := cons v (cons (sourceM k) (cons k (fun _ => (0 : M))))
  change sat (provOps M gsC) ρ (finiteSelectionBody q)
  apply (sat_selectionImp (provOps M gsC) (selectorSourceAt (.var 2)) q.encode.length q.action.id
    SelectorLanguage.sourcePredicate (jointHitFormula q.action) q.guard
    ((language gsC).individualHit q.action) (retFormula gsC) (retFormula_scope gsC) k u v).mpr
  rintro ⟨hSource, hWord, hBudget, hJoint, hGuardTrue, hIndividual⟩
  rw [selectorSourceAt_value] at hSource
  have he : u = sourceM k := hSource
  have hEnv : ρ = σ := congrArg (fun s => cons v (cons s (cons k (fun _ => 0)))) he
  have hv : TrialC.IsWord v := (SelectorLanguage.sat_sourcePredicate_iff (provOps M gsC) ρ).mp hWord
  change sat (provOps M gsC) ρ (jointHitFormula q.action) at hJoint
  change sat (provOps M gsC) ρ q.guard at hGuardTrue
  change sat (provOps M gsC) ρ ((language gsC).individualHit q.action) at hIndividual
  rw [hEnv] at hJoint hGuardTrue hIndividual
  have h := finite_selection_model q hValid k v hv hBudget
    ((sat_jointHitFormula q.action k (sourceM k) v).mp hJoint) hGuardTrue hIndividual
  exact (congrArg (fun s => envM [s, v, (q.action.id : M)]) he).symm ▸ h

end CDEBot.Arith.SelectorReturn
