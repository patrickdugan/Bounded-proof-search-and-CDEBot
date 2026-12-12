import CDEBot.Arith.BoundedSearch
import CDEBot.Arith.GoodModel
import CDEBot.Arith.GoalProg
import CDEBot.Arith.RuleFields
import CDEBot.Arith.SelectorGuard
import CDEBot.Arith.VerifierModel
import CDEBot.Lob.HalfBudget
import CDEBot.Statements.Guest.Selector
import Mathlib.Tactic.FinCases

/-!
# Arithmetic sentences for certified responses

The target graph takes the return-formula code as an input. The same graph can be used by a
selector transition before the return fixed point is installed, and by the rules after it is
installed.
-/

namespace CDEBot.Arith.SelectorLanguage

-- Keep only one elaboration of the installed checker and formula graphs in memory.
set_option Elab.async false

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface CDEBot.Interpreter CDEBot.Guest.Selector
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open InstProg (wordC ifEq ifEq₂)

/-- The code of the selector's individual goal, given `(r, u, v, a)`. -/
def targetP : Fn 4 :=
  .call₃ GoalProg.queryXP (.var 0) (.pr (.var 1) (.var 2)) (.var 3)

theorem targetP_nat (r : Formula) (hr : r.noParam = true) (x : Frame) (a : ℕ) :
    targetP.eval ![wordnum r.encode, wordnum x.1, wordnum x.2, a] =
      wordnum (queryX r x a).encode := by
  simpa [targetP] using GoalProg.queryXP_nat r hr x a

/-- Interpret a successful rule trial's value as an action identifier. If every trial in
the supplied prefix fails, return cooperation. -/
def winnerActionP (trial : Fn 2) : Fn 2 :=
  let rank := Fn.call₂ (BoundedSearch.firstRankP trial) (.var 0) (.var 1)
  .ite rank (.call₂ trial (rank.sub .one) (.var 1)) (.num Action.coop.id)

/-- The arithmetic selector once its rule trial is supplied. The inputs are the budget,
return-formula code and `⟪verifier,⟪own,partner⟫⟫`. A rule trial reads a
rank and these four values packed in order, returning zero for an inapplicable word. -/
noncomputable def selectorP (gs : ℕ) (ruleTrial : Fn 2) : Fn 3 :=
  let k : Fn 3 := .var 0
  let r : Fn 3 := .var 1
  let data : Fn 3 := .var 2
  let v := data.fst
  let x := data.snd
  let joint (a : Action) := Fn.call₃ (BoundedSearch.scanP gs) k v
    (.call₃ GoalProg.queryJP r x (.num a.id))
  let rules := Fn.call₂ (winnerActionP ruleTrial) (.call₁ RankProg.countP k)
    (.pr k (.pr r (.pr v x)))
  .ite (joint .coop) (.ite (joint .defect) rules (.num Action.coop.id))
    (.ite (joint .defect) (.num Action.defect.id) (.num (Installed.aid b!"E")))

/-- The rule scan returns the action of its first applicable rank, or cooperation on exhaustion. -/
theorem winnerActionP_model {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (trial : Fn 2) (count data : M) :
    let out := (winnerActionP trial).eval ![count, data]
    (¬ ∃ j < count, trial.eval ![j, data] ≠ 0) ∧ out = (Action.coop.id : M) ∨
      ∃ j < count, trial.eval ![j, data] ≠ 0 ∧
        (∀ i < j, trial.eval ![i, data] = 0) ∧ out = trial.eval ![j, data] := by
  let rank := BoundedSearch.firstRankM trial count data
  by_cases h : rank = 0
  · refine Or.inl ⟨fun hm => (BoundedSearch.firstRankP_hit trial data count).mpr hm h, ?_⟩
    change (BoundedSearch.firstRankP trial).eval ![count, data] = 0 at h
    simp [winnerActionP, h]
  · obtain ⟨b, hb, hTrial⟩ := (BoundedSearch.firstRankP_hit trial data count).mp h
    obtain ⟨j, hj, hRank, hActive, hPrev⟩ :=
      BoundedSearch.firstRankM_first trial data count b hb hTrial
    refine Or.inr ⟨j, hj.trans_lt hb, hActive, hPrev, ?_⟩
    change (BoundedSearch.firstRankP trial).eval ![count, data] = j + 1 at hRank
    simp [winnerActionP, hRank,
      ne_of_gt (lt_of_lt_of_le one_pos (le_add_self : (1 : M) ≤ j + 1))]

/-- The four branches of the arithmetic selector, over any arithmetic model. -/
theorem selectorP_model {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (gs : ℕ) (trial : Fn 2) (k r v u t : M) :
    let x := pair u t
    let hit (a : Action) := (BoundedSearch.scanP gs).eval
      ![k, v, GoalProg.queryJP.eval ![r, x, (a.id : M)]]
    (selectorP gs trial).eval ![k, r, pair v x] =
      if hit .coop = 0 then
        if hit .defect = 0 then (Installed.aid b!"E" : M) else (Action.defect.id : M)
      else if hit .defect = 0 then (Action.coop.id : M) else
        (winnerActionP trial).eval ![RankProg.wordCountM k, pair k (pair r (pair v x))] := by
  simp only [selectorP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_pr, Fn.eval_num, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    pi₁_pair, pi₂_pair, RankProg.wordCountM]

/-- All possible winners belong to the standard prefix through the supplied applicable
rule. The caller can discharge `hAction` by proving each fixed rule's response and then
using determinism. -/
theorem winnerActionP_of_prefix {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (trial : Fn 2) (data count a : M) (bound : ℕ) (hb : (bound : M) < count)
    (h : trial.eval ![(bound : M), data] ≠ 0)
    (hAction : ∀ j : ℕ, j ≤ bound → trial.eval ![(j : M), data] ≠ 0 →
      trial.eval ![(j : M), data] = a) : (winnerActionP trial).eval ![count, data] = a := by
  obtain ⟨j, hj, hr, ht⟩ := BoundedSearch.firstRankM_through_nat trial data count bound hb h
  have hpos : (j : M) + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  change (BoundedSearch.firstRankP trial).eval ![count, data] = (j : M) + 1 at hr
  simp [winnerActionP, hr, hpos, hAction j hj ht]

/-- A fixed rank from a standard search prefix still prints its original word at
any model budget large enough to include that prefix. -/
theorem fixed_rank_in_model {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (n j : ℕ) (hj : j < RankProg.wordCountM n) (k : M) (hk : (n : M) ≤ k) :
    (j : M) < RankProg.wordCountM k ∧
      RankProg.rankwordP.eval ![k, (j : M)] = (RankProg.rankwordP.eval ![n, j] : ℕ) := by
  have hCount (d : ℕ) : RankProg.wordCountM (d : M) =
      (RankProg.wordCountM d : ℕ) := (InstProg.eval_cast₁ RankProg.countP d).symm
  have hPower (d : ℕ) : RankProg.powerM (d : M) =
      (RankProg.powerM d : ℕ) := (InstProg.eval_cast₁ RankProg.pow100P d).symm
  have hj' : (j : M) < RankProg.wordCountM (n : M) := by
    rw [hCount]
    exact Nat.cast_lt.mpr hj
  have hBound : (j : M) < RankProg.wordCountM k := by
    exact hj'.trans_le (RankProg.wordCountM_mono hk)
  refine ⟨hBound, ?_⟩
  obtain ⟨d, v, hd, hv, rfl⟩ := RankProg.rankClass hj
  have hdNat : d + 1 ≤ n := (TrialC.fle_nat _ _).mp hd
  have hdModel : ((d + 1 : ℕ) : M) ≤ (n : M) := Nat.cast_le.mpr hdNat
  have hD : (d : M) + 1 ≤ k := by
    simpa only [Nat.cast_add, Nat.cast_one] using hdModel.trans hk
  have hV : (v : M) < RankProg.powerM ((d : M) + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, hPower]
    exact Nat.cast_lt.mpr hv
  have hDigits := InstProg.eval_cast₂ (V := M) RankProg.rankDigitsP (d + 1) v
  rw [Nat.cast_add, ← hCount, RankProg.rankwordP_at_class hD hV,
    RankProg.rankwordP_at_class hd hv, Nat.cast_add, Nat.cast_one]
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (· + (1 : M)) hDigits.symm

/-- A source code has a nonzero result under the sentinel-word test. -/
def sourcePredicate : Formula :=
  .ex (.and ((graphOf InstProg.wordTestP.graph).many [.var 1, .var 0]) (.lt .zero (.var 0)))

private def ruleEndFromP (vf src graph : Formula) (a : Action) : Fn 2 :=
  let target := graph.many [.var 5, .var 3, .var 2, Term.num a.id, .var 0]
  let r : Fn 2 := .var 0
  let guard : Fn 2 := .var 1
  let rNumeral := Fn.call₁ InstProg.numcodeP r
  let target := Fn.call₃ SubstProg.fsubstP (wordC target.encode) (.num 5) (.pr rNumeral .zero)
  let response := Fn.call₃ SubstProg.fsubstP r (.num 2)
    (.pr (.call₁ InstProg.numcodeP (.num a.id)) .zero)
  let bound : Formula := .lt (.len (.var 1)) (.succ (.var 4))
  let hit := [wordC [55, 55, 52], wordC bound.encode, wordC [52], target,
    wordC (vf.many [.var 1, .var 0]).encode]
  ([wordC [54, 54, 54, 51, 52], wordC (src.many [.var 1]).encode, wordC [52],
    wordC (src.many [.var 0]).encode, wordC [52], guard] ++ hit ++ [response]).foldr
      Fn.cat (wordC [])

/-- Print the end required for a rule. Its inputs are the return-formula code and the
guard code. The target graph has a spare free slot for the numeral of the return code. -/
noncomputable def ruleEndP (gs : List Formula) (a : Action) : Fn 2 :=
  ruleEndFromP (Verifier.verifier false gs) sourcePredicate (graphOf targetP.graph) a

private def ruleTrialWithP (endP : Action → Fn 2) (checkP scanP : Fn 3) : Fn 2 :=
  let d : Fn 2 := .var 1
  let k := d.fst
  let r := d.snd.fst
  let v := d.snd.snd.fst
  let x := d.snd.snd.snd
  let wordOpt := Fn.call₂ RankProg.rankwordP k (.var 0)
  let fieldsOpt := Fn.call₁ ruleFieldsP (wordOpt.sub .one)
  let fields := fieldsOpt.sub .one
  let action := fields.fst
  let guard := fields.snd.fst
  let proof := fields.snd.snd
  let interpretation := Fn.call₂ SelectorGuard.testP guard (.pr x.snd (.pr x.fst k))
  let check (a : Action) :=
    let goal := Fn.call₂ (endP a) r guard
    let accepted := Fn.call₃ checkP v proof goal
    let individual := Fn.call₃ GoalProg.queryXP r x (.num a.id)
    let hit := Fn.call₃ scanP k v individual
    ifEq accepted 1 (.ite hit (.num a.id) .zero) .zero
  let checked := ifEq action Action.coop.id (check .coop) (ifEq action Action.defect.id (check .defect) .zero)
  .ite wordOpt (.ite fieldsOpt (.ite interpretation checked .zero) .zero) .zero

/-- Test one rule word and return the claimed action identifier on acceptance. -/
noncomputable def ruleTrialP (gs : List Formula) : Fn 2 :=
  ruleTrialWithP (ruleEndP gs) (CertProg.checkCP false (TrProg.gsCode gs))
    (BoundedSearch.scanP (TrProg.gsCode gs))

private theorem ruleTrialWithP_model {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (endP : Action → Fn 2) (checkP scanP : Fn 3) (j k r vf u v : M) :
    let w := RankProg.rankwordP.eval ![k, j]
    let fields := ruleFieldsP.eval ![w - 1]
    let a := π₁ (fields - 1)
    let g := π₁ (π₂ (fields - 1))
    let p := π₂ (π₂ (fields - 1))
    let guard := SelectorGuard.testP.eval ![g, pair v (pair u k)]
    let test (a : Action) :=
      if checkP.eval ![vf, p, (endP a).eval ![r, g]] = 1 then
        if scanP.eval ![k, vf, GoalProg.queryXP.eval ![r, pair u v, (a.id : M)]] = 0 then 0
        else (a.id : M)
      else 0
    (ruleTrialWithP endP checkP scanP).eval ![j, pair k (pair r (pair vf (pair u v)))] =
      if w = 0 then 0 else if fields = 0 then 0 else if guard = 0 then 0
      else if a = (Action.coop.id : M) then test .coop
      else if a = (Action.defect.id : M) then test .defect else 0 := by
  simp only [ruleTrialWithP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_call₃,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_pr, Fn.eval_sub, Fn.eval_num, Fn.eval_one, Fn.eval_zero,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, pi₁_pair, pi₂_pair,
    InstProg.eval_ifEq, Nat.cast_one]

/-- A literal candidate with malformed lexical fields fails at every model budget. -/
theorem ruleTrialP_invalid_fields {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (gs : List Formula) (j k r vf u v : M) (w : Bytes) (hFields : Rule.fields w = none)
    (hWord : RankProg.rankwordP.eval ![k, j] = (wordnum w : M) + 1) :
    (ruleTrialP gs).eval ![j, pair k (pair r (pair vf (pair u v)))] = 0 := by
  have hn : (wordnum w : M) + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hLex : ruleFieldsP.eval ![(wordnum w : M)] = 0 := by
    rw [ruleFieldsP_model, hFields, ruleFieldsCode, Nat.cast_zero]
  simp only [ruleTrialP, ruleTrialWithP_model, hWord, hn, add_tsub_cancel_right, hLex, ↓reduceIte]

/-- For a fixed word with complete fields, the remaining tests are guard truth, the exact
rule certificate, and an individual hit. -/
theorem ruleTrialP_fields {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (gs : List Formula) (j k r vf u v : M) (w g p : Bytes) (a : Action)
    (hFields : Rule.fields w = some (a, g, p))
    (hWord : RankProg.rankwordP.eval ![k, j] = (wordnum w : M) + 1) :
    let guard := SelectorGuard.testP.eval ![(wordnum g : M), pair v (pair u k)]
    let accepted := (CertProg.checkCP false (TrProg.gsCode gs)).eval
      ![vf, (wordnum p : M), (ruleEndP gs a).eval ![r, (wordnum g : M)]]
    let hit := (BoundedSearch.scanP (TrProg.gsCode gs)).eval
      ![k, vf, GoalProg.queryXP.eval ![r, pair u v, (a.id : M)]]
    (ruleTrialP gs).eval ![j, pair k (pair r (pair vf (pair u v)))] =
      if guard = 0 then 0 else if accepted = 1 then if hit = 0 then 0 else (a.id : M) else 0 := by
  have hn (x : M) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hLex : ruleFieldsP.eval ![(wordnum w : M)] =
      pair (a.id : M) (pair (wordnum g : M) (wordnum p : M)) + 1 := by
    rw [ruleFieldsP_model, hFields, ruleFieldsCode, Nat.cast_add, Nat.cast_one,
      pair_model_cast, pair_model_cast]
  have hne : (Action.defect.id : M) ≠ (Action.coop.id : M) :=
    fun h => (by decide : Action.defect.id ≠ Action.coop.id) (Nat.cast_inj.mp h)
  cases a <;> simp only [ruleTrialP, ruleTrialWithP_model, hWord, hn, add_tsub_cancel_right,
    hLex, pi₁_pair, pi₂_pair, hne, ↓reduceIte]

/-- The selector's bounded arithmetic computation, including the certified rule scan. -/
noncomputable def certifiedSelectorP (gs : List Formula) : Fn 3 :=
  selectorP (TrProg.gsCode gs) (ruleTrialP gs)

private theorem subst_response_eq (r : Formula) (hr : r.scope ≤ 3) (a : Action) :
    r.subst 2 (Term.num a.id) 0 = r.many [.var 0, .var 1, Term.num a.id] := by
  unfold Formula.subst Formula.many
  refine Lob.Formula.bind_congr r 0 (fun m i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  by_cases h : i < m
  · simp [Formula.substVar, Formula.manyVar, h]
  · have hi' : i = m ∨ i = m + 1 ∨ i = m + 2 := by omega
    rcases hi' with hi' | hi' | hi' <;> subst i <;>
      simp [Formula.substVar, Formula.manyVar, Term.shift, Term.bind, h,
        show m + 1 - m = 1 by omega, show m + 2 - m = 2 by omega,
        Nat.add_comm 1 m]

private theorem subst_target_slots (g : Formula) (hg : g.scope ≤ 5) (code id : ℕ) :
    (g.many [.var 5, .var 3, .var 2, Term.num id, .var 0]).subst 5 (Term.num code) 0 =
      g.many [.num code, .var 3, .var 2, .num id, .var 0] := by
  unfold Formula.subst
  refine Lob.many_bind_eq (vf := g) (args := [.var 5, .var 3, .var 2, Term.num id, .var 0])
    (args' := [.num code, .var 3, .var 2, .num id, .var 0]) (n' := 0)
    (by simpa only [List.length_cons, List.length_nil] using hg) rfl ?_ ?_
  · intro m i hi
    simp [Formula.substVar, hi]
  · intro m i hi
    have hVar (j : ℕ) (hj : j ≠ 5) :
        ((Term.var j).shift m 0).bind (Formula.substVar 5 (Term.num code) 0 m)
          .param = (Term.var j).shift m 0 := by
      simp [Term.shift, Term.bind, Formula.substVar, show ¬j + m < m by omega,
        show j + m ≠ m + 5 by omega]
    have hIndex : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi; omega
    rcases hIndex with rfl | rfl | rfl | rfl | rfl
    · simp [Term.shift, Term.bind, Formula.substVar, Abstract.bind_num,
        show ¬5 + m < m by omega, show 5 + m = m + 5 by omega]
    · exact hVar 3 (by decide)
    · exact hVar 2 (by decide)
    · simp [Abstract.bind_num]
    · exact hVar 0 (by decide)

/-- Install the rule language over the closed verifier and the chosen return formula. -/
noncomputable def language (gs : List Formula) (r : Formula) : Guest.Selector.Language where
  verifier := Verifier.verifier false gs
  registry := gs
  ret := r
  sourceCode := sourcePredicate
  targetGraph := graphOf targetP.graph

private theorem ruleEndFromP_nat (L : Guest.Selector.Language) (hr : L.ret.scope ≤ 3)
    (hg : L.targetGraph.scope ≤ 5) (q : Rule) :
    (ruleEndFromP L.verifier L.sourceCode L.targetGraph q.action).eval
      ![wordnum L.ret.encode, wordnum q.guard.encode] = wordnum (L.ruleEnd q).encode := by
  simp [ruleEndFromP, InstProg.eval_wordC_nat, InstProg.eval_num_nat, InstProg.numcodeP_nat,
    SubstProg.fsubstP_nat, subst_response_eq L.ret hr, subst_target_slots L.targetGraph hg,
    wcat_nat, InstProg.catCode_wordnum, Guest.Selector.Language.ruleEnd,
    Guest.Selector.Language.individualHit,
    Formula.encode, List.append_assoc]

/-- The numeric rule printer produces the exact surface sentence checked by the selector. -/
theorem ruleEndP_nat (gs : List Formula) (r : Formula) (hr : r.scope ≤ 3) (q : Rule) :
    (ruleEndP gs q.action).eval ![wordnum r.encode, wordnum q.guard.encode] =
      wordnum ((language gs r).ruleEnd q).encode :=
  ruleEndFromP_nat (language gs r) hr (graphOf_props targetP.graph).2.2 q

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The source predicate recognizes exactly the sentinel word codes in a model. -/
theorem sat_sourcePredicate_iff (o : Ops M) (ρ : ℕ → M) :
    sat o ρ sourcePredicate ↔ TrialC.IsWord (ρ 0) := by
  have hGraph (y : M) : sat o (cons y ρ)
      ((graphOf InstProg.wordTestP.graph).many [.var 1, .var 0]) ↔
        y = InstProg.wordTestP.eval ![ρ 0] := by
    rw [sat_many_env _ _ _ _ (graphOf_props InstProg.wordTestP.graph).2.2]
    change sat o (envM ([ρ 0] ++ [y])) (graphOf InstProg.wordTestP.graph) ↔ _
    rw [sat_graphOf_env _ _ _ rfl, Fn.graph_iff]
    rfl
  change (∃ y, sat o (cons y ρ)
    ((graphOf InstProg.wordTestP.graph).many [.var 1, .var 0]) ∧ 0 < y) ↔ _
  simp only [hGraph, exists_eq_left, GoodProg.wordTestP_model]
  by_cases h : TrialC.IsWord (ρ 0)
  · have hPos : 0 < ρ 0 := lt_of_lt_of_le one_pos (TrialC.one_le_of_isWord h)
    simp [h, hPos]
  · simp [h]

private theorem sat_four_input_graph (o : Ops M) (f : Fn 4) (a b c d e : M) :
    sat o (envM [a, b, c, d, e]) (graphOf f.graph) ↔ e = f.eval ![a, b, c, d] := by
  let inputs : List M := [a, b, c, d]
  change sat o (envM (inputs ++ [e])) (graphOf f.graph) ↔ _
  rw [sat_graphOf_env _ _ inputs rfl e, Fn.graph_iff]
  have hInputs : (fun i : Fin 4 => inputs.getD i 0) = ![a, b, c, d] := by
    funext i
    fin_cases i <;> rfl
  change (e = f.eval (fun i : Fin 4 => inputs.getD i 0)) ↔ e = f.eval ![a, b, c, d]
  exact iff_of_eq (congrArg (fun x : Fin 4 → M => e = f.eval x) hInputs)

private theorem exists_target_iff {A : Type} {L T P : A → A → Prop}
    {B : A → Prop} {C : A → A → Prop} {t : A}
    (hL : ∀ w e, L w e ↔ B w) (hT : ∀ w e, T w e ↔ e = t)
    (hP : ∀ w e, P w e ↔ C w e) :
    (∃ w e, L w e ∧ T w e ∧ P w e) ↔ ∃ w, B w ∧ C w t := by
  constructor
  · rintro ⟨w, e, hw, ht, hc⟩
    have he := (hT w e).mp ht
    subst e
    exact ⟨w, (hL w t).mp hw, (hP w t).mp hc⟩
  · rintro ⟨w, hw, hc⟩
    exact ⟨w, t, (hL w t).mpr hw, (hT w t).mpr rfl, (hP w t).mpr hc⟩

private theorem response_box_model (o : Ops M) (ρ : ℕ → M) (T P : Formula)
    (k t : M) (C : M → M → Prop)
    (hL : ∀ w e, sat o (cons e (cons w ρ)) (.lt (.len (.var 1)) (.succ (.var 4))) ↔
      TrialC.wlen w ≤ k)
    (hT : ∀ w e, sat o (cons e (cons w ρ)) T ↔ e = t)
    (hP : ∀ w e, sat o (cons e (cons w ρ)) P ↔ C w e) :
    sat o ρ (.ex (.ex (.and (.lt (.len (.var 1)) (.succ (.var 4))) (.and T P)))) ↔
      ∃ w, TrialC.wlen w ≤ k ∧ C w t :=
  exists_target_iff hL hT hP

/-- The response rule's individual-hit formula reads the selector's own target in PA. -/
theorem sat_individualHit_iff {gs : List Formula} (hP : GraphProvider gs)
    (hC : Verifier.ConcreteOps gs) (r : Formula) (a : Action) (k u v : M) :
    sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0)))) ((language gs r).individualHit a) ↔
      ∃ w, TrialC.wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gs)).eval
        ![(wordnum (Verifier.verifier false gs).encode : M), w,
          targetP.eval ![(wordnum r.encode : M), u, v, (a.id : M)]] = 1 := by
  let ρ := cons v (cons u (cons k (fun _ => (0 : M))))
  let goal := targetP.eval ![(wordnum r.encode : M), u, v, (a.id : M)]
  let vf := Verifier.verifier false gs
  let checked (w e : M) :=
    (CertProg.checkCP false (TrProg.gsCode gs)).eval ![(wordnum vf.encode : M), w, e] = 1
  let T := (graphOf targetP.graph).many [Term.num (wordnum r.encode), .var 3, .var 2,
    Term.num a.id, .var 0]
  let P := vf.many [.var 1, .var 0]
  have hTarget (w e : M) : sat (provOps M gs) (cons e (cons w ρ)) T ↔ e = goal := by
    dsimp only [T]
    rw [sat_many_env _ _ _ _ (graphOf_props targetP.graph).2.2]
    simp only [List.map_cons, List.map_nil, tval, tval_num, cons_succ, cons_zero, ρ]
    exact sat_four_input_graph _ targetP (wordnum r.encode : M) u v (a.id : M) e
  have hCheck (w e : M) : sat (provOps M gs) (cons e (cons w ρ)) P ↔ checked w e := by
    dsimp only [P]
    rw [sat_many_env _ _ _ _ (Verifier.verifier_scope false gs)]
    change sat (provOps M gs) (envM [w, e]) vf ↔ _
    exact Verifier.sat_verifier_iff hP false (envM [w, e])
  have hLength (w e : M) :
      sat (provOps M gs) (cons e (cons w ρ)) (.lt (.len (.var 1)) (.succ (.var 4))) ↔
        TrialC.wlen w ≤ k := by
    change (provOps M gs).len w < k + 1 ↔ _
    rw [Verifier.provOps_len hP hC w, lt_succ_iff_le]
  change sat (provOps M gs) ρ (.ex (.ex (.and (.lt (.len (.var 1)) (.succ (.var 4))) (.and T P)))) ↔
    ∃ w, TrialC.wlen w ≤ k ∧ checked w goal
  exact response_box_model _ ρ T P k goal checked hLength hTarget hCheck

end Model

private theorem decode_of_valid {gs : List Formula} {r : Formula} {q : Rule}
    (h : (language gs r).valid q = true) :
    decode q.proof (Verifier.verifier false gs) gs false = some ((language gs r).ruleEnd q) := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

/-- Erase the certificate of a fixed valid rule to a PA proof of its response sentence. -/
theorem valid_paThm {gs : List Formula} (hP : GraphProvider gs) {r : Formula} {q : Rule}
    (h : (language gs r).valid q = true) : paThm (tr gs ((language gs r).ruleEnd q)) :=
  Verifier.decode_paThm hP (decode_of_valid h)

/-- An applicable fixed rule entails the opponent's response in every model of PA. Here
`ρ = (v,u,x,0,…)` is the assignment after opening the rule's three universal binders. -/
theorem valid_response_model {gs : List Formula} (hP : GraphProvider gs) {r : Formula}
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {q : Rule}
    (h : (language gs r).valid q = true) (k u v : M)
    (hu : sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
      (sourcePredicate.many [.var 1]))
    (hv : sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
      (sourcePredicate.many [.var 0]))
    (hg : sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0)))) q.guard)
    (ha : sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
      ((language gs r).individualHit q.action)) :
    sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
      (r.many [.var 0, .var 1, Term.num q.action.id]) := by
  have hd := Abstract.cert_of_decode (decode_of_valid h)
  let vf := Verifier.verifier false gs
  have hs : Verifier.VerifierSat M gs vf :=
    ⟨InstProg.fNoParam_of_noParam (Verifier.verifier_noParam false gs),
      Verifier.verifier_scope false gs, Verifier.sat_verifier hP false⟩
  have ht := Verifier.certM_true hP hs _ _ _ _ hd
  change ∀ (k u v : M),
      sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
        (sourcePredicate.many [.var 1]) ∧
        sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
          (sourcePredicate.many [.var 0]) ∧
        sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0)))) q.guard ∧
        sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
          ((language gs r).individualHit q.action) →
      sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
        (r.many [.var 0, .var 1, Term.num q.action.id]) at ht
  exact ht k u v ⟨hu, hv, hg, ha⟩

/-- Apply a valid rule to model source codes and an explicit certificate of the selector's
individual goal. The resulting return has the source codes in the opponent's order. -/
theorem response_of_model_check {gs : List Formula} (hP : GraphProvider gs)
    (hC : Verifier.ConcreteOps gs) {r : Formula} (hr : r.scope ≤ 3)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {q : Rule}
    (h : (language gs r).valid q = true) (k u v w : M)
    (hu : TrialC.IsWord u) (hv : TrialC.IsWord v)
    (hg : sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0)))) q.guard)
    (hLen : TrialC.wlen w ≤ k)
    (hCheck : (CertProg.checkCP false (TrProg.gsCode gs)).eval
      ![(wordnum (Verifier.verifier false gs).encode : M), w,
        targetP.eval ![(wordnum r.encode : M), u, v, (q.action.id : M)]] = 1) :
    sat (provOps M gs) (envM [v, u, (q.action.id : M)]) r := by
  have hS : sourcePredicate.scope ≤ 1 := by
    unfold sourcePredicate
    have hG := (graphOf_props InstProg.wordTestP.graph).2.2
    have hScope : ((graphOf InstProg.wordTestP.graph).many [.var 1, .var 0]).scope ≤ 2 :=
      Formula.scope_many_le hG (by simp [Term.scope])
    simp only [Formula.scope, Term.scope, max_le_iff] at *
    omega
  have hu' : sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
      (sourcePredicate.many [.var 1]) := by
    rw [sat_many_env _ _ _ _ hS, sat_sourcePredicate_iff]
    exact hu
  have hv' : sat (provOps M gs) (cons v (cons u (cons k (fun _ => 0))))
      (sourcePredicate.many [.var 0]) := by
    rw [sat_many_env _ _ _ _ hS, sat_sourcePredicate_iff]
    exact hv
  have ha := (sat_individualHit_iff hP hC r q.action k u v).mpr ⟨w, hLen, hCheck⟩
  have response := valid_response_model hP h k u v hu' hv' hg ha
  rw [sat_many_env _ _ _ _ hr] at response
  simpa only [List.map_cons, List.map_nil, tval, tval_num, cons_zero, cons_succ] using response

end CDEBot.Arith.SelectorLanguage
