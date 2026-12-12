import CDEBot.Arith.ReturnFunctional
import CDEBot.Arith.SelectorLanguage
import CDEBot.Arith.Template
import CDEBot.Arith.TextFold

/-!
# The return fixed point with the selector installed

The selector branch is a bounded computation followed by a halt. Other sources execute the
existing closed interpreter, with the same return-formula code used to build all queries.
-/

namespace CDEBot.Arith.SelectorReturn

set_option Elab.async false

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface CDEBot.Guest.Selector
open CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC wordTestP)

/-- Read `SELECT(k)` as the optional budget code `k + 1`. -/
def readBudgetP : Fn 1 :=
  let restOpt : Fn 1 := .call₂ TextProg.stripPrefixP (wordC b!"SELECT(") (.var 0)
  let rest := restOpt.sub .one
  let last := rest.len.sub .one
  let digits := Fn.call₃ WireProg.sliceP rest .zero last
  .ite restOpt (ifEq (WireProg.byteAt rest last) 41 (.call₁ DecProg.canonP digits) .zero) .zero

private noncomputable def traceWithP (selector : Fn 3) : Fn 3 :=
  let ctx : Fn 3 := .var 0
  let n : Fn 3 := .var 1
  let a : Fn 3 := .var 2
  let x := ctx.snd.snd
  let v := ctx.fst.snd.fst
  let r := ctx.snd.fst
  let k := Fn.call₁ readBudgetP x.fst
  let result := Fn.call₃ selector (k.sub .one) r (.pr v x)
  let valid := Fn.mul (.call₁ wordTestP x.snd) (Fn.mul n (Fn.mul a (ltP a (.num 4))))
  .ite k (.ite valid (ifEq₂ a result .one .zero) .zero)
    (.call₃ (RunProg.trCP .closed) ctx n a)

/-- Check a count witness in the extended interpreter (inputs run data, count, action). -/
noncomputable def traceP (gs : List Formula) : Fn 3 :=
  traceWithP (SelectorLanguage.certifiedSelectorP gs)

private def returnCheckWithP (trace : Fn 3) : Fn 8 :=
  .call₃ trace
    (.pr (.pr (.var 7) (.pr (.var 5) (.var 6))) (.pr (.var 1) (.pr (.var 2) (.var 3))))
    (.var 0) (.var 4)

/-- Present the count checker with the slots `n, r, s, t, a, v, g, m`. -/
noncomputable def returnCheckP (gs : List Formula) : Fn 8 :=
  returnCheckWithP (traceP gs)

private def traceArgsWith (v g m : ℕ) : List Term :=
  [.var 0, .var 1, .var 2, .var 3, .var 4, Term.num v, Term.num g, Term.num m, Term.num 1]

private noncomputable def traceArgs (gs : List Formula) (m : List Bytes := menu) : List Term :=
  traceArgsWith (wordnum (Verifier.verifier false gs).encode) (TrProg.gsCode gs)
    (MenuProg.wordsCode m)

/-- The extended return equation with the return-formula code still free. -/
noncomputable def retG (gs : List Formula) (m : List Bytes := menu) : Formula :=
  .and (.and (.eq (.var 1) (.var 1)) (.eq (.var 2) (.var 2)))
    (.ex ((graphOf (returnCheckP gs).graph).many (traceArgs gs m)))

private theorem retG_shape (gs : List Formula) (m : List Bytes := menu) :
    (retG gs m).noParam = true ∧ (retG gs m).scope ≤ 4 := by
  let G := graphOf (returnCheckP gs).graph
  let args := traceArgs gs m
  have hp := (graphOf_props (returnCheckP gs).graph).2.1
  have hs := (graphOf_props (returnCheckP gs).graph).2.2
  have ha : ∀ a ∈ args, a.noParam = true ∧ a.scope ≤ 5 := by
    intro a h
    simp only [args, traceArgs, traceArgsWith, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Term.noParam, Term.scope, Lob.Term.noParam_num, Term.scope_num]
  have hnp : (G.many args).noParam = true := Formula.noParam_many hp fun t ht => (ha t ht).1
  have hsc : (G.many args).scope ≤ 5 := Formula.scope_many_le
    (by simpa only [args, traceArgs, traceArgsWith, List.length_cons, List.length_nil] using hs)
    (fun t ht => (ha t ht).2)
  change (Formula.and (.and (.eq (.var 1) (.var 1)) (.eq (.var 2) (.var 2)))
    (.ex (G.many args))).noParam = true ∧
    (Formula.and (.and (.eq (.var 1) (.var 1)) (.eq (.var 2) (.var 2)))
      (.ex (G.many args))).scope ≤ 4
  simp only [Formula.noParam, Term.noParam, Bool.and_self, Bool.true_and, hnp, true_and,
    Formula.scope, Term.scope, max_le_iff]
  omega

private theorem retG_ordTerms (gs : List Formula) (m : List Bytes) : (retG gs m).ordTerms = true := by
  have hGraph := (graphOf_props (returnCheckP gs).graph).1
  have hArgs : ∀ t ∈ traceArgs gs m, t.ordinary = true := by
    intro t ht
    simp only [traceArgs, traceArgsWith, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Term.ordinary, Term.ordinary_num]
  simp only [retG, Formula.ordTerms, Term.ordinary, Bool.and_self, Bool.true_and,
    Formula.ordTerms_many hGraph hArgs]

/-- The one return formula used by the selector, its rule consequences and all search goals. -/
@[irreducible] noncomputable def retFormula (gs : List Formula) (m : List Bytes := menu) : Formula :=
  fixpt (retG gs m)

theorem retFormula_scope (gs : List Formula) (m : List Bytes := menu) : (retFormula gs m).scope ≤ 3 := by
  unfold retFormula
  exact fixpt_scope (retG_shape gs m).2

theorem retFormula_noParam (gs : List Formula) (m : List Bytes := menu) :
    (retFormula gs m).noParam = true := by
  unfold retFormula
  exact fixpt_noParam (retG_shape gs m).1

theorem retFormula_frees (gs : List Formula) (m : List Bytes := menu) :
    (retFormula gs m).frees 0 = true ∧ (retFormula gs m).frees 1 = true := by
  rw [retFormula, fixpt]
  let g := retG gs m
  generalize wordnum (diagH g).encode = h
  change (Formula.and (.and (.eq (.var 0) (.var 0)) (.eq (.var 1) (.var 1))) _).frees 0 = true ∧
    (Formula.and (.and (.eq (.var 0) (.var 0)) (.eq (.var 1) (.var 1))) _).frees 1 = true
  simp [Formula.frees, Formula.anyVar, Term.anyVar]

/-- PA proves the return equation for the selector installation. -/
@[headline] theorem ret_paThm {gs : List Formula} (hP : GraphProvider gs) :
    paThm (tr gs (foralln 3 (iff (retFormula gs)
      ((retG gs).instantiate (Term.num (wordnum (retFormula gs).encode)))))) := by
  unfold retFormula
  exact fixpt_paThm hP 3 (retG_shape gs).2 (retG_shape gs).1

/-- The closed checker and the extended return formula, shared by both players. -/
noncomputable def language (gs : List Formula) : Guest.Selector.Language :=
  SelectorLanguage.language gs (retFormula gs)

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open TrialC (IsWord dec wcat wlen byteM)

/-- The selector's source code with a budget ranging over the model. -/
noncomputable def sourceM (k : M) : M :=
  wcat (wordnum b!"SELECT(" : M) (wcat (dec k) (wordnum b!")" : M))

/-- The model source specializes to the executable selector's literal print. -/
theorem sourceM_cast (k : ℕ) : sourceM (k : M) = (wordnum (source k) : M) := by
  rw [sourceM, ← DecProg.decP_eval (V := M) (k : M),
    ← InstProg.eval_cast₁ (V := M) DecProg.decP k, DecProg.decP_eval,
    TrialC.dec_nat, TrialC.wcat_cast, TrialC.wcat_cast, source]

theorem readBudgetP_sourceM (k : M) : readBudgetP.eval ![sourceM k] = k + 1 := by
  let d := dec k
  let last := (wordnum b!")" : M)
  let tail := wcat d last
  have hD : IsWord d := (decimal_word k).1
  have hL : IsWord last := (TrialC.isWord_cast (V := M) b!")").1
  have hTail : IsWord tail := TrialC.isWord_wcat hD hL
  have hStrip : TextProg.stripPrefixP.eval ![(wordnum b!"SELECT(" : M), sourceM k] = tail + 1 :=
    TextModel.stripPrefixP_join (TrialC.isWord_cast (V := M) b!"SELECT(").1 hTail
  have hLenLast : wlen last = 1 := by simpa [last] using (TrialC.isWord_cast (V := M) b!")").2
  have hLen : wlen tail - 1 = wlen d := by
    rw [show wlen tail = wlen d + wlen last from TrialC.wlen_wcat hD hL, hLenLast,
      add_tsub_cancel_right]
  have hByte : byteM tail (wlen d) = (41 : M) := by
    have h := TrialC.byteM_wcat_right hD hL (i := (0 : M)) (by rw [hLenLast]; exact one_pos)
    rw [add_zero] at h
    rw [show byteM tail (wlen d) = byteM last 0 from h]
    simpa [last] using TrialC.byteM_cast (V := M) b!")" (i := 0) (by decide)
  have hSlice : WireProg.sliceP.eval ![tail, (0 : M), wlen d] = d := by
    change WireProg.sliceM tail 0 (wlen d) = d
    have h := WireProg.sliceM_hasAt hD (TrialC.hasAt_wcat_left hD hL)
    rw [zero_add] at h
    exact h
  have hNZ : tail + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [readBudgetP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_call₁, Fn.eval_var,
    Fn.eval_len, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero,
    InstProg.eval_wordC, InstProg.eval_ifEq, hStrip, hNZ, ↓reduceIte, add_tsub_cancel_right, hLen,
    WireProg.byteAt]
  change (if byteM tail (wlen d) = (41 : M) then DecProg.canonP.eval
    ![WireProg.sliceP.eval ![tail, (0 : M), wlen d]] else 0) = k + 1
  rw [hByte, if_pos rfl, hSlice]
  exact canonP_decimal k

private theorem sat_returnGraph (trace : Fn 3) (o : Ops M) (ρ : ℕ → M) (v g m : ℕ) :
    sat o ρ ((graphOf (returnCheckWithP trace).graph).many (traceArgsWith v g m)) ↔
      trace.eval ![pair (pair (m : M) (pair (v : M) (g : M)))
        (pair (ρ 1) (pair (ρ 2) (ρ 3))), ρ 0, ρ 4] = 1 := by
  have hScope : (graphOf (returnCheckWithP trace).graph).scope ≤ (traceArgsWith v g m).length := by
    simpa only [traceArgsWith, List.length_cons, List.length_nil] using
      (graphOf_props (returnCheckWithP trace).graph).2.2
  rw [sat_many_env o ρ _ _ hScope, sat_graphOf, Fn.graph_iff]
  let arg := envM (List.map (tval o ρ) (traceArgsWith v g m))
  have hArgs : (fun i : Fin 8 => arg i) =
      ![ρ 0, ρ 1, ρ 2, ρ 3, ρ 4, (v : M), (g : M), (m : M)] := by
    funext i
    fin_cases i <;> simp [arg, traceArgsWith, envM, tval, tval_num]
  have hOut : arg 8 = 1 := by simp [arg, traceArgsWith, envM, tval_num]
  change arg 8 = (returnCheckWithP trace).eval (fun i : Fin 8 => arg i) ↔ _
  rw [hArgs, hOut]
  simp [returnCheckWithP, eq_comm]

private theorem sat_retG_iff (gs : List Formula) (r : M) (ρ : ℕ → M) (m : List Bytes := menu) :
    sat (provOps M gs) (cons r ρ) (retG gs m) ↔
      ∃ n, (traceP gs).eval
        ![returnDataM (Verifier.verifier false gs) gs m r (ρ 0) (ρ 1), n, ρ 2] = 1 := by
  simp only [retG, returnCheckP, traceArgs, sat, tval, eq_self, and_self, true_and]
  apply exists_congr
  intro n
  simpa only [cons_zero, cons_succ, returnDataM] using
    sat_returnGraph (traceP gs) (provOps M gs) (cons n (cons r ρ))
      (wordnum (Verifier.verifier false gs).encode) (TrProg.gsCode gs) (MenuProg.wordsCode m)

/-- The extended fixed point reads as the count checker in every model of PA. -/
theorem ret_model {gs : List Formula} (hP : GraphProvider gs) (ρ : ℕ → M)
    (m : List Bytes := menu) :
    sat (provOps M gs) ρ (retFormula gs m) ↔
      ∃ n, (traceP gs).eval ![returnDataM (Verifier.verifier false gs) gs m
        (wordnum (retFormula gs m).encode : M) (ρ 0) (ρ 1), n, ρ 2] = 1 := by
  rw [show retFormula gs m = fixpt (retG gs m) by unfold retFormula; rfl,
    sat_fixpt hP (retG_shape gs m).1 M ρ, sat_instantiate, tval_num, sat_retG_iff gs _ ρ m]

private theorem traceWithP_ordinary (selector : Fn 3) (ctx n a : M)
    (h : readBudgetP.eval ![π₁ (π₂ (π₂ ctx))] = 0) :
    (traceWithP selector).eval ![ctx, n, a] = (RunProg.trCP .closed).eval ![ctx, n, a] := by
  simp only [traceWithP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h, ↓reduceIte]

private theorem traceWithP_selector (selector : Fn 3) (ctx n a : M)
    (h : readBudgetP.eval ![π₁ (π₂ (π₂ ctx))] ≠ 0) :
    let x := π₂ (π₂ ctx)
    let k := readBudgetP.eval ![π₁ x] - 1
    let v := π₁ (π₂ (π₁ ctx))
    let out := selector.eval ![k, π₁ (π₂ ctx), pair v x]
    (traceWithP selector).eval ![ctx, n, a] =
      if wordTestP.eval ![π₂ x] * (n * (a * (if a < 4 then 1 else 0))) = 0 then 0
      else if a = out then 1 else 0 := by
  simp only [traceWithP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Fn.eval_mul, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_num, Fn.eval_pr,
    InstProg.eval_ltP, InstProg.eval_ifEq₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h, ↓reduceIte,
    show ((4 : ℕ) : M) = 4 by norm_num]

/-- For an ordinary source the selector installation uses the original count interpreter
with the extended return-formula code in its search queries. -/
theorem ordinary_ret_model {gs : List Formula} (hP : GraphProvider gs) (ρ : ℕ → M)
    (hOrdinary : readBudgetP.eval ![ρ 0] = 0) (m : List Bytes := menu) :
    sat (provOps M gs) ρ (retFormula gs m) ↔
      ∃ n, (RunProg.trCP .closed).eval ![returnDataM (Verifier.verifier false gs) gs m
        (wordnum (retFormula gs m).encode : M) (ρ 0) (ρ 1), n, ρ 2] = 1 := by
  refine (ret_model hP ρ m).trans (exists_congr ?_)
  intro n
  let ctx := returnDataM (Verifier.verifier false gs) gs m (wordnum (retFormula gs m).encode : M)
    (ρ 0) (ρ 1)
  have hRead : readBudgetP.eval ![π₁ (π₂ (π₂ ctx))] = 0 := by
    simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair] using hOrdinary
  change (traceWithP (SelectorLanguage.certifiedSelectorP gs)).eval ![ctx, n, ρ 2] = 1 ↔
    (RunProg.trCP .closed).eval ![ctx, n, ρ 2] = 1
  exact iff_of_eq (congrArg (fun z => z = (1 : M))
    (traceWithP_ordinary (SelectorLanguage.certifiedSelectorP gs) ctx n (ρ 2) hRead))

/-- A selector value in the three-action menu gives a one-step return witness. -/
theorem return_of_selector_action {gs : List Formula} (hP : GraphProvider gs)
    (k t : M) (ht : IsWord t) (a : ℕ) (haNat : 0 < a ∧ a < 4)
    (h : (SelectorLanguage.certifiedSelectorP gs).eval
      ![k, (wordnum (retFormula gs).encode : M),
        pair (wordnum (Verifier.verifier false gs).encode : M) (pair (sourceM k) t)] = (a : M)) :
    sat (provOps M gs) (envM [sourceM k, t, (a : M)]) (retFormula gs) := by
  let vf := Verifier.verifier false gs
  have hT : wordTestP.eval ![t] ≠ 0 := by
    rw [GoodProg.wordTestP_model, if_pos ht]
    exact ne_of_gt (lt_of_lt_of_le one_pos (TrialC.one_le_of_isWord ht))
  have hk : k + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have ha : (a : M) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr haNat.1)
  have ha' : (a : M) < 4 := by exact_mod_cast haNat.2
  refine (ret_model hP _).mpr ⟨1, ?_⟩
  simp only [envM, List.getD_cons_zero, List.getD_cons_succ]
  let ctx := returnDataM vf gs menu (wordnum (retFormula gs).encode : M) (sourceM k) t
  change (traceWithP (SelectorLanguage.certifiedSelectorP gs)).eval ![ctx, 1, (a : M)] = 1
  have hRead : readBudgetP.eval ![π₁ (π₂ (π₂ ctx))] ≠ 0 := by
    simpa only [ctx, returnDataM, pi₁_pair, pi₂_pair, readBudgetP_sourceM] using hk
  rw [traceWithP_selector _ ctx 1 (a : M) hRead]
  simp only [ctx, returnDataM, pi₁_pair, pi₂_pair, readBudgetP_sourceM, add_tsub_cancel_right,
    ite_eq_left ha', mul_one, one_mul, mul_eq_zero, hT, ha, or_false, false_or, ↓reduceIte, vf, h]

/-- A selector value gives a one-step return witness for either of its searched actions. -/
theorem return_of_selector_value {gs : List Formula} (hP : GraphProvider gs)
    (k t : M) (ht : IsWord t) (a : Action)
    (h : (SelectorLanguage.certifiedSelectorP gs).eval
      ![k, (wordnum (retFormula gs).encode : M),
        pair (wordnum (Verifier.verifier false gs).encode : M) (pair (sourceM k) t)] = (a.id : M)) :
    sat (provOps M gs) (envM [sourceM k, t, (a.id : M)]) (retFormula gs) :=
  return_of_selector_action hP k t ht a.id (by cases a <;> decide) h

private theorem trace_functional (gs : List Formula) (ctx n j a b : M)
    (ha : (traceP gs).eval ![ctx, n, a] = 1) (hb : (traceP gs).eval ![ctx, j, b] = 1) : a = b := by
  let x := π₂ (π₂ ctx)
  let k := readBudgetP.eval ![π₁ x]
  by_cases hk : k = 0
  · have ha' : (RunProg.trCP .closed).eval ![ctx, n, a] = 1 :=
      (traceWithP_ordinary (SelectorLanguage.certifiedSelectorP gs) ctx n a hk).symm.trans ha
    have hb' : (RunProg.trCP .closed).eval ![ctx, j, b] = 1 :=
      (traceWithP_ordinary (SelectorLanguage.certifiedSelectorP gs) ctx j b hk).symm.trans hb
    have later {i j a b : M} (h : i ≤ j)
        (ha : RunProg.iterM .closed i ctx (pair 0 0) = pair 5 a)
        (hb : RunProg.iterM .closed j ctx (pair 0 0) = pair 5 b) : a = b := by
      obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h
      rw [RunProg.iterM_add, ha, RunProg.iterM_halt] at hb
      exact (pair_ext_iff.mp hb).2
    rcases le_total n j with h | h
    · exact later h (halt_of_count .closed ha') (halt_of_count .closed hb')
    · exact (later h (halt_of_count .closed hb') (halt_of_count .closed ha')).symm
  · let result := (SelectorLanguage.certifiedSelectorP gs).eval
      ![k - 1, π₁ (π₂ ctx), pair (π₁ (π₂ (π₁ ctx))) x]
    have action_eq (i z : M) (h : (traceP gs).eval ![ctx, i, z] = 1) : z = result := by
      by_contra hn
      change (traceWithP (SelectorLanguage.certifiedSelectorP gs)).eval ![ctx, i, z] = 1 at h
      rw [traceWithP_selector _ ctx i z hk] at h
      have hz := hn
      dsimp only [result, x, k] at hz
      simp only [hz, ↓reduceIte, ite_self, zero_ne_one] at h
    exact (action_eq n a ha).trans (action_eq j b hb).symm

/-- The extended return formula is functional in every model, for any installed menu. -/
theorem ret_functional_model_of {gs : List Formula} (hP : GraphProvider gs) (m : List Bytes)
    {ρ σ : ℕ → M}
    (hs : ρ 0 = σ 0) (ht : ρ 1 = σ 1)
    (h : sat (provOps M gs) ρ (retFormula gs m)) (h' : sat (provOps M gs) σ (retFormula gs m)) :
    ρ 2 = σ 2 := by
  obtain ⟨n, hn⟩ := (ret_model hP ρ m).mp h
  obtain ⟨j, hj⟩ := (ret_model hP σ m).mp h'
  rw [← hs, ← ht] at hj
  exact trace_functional gs _ n j (ρ 2) (σ 2) hn hj

/-- The extended return formula for the selector's fixed menu is functional. -/
theorem ret_functional_model {gs : List Formula} (hP : GraphProvider gs) {ρ σ : ℕ → M}
    (hs : ρ 0 = σ 0) (ht : ρ 1 = σ 1)
    (h : sat (provOps M gs) ρ (retFormula gs)) (h' : sat (provOps M gs) σ (retFormula gs)) :
    ρ 2 = σ 2 :=
  ret_functional_model_of hP menu hs ht h h'

/-- The selector accepts a fixed applicable rule's action in every model of PA once the
response of each applicable rule in the fixed prefix has been established. -/
theorem finite_selection_of_prefix {gs : List Formula} (hP : GraphProvider gs)
    (k u v : M) (a : Action) (bound : ℕ)
    (hb : (bound : M) < RankProg.wordCountM k)
    (hJoint : (BoundedSearch.scanP (TrProg.gsCode gs)).eval
      ![k, (wordnum (Verifier.verifier false gs).encode : M),
        GoalProg.queryJP.eval ![(wordnum (retFormula gs).encode : M), pair u v, (a.id : M)]] ≠ 0)
    (hRule : (SelectorLanguage.ruleTrialP gs).eval ![(bound : M),
      pair k (pair (wordnum (retFormula gs).encode : M)
        (pair (wordnum (Verifier.verifier false gs).encode : M) (pair u v)))] = (a.id : M))
    (hPrefix : ∀ j : ℕ, j ≤ bound →
      let out := (SelectorLanguage.ruleTrialP gs).eval ![(j : M),
        pair k (pair (wordnum (retFormula gs).encode : M)
          (pair (wordnum (Verifier.verifier false gs).encode : M) (pair u v)))]
      out ≠ 0 → sat (provOps M gs) (envM [v, u, out]) (retFormula gs)) :
    (SelectorLanguage.certifiedSelectorP gs).eval
      ![k, (wordnum (retFormula gs).encode : M),
        pair (wordnum (Verifier.verifier false gs).encode : M) (pair u v)] = (a.id : M) := by
  let trial := SelectorLanguage.ruleTrialP gs
  let r := (wordnum (retFormula gs).encode : M)
  let vf := (wordnum (Verifier.verifier false gs).encode : M)
  let data := pair k (pair r (pair vf (pair u v)))
  have ha : (a.id : M) ≠ 0 := by
    have ha' : 0 < a.id := by cases a <;> decide
    exact ne_of_gt (Nat.cast_pos.mpr ha')
  change trial.eval ![(bound : M), data] = (a.id : M) at hRule
  have hActive : trial.eval ![(bound : M), data] ≠ 0 := hRule.symm ▸ ha
  have hMatch : ∀ j : ℕ, j ≤ bound → trial.eval ![(j : M), data] ≠ 0 →
      trial.eval ![(j : M), data] = (a.id : M) := by
    intro j hj h
    have hA := hPrefix bound le_rfl hActive
    change sat (provOps M gs) (envM [v, u, trial.eval ![(bound : M), data]]) (retFormula gs) at hA
    rw [hRule] at hA
    exact ret_functional_model hP (ρ := envM [v, u, trial.eval ![(j : M), data]])
      (σ := envM [v, u, (a.id : M)]) rfl rfl (hPrefix j hj h) hA
  have hWin := SelectorLanguage.winnerActionP_of_prefix trial data (RankProg.wordCountM k)
    (a.id : M) bound hb hActive hMatch
  let hit (b : Action) := (BoundedSearch.scanP (TrProg.gsCode gs)).eval
    ![k, vf, GoalProg.queryJP.eval ![r, pair u v, (b.id : M)]]
  change hit a ≠ 0 at hJoint
  have hEval : (SelectorLanguage.certifiedSelectorP gs).eval ![k, r, pair vf (pair u v)] =
      if hit .coop = 0 then
        if hit .defect = 0 then (Installed.aid b!"E" : M) else (Action.defect.id : M)
      else if hit .defect = 0 then (Action.coop.id : M) else
        (SelectorLanguage.winnerActionP trial).eval ![RankProg.wordCountM k, data] := by
    exact SelectorLanguage.selectorP_model (TrProg.gsCode gs) trial k r vf u v
  change (SelectorLanguage.certifiedSelectorP gs).eval ![k, r, pair vf (pair u v)] = (a.id : M)
  rw [hEval, hWin]
  cases a with
  | coop => simp [hJoint]
  | defect => simp [hJoint]

/-- Finite selection at its literal selector source. A checked rule in the fixed rank
prefix supplies the opponent's response through erasure, guard truth and its individual hit. -/
theorem finite_selection_of_certified_prefix {gs : List Formula} (hP : GraphProvider gs)
    (hC : Verifier.ConcreteOps gs) (k v : M) (hv : IsWord v) (a : Action) (bound : ℕ)
    (hb : (bound : M) < RankProg.wordCountM k)
    (hJoint : (BoundedSearch.scanP (TrProg.gsCode gs)).eval
      ![k, (wordnum (Verifier.verifier false gs).encode : M),
        GoalProg.queryJP.eval ![(wordnum (retFormula gs).encode : M), pair (sourceM k) v,
          (a.id : M)]] ≠ 0)
    (hRule : (SelectorLanguage.ruleTrialP gs).eval ![(bound : M),
      pair k (pair (wordnum (retFormula gs).encode : M)
        (pair (wordnum (Verifier.verifier false gs).encode : M) (pair (sourceM k) v)))] =
      (a.id : M))
    (hPrefix : ∀ j : ℕ, j ≤ bound →
      let out := (SelectorLanguage.ruleTrialP gs).eval ![(j : M),
        pair k (pair (wordnum (retFormula gs).encode : M)
          (pair (wordnum (Verifier.verifier false gs).encode : M) (pair (sourceM k) v)))]
      out ≠ 0 → ∃ q : Rule, (language gs).valid q = true ∧ (q.action.id : M) = out ∧
        sat (provOps M gs) (cons v (cons (sourceM k) (cons k (fun _ => 0)))) q.guard ∧
        ∃ w, wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gs)).eval
          ![(wordnum (Verifier.verifier false gs).encode : M), w,
            SelectorLanguage.targetP.eval ![(wordnum (retFormula gs).encode : M),
              sourceM k, v, (q.action.id : M)]] = 1) :
    sat (provOps M gs) (envM [sourceM k, v, (a.id : M)]) (retFormula gs) := by
  have hSource : IsWord (sourceM k) := TrialC.isWord_wcat (TrialC.isWord_cast (V := M) _).1
    (TrialC.isWord_wcat (decimal_word k).1 (TrialC.isWord_cast (V := M) _).1)
  apply return_of_selector_value hP k v hv a
  apply finite_selection_of_prefix hP k (sourceM k) v a bound hb hJoint hRule
  intro j hj
  dsimp only
  intro hActive
  obtain ⟨q, hValid, hAct, hGuard, w, hw, hCheck⟩ := hPrefix j hj hActive
  rw [← hAct]
  exact SelectorLanguage.response_of_model_check hP hC (retFormula_scope gs)
    hValid k (sourceM k) v w hSource hv hGuard hw hCheck

end Model

/-- In the standard model the surface fixed point reads as the same count checker. -/
theorem holds_retFormula_of {gs : List Formula} (m : List Bytes) (s t a : ℕ) :
    (retFormula gs m).Holds (envM [s, t, a]) ↔
      ∃ n, (traceP gs).eval ![returnDataM (Verifier.verifier false gs) gs m
        (wordnum (retFormula gs m).encode) s t, n, a] = 1 := by
  let ρ := envM [s, t, a]
  let g := retG gs m
  have hg : g.noParam = true := (retG_shape gs m).1
  have hu : Function.update (Env.cons (wordnum (diagH g).encode) ρ) 0
      ((Term.d (.var 0)).value (Env.cons (wordnum (diagH g).encode) ρ)) =
      Env.cons (wordnum (retFormula gs m).encode) ρ := by
    funext i
    rcases i with _ | i
    · simp [Term.value, instcode_diagH hg, show retFormula gs m = fixpt g by unfold retFormula; rfl]
    · simp
  have hFix : (retFormula gs m).Holds ρ ↔
      g.Holds (Env.cons (wordnum (retFormula gs m).encode) ρ) := by
    rw [show retFormula gs m = fixpt g by unfold retFormula; rfl]
    refine (Abstract.holds_instantiate ρ _ (diagH g)).trans ?_
    rw [Abstract.value_num]
    exact (Abstract.holds_subst0 _ 0 _ g).trans (by rw [hu]; unfold retFormula; rfl)
  rw [hFix, holds_iff_sat (provOps ℕ gs) _ _ (retG_ordTerms gs m)]
  have hEnv (r : ℕ) : Env.cons r ρ = cons r ρ := by funext i; cases i <;> rfl
  rw [hEnv, sat_retG_iff gs _ ρ m]
  rfl

theorem holds_iff_model_of {gs : List Formula} (hP : GraphProvider gs) (m : List Bytes) (s t a : ℕ) :
    (retFormula gs m).Holds (envM [s, t, a]) ↔
      sat (provOps ℕ gs) (envM [s, t, a]) (retFormula gs m) := by
  rw [holds_retFormula_of]
  have h := ret_model (M := ℕ) hP (envM [s, t, a]) m
  simpa only [envM, List.getD_cons_zero, List.getD_cons_succ, TrialC.fcast_nat] using h.symm

theorem holds_retFormula {gs : List Formula} (s t a : ℕ) :
    (retFormula gs).Holds (envM [s, t, a]) ↔
      ∃ n, (traceP gs).eval ![returnDataM (Verifier.verifier false gs) gs menu
        (wordnum (retFormula gs).encode) s t, n, a] = 1 :=
  holds_retFormula_of menu s t a

theorem holds_iff_model {gs : List Formula} (hP : GraphProvider gs) (s t a : ℕ) :
    (retFormula gs).Holds (envM [s, t, a]) ↔
      sat (provOps ℕ gs) (envM [s, t, a]) (retFormula gs) :=
  holds_iff_model_of hP menu s t a

theorem ordinary_trace_nat (gs : List Formula) (s t n a : ℕ)
    (hOrdinary : readBudgetP.eval ![s] = 0) :
    let data := RunProg.rawRunData (Verifier.verifier false gs) gs menu
      (wordnum (retFormula gs).encode) s t
    (traceP gs).eval ![data, n, a] = (RunProg.trCP .closed).eval ![data, n, a] := by
  let data := RunProg.rawRunData (Verifier.verifier false gs) gs menu
    (wordnum (retFormula gs).encode) s t
  have hRead : readBudgetP.eval ![π₁ (π₂ (π₂ data))] = 0 := by
    simpa only [data, RunProg.rawRunData, ElabProg.checkData, pi₁_pair, pi₂_pair] using hOrdinary
  exact traceWithP_ordinary (SelectorLanguage.certifiedSelectorP gs) data n a hRead

/-- In the standard model, two accepted joint words for different selector actions
would certify two different returns of the same frame. -/
theorem no_double_joint_words {gs : List Formula} (hP : GraphProvider gs)
    (x : Frame) (w v : Bytes)
    (hw : decode w (Verifier.verifier false gs) gs false =
      some (queryJ (retFormula gs) x Action.coop.id))
    (hv : decode v (Verifier.verifier false gs) gs false =
      some (queryJ (retFormula gs) x Action.defect.id)) : False := by
  let r := retFormula gs
  let o := provOps ℕ gs
  let ρ : ℕ → ℕ := fun _ => 0
  have hs := retFormula_scope gs
  have hr := retFormula_noParam gs
  have hGround (s : Bytes) : tval o ρ (name s) = teval (name s) := by
    rw [tval_ground hP (name s) (Lob.Term.scope_name s) (Lob.Term.noParam_name s),
      TrialC.fcast_nat]
  have hX (y : Frame) (a : ℕ) : (queryX r y a).noParam = true :=
    Lob.Formula.noParam_many hr (by simp)
  have getReturn (a : Action) (word : Bytes)
      (h : decode word (Verifier.verifier false gs) gs false = some (queryJ r x a.id)) :
      sat o (envM [teval (name x.1), teval (name x.2), a.id]) r := by
    have hParam : (queryJ r x a.id).noParam = true := by
      simp only [queryJ, queryY, Formula.noParam, hX, Bool.and_self]
    have ht := (sat_tr (realizes hP) _ hParam ρ).mp
      (sat_of_paThm (Verifier.decode_paThm hP h) ℕ o ρ)
    have hx : sat o ρ (queryX r x a.id) := ht.1
    rw [queryX, sat_many_env _ _ _ _ hs] at hx
    simpa only [List.map_cons, List.map_nil, tval_num, hGround, TrialC.fcast_nat] using hx
  have hEq := ret_functional_model hP
    (ρ := envM [teval (name x.1), teval (name x.2), Action.coop.id])
    (σ := envM [teval (name x.1), teval (name x.2), Action.defect.id])
    rfl rfl (getReturn .coop w hw) (getReturn .defect v hv)
  exact (by decide : Action.coop.id ≠ Action.defect.id) hEq

/-- PA proves determinism for the extended return formula. -/
@[headline] theorem ret_functional_paThm {gs : List Formula} (hP : GraphProvider gs) :
    paThm (tr gs (foralln 4 (retFunctionalBody (retFormula gs)))) := by
  let r := retFormula gs
  have hr := retFormula_scope gs
  have hp := retFormula_noParam gs
  have hScope : (r.many [.var 0, .var 1, .var 3]).scope ≤ 4 := by
    apply Formula.scope_many_le hr
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp [Term.scope]
  have hParam : ((retFormula gs).many [.var 0, .var 1, .var 3]).noParam = true := by
    apply Formula.noParam_many hp
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  have hBody : (retFunctionalBody r).scope ≤ 4 := by
    simpa only [retFunctionalBody, Formula.scope, Term.scope, max_le_iff] using
      And.intro (And.intro (hr.trans (show (3 : ℕ) ≤ 4 by decide)) hScope)
        (show (2 : ℕ) + 1 ≤ 4 ∧ (3 : ℕ) + 1 ≤ 4 by decide)
  refine paThm_tr_of_sat hP (by simp [retFunctionalBody, Formula.noParam, Term.noParam, hp, hParam])
    (by rw [Formula.scope_foralln]; exact Nat.sub_eq_zero_of_le hBody) fun M _ _ => ?_
  rw [sat_foralln]
  intro ρ _
  simp only [retFunctionalBody, sat, tval]
  rintro ⟨h, h'⟩
  rw [sat_many_env _ _ _ _ hr] at h'
  let σ := envM [ρ 0, ρ 1, ρ 3]
  change sat (provOps M gs) σ (retFormula gs) at h'
  simpa only [σ, envM, List.getD_cons_zero, List.getD_cons_succ] using
    ret_functional_model hP (σ := σ) (by simp [σ, envM]) (by simp [σ, envM]) h h'

end CDEBot.Arith.SelectorReturn
