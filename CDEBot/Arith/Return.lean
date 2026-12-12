import CDEBot.Arith.RunProg
import CDEBot.Arith.Diag
import Mathlib.Tactic.FinCases

/-!
# The return fixed point and its trace equation

The fixed point says that there is a step count at which the selected interpreter halts with
the given action. The checker code, registry code, and menu code are numerals in the formula.
The program for each mode is independent of those codes.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Interpreter CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open StepProg (Mode)
open RunProg (trCP trCP_codes_nat)
open MenuProg (wordsCode)

/-- Pack the run data in a model. Its arguments include the code of the fixed point. -/
noncomputable def returnDataM {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (vf : Formula) (gs : List Formula) (m : List Bytes) (r s t : M) : M :=
  pair (pair (wordsCode m : M) (pair (wordnum vf.encode : M) (TrProg.gsCode gs : M)))
    (pair r (pair s t))

/-- Entry point of the graph, with the slots `n, r, s, t, a, v, g, m`. -/
noncomputable def returnCheckP (mode : Mode) : Fn 8 :=
  .call₃ (trCP mode)
    (.pr (.pr (.var 7) (.pr (.var 5) (.var 6))) (.pr (.var 1) (.pr (.var 2) (.var 3))))
    (.var 0) (.var 4)

private noncomputable def traceArgs (vf : Formula) (gs : List Formula) (m : List Bytes) :
    List Term :=
  [.var 0, .var 1, .var 2, .var 3, .var 4, Term.num (wordnum vf.encode),
    Term.num (TrProg.gsCode gs), Term.num (wordsCode m), Term.num 1]

private noncomputable def traceBody (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) : Formula :=
  (graphOf (returnCheckP mode).graph).many (traceArgs vf gs m)

/-- The return equation before diagonalization (slots `r, s, t, a`). The reflexive source
equations make the occurrences of both frame slots explicit in the surface formula. -/
noncomputable def retG (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) : Formula :=
  .and (.and (.eq (.var 1) (.var 1)) (.eq (.var 2) (.var 2))) (.ex (traceBody mode vf gs m))

/-- The return predicate of the selected mode. Its encoding is kept symbolic. -/
@[irreducible] noncomputable def retFormula (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) : Formula :=
  fixpt (retG mode vf gs m)

theorem retFormula_def (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes) :
    retFormula mode vf gs m = fixpt (retG mode vf gs m) := by
  unfold retFormula
  rfl

private theorem traceBody_props (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) :
    (traceBody mode vf gs m).ordTerms = true ∧ (traceBody mode vf gs m).noParam = true ∧
      (traceBody mode vf gs m).scope ≤ 5 := by
  obtain ⟨hO, hN, hS⟩ := graphOf_props (returnCheckP mode).graph
  have ha : ∀ t ∈ traceArgs vf gs m, t.ordinary = true ∧ t.scope ≤ 5 := by
    intro t ht
    simp only [traceArgs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Term.ordinary, Term.scope, Term.ordinary_num]
  exact ⟨Formula.ordTerms_many hO fun t ht => (ha t ht).1,
    Formula.noParam_many hN fun t ht => Term.noParam_of_ordinary (ha t ht).1,
    Formula.scope_many_le (by simpa [traceArgs] using hS) fun t ht => (ha t ht).2⟩

theorem retG_props (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes) :
    (retG mode vf gs m).ordTerms = true ∧ (retG mode vf gs m).noParam = true ∧
      (retG mode vf gs m).scope ≤ 4 := by
  obtain ⟨hO, hN, hS⟩ := traceBody_props mode vf gs m
  simp [retG, Formula.ordTerms, Formula.noParam, Formula.scope, Term.ordinary, Term.noParam,
    Term.scope, hO, hN]
  omega

theorem retFormula_noParam (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes) :
    (retFormula mode vf gs m).noParam = true := by
  rw [retFormula_def]
  exact fixpt_noParam (retG_props mode vf gs m).2.1

theorem retFormula_scope (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes) :
    (retFormula mode vf gs m).scope ≤ 3 := by
  rw [retFormula_def]
  exact fixpt_scope (retG_props mode vf gs m).2.2

theorem retFormula_frees (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes) :
    (retFormula mode vf gs m).frees 0 = true ∧
      (retFormula mode vf gs m).frees 1 = true := by
  rw [retFormula_def, fixpt]
  let g := retG mode vf gs m
  generalize wordnum (diagH g).encode = h
  change (Formula.and (.and (.eq (.var 0) (.var 0)) (.eq (.var 1) (.var 1))) _).frees 0 = true ∧
      (Formula.and (.and (.eq (.var 0) (.var 0)) (.eq (.var 1) (.var 1))) _).frees 1 = true
  simp [Formula.frees, Formula.anyVar, Term.anyVar]

/-! ## The count equation in a model -/

section Model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem sat_traceBody (o : Ops M) (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) (ρ : ℕ → M) :
    sat o ρ (traceBody mode vf gs m) ↔
      (trCP mode).eval ![returnDataM vf gs m (ρ 1) (ρ 2) (ρ 3), ρ 0, ρ 4] = 1 := by
  have hs := (graphOf_props (returnCheckP mode).graph).2.2
  rw [traceBody, sat_many_env _ _ _ _ (by simpa [traceArgs] using hs), sat_graphOf, Fn.graph_iff]
  let arg := envM (List.map (tval o ρ) (traceArgs vf gs m))
  have hArg : (fun i : Fin 8 => arg i) =
      ![ρ 0, ρ 1, ρ 2, ρ 3, ρ 4, (wordnum vf.encode : M), (TrProg.gsCode gs : M),
        (wordsCode m : M)] := by
    funext i
    fin_cases i <;> simp [arg, traceArgs, envM, tval, tval_num]
  have hOut : arg 8 = 1 := by simp [arg, traceArgs, envM, tval_num]
  change arg 8 = (returnCheckP mode).eval (fun i : Fin 8 => arg i) ↔ _
  rw [hArg, hOut]
  simp [returnCheckP, returnDataM, eq_comm]

/-- The code parameter of the trace equation can range over the model. -/
theorem sat_retG_iff (o : Ops M) (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) (r : M) (ρ : ℕ → M) :
    sat o (cons r ρ) (retG mode vf gs m) ↔
      ∃ n, (trCP mode).eval ![returnDataM vf gs m r (ρ 0) (ρ 1), n, ρ 2] = 1 := by
  simp only [retG, sat, tval, eq_self, and_self, true_and]
  simp only [sat_traceBody, cons_zero, cons_succ]

end Model

/-- The return predicate's step-count equation in any model of PA. -/
structure RetIff (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (mode : Mode)
    (vf : Formula) (gs : List Formula) (m : List Bytes) : Prop where
  iff_ (ρ : ℕ → M) :
    sat (provOps M gs) ρ (retFormula mode vf gs m) ↔
      ∃ n, (trCP mode).eval
        ![returnDataM vf gs m (wordnum (retFormula mode vf gs m).encode : M) (ρ 0) (ρ 1),
          n, ρ 2] = 1

theorem retIff {gs : List Formula} (hP : GraphProvider gs) (M : Type*) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (mode : Mode) (vf : Formula) (m : List Bytes) : RetIff M mode vf gs m := by
  constructor
  intro ρ
  rw [retFormula_def, sat_fixpt hP (retG_props mode vf gs m).2.1 M ρ, ← retFormula_def,
    sat_instantiate, tval_num, sat_retG_iff]

private noncomputable def traceTemplateArgs (R : Formula) (U W : Term) (a : ℕ) : List Term :=
  [.var 0, Term.num (wordnum R.encode), U.shift 1 0, W.shift 1 0,
    Term.num a]

/-- The count interpreter checks the literal source terms with the supplied return code. -/
noncomputable def returnTraceTemplateWith (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) (R : Formula) (U W : Term) (a : ℕ) : Formula :=
  (traceBody mode vf gs m).many (traceTemplateArgs R U W a)

/-- The accepting trace graph for a unary return template. Slot zero is the count and
slot one is the budget. -/
noncomputable def returnTraceTemplate (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) (U W : Term) (a : ℕ) : Formula :=
  returnTraceTemplateWith mode vf gs m (retFormula mode vf gs m) U W a

theorem returnTraceTemplateWith_shape (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) (R : Formula) {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1)
    (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ) :
    (returnTraceTemplateWith mode vf gs m R U W a).noParam = true ∧
      (returnTraceTemplateWith mode vf gs m R U W a).scope ≤ 2 := by
  obtain ⟨_, hn, hs⟩ := traceBody_props mode vf gs m
  have hu := Term.noParam_shift hU.1 1 0
  have hw := Term.noParam_shift hW.1 1 0
  have hu' : (U.shift 1 0).scope ≤ 2 := (Term.scope_shift_le U 1 0).trans (by omega)
  have hw' : (W.shift 1 0).scope ≤ 2 := (Term.scope_shift_le W 1 0).trans (by omega)
  refine ⟨Formula.noParam_many hn ?_, Formula.scope_many_le hs ?_⟩ <;>
    simp [traceTemplateArgs, Term.scope, Term.noParam, hu, hw, hu', hw']

theorem returnTraceTemplate_shape (mode : Mode) (vf : Formula) (gs : List Formula)
    (m : List Bytes) {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1)
    (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ) :
    (returnTraceTemplate mode vf gs m U W a).noParam = true ∧
      (returnTraceTemplate mode vf gs m U W a).scope ≤ 2 :=
  returnTraceTemplateWith_shape mode vf gs m (retFormula mode vf gs m) hU hW a

/-- The trace template evaluates a count against the two literal source terms. -/
theorem sat_returnTraceTemplateWith {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (o : Ops M) (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes)
    (R : Formula) (U W : Term) (a : ℕ) (n : M) (ρ : ℕ → M) :
    sat o (cons n ρ) (returnTraceTemplateWith mode vf gs m R U W a) ↔
      (trCP mode).eval ![returnDataM vf gs m (wordnum R.encode : M)
        (tval o ρ U) (tval o ρ W), n, (a : M)] = 1 := by
  have hs := (traceBody_props mode vf gs m).2.2
  rw [returnTraceTemplateWith, sat_many_env o _ _ _ hs, sat_traceBody]
  simp [traceTemplateArgs, envM, tval, tval_num, tval_shift_one]

theorem sat_returnTraceTemplate {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (o : Ops M) (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes)
    (U W : Term) (a : ℕ) (n : M) (ρ : ℕ → M) :
    sat o (cons n ρ) (returnTraceTemplate mode vf gs m U W a) ↔
      (trCP mode).eval ![returnDataM vf gs m (wordnum (retFormula mode vf gs m).encode : M)
        (tval o ρ U) (tval o ρ W), n, (a : M)] = 1 :=
  sat_returnTraceTemplateWith o mode vf gs m (retFormula mode vf gs m) U W a n ρ

/-- The count equation for the supplied return code gives the fixed trace-graph bridge. -/
theorem returnTraceTemplateWith_pa {gs : List Formula} (hP : GraphProvider gs) (mode : Mode)
    (vf : Formula) (m : List Bytes) (R : Formula) (hRn : R.noParam = true) (hRs : R.scope ≤ 3)
    {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1)
    (a : ℕ)
    (hRet : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k : M,
      let o := provOps M gs
      let u := tval o (cons k (fun _ => 0)) U
      let w := tval o (cons k (fun _ => 0)) W
      sat o (envM [u, w, (a : M)]) R ↔
        ∃ n, (trCP mode).eval ![returnDataM vf gs m (wordnum R.encode : M) u w, n, (a : M)] = 1) :
    let Z := R.many [U, W, Term.num a]
    let D := returnTraceTemplateWith mode vf gs m R U W a
    paThm (tr gs (.all (iff Z (.ex D)))) := by
  let Z := R.many [U, W, Term.num a]
  let D := returnTraceTemplateWith mode vf gs m R U W a
  have hZn : Z.noParam = true := Formula.noParam_many hRn (by simp [hU.1, hW.1])
  have hZs : Z.scope ≤ 1 := Formula.scope_many_le hRs (by simp [hU.2, hW.2])
  have hD : D.noParam = true ∧ D.scope ≤ 2 :=
    returnTraceTemplateWith_shape mode vf gs m R hU hW a
  have hEx : (Formula.ex D).scope ≤ 1 := Nat.sub_le_sub_right hD.2 1
  refine paThm_tr_of_sat hP (F := .all (iff Z (.ex D))) ?_ ?_ ?_
  · simp only [iff, Formula.noParam, hZn, hD.1, Bool.and_self]
  · exact Nat.sub_eq_zero_of_le (Nat.max_le.mpr
      ⟨Nat.max_le.mpr ⟨hZs, hEx⟩, Nat.max_le.mpr ⟨hEx, hZs⟩⟩)
  intro M _ _
  have hEq (k : M) :
      sat (provOps M gs) (cons k (fun _ => 0)) Z ↔
        sat (provOps M gs) (cons k (fun _ => 0)) (.ex D) := by
    let ρ : ℕ → M := cons k (fun _ => 0)
    rw [show Z = R.many [U, W, Term.num a] from rfl, sat_many_env _ _ _ _ hRs]
    simp only [List.map_cons, List.map_nil, tval_num]
    exact (hRet M k).trans (exists_congr fun n =>
      (sat_returnTraceTemplateWith (provOps M gs) mode vf gs m R U W a n ρ).symm)
  exact fun k => ⟨(hEq k).mp, (hEq k).mpr⟩

/-- Appendix A's fixed trace-graph bridge, uniformly in the budget. -/
theorem returnTraceTemplate_pa {gs : List Formula} (hP : GraphProvider gs) (mode : Mode)
    (vf : Formula) (m : List Bytes) {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1)
    (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ) :
    let Z := (retFormula mode vf gs m).many [U, W, Term.num a]
    let D := returnTraceTemplate mode vf gs m U W a
    paThm (tr gs (.all (iff Z (.ex D)))) :=
  returnTraceTemplateWith_pa hP mode vf m (retFormula mode vf gs m)
    (retFormula_noParam mode vf gs m) (retFormula_scope mode vf gs m) hU hW a
    (fun M _ _ _ => (retIff hP M mode vf m).iff_ _)

/-- The return equation is provable in PA for each of the three modes. -/
@[headline] theorem ret_paThm {gs : List Formula} (hP : GraphProvider gs) (mode : Mode)
    (vf : Formula) (m : List Bytes) :
    paThm (tr gs (foralln 3 (iff (retFormula mode vf gs m)
      ((retG mode vf gs m).instantiate
        (Term.num (wordnum (retFormula mode vf gs m).encode)))))) := by
  rw [retFormula_def]
  exact fixpt_paThm hP 3 (retG_props mode vf gs m).2.2 (retG_props mode vf gs m).2.1

/-! ## The standard-model return specification -/

private theorem holds_retG (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes)
    (r s t a : ℕ) :
    (retG mode vf gs m).Holds (Env.cons r (env [s, t, a])) ↔
      ∃ n, (trCP mode).eval ![RunProg.rawRunData vf gs m r s t, n, a] = 1 := by
  rw [holds_iff_sat (Ops.zero ℕ) _ _ (retG_props mode vf gs m).1]
  have he : Env.cons r (env [s, t, a]) = cons r (env [s, t, a]) := by
    funext i
    cases i <;> rfl
  rw [he, sat_retG_iff]
  simp [env, returnDataM, RunProg.rawRunData, ElabProg.checkData]

private theorem holds_retFormula (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes)
    (s t a : ℕ) :
    (retFormula mode vf gs m).Holds (env [s, t, a]) ↔
      (retG mode vf gs m).Holds (Env.cons (wordnum (retFormula mode vf gs m).encode)
        (env [s, t, a])) := by
  let g := retG mode vf gs m
  change (retFormula mode vf gs m).Holds _ ↔ g.Holds _
  have hu : Function.update (Env.cons (wordnum (diagH g).encode) (env [s, t, a])) 0
      ((Term.d (.var 0)).value (Env.cons (wordnum (diagH g).encode) (env [s, t, a]))) =
      Env.cons (wordnum (retFormula mode vf gs m).encode) (env [s, t, a]) := by
    funext i
    rcases i with _ | i
    · simp [Term.value, instcode_diagH (retG_props mode vf gs m).2.1, retFormula_def, g]
    · simp
  conv_lhs => rw [retFormula_def]
  refine (Abstract.holds_instantiate (env [s, t, a]) _ (diagH g)).trans ?_
  rw [Abstract.value_num]
  refine (Abstract.holds_subst0 _ 0 _ g).trans ?_
  rw [hu]

/-- Equation (14) for closed, padded and contextual decoding. -/
@[headline] theorem returnSpec (mode : Mode) (vf : Formula) (gs : List Formula) (m : List Bytes) :
    ReturnSpec (mode.install vf gs (retFormula mode vf gs m)) m := by
  simp only [ReturnSpec, StepProg.Mode.install_ret]
  refine ⟨retFormula_scope mode vf gs m, fun s t a => ?_⟩
  rw [holds_retFormula, holds_retG]
  let r := retFormula mode vf gs m
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨sb, tb, hs, ht, ha, hm, h⟩ :=
      (trCP_codes_nat mode m vf r gs (retFormula_noParam mode vf gs m) s t n a).mp hn
    exact ⟨sb, tb, hs, ht, (returns_iff_iterate _ _ _ _).mpr ⟨ha, hm, n, h⟩⟩
  · rintro ⟨sb, tb, hs, ht, h⟩
    obtain ⟨ha, hm, n, hn⟩ := (returns_iff_iterate _ _ _ _).mp h
    exact ⟨n, (trCP_codes_nat mode m vf r gs (retFormula_noParam mode vf gs m) s t n a).mpr
      ⟨sb, tb, hs, ht, ha, hm, hn⟩⟩

end CDEBot.Arith
