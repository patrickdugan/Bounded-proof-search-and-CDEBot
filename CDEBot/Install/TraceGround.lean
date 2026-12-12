import CDEBot.Install.GraphArithmetic
import CDEBot.Arith.Return

/-! Exact ground proof printing for the trace checker. -/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open CDEBot.Guest CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open CertProg (checkCP instanceM at₂M)
open GroundCertificate (verifier)

attribute [local irreducible] checkCP

private def termP {k : ℕ} : Term → Fn k
  | .var i => if h : i < k then .var ⟨i, h⟩ else .zero
  | .zero => .zero
  | .succ t => .add (termP t) .one
  | .add t u => .add (termP t) (termP u)
  | .mul t u => .mul (termP t) (termP u)
  | .cat t u => .cat (termP t) (termP u)
  | .dec t => .call₁ DecProg.decP (termP t)
  | .len t => .len (termP t)
  | .quot t u => .div (termP t) (termP u)
  | .d t => .call₁ InstProg.dP (termP t)
  | .inst t u => .call₂ InstProg.instP (termP t) (termP u)
  | .beta t => .call₁ BetaProg.betaP (termP t)
  | .good t u v w => GoodProg.goodP.applyP ![termP t, termP u, termP v, termP w]
  | .param _ => .zero
termination_by structural t => t

private theorem eval_termP {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {k : ℕ} (t : Term) (ρ : Fin k → M) :
    (termP t).eval ρ = tval (provOps M gsC) (envM (List.ofFn ρ)) t := by
  induction t with
  | var i =>
    by_cases h : i < k <;>
      simp [termP, h, tval, envM, List.getD_eq_getElem?_getD]
  | zero | param _ => rfl
  | succ t ih => simp only [termP, Fn.eval_add, Fn.eval_one, tval, ih]
  | add t u iht ihu => simp only [termP, Fn.eval_add, tval, iht, ihu]
  | mul t u iht ihu => simp only [termP, Fn.eval_mul, tval, iht, ihu]
  | cat t u iht ihu => simp only [termP, Fn.eval_cat, tval, iht, ihu, provOps_gsC_cat]
  | dec t ih => simp only [termP, Fn.eval_call₁, tval, ih, DecProg.decP_eval, provOps_gsC_dec]
  | len t ih =>
    simp only [termP, Fn.eval_len, tval, ih, Verifier.provOps_len graphProvider_gsC concreteOps_gsC]
  | quot t u iht ihu =>
    simp only [termP, Fn.eval_div, tval, iht, ihu,
      Verifier.provOps_quot graphProvider_gsC concreteOps_gsC]
  | d t ih => simp only [termP, Fn.eval_call₁, tval, ih, provOps_gsC_d]
  | inst t u iht ihu =>
    simp only [termP, Fn.eval_call₂, tval, iht, ihu,
      Verifier.provOps_inst graphProvider_gsC concreteOps_gsC, InstProg.instM]
  | beta t ih => simp only [termP, Fn.eval_call₁, tval, ih, provOps_gsC_beta]
  | good t u v w ht hu hv hw =>
    simp only [termP, Fn.eval_applyP, tval, provOps_gsC_good]
    congr 1
    funext i
    fin_cases i <;> simp [ht, hu, hv, hw]

private def traceInputsP (m g : ℕ) (v r : Bytes) (U W : Fn 1) : Fn 2 :=
  let s := Fn.call₁ U (.var 1)
  let t := Fn.call₁ W (.var 1)
  .pr (.pr (.num m) (.pr (InstProg.wordC v) (.num g)))
    (.pr (InstProg.wordC r) (.pr s t))

private theorem eval_traceInputsP {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (m g : ℕ) (v r : Bytes) (U W : Fn 1) (n k : M) :
    (traceInputsP m g v r U W).eval ![n, k] =
      pair (pair (m : M) (pair (wordnum v : M) (g : M)))
        (pair (wordnum r : M) (pair (U.eval ![k]) (W.eval ![k]))) := by
  simp only [traceInputsP, Fn.eval_pr, Fn.eval_call₁, Fn.eval_var, Fn.eval_num,
    InstProg.eval_wordC, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Run the supplied count checker at the two source terms and the installed action code. -/
noncomputable def traceTemplateTestP (trace : Fn 3) (m : List Bytes) (R : Formula)
    (U W : Term) (a : ℕ) : Fn 2 :=
  .call₃ trace (traceInputsP (MenuProg.wordsCode m) (TrProg.gsCode gsC) verifier.encode R.encode
    (termP U) (termP W)) (.var 0) (.num a)

/-- On inputs count and budget, compute the ordinary trace test for the supplied return code. -/
noncomputable def returnTemplateTestP (mode : StepProg.Mode) (m : List Bytes) (R : Formula)
    (U W : Term) (a : ℕ) : Fn 2 :=
  traceTemplateTestP (RunProg.trCP mode) m R U W a

theorem eval_traceTemplateTestP {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (trace : Fn 3) (m : List Bytes) (R : Formula) (U W : Term) (a : ℕ) (n k : M) :
    let o := provOps M gsC
    let ρ := cons k (fun _ => 0)
    (traceTemplateTestP trace m R U W a).eval ![n, k] =
      trace.eval ![returnDataM verifier gsC m (wordnum R.encode : M) (tval o ρ U) (tval o ρ W),
        n, (a : M)] := by
  have hEnv : envM (List.ofFn (![k] : Fin 1 → M)) = cons k (fun _ => 0) := by
    funext i
    cases i <;> simp [List.ofFn_succ, List.ofFn_zero, envM, cons]
  simp only [traceTemplateTestP, Fn.eval_call₃, eval_traceInputsP, Fn.eval_var,
    Fn.eval_num, Matrix.cons_val_zero, eval_termP, hEnv, returnDataM]

theorem sat_returnTemplateTestP {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (mode : StepProg.Mode) (m : List Bytes) (R : Formula) (U W : Term) (a : ℕ) (n k : M) :
    sat (provOps M gsC) (cons n (cons k (fun _ => 0)))
      (returnTraceTemplateWith mode verifier gsC m R U W a) ↔
      (returnTemplateTestP mode m R U W a).eval ![n, k] = 1 := by
  rw [sat_returnTraceTemplateWith, returnTemplateTestP, eval_traceTemplateTestP]

/-- Every accepting trace has a primitive-recursively computed certificate of its
literal ground instance. The checker accepts it in every model of PA. -/
theorem ground_test_printer {D : Formula} (hD : D.noParam = true ∧ D.scope ≤ 2) (test : Fn 2)
    (hSem : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k : M,
      sat (provOps M gsC) (cons n (cons k (fun _ => 0))) D ↔ test.eval ![n, k] = 1) :
    ∃ p : Fn 2, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k : M,
      sat (provOps M gsC) (cons n (cons k (fun _ => 0))) D →
      (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), p.eval ![n, k], at₂M D n k] = 1 := by
  let F := graphOf test.graph
  let O := Formula.eq (.var 2) (Term.num 1)
  let one := Formula.eq (Term.num 1) (Term.num 1)
  obtain ⟨p, hTest⟩ := GroundCertificate.program_printer test
  obtain ⟨word, hWord⟩ := GroundCertificate.fixedCertificate (F := one) (by simp [one, Formula.noParam])
    (by simp [one, Formula.scope, Term.scope_num]) (fun _ _ _ => rfl)
  let values : List (Fn 2) := [.one, .var 1, .var 0]
  let premises := [(O, InstProg.wordC word), (F, p)]
  have hF := (graphOf_props test.graph).2
  have hShapes : ∀ q ∈ premises, q.1.noParam = true ∧ q.1.scope ≤ values.length := by
    intro q hq
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h
    · rw [h]
      exact ⟨by simp [O, Formula.noParam, Term.noParam], by simp [O, values, Formula.scope, Term.scope]⟩
    · rw [h]
      exact hF
  have hRule (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ρ : ℕ → M) :
      sat (provOps M gsC) ρ (chain (premises.map Prod.fst) D) := by
    let o := provOps M gsC
    change sat o ρ O → sat o ρ F → sat o ρ D
    intro hOne hGraph
    have hVal : ρ 2 = (1 : M) := by
      simpa only [O, sat, tval_num, tval, Nat.cast_one] using hOne
    have hRun := (GroundCertificate.sat_program_graph test o ρ).mp hGraph
    have hInput : (fun i : Fin 2 => ρ i) = ![ρ 0, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hVal, hInput] at hRun
    apply (sat_congr o D ρ (cons (ρ 0) (cons (ρ 1) (fun _ => 0))) ?_).mpr
      ((hSem M (ρ 0) (ρ 1)).mpr hRun.symm)
    intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> rfl
  obtain ⟨printer, hPrinter⟩ := GroundCertificate.implicationPrinter values premises
    ⟨hD.1, hD.2.trans (show 2 ≤ values.length by simp [values])⟩ hShapes hRule
  refine ⟨printer, fun M _ _ n k h => ?_⟩
  let ρ := (![n, k] : Fin 2 → M)
  let xs := [n, k, (1 : M)]
  have hVals : values.reverse.map (·.eval ρ) = xs := rfl
  have hRun := (hSem M n k).mp h
  have hPremises : ∀ q ∈ premises, (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum verifier.encode : M), q.2.eval ρ, instanceM q.1 xs] = 1 := by
    intro q hq
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hQ | hQ
    · rw [hQ]
      have hNum : InstProg.numcodeM (1 : M) = (wordnum (Term.num 1).encode : M) := by
        have hCode : InstProg.numcodeP.eval (![1] : Fin 1 → ℕ) = wordnum (Term.num 1).encode :=
          InstProg.numcodeP_nat 1
        have hCast := InstProg.eval_cast₁ (V := M) InstProg.numcodeP 1
        rw [hCode, Nat.cast_one] at hCast
        exact hCast.symm
      have hEnd : instanceM O xs = (wordnum one.encode : M) := by
        change instanceM (.eq (.var 2) (Term.num 1)) xs = _
        rw [CertProg.instanceM_eq_closed_term (xs := xs) (i := 2) rfl (Term.scope_num 1), hNum,
          TrialC.wcat_cast, TrialC.wcat_cast]
        rfl
      rw [hEnd, InstProg.eval_wordC]
      exact CertProg.accept_of_entry (Verifier.verifier_noParam false gsC)
        (Verifier.verifier_scope false gsC) (TrialC.isWord_cast word).1 (TrialC.isWord_cast one.encode).1
        (CertProg.word_leaf hWord)
    · rw [hQ]
      have hChecked := hTest M ρ
      simpa only [GroundCertificate.PrintsGraph, GroundCertificate.Prints, List.map_append,
        List.map_ofFn, Function.comp_def, Fn.eval_var, List.ofFn_succ, List.ofFn_zero,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil, Matrix.cons_val_zero,
        Matrix.cons_val_succ, hRun, xs, ρ] using hChecked
  have hOut := hPrinter M ρ (by simpa only [hVals] using hPremises)
  have hEnd : instanceM D xs = at₂M D n k :=
    CertProg.instanceM_append [n, k] [1] hD.2
  simpa only [hVals, hEnd, ρ] using hOut

/-- Apply the ground computation printer to the ordinary trace formula. -/
theorem ground_trace_printer (mode : StepProg.Mode) (m : List Bytes) (R : Formula)
    {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ) :
    let D := returnTraceTemplateWith mode verifier gsC m R U W a
    ∃ p : Fn 2, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k : M,
      sat (provOps M gsC) (cons n (cons k (fun _ => 0))) D →
      (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), p.eval ![n, k], at₂M D n k] = 1 :=
  ground_test_printer (returnTraceTemplateWith_shape mode verifier gsC m R hU hW a)
    (returnTemplateTestP mode m R U W a) (fun _ _ _ => sat_returnTemplateTestP mode m R U W a)

end CDEBot.Install
