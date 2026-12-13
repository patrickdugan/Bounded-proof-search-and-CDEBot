import CDEBot.Install.TraceGround
import CDEBot.Install.OrderedPA
import CDEBot.Install.TraceCertificateFinish

/-! PA replay of trace certificates and consistency of common-default ladder agreement. -/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open CDEBot.Guest CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open CertProg (checkCP at₂M)
open GroundCertificate (verifier)

attribute [local irreducible] checkCP Fn.eval gsC tr SelectorReturn.traceP

private def acceptingGraph (test : Fn 2) : Formula :=
  (graphOf test.graph).many [.var 0, .var 1, Term.num 1]

private theorem acceptingGraph_shape (test : Fn 2) :
    (acceptingGraph test).noParam = true ∧ (acceptingGraph test).scope ≤ 2 := by
  obtain ⟨_, hN, hS⟩ := graphOf_props test.graph
  exact ⟨Lob.Formula.noParam_many hN (by simp [Term.noParam]),
    Lob.Formula.scope_many_le hS (by simp [Term.scope, Term.scope_num])⟩

private theorem sat_acceptingGraph {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (test : Fn 2) (o : Ops M) (n k : M) :
    sat o (cons n (cons k (fun _ => 0))) (acceptingGraph test) ↔ test.eval ![n, k] = 1 := by
  have hScope := (graphOf_props test.graph).2.2
  rw [acceptingGraph, sat_many_env _ _ _ _ hScope, GroundCertificate.sat_program_graph test]
  simp only [List.map_cons, List.map_nil, tval_num, tval, cons_zero, cons_succ, Nat.cast_one]
  let args := envM [n, k, (1 : M)]
  have hArgs : (fun i : Fin 2 => args i) = ![n, k] := by
    funext i
    fin_cases i <;> rfl
  have hOut : args 2 = 1 := rfl
  change args 2 = test.eval (fun i : Fin 2 => args i) ↔ test.eval ![n, k] = 1
  rw [hArgs, hOut]
  exact eq_comm

/-- The graph of the shared count test at the supplied source terms, with output one. -/
noncomputable def sharedTraceTemplate (m : List Bytes) (U W : Term) (a : ℕ) : Formula :=
  acceptingGraph (traceTemplateTestP (SelectorReturn.traceP gsC) m (dShared m).ret U W a)

theorem sharedTraceTemplate_shape (m : List Bytes) (U W : Term) (a : ℕ) :
    (sharedTraceTemplate m U W a).noParam = true ∧ (sharedTraceTemplate m U W a).scope ≤ 2 :=
  acceptingGraph_shape _

theorem sat_sharedTraceTemplate {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (m : List Bytes) (U W : Term) (a : ℕ) (n k : M) :
    let trace := SelectorReturn.traceP gsC
    sat (provOps M gsC) (cons n (cons k (fun _ => 0))) (sharedTraceTemplate m U W a) ↔
      (traceTemplateTestP trace m (dShared m).ret U W a).eval ![n, k] = 1 :=
  sat_acceptingGraph _ _ n k

attribute [local irreducible] sharedTraceTemplate

private theorem counts_iff_graph {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (trace : Fn 3) (m : List Bytes) (R : Formula) (U W : Term) (a : ℕ) (k : M) :
    let o := provOps M gsC
    let ρ := cons k (fun _ => 0)
    (∃ n, trace.eval ![returnDataM verifier gsC m (wordnum R.encode : M)
      (tval o ρ U) (tval o ρ W), n, (a : M)] = 1) ↔
      ∃ n, sat o (cons n ρ) (acceptingGraph (traceTemplateTestP trace m R U W a)) := by
  apply exists_congr
  intro n
  rw [← eval_traceTemplateTestP trace m R U W a n k]
  exact (sat_acceptingGraph (traceTemplateTestP trace m R U W a) (provOps M gsC) n k).symm

private theorem template_equation_of_counts {gs : List Formula} (hP : GraphProvider gs)
    (R D : Formula) (hRn : R.noParam = true) (hRs : R.scope ≤ 3)
    (hD : D.noParam = true ∧ D.scope ≤ 2) {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ)
    (hCount : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k : M,
      let o := provOps M gs
      let ρ := cons k (fun _ => 0)
      sat o (envM [tval o ρ U, tval o ρ W, (a : M)]) R ↔ ∃ n, sat o (cons n ρ) D) :
    paThm (tr gs (.all (iff (R.many [U, W, Term.num a]) (.ex D)))) := by
  let Z := R.many [U, W, Term.num a]
  have hZn : Z.noParam = true := Lob.Formula.noParam_many hRn (by simp [hU.1, hW.1])
  have hZs : Z.scope ≤ 1 := Lob.Formula.scope_many_le hRs (by simp [hU.2, hW.2])
  have hEx : (Formula.ex D).scope ≤ 1 := Nat.sub_le_sub_right hD.2 1
  refine paThm_tr_of_sat hP (F := .all (iff Z (.ex D))) ?_ ?_ ?_
  · simp only [iff, Formula.noParam, hZn, hD.1, Bool.and_self]
  · exact Nat.sub_eq_zero_of_le (Nat.max_le.mpr
      ⟨Nat.max_le.mpr ⟨hZs, hEx⟩, Nat.max_le.mpr ⟨hEx, hZs⟩⟩)
  intro M _ _ k
  let o := provOps M gs
  let ρ := cons k (fun _ => 0)
  have hZ : sat o ρ Z ↔ sat o ρ (.ex D) := by
    rw [show Z = R.many [U, W, Term.num a] from rfl, sat_many_env o ρ _ _ hRs]
    simp only [List.map_cons, List.map_nil, tval_num]
    exact hCount M k
  exact ⟨hZ.mp, hZ.mpr⟩

private theorem sharedTrace_equation (m : List Bytes) {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ) :
    let Z := (dShared m).ret.many [U, W, Term.num a]
    paThm (tr gsC (.all (iff Z (.ex (sharedTraceTemplate m U W a))))) := by
  refine template_equation_of_counts graphProvider_gsC (dShared m).ret (sharedTraceTemplate m U W a)
    (SelectorReturn.retFormula_noParam gsC m) (SelectorReturn.retFormula_scope gsC m)
    (sharedTraceTemplate_shape m U W a) hU hW a ?_
  intro M _ _ k
  let o := provOps M gsC
  let ρ := cons k (fun _ => 0)
  let e := envM [tval o ρ U, tval o ρ W, (a : M)]
  have h := counts_iff_graph (SelectorReturn.traceP gsC) m (dShared m).ret U W a k
  unfold sharedTraceTemplate
  exact (SelectorReturn.ret_model graphProvider_gsC e m).trans h

private theorem shared_ground_trace_printer (m : List Bytes) (U W : Term) (a : ℕ) :
    ∃ p : Fn 2, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k : M,
      sat (provOps M gsC) (cons n (cons k (fun _ => 0))) (sharedTraceTemplate m U W a) →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), p.eval ![n, k],
        at₂M (sharedTraceTemplate m U W a) n k] = 1 :=
  ground_test_printer (sharedTraceTemplate_shape m U W a)
    (traceTemplateTestP (SelectorReturn.traceP gsC) m (dShared m).ret U W a)
    (fun _ _ _ => sat_sharedTraceTemplate m U W a)

private theorem finish_ground_trace (m : List Bytes) {D Z : Formula}
    (hD : D.noParam = true ∧ D.scope ≤ 2) (hZ : Z.noParam = true ∧ Z.scope ≤ 1)
    (hEq : paThm (tr gsC (.all (iff Z (.ex D))))) (ground : Fn 2)
    (hg : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k : M,
      sat (provOps M gsC) (cons n (cons k (fun _ => 0))) D →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), ground.eval ![n, k],
        at₂M D n k] = 1) :
    ∃ p : Fn 2, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k : M,
      sat (provOps M gsC) (cons n (cons k (fun _ => 0))) D →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), p.eval ![n, k],
        CertProg.atM Z k] = 1 := by
  obtain ⟨finish, hf⟩ := finish_trace_witness_of_equation m hD hZ hEq
  refine ⟨.call₃ finish (.var 0) (.var 1) ground, fun M _ _ n k h => ?_⟩
  simp only [Fn.eval_call₃, Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hf M n k (ground.eval ![n, k]) (hg M n k h)

/-- Lemma A.3, the primitive-recursive certificate printer at the shared return code. -/
@[headline] theorem return_replay_printer (m : List Bytes) {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ) :
    let Z := (dShared m).ret.many [U, W, Term.num a]
    ∃ p : Fn 2, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k : M,
      sat (provOps M gsC) (cons n (cons k (fun _ => 0))) (sharedTraceTemplate m U W a) →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), p.eval ![n, k],
        CertProg.atM Z k] = 1 := by
  let Z := (dShared m).ret.many [U, W, Term.num a]
  have hD := sharedTraceTemplate_shape m U W a
  have hZ : Z.noParam = true ∧ Z.scope ≤ 1 :=
    ⟨Lob.Formula.noParam_many (SelectorReturn.retFormula_noParam gsC m) (by simp [hU.1, hW.1]),
      Lob.Formula.scope_many_le (SelectorReturn.retFormula_scope gsC m) (by simp [hU.2, hW.2])⟩
  obtain ⟨ground, hg⟩ := shared_ground_trace_printer m U W a
  exact finish_ground_trace m hD hZ (sharedTrace_equation m hU hW a) ground hg

private theorem replay_pa_of_printer (m : List Bytes) {D Z : Formula}
    (hD : D.noParam = true) (hZ : Z.noParam = true ∧ Z.scope ≤ 1)
    (hEq : paThm (tr gsC (.all (iff Z (.ex D))))) (printer : Fn 2)
    (hPrinter : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k : M,
      sat (provOps M gsC) (cons n (cons k (fun _ => 0))) D →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), printer.eval ![n, k],
        CertProg.atM Z k] = 1) :
    (dShared m).Thm (.all (.imp Z (certifiedAt Z))) := by
  have hCert := certifiedAt_shape Z
  apply (thm_iff (d := dShared m) rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC (F := .all (.imp Z (certifiedAt Z))) ?_ ?_ ?_
  · exact Bool.and_eq_true_iff.mpr ⟨hZ.1, hCert.1⟩
  · exact Nat.sub_eq_zero_of_le (Nat.max_le.mpr ⟨hZ.2, hCert.2⟩)
  intro M _ _ k hReturn
  obtain ⟨n, hn⟩ := (certificate_exists_iff hD hZ.1 hEq k).mp hReturn
  exact (sat_certifiedAt hZ.1 k (fun _ => 0)).mpr ⟨printer.eval ![n, k], hPrinter M n k hn⟩

/-- Lemma A.3 in PA, uniformly at every budget with the literal shared return end. -/
@[headline] theorem return_trace_replay_pa (m : List Bytes) {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ) :
    let Z := (dShared m).ret.many [U, W, Term.num a]
    (dShared m).Thm (.all (.imp Z (certifiedAt Z))) := by
  let Z := (dShared m).ret.many [U, W, Term.num a]
  have hZ : Z.noParam = true ∧ Z.scope ≤ 1 :=
    ⟨Lob.Formula.noParam_many (SelectorReturn.retFormula_noParam gsC m) (by simp [hU.1, hW.1]),
      Lob.Formula.scope_many_le (SelectorReturn.retFormula_scope gsC m) (by simp [hU.2, hW.2])⟩
  obtain ⟨printer, hPrinter⟩ := return_replay_printer m hU hW a
  exact replay_pa_of_printer m (sharedTraceTemplate_shape m U W a).1 hZ
    (sharedTrace_equation m hU hW a) printer hPrinter

/-- Both orientations of an ordered ladder pair use the uniform shared trace printer. -/
@[headline] theorem ladder_replay (m l r : List Bytes) : LadderReplay m l r := by
  intro a _
  exact return_trace_replay_pa m (ladderName_shape l) (ladderName_shape r) (Installed.aid a)

/-- Proposition 3.6 in PA with both trace-replay premises discharged. -/
@[headline] theorem ladder_consistency_equivalences {m l r : List Bytes} {a b : Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m)
    (ha : l.head? = some a) (hb : r.head? = some b) (hne : a ≠ b) (hDef : dflt l = dflt r) :
    let d := dShared m
    let Agr := agrees d.ret (ladderName l) (ladderName r)
    d.Thm (.imp checkerConsistent (.all Agr)) ∧
      d.Thm (.imp (.all Agr) (eventuallyAt Agr)) ∧
      d.Thm (.imp (eventuallyAt Agr) (cofinallyAt Agr)) ∧
      d.Thm (.imp (cofinallyAt Agr) checkerConsistent) :=
  ladder_consistency_equivalences_of_replay hm hm2 hl hr ha hb hne hDef
    (ladder_replay m l r) (ladder_replay m r l)

end CDEBot.Install
