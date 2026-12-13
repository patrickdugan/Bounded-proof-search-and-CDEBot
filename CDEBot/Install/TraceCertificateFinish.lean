import CDEBot.Arith.CertificateTransform
import CDEBot.Arith.JointPrintModel
import CDEBot.Install.Concrete

/-! Finish an exact return certificate from a certificate of the trace existential. -/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (fPrintM numcodeM)

private theorem at₂M_budget {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {F : Formula} (hF : F.scope ≤ 1) (n k : M) :
    CertProg.at₂M (F.many [.var 1]) n k = CertProg.atM F k := by
  let L : List (Option M) := [some (numcodeM n), some (numcodeM k)]
  have hL : ∀ i < L.length, ∃ c, L.getD i none = some c := by
    intro i hi
    change i < 2 at hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact ⟨numcodeM n, rfl⟩
    · exact ⟨numcodeM k, rfl⟩
  have hArg : ∀ t ∈ ([Term.var 1] : List Term), t.scope ≤ L.length := by
    intro t ht
    rcases List.mem_singleton.mp ht with rfl
    exact le_rfl
  have hVar : InstProg.tPrintM L 0 (.var 1) = numcodeM k :=
    InstProg.varM_some (n := 0) (i := 1) (by decide) rfl
  calc
    _ = fPrintM [some (InstProg.tPrintM L 0 (.var 1))] 0 F :=
      fPrintM_many_slots L hL [.var 1] hArg F hF
    _ = _ := congrArg (fun c => fPrintM [some c] 0 F) hVar

private theorem witness_implication_shape {F G : Formula}
    (hF : F.noParam = true ∧ F.scope ≤ 2) (hG : G.noParam = true ∧ G.scope ≤ 1) :
    let B := Formula.imp F (G.many [.var 1])
    B.noParam = true ∧ B.scope ≤ 2 := by
  have hN : (G.many [.var 1]).noParam = true :=
    Lob.Formula.noParam_many hG.1 (by simp [Term.noParam])
  have hS : (G.many [.var 1]).scope ≤ 2 := Lob.Formula.scope_many_le hG.2 (by simp [Term.scope])
  exact ⟨Bool.and_eq_true_iff.mpr ⟨hF.1, hN⟩, Nat.max_le.mpr ⟨hF.2, hS⟩⟩

private theorem close_witness_implication {m : List Bytes} {F G : Formula}
    (hF : F.noParam = true ∧ F.scope ≤ 2) (hG : G.noParam = true ∧ G.scope ≤ 1)
    (hImp : (dC m).Thm (.all (.all (.imp F (G.many [.var 1]))))) :
    ∃ finish : Fn 3, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k w : M,
      (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dC m).vf.encode : M), w, CertProg.at₂M F n k] = 1 →
      (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dC m).vf.encode : M), finish.eval ![n, k, w], CertProg.atM G k] = 1 := by
  let B := G.many [.var 1]
  let C := Formula.all (.all (.imp F B))
  obtain ⟨hN, hS⟩ := witness_implication_shape hF hG
  have hClosed : C.scope = 0 := Nat.sub_eq_zero_of_le (Nat.sub_le_sub_right hS 1)
  obtain ⟨p, hp⟩ := (certLaws_dC m).base hClosed hN hImp
  have hWord : decode (baseWord C p) (dC m).vf gsC false = some C :=
    Lob.decode_baseWord hClosed hN hp
  refine ⟨CertProg.transformAt₂P F B (baseWord C p), ?_⟩
  intro M _ _ n k w hw
  have hAccept := CertProg.transformAt₂P_accept n k w (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC) hS hN hWord hw
  simpa only [dC, B, at₂M_budget hG.2 n k] using hAccept

theorem certificate_exists_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {F G : Formula} (hF : F.noParam = true) (hG : G.noParam = true)
    (hProof : paThm (tr gsC (.all (iff G (.ex F))))) (k : M) :
    sat (provOps M gsC) (cons k (fun _ => 0)) G ↔
      ∃ n : M, sat (provOps M gsC) (cons n (cons k (fun _ => 0))) F := by
  let C := Formula.all (iff G (.ex F))
  have hN : C.noParam = true := by simp only [C, iff, Formula.noParam, hF, hG, Bool.and_self]
  have hEq : sat (provOps M gsC) (fun _ => 0) C :=
    (sat_tr (realizes graphProvider_gsC) C hN (fun _ => 0)).mp
      (sat_of_paThm hProof M _ _)
  exact ⟨(hEq k).1, (hEq k).2⟩

private theorem witness_implication_of_exists {m : List Bytes} {F G : Formula}
    (hF : F.noParam = true ∧ F.scope ≤ 2) (hG : G.noParam = true ∧ G.scope ≤ 1)
    (hEq : paThm (tr gsC (.all (iff G (.ex F))))) :
    (dC m).Thm (.all (.all (.imp F (G.many [.var 1])))) := by
  let B := G.many [.var 1]
  obtain ⟨hN, hS⟩ := witness_implication_shape hF hG
  have hClosed : (Formula.all (.all (.imp F B))).scope = 0 :=
    Nat.sub_eq_zero_of_le (Nat.sub_le_sub_right hS 1)
  apply (thm_iff (d := dC m) rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC (F := .all (.all (.imp F B))) hN hClosed fun M _ _ => ?_
  let o := provOps M gsC
  change ∀ k n : M, sat o (cons n (cons k (fun _ => 0))) F →
    sat o (cons n (cons k (fun _ => 0))) B
  intro k n hf
  have hg := (certificate_exists_iff hF.1 hG.1 hEq k).mpr ⟨n, hf⟩
  change sat o (cons n (cons k (fun _ => 0))) (G.many [.var 1])
  rw [sat_many_env _ _ _ _ hG.2]
  have hEnv : envM [k] = cons k (fun _ => 0) := by
    funext i; cases i <;> simp [envM, cons]
  simpa only [List.map_cons, List.map_nil, tval, cons_succ, cons_zero, hEnv] using hg

/-- Finish a literal return certificate directly from an accepted certificate of
the ground trace check at the supplied count and budget. -/
theorem finish_trace_witness_of_equation (m : List Bytes) {D Z : Formula}
    (hD : D.noParam = true ∧ D.scope ≤ 2) (hZ : Z.noParam = true ∧ Z.scope ≤ 1)
    (hEq : paThm (tr gsC (.all (iff Z (.ex D))))) :
    ∃ finish : Fn 3, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n k w : M,
      (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dC m).vf.encode : M), w, CertProg.at₂M D n k] = 1 →
      (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dC m).vf.encode : M), finish.eval ![n, k, w], CertProg.atM Z k] = 1 :=
  close_witness_implication (m := m) (F := D) (G := Z) hD hZ
    (witness_implication_of_exists (m := m) hD hZ hEq)

end CDEBot.Install
