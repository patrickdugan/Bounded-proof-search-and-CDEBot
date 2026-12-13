import CDEBot.Install.SearchFailure
import CDEBot.Arith.LadderModel
import CDEBot.Arith.LiteralRetraction

/-! Exact-end PA certificates for standard closed return traces. -/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Interpreter CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

private def certInstanceArgs (code : ℕ) : List Term := [.var 0, .inst (Term.num code) (.var 1)]

/-- An unbounded certificate with the literal budget instance as its end. -/
noncomputable def certifiedAt (F : Formula) : Formula :=
  .ex ((Verifier.verifier false gsC).many (certInstanceArgs (wordnum F.encode)))

private theorem certInstance_shape (vf : Formula) (hn : vf.noParam = true) (hs : vf.scope ≤ 2)
    (code : ℕ) : (Formula.ex (vf.many (certInstanceArgs code))).noParam = true ∧
      (Formula.ex (vf.many (certInstanceArgs code))).scope ≤ 1 := by
  have hN : (vf.many (certInstanceArgs code)).noParam = true :=
    Lob.Formula.noParam_many (args := certInstanceArgs code) hn (by simp [certInstanceArgs, Term.noParam])
  have hS : (vf.many (certInstanceArgs code)).scope ≤ 2 :=
    Lob.Formula.scope_many_le (B := 2) (args := certInstanceArgs code) hs
      (by simp [certInstanceArgs, Term.scope, Term.scope_num])
  exact ⟨hN, Nat.sub_le_sub_right hS 1⟩

theorem certifiedAt_shape (F : Formula) : (certifiedAt F).noParam = true ∧ (certifiedAt F).scope ≤ 1 :=
  certInstance_shape (Verifier.verifier false gsC) (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC) (wordnum F.encode)

theorem sat_certifiedAt {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {F : Formula} (hF : F.noParam = true) (k : M) (ρ : ℕ → M) :
    sat (provOps M gsC) (cons k ρ) (certifiedAt F) ↔
      ∃ w, (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (Verifier.verifier false gsC).encode : M), w, CertProg.atM F k] = 1 := by
  simp only [certifiedAt, sat]
  apply exists_congr
  intro w
  have hs : (Verifier.verifier false gsC).scope ≤ (certInstanceArgs (wordnum F.encode)).length :=
    Verifier.verifier_scope false gsC
  rw [sat_many_env _ _ _ _ hs, (Verifier.verifierIff graphProvider_gsC M).iff]
  simp only [certInstanceArgs, envM, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    tval, cons_zero, cons_succ, tval_num, Verifier.provOps_inst graphProvider_gsC concreteOps_gsC,
    CertProg.instM_cast_atM hF]

end CDEBot.Install
