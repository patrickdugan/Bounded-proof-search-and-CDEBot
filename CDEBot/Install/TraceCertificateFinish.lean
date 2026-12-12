import CDEBot.Install.TraceReplay

/-! Finish an exact return certificate from a certificate of the trace existential. -/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

private theorem taut_iff_mpr (F G : Formula) : PropTaut (.imp (iff F G) (.imp G F)) := by
  intro v
  simp only [propVal, iff]
  cases propVal v F <;> cases propVal v G <;> rfl

private theorem close_certificate_implication {m : List Bytes} {F G : Formula}
    (hN : (Formula.imp F G).noParam = true) (hS : (Formula.imp F G).scope ≤ 1)
    (hImp : (dC m).Thm (.all (.imp F G))) :
    ∃ finish : Fn 2, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w : M,
      (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dC m).vf.encode : M), w, CertProg.atM F k] = 1 →
      (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dC m).vf.encode : M), finish.eval ![k, w], CertProg.atM G k] = 1 := by
  have hClosed : (Formula.all (.imp F G)).scope = 0 := Nat.sub_eq_zero_of_le hS
  obtain ⟨p, hp⟩ := (certLaws_dC m).base hClosed hN hImp
  have hWord : decode (baseWord (.all (.imp F G)) p) (dC m).vf gsC false =
      some (.all (.imp F G)) := Lob.decode_baseWord hClosed hN hp
  refine ⟨CertProg.transformP F G (baseWord (.all (.imp F G)) p), ?_⟩
  intro M _ _ k w hw
  rw [CertProg.eval_transformP hN]
  exact CertProg.transformM_accept (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC) hS hN hWord hw

/-- Once the existential trace graph has an accepted certificate, this primitive-recursive
finishing operation produces an accepted certificate with the exact literal return end. -/
theorem finish_trace_certificate (m : List Bytes) {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ) :
    let F := Formula.ex (returnTraceTemplate .closed (dC m).vf gsC m U W a)
    let Z := (dC m).ret.many [U, W, Term.num a]
    ∃ finish : Fn 2, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w : M,
      (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dC m).vf.encode : M), w, CertProg.atM F k] = 1 →
      (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dC m).vf.encode : M), finish.eval ![k, w], CertProg.atM Z k] = 1 := by
  let d := dC m
  let D := returnTraceTemplate .closed d.vf gsC m U W a
  let F := Formula.ex D
  let Z := d.ret.many [U, W, Term.num a]
  obtain ⟨hDN, hDS⟩ := returnTraceTemplate_shape .closed d.vf gsC m hU hW a
  have hFS : F.scope ≤ 1 := Nat.sub_le_sub_right hDS 1
  have hZN : Z.noParam = true := Lob.Formula.noParam_many (retFormula_noParam .closed d.vf gsC m)
    (by simp [hU.1, hW.1])
  have hZS : Z.scope ≤ 1 := Lob.Formula.scope_many_le (retFormula_scope .closed d.vf gsC m)
    (by simp [hU.2, hW.2])
  have hFN : F.noParam = true := hDN
  have hN : (Formula.imp F Z).noParam = true := by simp only [Formula.noParam, hFN, hZN, Bool.and_self]
  have hS : (Formula.imp F Z).scope ≤ 1 := Nat.max_le.mpr ⟨hFS, hZS⟩
  have hEq : d.Thm (.all (iff Z F)) := (thm_iff rfl).mpr
    (returnTraceTemplate_pa graphProvider_gsC .closed d.vf m hU hW a)
  have hElim : d.Thm (.all (.imp (iff Z F) (.imp F Z))) :=
    (certLaws_dC m).taut
      (by simp only [iff, Formula.scope, max_le_iff, hFS, hZS, and_self])
      (by simp only [iff, Formula.noParam, hFN, hZN, Bool.and_self]) (taut_iff_mpr Z F)
  exact close_certificate_implication (m := m) hN hS ((certLaws_dC m).allMp hElim hEq)

end CDEBot.Install
