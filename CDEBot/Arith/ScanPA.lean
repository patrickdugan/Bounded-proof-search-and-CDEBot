import CDEBot.Arith.BoundedSearch
import CDEBot.Arith.Registry
import CDEBot.Arith.TemplatePA
import CDEBot.Arith.Uniform

/-!
# Uniform closed scan correctness in PA

The free slots of the search formulas are the end code (slot zero) and the budget
(slot one). Quantifying both gives the object-language form of Appendix A.2.
-/

namespace CDEBot.Arith.BoundedSearch

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Verifier (verifier verifier_noParam verifier_scope VerifierIff)
open TrialA (Fn)

private def scanArgs (vf : Formula) : Fin 3 → Term :=
  ![.var 2, .num (wordnum vf.encode), .var 1]

private def scanHits (scan : Fn 3) (vf : Formula) : Formula :=
  .ex (.and (.lt (.num 0) (.var 0))
    ((graphOf scan.graph).many (List.ofFn (scanArgs vf) ++ [.var 0])))

private def boundedCertificate (vf : Formula) : Formula :=
  .ex (.and (.lt (.len (.var 0)) (.succ (.var 2))) (vf.many [.var 0, .var 1]))

private def scanSentence (scan : Fn 3) (vf : Formula) : Formula :=
  .all (.all (iff (scanHits scan vf) (boundedCertificate vf)))

private theorem scanSentence_pa (scan : Fn 3) (vf : Formula)
    (hn : vf.noParam = true) (hs : vf.scope ≤ 2)
    (hV : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], VerifierIff M gsC vf)
    (hScanSpec : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k e : M,
      scan.eval ![k, (wordnum vf.encode : M), e] ≠ 0 ↔
        ∃ w, TrialC.wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gsC)).eval
          ![(wordnum vf.encode : M), w, e] = 1) :
    paThm (tr gsC (scanSentence scan vf)) := by
  have hG := graphOf_props scan.graph
  have hScanN : ((scanHits scan vf).noParam = true) := by
    have h := Formula.noParam_many hG.2.1
      (args := List.ofFn (scanArgs vf) ++ [.var 0]) (by simp [scanArgs, List.ofFn_succ, Term.noParam,
        Term.noParam_of_ordinary, Term.ordinary_num])
    simpa [scanHits, Formula.noParam, Term.noParam] using h
  have hCertN : (boundedCertificate vf).noParam = true := by
    have h := Formula.noParam_many hn
      (args := [.var 0, .var 1]) (by simp [Term.noParam])
    simpa [boundedCertificate, Formula.noParam, Term.noParam] using h
  have hScanS : (scanHits scan vf).scope ≤ 2 := by
    have h := Formula.scope_many_le (B := 3) (args := List.ofFn (scanArgs vf) ++ [.var 0])
      (by simpa using hG.2.2) (by simp [scanArgs, List.ofFn_succ, Term.scope, Term.scope_num])
    simp only [scanHits, Formula.scope, Term.scope, Term.scope_num]
    omega
  have hCertS : (boundedCertificate vf).scope ≤ 2 := by
    have h := Formula.scope_many_le (B := 2) (args := [.var 0, .var 1])
      hs (by simp [Term.scope])
    simp only [boundedCertificate, Formula.scope, Term.scope]
    omega
  apply paThm_tr_of_sat graphProvider_gsC
  · simp [scanSentence, iff, Formula.noParam, hScanN, hCertN]
  · simp only [scanSentence, iff, Formula.scope]
    omega
  intro M _ _ k e
  have hScan : sat (provOps M gsC) (cons e (cons k fun _ => 0)) (scanHits scan vf) ↔
      scan.eval ![k, (wordnum vf.encode : M), e] ≠ 0 := by
    simp only [scanHits, sat, tval_num, tval, cons_zero]
    have hGraph (r : M) := sat_programGraph (provOps M gsC) (cons r (cons e (cons k fun _ => 0)))
      scan (scanArgs vf) (.var 0)
    have hArg (r : M) : (fun i : Fin 3 => tval (provOps M gsC) (cons r (cons e (cons k fun _ => 0)))
        (scanArgs vf i)) = ![k, (wordnum vf.encode : M), e] := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun n => n.elim0) l) j) i <;>
        simp [scanArgs, tval, tval_num, cons_zero, cons_succ]
    constructor
    · rintro ⟨r, hr, h⟩
      have he := hGraph r |>.mp h
      rw [hArg, tval, cons_zero] at he
      exact he ▸ ne_of_gt hr
    · intro h
      refine ⟨_, pos_iff_ne_zero.mpr h, (hGraph _).mpr ?_⟩
      rw [hArg, tval, cons_zero]
  have hCert : sat (provOps M gsC) (cons e (cons k fun _ => 0)) (boundedCertificate vf) ↔
      ∃ w, TrialC.wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum vf.encode : M), w, e] = 1 := by
    simp only [boundedCertificate, sat, tval, cons_zero, cons_succ,
      Verifier.provOps_len graphProvider_gsC concreteOps_gsC, lt_succ_iff_le]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [sat_many_env _ _ _ _ hs, (hV M).iff]
    simp [envM, tval, cons_zero, cons_succ]
  exact ⟨fun h => hCert.mpr ((hScanSpec M k e).mp (hScan.mp h)),
    fun h => hScan.mpr ((hScanSpec M k e).mpr (hCert.mp h))⟩

/-- The closed scan succeeds exactly when a word within budget certifies the end code. -/
noncomputable def scanCorrectness : Formula :=
  scanSentence (scanP (TrProg.gsCode gsC)) (verifier false gsC)

@[headline] theorem scanCorrectness_pa : paThm (tr gsC scanCorrectness) :=
  scanSentence_pa (scanP (TrProg.gsCode gsC)) (verifier false gsC)
    (verifier_noParam false gsC) (verifier_scope false gsC)
    (fun M _ _ => Verifier.verifierIff graphProvider_gsC M)
    (fun M _ _ k e => scanP_hit (TrProg.gsCode gsC) k (wordnum (verifier false gsC).encode : M) e)

end CDEBot.Arith.BoundedSearch
