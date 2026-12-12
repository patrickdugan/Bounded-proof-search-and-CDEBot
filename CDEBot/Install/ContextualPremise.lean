import CDEBot.Arith.ContextualTemplate
import CDEBot.Install.Concrete

/-!
# Reducing the contextual premise to interpreter traces (M22b)

The selected template and the exact return equations identify the two traces needed by the
bounded box. The trace hypothesis uses the installed interpreter in each orientation.
-/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialC (wlen)
open CertProg (atM checkCP)
open RunProg (trCP)
open LadderProg (ladderP)
open MenuProg (wordsCode)

/-- Model traces for the two accepting contextual calls imply the fixed-cutoff premise. -/
theorem contextualPremise_dC_of_traces (m : List Bytes) (i : ℕ)
    (htrace : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k t w : M,
      (7 : M) < k → wlen w ≤ k / 2 →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (dC m).vf.encode : M), w,
        atM (contextualTemplate (dC m) m i) k] = 1 →
      GoodProg.goodP.eval ![(Installed.menucode m : M), (i : M), k, t] = 1 →
      let d := dC m
      let s := ladderP.eval ![k, (wordsCode m : M)]
      let r := (wordnum d.retLoc.encode : M)
      let a := (Installed.aid (act m i) : M)
      (∃ n, (trCP .contextual).eval ![returnDataM d.vf gsC m r s t, n, a] = 1) ∧
        (∃ n, (trCP .contextual).eval ![returnDataM d.vf gsC m r t s, n, a] = 1)) :
    ContextualPremise (dC m) m i := by
  let d := dC m
  let P := contextualTemplate d m i
  have hR := retFormula_scope .contextual d.vf gsC m
  have hP := contextualTemplate_uniform d m i hR
  have hPp := contextualTemplate_noParam d m i (retFormula_noParam .contextual d.vf gsC m)
  have hboxp : (boxHalf d.vf P).noParam = true := Lob.boxDiv_noParam
    (Verifier.verifier_noParam false gsC) P 2
  have hboxs : (boxHalf d.vf P).scope ≤ 1 := Lob.boxDiv_scope
    (Verifier.verifier_scope false gsC) P 2
  have hnp : (Formula.imp (boxHalf d.vf P) P).noParam = true :=
    Bool.and_eq_true_iff.mpr ⟨hboxp, hPp⟩
  have hns : (Formula.imp (boxHalf d.vf P) P).scope ≤ 1 := Nat.max_le.mpr ⟨hboxs, hP.1⟩
  refine ⟨P, hP, (thm_iff rfl).mpr ?_⟩
  apply paThm_tr_of_sat graphProvider_gsC (Lob.tailForm_noParam hnp 7) (Lob.tailForm_scope hns 7)
  intro M _ _
  simp only [tailForm, sat, tval_num]
  intro k hk hbox
  obtain ⟨w, hlen, hcheck⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hPp 2 k (fun _ => 0)).mp hbox
  let s := ladderP.eval ![k, (wordsCode m : M)]
  let a := Installed.aid (act m i)
  let u := (ladderName m).shift 1 0
  dsimp only [P, contextualTemplate, contextualBody, sat]
  intro t hg
  let ρ := cons t (cons k (fun _ => 0))
  have hGood : GoodProg.goodP.eval ![(Installed.menucode m : M), (i : M), k, t] = 1 := by
    change (provOps M gsC).good (tval (provOps M gsC) ρ (Term.num (Installed.menucode m)))
      (tval (provOps M gsC) ρ (Term.num i)) k t = tval (provOps M gsC) ρ (Term.num 1) at hg
    rw [tval_num, tval_num, tval_num, Nat.cast_one, provOps_gsC_good] at hg
    exact hg
  have hk' : (7 : M) < k := by simpa only [tval, cons_zero, Nat.cast_ofNat] using hk
  have ⟨hL, hRt⟩ := htrace M k t w hk' hlen hcheck hGood
  have hu : tval (provOps M gsC) ρ u = s := calc
    _ = tval (provOps M gsC) (cons k (fun _ => 0)) (ladderName m) := tval_shift_one _ _ _ _
    _ = _ := ladderName_value m _
  have hρ : tval (provOps M gsC) ρ (.var 0) = t := rfl
  have hcode : (dC m).retLoc = retFormula .contextual d.vf gsC m := rfl
  rw [hcode] at hL hRt
  change sat (provOps M gsC) ρ (d.retLoc.many [u, .var 0, Term.num a]) ∧
    sat (provOps M gsC) ρ (d.retLoc.many [.var 0, u, Term.num a])
  constructor
  · rw [sat_many_env _ _ _ _ hR]
    change sat (provOps M gsC) _ (retFormula .contextual d.vf gsC m)
    rw [(retIff graphProvider_gsC M .contextual d.vf m).iff_]
    simpa only [List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
      hu, hρ, tval_num, a, s, d] using hL
  · rw [sat_many_env _ _ _ _ hR]
    change sat (provOps M gsC) _ (retFormula .contextual d.vf gsC m)
    rw [(retIff graphProvider_gsC M .contextual d.vf m).iff_]
    simpa only [List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
      hu, hρ, tval_num, a, s, d] using hRt

end CDEBot.Install
