import CDEBot.Arith.Complete
import CDEBot.Arith.Return
import CDEBot.Arith.Registry
import CDEBot.Arith.Uniform
import CDEBot.Lob.Logarithmic
import CDEBot.Lob.Quotation
import CDEBot.Lob.Scan

/-!
# The concrete installation over PA

The installation `dC m` uses PA provability, the common verifier and the eight ground-symbol
graphs. Its closed and contextual modes each have their own return formula. `certLaws_dC` proves
that it satisfies the certificate calculus `CertLaws`.
-/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Arith.StepProg
open CDEBot.Bytes CDEBot.Surface CDEBot.Claims CDEBot.Interpreter
open Verifier (verifier)

/-- The concrete closed and contextual installation for a fixed menu. -/
noncomputable def dC (m : List Bytes) : LobData where
  prov := paProv
  vf := verifier false gsC
  gs := gsC
  ret := retFormula .closed (verifier false gsC) gsC m
  retLoc := retFormula .contextual (verifier false gsC) gsC m

/-- The concrete PA installation satisfies the certificate calculus. -/
theorem certLaws_dC (m : List Bytes) : CertLaws (dC m) := by
  have hP : GraphProvider (dC m).gs := graphProvider_gsC
  have hpa : (dC m).prov = paProv := rfl
  have hv : (dC m).vf = verifier false (dC m).gs := rfl
  have ⟨hvN, hvS⟩ := Verifier.certLaws_wf_vf false gsC
  have ⟨hx, hy⟩ := retFormula_frees .closed (dC m).vf gsC m
  have ⟨hx', hy'⟩ := retFormula_frees .contextual (dC m).vf gsC m
  exact {
    wf := ⟨hvN, hvS, retFormula_noParam .closed _ _ _, retFormula_scope .closed _ _ _,
      retFormula_noParam .contextual _ _ _, retFormula_scope .contextual _ _ _, hx, hy, hx', hy'⟩
    mp := thm_mp hpa
    allMp := thm_allMp hpa
    taut := thm_taut hpa hP
    spec := thm_spec hpa hP
    ltMono := thm_ltMono hpa hP
    groundEq := thm_groundEq hpa hP
    groundLt := thm_groundLt hpa hP
    erasure := Verifier.certLaws_erasure hpa hP hv
    base := thm_base hpa
    diag := certLaws_diag hpa hP
    uniform := Verifier.certLaws_uniform hpa hP concreteOps_gsC hv }

end CDEBot.Install
