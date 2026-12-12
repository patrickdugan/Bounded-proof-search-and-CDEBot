import CDEBot.Arith.Complete
import CDEBot.Arith.Return
import CDEBot.Arith.Registry
import CDEBot.Arith.Uniform
import CDEBot.Lob.Contextual
import CDEBot.Lob.Padded

/-!
# The concrete installation over PA (M21c)

The closed and contextual installations use the common verifier and the eight ground-symbol
graphs. Each mode has its own return formula. Lemmas 16 and 25 are inputs to the assembly of the
full `ConcreteInstallation`, as they are proved in M22.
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

/-- The separate padded installation, with the padded verifier in its return equation. -/
noncomputable def paddedC (m : List Bytes) : Installation :=
  .closed (verifier true gsC) gsC (retFormula .padded (verifier true gsC) gsC m) true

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

/-- The closed installation has both standard-model equations. -/
theorem standardModel_closed {m : List Bytes} (hm : Installed.menugood m = true) :
    StandardModel m false (dC m).vf (dC m).gs (dC m).closedI :=
  ⟨hm, groundSpec_gsC, Verifier.verifierSpec_closed gsC,
    returnSpec .closed (dC m).vf gsC m⟩

/-- The same verifier and the contextual return equation give the contextual standard model. -/
theorem standardModel_contextual {m : List Bytes} (hm : Installed.menugood m = true) :
    StandardModel m false (dC m).vf (dC m).gs (dC m).contextualI :=
  ⟨hm, groundSpec_gsC, Verifier.verifierSpec_closed gsC,
    returnSpec .contextual (dC m).vf gsC m⟩

/-- The standard model of the padded mode. -/
theorem standardModel_padded {m : List Bytes} (hm : Installed.menugood m = true) :
    StandardModel m true (verifier true gsC) gsC (paddedC m) :=
  ⟨hm, groundSpec_gsC, Verifier.verifierSpec_padded gsC,
    returnSpec .padded (verifier true gsC) gsC m⟩

/-- Assemble the full installation once the two scan lemmas are available. -/
theorem concreteInstallation_of {m : List Bytes} (hm : Installed.menugood m = true)
    (h16 : Lemma16 (dC m) m) (h25 : Lemma25 (dC m) m) : ConcreteInstallation m (dC m) :=
  ⟨rfl, graphProvider_gsC, certLaws_dC m, standardModel_closed hm,
    standardModel_contextual hm, h16, h25⟩

/-- Lemma 17 for the concrete installation. -/
theorem lemma17_dC (m : List Bytes) : HalfBudgetLifting (dC m) := Lob.lemma17 _ (certLaws_dC m)

/-- Lemma 26 for the concrete installation. A closed end elaborates at every frame, and an
accepted contextual end is a theorem of the installation. -/
theorem lemma26_dC (m : List Bytes) :
    (∀ w x, (dC m).contextualI.decode x (64 :: w) = (dC m).closedI.decode x w) ∧
      (∀ x w H, (dC m).contextualI.decode x w = some H → (dC m).Thm H) :=
  ⟨fun w x => Lob.lemma26.1 w x.1 x.2 _ _, Lob.lemma26.2 _ (certLaws_dC m)⟩

/-- The padded checker has an empty exception set. -/
theorem exceptions_padded_dC {m : List Bytes} (hm : Installed.menugood m = true) (k : ℕ) :
    exceptions (paddedC m) m k = ∅ :=
  Lob.exceptions_padded (standardModel_padded hm)

end CDEBot.Install
