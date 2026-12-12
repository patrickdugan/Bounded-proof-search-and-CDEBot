import CDEBot.Arith.CertificateSpecialization
import CDEBot.Arith.PackedProgram
import CDEBot.Install.Concrete

/-! Fixed PA proof templates and primitive-recursive ground instantiation. -/

namespace CDEBot.Install.GroundCertificate

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open CertProg (checkCP instanceM)

noncomputable abbrev verifier : Formula := Verifier.verifier false gsC

/-- The printer certifies the exact numeral instance of a formula. The programs in `values`
supply the numerals in slot order. -/
def Prints {k : ℕ} (F : Formula) (values : List (Fn k)) (printer : Fn k) : Prop :=
  ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ ρ : Fin k → M,
    (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), printer.eval ρ,
      instanceM F (values.map (·.eval ρ))] = 1

/-- The graph's value is appended after the input slots, in the order used by `graphOf`. -/
def PrintsGraph {k : ℕ} (f printer : Fn k) : Prop :=
  Prints (graphOf f.graph) (List.ofFn (fun i : Fin k => Fn.var i) ++ [f]) printer

theorem fixedCertificate {F : Formula} (hN : F.noParam = true) (hS : F.scope = 0)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      sat (provOps M gsC) (fun _ => 0) F) : ∃ w, decode w verifier gsC false = some F := by
  have hProof : (dC []).Thm F := (thm_iff (d := dC []) rfl).mpr
    (paThm_tr_of_sat graphProvider_gsC hN hS h)
  obtain ⟨p, hp⟩ := (certLaws_dC []).base hS hN hProof
  exact ⟨baseWord F p, Lob.decode_baseWord hS hN hp⟩

/-- Quote a single fixed universally valid implication or arithmetic identity. -/
theorem universalCertificate {F : Formula} {arity : ℕ}
    (hN : F.noParam = true) (hS : F.scope ≤ arity)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ ρ : ℕ → M, sat (provOps M gsC) ρ F) :
    ∃ w, decode w verifier gsC false = some (foralln arity F) := by
  apply fixedCertificate (by simpa using hN)
    (by rw [Formula.scope_foralln]; exact Nat.sub_eq_zero_of_le hS)
  intro M _ _
  exact (sat_foralln (provOps M gsC) (fun _ => 0) arity F).mpr (fun ρ _ => h M ρ)

/-- Instantiate a fixed theorem at values computed by primitive-recursive programs. -/
theorem specializeCertificate {k : ℕ} {F : Formula} (values : List (Fn k))
    (hN : F.noParam = true) (hS : F.scope ≤ values.length)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ ρ : ℕ → M, sat (provOps M gsC) ρ F) :
    ∃ printer : Fn k, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ ρ : Fin k → M,
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), printer.eval ρ,
        instanceM F (values.reverse.map (·.eval ρ))] = 1 := by
  obtain ⟨word, hWord⟩ := universalCertificate hN hS h
  let result := CertProg.specializeManyP F word values
  refine ⟨result.2, fun M _ _ ρ => ?_⟩
  obtain ⟨hEnd, hCheck⟩ := CertProg.specializeManyP_accept (vf := verifier) (gs := gsC)
    (Verifier.verifier_noParam false gsC) (Verifier.verifier_scope false gsC) hN ρ values hS hWord
  rw [← hEnd]
  exact hCheck

/-- Specialize a fixed rule and attach one ground certificate for each premise. -/
theorem implicationPrinter {k : ℕ} {F : Formula} (values : List (Fn k))
    (premises : List (Formula × Fn k)) (hF : F.noParam = true ∧ F.scope ≤ values.length)
    (hS : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ values.length)
    (hRule : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ ρ : ℕ → M,
      sat (provOps M gsC) ρ (chain (premises.map Prod.fst) F)) :
    ∃ printer : Fn k, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ ρ : Fin k → M,
      (∀ p ∈ premises,
        (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), p.2.eval ρ,
          instanceM p.1 (values.reverse.map (·.eval ρ))] = 1) →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), printer.eval ρ,
        instanceM F (values.reverse.map (·.eval ρ))] = 1 := by
  have hChain := CertProg.chain_shape hF (premises.map Prod.fst) fun P hP => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
    exact hS p hp
  obtain ⟨rule, hRuleCheck⟩ := specializeCertificate values hChain.1 hChain.2 hRule
  refine ⟨CertProg.applyPremisesP values F premises rule, fun M _ _ ρ hInput => ?_⟩
  exact CertProg.applyPremisesP_accept (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC) ρ values premises rule hF hS hInput (hRuleCheck M ρ)

section Recursion

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def runChecker (vf word endCode : M) : M :=
  (checkCP false (TrProg.gsCode gsC)).eval ![vf, word, endCode]

private instance : 𝚺ᴬ₁-Function₃ (runChecker : M → M → M → M) :=
  (Fn.defined₃ (checkCP false (TrProg.gsCode gsC)) fun _ _ _ => rfl).to_definable

/-- A verified zero clause and a transformation of each accepted predecessor word verify
the recursive printer on every counter in the model. -/
theorem check_recursion {k : ℕ} (base : Fn k) (step : Fn (k + 2)) (endCode : Fn (k + 1))
    (ρ : Fin k → M) (n : M)
    (hBase : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
      base.eval ρ, endCode.eval (0 :> ρ)] = 1)
    (hStep : ∀ i old : M,
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), old,
        endCode.eval (i :> ρ)] = 1 →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
        step.eval (old :> i :> ρ), endCode.eval ((i + 1) :> ρ)] = 1) :
    (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
      (Fn.prec base step).eval (n :> ρ), endCode.eval (n :> ρ)] = 1 := by
  let proofAt (i : M) := (Fn.prec base step).eval (i :> ρ)
  let endAt (i : M) := endCode.eval (i :> ρ)
  have : 𝚺ᴬ₁-Function₁ proofAt := Fn.eval_head_definable (Fn.prec base step) ρ
  have : 𝚺ᴬ₁-Function₁ endAt := Fn.eval_head_definable endCode ρ
  let v := (wordnum verifier.encode : M)
  change runChecker v (proofAt n) (endAt n) = 1
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    have hZero : proofAt 0 = base.eval ρ := Fn.eval_prec_zero base step ρ
    rw [hZero]
    exact hBase
  case succ i ih =>
    have hSucc : proofAt (i + 1) = step.eval (proofAt i :> i :> ρ) :=
      Fn.eval_prec_succ base step ρ i
    rw [hSucc]
    exact hStep i (proofAt i) ih

end Recursion

end CDEBot.Install.GroundCertificate
