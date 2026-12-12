import CDEBot.Install.Concrete
import CDEBot.Arith.ScanModel
import CDEBot.Lob.BoundedTransform

/-!
# Transforming an accepted closed word in the concrete installation (M22c and M22d)

The fixed logical implication yields the same specialization and modus ponens scheme for
every input certificate. The model form of uniform acceptance supplies the word and its bound.
-/

namespace CDEBot.Install

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open CDEBot.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (checkCP atM)
open Verifier (verifier verifier_noParam verifier_scope)
open TrialC (wlen)

/-- Interpret a verified halt as the literal closed return at the budget. -/
theorem sat_closed_of_halt {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (m : List Bytes) (k : M) (F G : Term) (f g l : M) (u : ℕ)
    (hF : tval (provOps M gsC) (cons k (fun _ => 0)) F = f)
    (hG : tval (provOps M gsC) (cons k (fun _ => 0)) G = g)
    (hf : TrialC.IsWord f) (hg : TrialC.IsWord g) (hpos : 0 < (u : M)) (hle : (u : M) ≤ (m.length : M))
    (he : RunProg.iterM .closed l (returnDataM (dC m).vf gsC m (wordnum (dC m).ret.encode : M) f g)
      (pair 0 0) = pair 5 (u : M)) :
    sat (provOps M gsC) (cons k (fun _ => 0)) ((dC m).ret.many [F, G, Term.num u]) := by
  let d := dC m
  let args := [F, G, Term.num u]
  have hs : d.ret.scope ≤ args.length := retFormula_scope .closed d.vf gsC m
  change sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many args)
  rw [sat_many_env _ _ _ _ hs]
  change sat (provOps M gsC) _ (retFormula .closed d.vf gsC m)
  rw [(retIff graphProvider_gsC M .closed d.vf m).iff_]
  simp only [args, List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
    hF, hG, tval_num]
  exact ⟨l, RunProg.trCP_of_halt .closed d.vf d.ret gsC m f g l (u : M) hf hg hpos hle he⟩

/-- In a model of PA, the half-budget bound implies the full-budget bound. -/
theorem model_half_le {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : M) :
    k / 2 ≤ k := calc
  k / 2 = 1 * (k / 2) := (one_mul _).symm
  _ ≤ 2 * (k / 2) := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  _ ≤ k := Arithmetic.mul_div_le k 2

/-- A fixed logical implication sends a half-budget input to an accepted full-budget word
beyond the cutoff of its scheme. -/
theorem closed_transform_model (m : List Bytes) {P Q : Formula}
    (hs : (Formula.imp P Q).scope ≤ 1) (hn : (Formula.imp P Q).noParam = true)
    (ht : PropTaut (.imp P Q)) :
    ∃ K : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w : M,
      (K : M) < k → wlen w ≤ k / 2 →
      (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), w, atM P k] = 1 →
      ∃ w' : M, wlen w' ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), w', atM Q k] = 1 := by
  let d := dC m
  obtain ⟨p, hp, hm⟩ := Lob.implication_scheme (certLaws_dC m) hs hn ht
  let S := Scheme.mp (.spec (.word (baseWord (.all (.imp P Q)) p))) .hole
  have hS : S.typed d.vf d.gs P 2 = some Q := hp
  have hcount : (S.printer d.vf d.gs P 2).lam.m = 1 := hm
  have hmult : (S.printer d.vf d.gs P 2).lam.m * 1 < 2 := by rw [hcount]; decide
  have hP : P.noParam = true := (Bool.and_eq_true_iff.mp hn).1
  have hscope : P.scope ≤ 1 := (Nat.max_le.mp hs).1
  refine ⟨S.cutoff d.vf d.gs P 2 1, fun M _ _ k w hK hlen hcheck => ?_⟩
  obtain ⟨hw, hentry⟩ := CertProg.input_leaf hcheck
  obtain ⟨hl, hc⟩ := CertProg.scheme_accept (D := 2) (D' := 1)
    (verifier_noParam false gsC) (verifier_scope false gsC) hP hscope (by decide) le_rfl
    S hmult hS hw hK (fun _ => ⟨hentry, hlen⟩)
  exact ⟨_, by simpa using hl, hc⟩

/-- Lemma 2.2 in PA. The original word fits at full budget and the specialization scheme
supplies the second hit beyond its computable cutoff. -/
@[headline] theorem halfBudget_transform_pa (m : List Bytes) {P Q : Formula}
    (hs : (Formula.imp P Q).scope ≤ 1) (hn : (Formula.imp P Q).noParam = true)
    (hProof : (dC m).Thm (.all (.imp P Q))) :
    ∃ K, (dC m).Thm (tailForm K (.imp (boxHalf (dC m).vf P)
      (.and (boxDiv (dC m).vf P 1) (boxDiv (dC m).vf Q 1)))) := by
  have hp := (Bool.and_eq_true_iff.mp hn).1
  have hPN (D : ℕ) : (boxDiv (dC m).vf P D).noParam = true :=
    Lob.boxDiv_noParam (verifier_noParam false gsC) P D
  have hQN : (boxDiv (dC m).vf Q 1).noParam = true :=
    Lob.boxDiv_noParam (verifier_noParam false gsC) Q 1
  have hPS (D : ℕ) : (boxDiv (dC m).vf P D).scope ≤ 1 :=
    Lob.boxDiv_scope (verifier_scope false gsC) P D
  have hQS : (boxDiv (dC m).vf Q 1).scope ≤ 1 :=
    Lob.boxDiv_scope (verifier_scope false gsC) Q 1
  obtain ⟨K, hK⟩ := Lob.bounded_transform_of_proof (certLaws_dC m) hs hn hProof
  refine ⟨K, (thm_iff rfl).mpr (paThm_tr_of_sat graphProvider_gsC ?_ ?_ ?_)⟩
  · apply Lob.tailForm_noParam
    simp only [boxHalf, Formula.noParam, hPN, hQN, Bool.and_self]
  · apply Lob.tailForm_scope
    exact Nat.max_le.mpr ⟨hPS 2, Nat.max_le.mpr ⟨hPS 1, hQS⟩⟩
  intro M _ _
  let ρ : ℕ → M := fun _ => 0
  have hN := Lob.tailForm_noParam (F := .imp (boxHalf (dC m).vf P) (boxDiv (dC m).vf Q 1)) (by
    simp only [Formula.noParam, boxHalf, hPN, hQN, Bool.and_self]) K
  have hTail := (sat_tr (realizes graphProvider_gsC) _ hN ρ).mp
    (sat_of_paThm ((thm_iff rfl).mp hK) M (provOps M gsC) ρ)
  simp only [tailForm, sat, tval, cons_zero, tval_num] at hTail ⊢
  intro k hk hHalf
  refine ⟨?_, hTail k hk hHalf⟩
  have hV := Verifier.verifierIff graphProvider_gsC M
  obtain ⟨w, hLen, hCheck⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC hV hp 2 k ρ).mp hHalf
  exact (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC hV hp 1 k ρ).mpr
    ⟨w, by simpa [Arithmetic.div_one] using hLen.trans (model_half_le k), hCheck⟩

end CDEBot.Install
