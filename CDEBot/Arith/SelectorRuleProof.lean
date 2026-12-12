import CDEBot.Arith.Complete
import CDEBot.Arith.SelectorPA

/-! Quoting a proof of a fixed selector response rule. -/

namespace CDEBot.Arith.SelectorReturn

open CDEBot.Bytes CDEBot.Claims CDEBot.Guest.Selector CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] baseWord gsC tr

private theorem valid_of_exact_rule_word (L : Guest.Selector.Language) (a : Action) (g : Formula) (p : Bytes)
    (hGuard : guardShape g = true)
    (hWord : decode p L.verifier L.registry false = some (L.ruleEnd ⟨a, g, []⟩)) :
    L.valid ⟨a, g, p⟩ = true := by
  change (guardShape g && decide (decode p L.verifier L.registry false = some (L.ruleEnd ⟨a, g, []⟩))) = true
  exact Bool.and_eq_true_iff.mpr ⟨hGuard, decide_eq_true hWord⟩

private theorem quote_rule (L : Guest.Selector.Language) (a : Action) (g : Formula)
    (hGuard : guardShape g = true) (hN : (L.ruleEnd ⟨a, g, []⟩).noParam = true)
    (hS : (L.ruleEnd ⟨a, g, []⟩).scope = 0)
    (hProof : paThm (tr L.registry (L.ruleEnd ⟨a, g, []⟩))) :
    ∃ p : Bytes, L.valid ⟨a, g, p⟩ = true := by
  obtain ⟨p, hp⟩ := payload_of_paThm hProof
  let word := baseWord (L.ruleEnd ⟨a, g, []⟩) p
  have hDecode : decode word L.verifier L.registry false = some (L.ruleEnd ⟨a, g, []⟩) :=
    Lob.decode_baseWord hS hN hp
  exact ⟨word, valid_of_exact_rule_word L a g word hGuard hDecode⟩

private theorem quote_rule_of_sentence (L : Guest.Selector.Language) (a : Action) (g F : Formula)
    (gs : List Formula) (hF : F = L.ruleEnd ⟨a, g, []⟩) (hRegistry : gs = L.registry)
    (hGuard : guardShape g = true) (hN : F.noParam = true) (hS : F.scope = 0)
    (hProof : paThm (tr gs F)) : ∃ p : Bytes, L.valid ⟨a, g, p⟩ = true := by
  subst F gs
  exact quote_rule L a g hGuard hN hS hProof

/-- The guarded response sentence is a PA theorem once the response holds in all PA models. -/
theorem rule_pa_proof_of_response {gs : List Formula} (hP : GraphProvider gs)
    (L : Guest.Selector.Language) (a : Action) (g : Formula) (hGuard : guardShape g = true)
    (hRet : L.ret.noParam = true ∧ L.ret.scope ≤ 3)
    (hSrc : L.sourceCode.noParam = true ∧ L.sourceCode.scope ≤ 1)
    (hHitShape : (L.individualHit a).noParam = true ∧ (L.individualHit a).scope ≤ 3)
    (hSource : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ u : M,
      sat (provOps M gs) (envM [u]) L.sourceCode ↔ TrialC.IsWord u)
    (hResponse : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k u v : M,
      let ρ := cons v (cons u (cons k (fun _ => 0)))
      TrialC.IsWord u → TrialC.IsWord v → sat (provOps M gs) ρ g →
      sat (provOps M gs) ρ (L.individualHit a) →
      sat (provOps M gs) (envM [v, u, (a.id : M)]) L.ret) :
    let F := L.ruleEnd ⟨a, g, []⟩
    F.noParam = true ∧ F.scope = 0 ∧ paThm (tr gs F) := by
  let U := L.sourceCode.many [.var 1]
  let W := L.sourceCode.many [.var 0]
  let R := L.ret.many [.var 0, .var 1, Term.num a.id]
  let B := Formula.imp (.and U (.and W (.and g (L.individualHit a)))) R
  have hRN : R.noParam = true := Lob.Formula.noParam_many hRet.1 (by simp [Term.noParam])
  have hRS : R.scope ≤ 3 := Lob.Formula.scope_many_le hRet.2 (by simp [Term.scope])
  have hUN : U.noParam = true := Lob.Formula.noParam_many hSrc.1 (by simp [Term.noParam])
  have hWN : W.noParam = true := Lob.Formula.noParam_many hSrc.1 (by simp [Term.noParam])
  have hUS : U.scope ≤ 2 := Lob.Formula.scope_many_le hSrc.2 (by simp [Term.scope])
  have hWS : W.scope ≤ 1 := Lob.Formula.scope_many_le hSrc.2 (by simp [Term.scope])
  have hN : (foralln 3 B).noParam = true := by
    simp only [foralln, B, Formula.noParam, hUN, hWN, guardShape_noParam hGuard, hHitShape.1, hRN,
      Bool.and_self]
  have hS : (foralln 3 B).scope = 0 := by
    have hGS := guard_scope hGuard
    have hHitS := hHitShape.2
    rw [Formula.scope_foralln]
    exact Nat.sub_eq_zero_of_le (by simp only [B, Formula.scope, max_le_iff]; omega)
  change (foralln 3 B).noParam = true ∧ (foralln 3 B).scope = 0 ∧ paThm (tr gs (foralln 3 B))
  refine ⟨hN, hS, paThm_tr_of_sat hP hN hS ?_⟩
  intro M _ _ k u v
  let o := provOps M gs
  let ρ := cons v (cons u (cons k (fun _ => 0)))
  change (sat o ρ U ∧ sat o ρ W ∧ sat o ρ g ∧ sat o ρ (L.individualHit a)) → sat o ρ R
  rintro ⟨hu, hv, hg, hHit⟩
  rw [sat_many_env o ρ [.var 1] _ hSrc.2] at hu
  rw [sat_many_env o ρ [.var 0] _ hSrc.2] at hv
  have hu' : sat o (envM [u]) L.sourceCode := by
    simpa only [List.map_cons, List.map_nil, tval, ρ, cons_succ, cons_zero] using hu
  have hv' : sat o (envM [v]) L.sourceCode := by
    simpa only [List.map_cons, List.map_nil, tval, ρ, cons_zero] using hv
  rw [sat_many_env o ρ [.var 0, .var 1, Term.num a.id] _ hRet.2]
  simp only [List.map_cons, List.map_nil, tval_num, tval, ρ, cons_succ, cons_zero]
  exact hResponse M k u v ((hSource M u).mp hu') ((hSource M v).mp hv') hg hHit

/-- Quote the PA proof in a fixed base word accepted by the shared rule checker. -/
theorem fixed_rule_of_response (a : Action) (g : Formula) (hGuard : guardShape g = true)
    (hResponse : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k u v : M,
      let ρ := cons v (cons u (cons k (fun _ => 0)))
      TrialC.IsWord u → TrialC.IsWord v → sat (provOps M gsC) ρ g →
      sat (provOps M gsC) ρ ((language gsC).individualHit a) →
      sat (provOps M gsC) (envM [v, u, (a.id : M)]) (retFormula gsC)) :
    ∃ p : Bytes, (language gsC).valid ⟨a, g, p⟩ = true := by
  let L := language gsC
  have hRet : L.ret.noParam = true ∧ L.ret.scope ≤ 3 :=
    ⟨retFormula_noParam gsC, retFormula_scope gsC⟩
  have hSrc : L.sourceCode.noParam = true ∧ L.sourceCode.scope ≤ 1 := sourcePredicate_shape
  have hSource (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (u : M) :
      sat (provOps M gsC) (envM [u]) L.sourceCode ↔ TrialC.IsWord u :=
    SelectorLanguage.sat_sourcePredicate_iff (provOps M gsC) (envM [u])
  obtain ⟨hN, hS, hProof⟩ := rule_pa_proof_of_response graphProvider_gsC L a g hGuard hRet hSrc
    (individualHit_shape a) hSource hResponse
  exact quote_rule_of_sentence L a g (L.ruleEnd ⟨a, g, []⟩) gsC rfl rfl hGuard hN hS hProof

end CDEBot.Arith.SelectorReturn
