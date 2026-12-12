import CDEBot.Arith.NameProg
import CDEBot.Arith.OfFoundation

/-!
# The naming retraction in PA (M21d)

The formula relates the graph of the naming program to the graph of the ground evaluator,
with the source code free before universal closure.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

@[irreducible] private noncomputable def unaryGraph (p : Fn 1) (a b : Term) : Formula :=
  (graphOf p.graph).many [a, b]

private theorem unaryGraph_props (p : Fn 1) {a b : Term}
    (ha : a.ordinary = true) (hb : b.ordinary = true) :
    (unaryGraph p a b).ordTerms = true ∧
      (unaryGraph p a b).scope ≤ max a.scope b.scope := by
  unfold unaryGraph
  obtain ⟨hO, _, hS⟩ := graphOf_props p.graph
  have h (t : Term) (ht : t ∈ [a, b]) : t.ordinary = true ∧ t.scope ≤ max a.scope b.scope := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨ha, le_max_left ..⟩
    · exact ⟨hb, le_max_right ..⟩
  exact ⟨Formula.ordTerms_many hO fun t ht => (h t ht).1,
    Formula.scope_many_le hS fun t ht => (h t ht).2⟩

private theorem sat_unaryGraph {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (o : Ops M) (ρ : ℕ → M) (p : Fn 1) (a b : Term) :
    sat o ρ (unaryGraph p a b) ↔ tval o ρ b = p.eval ![tval o ρ a] := by
  rw [unaryGraph, sat_many_env _ _ _ _ (graphOf_props p.graph).2.2, sat_graphOf,
    Fn.graph_iff]
  let arg := envM (List.map (tval o ρ) [a, b])
  have hArg : (fun i : Fin 1 => arg i) = ![tval o ρ a] := by
    funext i
    rw [Fin.fin_one_eq_zero i]; rfl
  change tval o ρ b = p.eval (fun i : Fin 1 => arg i) ↔ _
  rw [hArg]

/-- An arithmetic predicate for source codes, using the M18 word test. -/
noncomputable def sourceCode (a : Term) : Formula :=
  .neg (unaryGraph InstProg.wordTestP a .zero)

/-- The graph of the M21b naming program. -/
noncomputable def nameCode (a b : Term) : Formula := unaryGraph NameProg.nameP a b

private noncomputable def retractionOf (printer reader : Fn 1) : Formula :=
  .all (.all (.imp (.and (sourceCode (.var 0)) (unaryGraph printer (.var 0) (.var 1)))
    (unaryGraph reader (.var 1) (.var 0))))

private theorem sat_sourceCode {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (o : Ops M) (ρ : ℕ → M) (a : Term) :
    sat o ρ (sourceCode a) ↔ TrialC.IsWord (tval o ρ a) := by
  simp only [sourceCode, Formula.neg, sat, sat_unaryGraph, tval]
  change (0 = TrialC.wcat (tval o ρ a) 1 → False) ↔ _
  by_cases h : TrialC.IsWord (tval o ρ a)
  · rw [TrialC.wcat_one_right h]
    exact iff_of_true (ne_of_lt (lt_of_lt_of_le _root_.zero_lt_one (TrialC.one_le_of_isWord h))) h
  · simp [TrialC.wcat, h]

-- Prove the formula properties with the programs abstract, so their graphs stay symbolic.
private theorem retractionOf_pa (printer reader : Fn 1)
    (read_print : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s : M),
      TrialC.IsWord s → reader.eval ![printer.eval ![s]] = s) :
    paThm (retractionOf printer reader) := by
  have hS := unaryGraph_props InstProg.wordTestP
    (a := .var 0) (b := .zero) rfl rfl
  have hN := unaryGraph_props printer
    (a := .var 0) (b := .var 1) rfl rfl
  have hV := unaryGraph_props reader
    (a := .var 1) (b := .var 0) rfl rfl
  have hord : (retractionOf printer reader).ordTerms = true := by
    simp only [retractionOf, sourceCode, Formula.neg,
      Formula.ordTerms, hS.1, hN.1, hV.1, Bool.and_self]
  have hscope : (retractionOf printer reader).scope = 0 := by
    have hl := hS.2
    have hm := hN.2
    have hr := hV.2
    simp only [Term.scope] at hl hm hr
    simp only [retractionOf, sourceCode, Formula.neg, Formula.scope]
    omega
  refine paThm_of_sat hord hscope fun M _ _ => ?_
  simp only [retractionOf, sat, sat_sourceCode, sat_unaryGraph, tval, cons_zero, cons_succ]
  intro n s h
  rw [h.2]
  exact (read_print M s h.1).symm

/-- For every source and its emitted name, ground evaluation recovers the source. -/
noncomputable def literalRetractionFormula : Formula := retractionOf NameProg.nameP ValueProg.tevalP

/-- Proposition 8(a), over all source codes in PA. -/
@[headline] theorem literalRetraction_pa : paThm literalRetractionFormula :=
  retractionOf_pa NameProg.nameP ValueProg.tevalP fun _ _ _ _ hs => NameProg.tevalM_nameM hs

/-- PA proves the numerical computation of the name of each literal byte string. -/
theorem name_paThm (s : Bytes) :
    paThm (nameCode (Term.num (wordnum s)) (Term.num (wordnum (name s).encode))) := by
  have h := unaryGraph_props NameProg.nameP
    (Term.ordinary_num (wordnum s)) (Term.ordinary_num (wordnum (name s).encode))
  have hscope : (nameCode (Term.num (wordnum s)) (Term.num (wordnum (name s).encode))).scope = 0 :=
    Nat.eq_zero_of_le_zero (by simpa only [Term.scope_num, max_self, nameCode] using h.2)
  refine paThm_of_sat h.1 hscope fun M _ _ => ?_
  rw [nameCode, sat_unaryGraph, tval_num, tval_num,
    ← InstProg.eval_cast₁ (V := M) NameProg.nameP (wordnum s), NameProg.nameP_nat]

end CDEBot.Arith
