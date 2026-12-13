import CDEBot.Arith.ArithmeticExpansion
import CDEBot.Arith.NumeralComparison
import CDEBot.Install.GraphRecursion

/-! Ground certificates for the arithmetic and word primitives of the program compiler. -/

namespace CDEBot.Install.GroundCertificate

open CDEBot.Arith CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open ArithmeticExpansion
open CertProg (checkCP instanceM)

attribute [local irreducible] checkCP

private theorem add_values_printer :
    ∃ p, PrintsGraph (Fn.add (.var 0) (.var 1) : Fn 2) p := by
  let add := (Fn.add (.var 0) (.var 1) : Fn 2)
  obtain ⟨p, hp⟩ := NumeralCertificate.addition_printer
  apply graph_printer_of_relation add (H := NumeralCertificate.additionEq) (by decide)
  · intro M _ _ ρ h
    change ρ 0 + ρ 1 = ρ 2 at h
    exact h.symm
  · refine ⟨Fn.call₂ p (.var 1) (.var 0), fun M _ _ ρ => ?_⟩
    simpa only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, Fn.eval_call₂, Fn.eval_add, Fn.eval_var, add,
      show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl] using hp M (ρ 0) (ρ 1)

theorem add_printer {k : ℕ} (f g : Fn k) (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ p, PrintsGraph (f.add g) p := by
  refine composition_printer (.add (.var 0) (.var 1)) ![f, g] (f.add g) add_values_printer ?_ ?_
  · intro i
    exact Fin.cases hf (fun j => Fin.cases hg (fun t => t.elim0) j) i
  · intro M _ _ ρ
    rfl

private theorem mul_values_printer :
    ∃ p, PrintsGraph (Fn.mul (.var 0) (.var 1) : Fn 2) p := by
  let mul := (Fn.mul (.var 0) (.var 1) : Fn 2)
  obtain ⟨p, hp⟩ := NumeralCertificate.multiplication_printer
  apply graph_printer_of_relation mul (H := NumeralCertificate.multiplicationEq) (by decide)
  · intro M _ _ ρ h
    change ρ 0 * ρ 1 = ρ 2 at h
    exact h.symm
  · refine ⟨Fn.call₂ p (.var 1) (.var 0), fun M _ _ ρ => ?_⟩
    simpa only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, Fn.eval_call₂, Fn.eval_mul, Fn.eval_var, mul,
      show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl] using hp M (ρ 0) (ρ 1)

theorem mul_printer {k : ℕ} (f g : Fn k) (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ p, PrintsGraph (f.mul g) p := by
  refine composition_printer (.mul (.var 0) (.var 1)) ![f, g] (f.mul g) mul_values_printer ?_ ?_
  · intro i
    exact Fin.cases hf (fun j => Fin.cases hg (fun t => t.elim0) j) i
  · intro M _ _ ρ
    rfl

private theorem predecessor_printer : ∃ p, PrintsGraph predecessor p :=
  prec_printer .zero (.var 1) (zero_printer 0) (projection_printer 1)

private theorem sub_values_printer : ∃ p, PrintsGraph subtract p :=
  prec_printer (.var 0) (.call₁ predecessor (.var 0)) (projection_printer 0)
    (call₁_printer predecessor (.var 0) predecessor_printer (projection_printer 0))

theorem sub_printer {k : ℕ} (f g : Fn k) (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ p, PrintsGraph (f.sub g) p := by
  refine composition_printer subtract ![g, f] (f.sub g) sub_values_printer ?_ ?_
  · intro i
    exact Fin.cases hg (fun j => Fin.cases hf (fun t => t.elim0) j) i
  · intro M _ _ ρ
    rw [Fn.eval_sub, ← eval_subtract]
    apply congrArg subtract.eval
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun t => t.elim0) j) i

theorem call₂_printer {k : ℕ} (f : Fn 2) (a b : Fn k)
    (hf : ∃ p, PrintsGraph f p) (ha : ∃ p, PrintsGraph a p) (hb : ∃ p, PrintsGraph b p) :
    ∃ p, PrintsGraph (Fn.call₂ f a b) p := by
  refine composition_printer f ![a, b] (Fn.call₂ f a b) hf ?_ ?_
  · intro i
    exact Fin.cases ha (fun j => Fin.cases hb (fun t => t.elim0) j) i
  · intro M _ _ ρ
    rw [Fn.eval_call₂]
    apply congrArg f.eval
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun t => t.elim0) j) i

theorem call₃_printer {k : ℕ} (f : Fn 3) (a b c : Fn k)
    (hf : ∃ p, PrintsGraph f p) (ha : ∃ p, PrintsGraph a p) (hb : ∃ p, PrintsGraph b p)
    (hc : ∃ p, PrintsGraph c p) : ∃ p, PrintsGraph (Fn.call₃ f a b c) p := by
  refine composition_printer f ![a, b, c] (Fn.call₃ f a b c) hf ?_ ?_
  · intro i
    exact Fin.cases ha (fun j => Fin.cases hb (fun t => Fin.cases hc (fun u => u.elim0) t) j) i
  · intro M _ _ ρ
    rw [Fn.eval_call₃]
    apply congrArg f.eval
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun t => Fin.cases rfl (fun u => u.elim0) t) j) i

private theorem powerTwo_printer : ∃ p, PrintsGraph powerTwo p :=
  prec_printer .one (.add (.var 0) (.var 0)) (one_printer 0)
    (add_printer (.var 0) (.var 0) (projection_printer 0) (projection_printer 0))

theorem pow2_printer {k : ℕ} (f : Fn k) (h : ∃ p, PrintsGraph f p) : ∃ p, PrintsGraph f.pow2 p := by
  apply graph_printer_of_eval_eq (call₁_printer powerTwo f powerTwo_printer h)
  intro M _ _ ρ
  exact eval_powerTwo (f.eval ρ)

private def branchCondition (isZero : Bool) (slot : ℕ) : Formula :=
  if isZero then .eq (.var slot) .zero else .lt .zero (.var slot)

private theorem branchCondition_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (isZero : Bool) (slot : ℕ)
    (o : Ops M) (ρ : ℕ → M) :
    sat o ρ (branchCondition isZero slot) ↔ ((ρ slot = 0) ↔ isZero = true) := by
  cases isZero with
  | false => simpa only [branchCondition, Bool.false_eq_true, ite_false, sat, tval, iff_false]
      using (pos_iff_ne_zero (a := ρ slot))
  | true => simp [branchCondition, sat, tval]

private theorem branchCondition_printer {k : ℕ} (c : Fn k) (isZero : Bool) : ∃ proof : Fn k,
    ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ (ρ : Fin k → M) (xs : List M) slot,
      xs[slot]? = some (c.eval ρ) → ((c.eval ρ = 0) ↔ isZero = true) →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
        proof.eval ρ, instanceM (branchCondition isZero slot) xs] = 1 := by
  cases isZero with
  | false =>
    refine ⟨.call₂ CertProg.numeralLtP .zero c, fun M _ _ ρ xs slot hSlot hFalse => ?_⟩
    have hn : c.eval ρ ≠ 0 := fun h => by simpa using hFalse.mp h
    change (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
      (Fn.call₂ CertProg.numeralLtP .zero c).eval ρ, instanceM (.lt .zero (.var slot)) xs] = 1
    rw [CertProg.instanceM_lt_zero hSlot, Fn.eval_call₂, Fn.eval_zero]
    exact CertProg.numeralLtP_accept (Verifier.verifier_noParam false gsC)
      (Verifier.verifier_scope false gsC) (pos_iff_ne_zero.mpr hn)
  | true =>
    let F := Formula.eq .zero .zero
    obtain ⟨word, hWord⟩ := fixedCertificate (F := F) rfl rfl (fun _ _ _ => rfl)
    refine ⟨InstProg.wordC word, fun M _ _ ρ xs slot hSlot hTrue => ?_⟩
    have hz : c.eval ρ = 0 := hTrue.mpr rfl
    have hEnd : instanceM (branchCondition true slot) xs = (wordnum F.encode : M) := by
      change instanceM (.eq (.var slot) .zero) xs = _
      rw [CertProg.instanceM_eq_closed_term hSlot rfl, hz, InstProg.numcodeM_zero,
        TrialC.wcat_cast, TrialC.wcat_cast]
      rfl
    rw [hEnd, InstProg.eval_wordC]
    exact CertProg.accept_of_entry (Verifier.verifier_noParam false gsC)
      (Verifier.verifier_scope false gsC) (TrialC.isWord_cast word).1 (TrialC.isWord_cast F.encode).1
      (CertProg.word_leaf hWord)

private theorem conditional_branch_printer {k : ℕ} (c f g : Fn k) (isZero : Bool)
    (hc : ∃ p, PrintsGraph c p) (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ proof : Fn k, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ ρ : Fin k → M,
      ((c.eval ρ = 0) ↔ isZero = true) →
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
        proof.eval ρ, (graphEndP (Fn.ite c f g)).eval ρ] = 1 := by
  let result := Fn.ite c f g
  let branch := if isZero then g else f
  have hBranch : ∃ p, PrintsGraph branch p := by cases isZero <;> assumption
  obtain ⟨branchProof, hBranchProof⟩ := hBranch
  obtain ⟨testProof, hTestProof⟩ := hc
  obtain ⟨condProof, hCondProof⟩ := branchCondition_printer c isZero
  let G := graphOf result.graph
  let C := branchCondition isZero (k + 1)
  let T := graphAt c Fin.val (k + 1)
  let B := graphAt branch Fin.val k
  let premises : List (Formula × Fn k) := [(C, condProof), (T, testProof), (B, branchProof)]
  let values := List.ofFn (fun i : Fin k => Fn.var i) ++ [result, c]
  have hLen : values.reverse.length = k + 2 := by simp [values]
  have hShapes : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ values.reverse.length := by
    intro p hp
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h, hLen]
      cases isZero <;> simp [C, branchCondition, Formula.noParam, Term.noParam, Formula.scope, Term.scope]
    · rw [h, hLen]
      exact graphAt_shape c Fin.val (k + 1) (fun i => by omega) (by omega)
    · rw [h, hLen]
      exact graphAt_shape branch Fin.val k (fun i => by omega) (by omega)
  have hEval (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ρ : Fin k → M)
      (hBranch : (c.eval ρ = 0) ↔ isZero = true) : result.eval ρ = branch.eval ρ := by
    change (Fn.ite c f g).eval ρ = _
    rw [Fn.eval_ite]
    cases isZero with
    | false =>
      have hn : c.eval ρ ≠ 0 := fun h => by simpa using hBranch.mp h
      simp [branch, hn]
    | true => simp [branch, hBranch.mpr rfl]
  have hRule (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ρ : ℕ → M) :
      sat (provOps M gsC) ρ (chain (premises.map Prod.fst) G) := by
    let o := provOps M gsC
    change sat o ρ C → sat o ρ T → sat o ρ B → sat o ρ G
    intro hCond hTest hBranch
    have ht := (sat_graphAt c Fin.val (k + 1) o ρ).mp hTest
    have hCond' := (branchCondition_model isZero (k + 1) o ρ).mp hCond
    rw [ht] at hCond'
    exact (sat_program_graph result o ρ).mpr
      (((sat_graphAt branch Fin.val k o ρ).mp hBranch).trans (hEval M _ hCond').symm)
  have hG := (graphOf_props result.graph).2
  obtain ⟨proof, hp⟩ := implicationPrinter values.reverse premises
    ⟨hG.1, by rw [hLen]; exact hG.2.trans (by omega)⟩ hShapes hRule
  refine ⟨proof, fun M _ _ ρ hCond => ?_⟩
  let inputAndValue := List.ofFn ρ ++ [result.eval ρ]
  let xs := inputAndValue ++ [c.eval ρ]
  have hXs : values.reverse.reverse.map (·.eval ρ) = xs := by
    simp [values, xs, inputAndValue, List.map_ofFn, Function.comp_def, List.append_assoc]
  have hInput (i : Fin k) : xs.getD i 0 = ρ i := by
    simpa only [xs, inputAndValue, List.append_assoc, List.singleton_append] using
      getD_inputs ρ [result.eval ρ, c.eval ρ] 0 i
  have hTest : xs.getD (k + 1) 0 = c.eval ρ := by
    simpa only [xs, inputAndValue, List.append_assoc, List.singleton_append, List.getD_cons_succ,
      List.getD_cons_zero] using getD_extra ρ [result.eval ρ, c.eval ρ] 0 1
  have hOut : xs.getD k 0 = result.eval ρ := by
    simpa only [xs, inputAndValue, List.append_assoc, List.singleton_append, List.getD_cons_zero,
      Nat.add_zero] using
      getD_extra ρ [result.eval ρ, c.eval ρ] 0 0
  have hSlot : xs[k + 1]? = some (c.eval ρ) := by simp [xs, inputAndValue]
  have hLength : xs.length = k + 2 := by simp [xs, inputAndValue]
  have hPremises : ∀ p ∈ premises, (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum verifier.encode : M), p.2.eval ρ, instanceM p.1 xs] = 1 := by
    intro p hp
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]
      exact hCondProof M ρ xs (k + 1) hSlot hCond
    · rw [h]
      change (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
        testProof.eval ρ, instanceM T xs] = 1
      have hEnd : instanceM T xs = (graphEndP c).eval ρ :=
        graphAt_end c Fin.val (k + 1) xs (fun i => by omega) (by omega) ρ hInput hTest
      rw [hEnd, eval_graphEndP]
      simpa only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def,
        Fn.eval_var] using hTestProof M ρ
    · rw [h]
      change (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
        branchProof.eval ρ, instanceM B xs] = 1
      have hEnd : instanceM B xs = (graphEndP branch).eval ρ :=
        graphAt_end branch Fin.val k xs (fun i => by omega) (by omega) ρ hInput
          (hOut.trans (hEval M ρ hCond))
      rw [hEnd, eval_graphEndP]
      simpa only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def,
        Fn.eval_var] using hBranchProof M ρ
  rw [eval_graphEndP]
  have hAccepted := hp M ρ (by simpa only [hXs] using hPremises)
  have hEnd : instanceM (graphOf result.graph) xs = instanceM G inputAndValue :=
    CertProg.instanceM_append _ _ (by simpa [inputAndValue] using hG.2)
  simpa only [hXs, hEnd, inputAndValue] using hAccepted

theorem ite_printer {k : ℕ} (c f g : Fn k) (hc : ∃ p, PrintsGraph c p)
    (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) : ∃ p, PrintsGraph (.ite c f g) p := by
  obtain ⟨onZero, hZero⟩ := conditional_branch_printer c f g true hc hf hg
  obtain ⟨onPositive, hPositive⟩ := conditional_branch_printer c f g false hc hf hg
  refine ⟨Fn.ite c onPositive onZero, fun M _ _ ρ => ?_⟩
  let values := List.ofFn (fun i : Fin k => Fn.var i) ++ [Fn.ite c f g]
  have hEnd : (graphEndP (.ite c f g)).eval ρ =
      instanceM (graphOf (Fn.ite c f g).graph) (values.map (·.eval ρ)) := by
    rw [eval_graphEndP]
    simp only [values, List.map_append, List.map_ofFn, Function.comp_def, Fn.eval_var,
      List.map_cons, List.map_nil]
  change (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
    (Fn.ite c onPositive onZero).eval ρ, instanceM (graphOf (Fn.ite c f g).graph) (values.map (·.eval ρ))] = 1
  rw [← hEnd, Fn.eval_ite]
  by_cases h : c.eval ρ = 0
  · rw [if_pos h]
    exact hZero M ρ (by simp [h])
  · rw [if_neg h]
    exact hPositive M ρ (by simp [h])

private theorem pairKernel_printer : ∃ p, PrintsGraph pairKernel p := by
  have hx := projection_printer (0 : Fin 2)
  have hy := projection_printer (1 : Fin 2)
  exact ite_printer _ _ _ (sub_printer _ _ hy hx) (add_printer _ _ (mul_printer _ _ hy hy) hx)
    (add_printer _ _ (add_printer _ _ (mul_printer _ _ hx hx) hx) hy)

theorem pair_printer {k : ℕ} (f g : Fn k) (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ p, PrintsGraph (f.pr g) p := by
  apply graph_printer_of_eval_eq (call₂_printer pairKernel f g pairKernel_printer hf hg)
  intro M _ _ ρ
  exact eval_pairKernel (f.eval ρ) (g.eval ρ)

private theorem unpair_values_printer (left : Bool) :
    ∃ p, PrintsGraph (if left then (Fn.fst (.var 0) : Fn 1) else .snd (.var 0)) p := by
  let x : Fn 1 := .var 0
  let f := if left then x.fst else x.snd
  let g := if left then x.snd else x.fst
  let G := graphOf f.graph
  let values := [x, f, g]
  let args : Fin 2 → ℕ := if left then ![1, 2] else ![2, 1]
  let inputs : Fin 2 → Fn 1 := ![x.fst, x.snd]
  obtain ⟨pairProof, hPair⟩ := pairKernel_printer
  let premise := graphAt pairKernel args 0
  let premises : List (Formula × Fn 1) := [(premise, pairProof.applyP inputs)]
  have hArgs (i : Fin 2) : args i < values.length := by
    cases left <;> fin_cases i <;> decide
  have hShape : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ values.reverse.length := by
    intro p hp
    rw [List.mem_singleton.mp hp, List.length_reverse]
    exact graphAt_shape pairKernel args 0 hArgs (by simp [values])
  have hRule (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ρ : ℕ → M) :
      sat (provOps M gsC) ρ (chain (premises.map Prod.fst) G) := by
    let o := provOps M gsC
    change sat o ρ premise → sat o ρ G
    intro h
    have hPair := (sat_graphAt pairKernel args 0 o ρ).mp h
    apply (sat_program_graph f o ρ).mpr
    cases left with
    | false =>
      have hEq : ρ 0 = pair (ρ 2) (ρ 1) := hPair.trans (eval_pairKernel (ρ 2) (ρ 1))
      change ρ 1 = (Fn.snd (Fn.var (0 : Fin 1))).eval (fun i => ρ i.val)
      rw [Fn.eval_snd, Fn.eval_var]
      change ρ 1 = π₂ (ρ 0)
      simpa only [pi₂_pair] using (congrArg (fun u : M => π₂ u) hEq).symm
    | true =>
      have hEq : ρ 0 = pair (ρ 1) (ρ 2) := hPair.trans (eval_pairKernel (ρ 1) (ρ 2))
      change ρ 1 = (Fn.fst (Fn.var (0 : Fin 1))).eval (fun i => ρ i.val)
      rw [Fn.eval_fst, Fn.eval_var]
      change ρ 1 = π₁ (ρ 0)
      simpa only [pi₁_pair] using (congrArg (fun u : M => π₁ u) hEq).symm
  have hG := (graphOf_props f.graph).2
  obtain ⟨printer, hp⟩ := implicationPrinter values.reverse premises
    ⟨hG.1, by simpa only [values, List.length_reverse, List.length_cons, List.length_nil] using
      hG.2.trans (show (2 : ℕ) ≤ 3 by decide)⟩ hShape hRule
  have hPremise : Prints premise values (pairProof.applyP inputs) :=
    prints_graphAt hPair args 0 values hArgs (by simp [values]) inputs
      (by intro i; cases left <;> fin_cases i <;> rfl) (by
        intro M _ _ ρ
        exact (pair_unpair (ρ 0)).symm.trans (eval_pairKernel (π₁ (ρ 0)) (π₂ (ρ 0))).symm)
  refine ⟨printer, fun M _ _ ρ => ?_⟩
  have hCheck := hp M ρ fun p hp => by
    rw [List.mem_singleton.mp hp, List.reverse_reverse]
    exact hPremise M ρ
  have hEnd : instanceM G (values.map (·.eval ρ)) =
      instanceM G (List.ofFn ρ ++ [f.eval ρ]) := by
    change instanceM G ([ρ 0, f.eval ρ] ++ [g.eval ρ]) = _
    rw [CertProg.instanceM_append _ _ hG.2]
    rfl
  rw [List.reverse_reverse, hEnd] at hCheck
  simpa only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def,
    Fn.eval_var, f, x] using hCheck

theorem fst_printer {k : ℕ} (f : Fn k) (h : ∃ p, PrintsGraph f p) : ∃ p, PrintsGraph f.fst p := by
  apply graph_printer_of_eval_eq (call₁_printer (.fst (.var 0)) f (unpair_values_printer true) h)
  intro M _ _ ρ
  rfl

theorem snd_printer {k : ℕ} (f : Fn k) (h : ∃ p, PrintsGraph f p) : ∃ p, PrintsGraph f.snd p := by
  apply graph_printer_of_eval_eq (call₁_printer (.snd (.var 0)) f (unpair_values_printer false) h)
  intro M _ _ ρ
  rfl

private theorem divisionState_printer : ∃ p, PrintsGraph divisionState p := by
  apply prec_printer _ _ (pair_printer .zero .zero (zero_printer 1) (zero_printer 1))
  have hPrev := projection_printer (0 : Fin 3)
  have hDivisor := projection_printer (2 : Fin 3)
  have hQ := fst_printer _ hPrev
  have hR := add_printer _ _ (snd_printer _ hPrev) (one_printer 3)
  have hTest := add_printer _ _ (sub_printer _ _ hR hDivisor) (sub_printer _ _ hDivisor hR)
  exact ite_printer _ _ _ hTest (pair_printer _ _ hQ hR)
    (pair_printer _ _ (add_printer _ _ hQ (one_printer 3)) (zero_printer 3))

private theorem quotient_printer : ∃ p, PrintsGraph quotient p :=
  ite_printer _ _ _ (projection_printer 1) (fst_printer _ divisionState_printer) (zero_printer 2)

private theorem remainder_printer : ∃ p, PrintsGraph remainder p :=
  ite_printer _ _ _ (projection_printer 1) (snd_printer _ divisionState_printer) (projection_printer 0)

theorem div_printer {k : ℕ} (f g : Fn k) (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ p, PrintsGraph (f.div g) p := by
  apply graph_printer_of_eval_eq (call₂_printer quotient f g quotient_printer hf hg)
  intro M _ _ ρ
  exact eval_quotient (f.eval ρ) (g.eval ρ)

theorem mod_printer {k : ℕ} (f g : Fn k) (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ p, PrintsGraph (f.mod g) p := by
  apply graph_printer_of_eval_eq (call₂_printer remainder f g remainder_printer hf hg)
  intro M _ _ ρ
  exact eval_remainder (f.eval ρ) (g.eval ρ)

private theorem binaryLog_printer : ∃ p, PrintsGraph binaryLog p := by
  apply prec_printer _ _ (zero_printer 0)
  have hPrev := projection_printer (0 : Fin 2)
  have hNext := add_printer _ _ hPrev (one_printer 2)
  have hCounter := add_printer _ _ (projection_printer (1 : Fin 2)) (one_printer 2)
  have hThreshold := pow2_printer _ hNext
  have hTest := add_printer _ _ (sub_printer _ _ hCounter hThreshold)
    (sub_printer _ _ hThreshold hCounter)
  exact ite_printer _ _ _ hTest hPrev hNext

theorem log2_printer {k : ℕ} (f : Fn k) (hf : ∃ p, PrintsGraph f p) :
    ∃ p, PrintsGraph (f.log2) p := by
  apply graph_printer_of_eval_eq (call₁_printer binaryLog f binaryLog_printer hf)
  intro M _ _ ρ
  exact eval_binaryLog (f.eval ρ)

private theorem numeral_printer (k c : ℕ) : ∃ p, PrintsGraph (Fn.num c : Fn k) p := by
  induction c with
  | zero => exact zero_printer k
  | succ c ih => exact add_printer _ _ ih (one_printer k)

private theorem wordFlag_printer : ∃ p, PrintsGraph wordFlag p := by
  have hx := projection_printer (0 : Fin 1)
  have hRem := mod_printer _ _ (log2_printer _ hx) (numeral_printer 1 8)
  exact ite_printer _ _ _ hx (ite_printer _ _ _ hRem (zero_printer 1) (one_printer 1)) (zero_printer 1)

private theorem wordLength_printer : ∃ p, PrintsGraph wordLength p :=
  ite_printer _ _ _ wordFlag_printer (div_printer _ _ (log2_printer _ (projection_printer 0))
    (numeral_printer 1 8)) (zero_printer 1)

theorem len_printer {k : ℕ} (f : Fn k) (hf : ∃ p, PrintsGraph f p) : ∃ p, PrintsGraph f.len p := by
  apply graph_printer_of_eval_eq (call₁_printer wordLength f wordLength_printer hf)
  intro M _ _ ρ
  exact eval_wordLength (f.eval ρ)

private theorem concatenate_printer : ∃ p, PrintsGraph concatenate p := by
  have ha := projection_printer (0 : Fin 2)
  have hb := projection_printer (1 : Fin 2)
  have hValid := mul_printer _ _ (call₁_printer wordFlag _ wordFlag_printer ha)
    (call₁_printer wordFlag _ wordFlag_printer hb)
  have hShift := pow2_printer _ (mul_printer _ _ (numeral_printer 2 8)
    (call₁_printer wordLength _ wordLength_printer hb))
  exact ite_printer _ _ _ hValid (add_printer _ _ (mul_printer _ _ (sub_printer _ _ ha (one_printer 2))
    hShift) hb) (zero_printer 2)

theorem cat_printer {k : ℕ} (f g : Fn k) (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ p, PrintsGraph (f.cat g) p := by
  apply graph_printer_of_eval_eq (call₂_printer concatenate f g concatenate_printer hf hg)
  intro M _ _ ρ
  exact eval_concatenate (f.eval ρ) (g.eval ρ)

/-- Every fixed primitive-recursive program has a primitive-recursive printer of its
ground graph proofs, verified at all its inputs in every model of PA. -/
@[headline] theorem program_printer {k : ℕ} (f : Fn k) : ∃ p, PrintsGraph f p := by
  induction f with
  | zero => exact zero_printer _
  | one => exact one_printer _
  | var i => exact projection_printer i
  | add f g hf hg => exact add_printer f g hf hg
  | mul f g hf hg => exact mul_printer f g hf hg
  | sub f g hf hg => exact sub_printer f g hf hg
  | div f g hf hg => exact div_printer f g hf hg
  | mod f g hf hg => exact mod_printer f g hf hg
  | pow2 f hf => exact pow2_printer f hf
  | log2 f hf => exact log2_printer f hf
  | ite c f g hc hf hg => exact ite_printer c f g hc hf hg
  | call₁ f a hf ha => exact call₁_printer f a hf ha
  | call₂ f a b hf ha hb => exact call₂_printer f a b hf ha hb
  | call₃ f a b c hf ha hb hc => exact call₃_printer f a b c hf ha hb hc
  | prec z s hz hs => exact prec_printer z s hz hs
  | pr f g hf hg => exact pair_printer f g hf hg
  | fst f hf => exact fst_printer f hf
  | snd f hf => exact snd_printer f hf
  | cat f g hf hg => exact cat_printer f g hf hg
  | len f hf => exact len_printer f hf

end CDEBot.Install.GroundCertificate
