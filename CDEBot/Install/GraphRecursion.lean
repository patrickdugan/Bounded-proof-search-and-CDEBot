import CDEBot.Install.GraphCertificate
import CDEBot.Install.NumeralCertificate

/-! Ground certificates for primitive recursion. -/

namespace CDEBot.Install.GroundCertificate

open CDEBot.Arith CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open CertProg (checkCP instanceM)

section RecursionRules

private def recZeroClause : Formula := .eq (.var 0) .zero

private def recInitial {k : ℕ} (z : Fn k) : Formula :=
  graphAt z (fun i => i.val + 1) (k + 1)

private def recCounter (k : ℕ) : Formula := .eq (.succ (.var (k + 2))) (.var 0)

private def recPrevious {k : ℕ} (f : Fn (k + 1)) : Formula :=
  graphAt f ((k + 2) :> fun i : Fin k => i.val + 1) (k + 3)

private def recStep {k : ℕ} (s : Fn (k + 2)) : Formula :=
  graphAt s ((k + 3) :> (k + 2) :> fun i : Fin k => i.val + 1) (k + 1)

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem sat_graphOf_prec {k : ℕ} (z : Fn k) (s : Fn (k + 2))
    (o : Ops M) (ρ : ℕ → M) :
    sat o ρ (graphOf (Fn.prec z s).graph) ↔
      ρ (k + 1) = (Fn.prec z s).eval (ρ 0 :> fun i : Fin k => ρ (i.val + 1)) := by
  rw [sat_program_graph]
  have hArgs : (fun i : Fin (k + 1) => ρ i) = (ρ 0 :> fun i : Fin k => ρ (i.val + 1)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hArgs]

/-- The zero clause of the graph recursion, expressed as a fixed implication. -/
theorem recZero_rule {k : ℕ} (z : Fn k) (s : Fn (k + 2)) (o : Ops M) (ρ : ℕ → M) :
    sat o ρ (.imp recZeroClause (.imp (recInitial z) (graphOf (Fn.prec z s).graph))) := by
  change ρ 0 = 0 → sat o ρ (recInitial z) → sat o ρ (graphOf (Fn.prec z s).graph)
  intro hZero hBase
  have h := (sat_graphAt z (fun i => i.val + 1) (k + 1) o ρ).mp hBase
  rw [sat_graphOf_prec, hZero, Fn.eval_prec_zero]
  exact h

/-- A previous value, a step value, and the counter increment imply the next graph value. -/
theorem recStep_rule {k : ℕ} (z : Fn k) (s : Fn (k + 2)) (o : Ops M) (ρ : ℕ → M) :
    sat o ρ (.imp (recCounter k) (.imp (recPrevious (Fn.prec z s))
      (.imp (recStep s) (graphOf (Fn.prec z s).graph)))) := by
  let tail (i : Fin k) := ρ (i.val + 1)
  let f := Fn.prec z s
  change (ρ (k + 2) + 1 = ρ 0) → sat o ρ (recPrevious f) →
    sat o ρ (recStep s) → sat o ρ (graphOf f.graph)
  intro hCounter hPrev hStep
  have hOld : ρ (k + 3) = f.eval (ρ (k + 2) :> tail) := by
    refine ((sat_graphAt f _ _ o ρ).mp hPrev).trans ?_
    apply congrArg f.eval
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hNew : ρ (k + 1) = s.eval (ρ (k + 3) :> ρ (k + 2) :> tail) := by
    refine ((sat_graphAt s _ _ o ρ).mp hStep).trans ?_
    apply congrArg s.eval
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [sat_graphOf_prec, ← hCounter, Fn.eval_prec_succ]
  exact hNew.trans (congrArg (fun v => s.eval (v :> ρ (k + 2) :> tail)) hOld)

end RecursionRules

private theorem rec_base_printer {k : ℕ} (z : Fn k) (s : Fn (k + 2)) (p : Fn k)
    (hBase : PrintsGraph z p) : ∃ base : Fn k,
      ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ ρ : Fin k → M,
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), base.eval ρ,
        (graphEndP (Fn.prec z s)).eval (0 :> ρ)] = 1 := by
  let f := Fn.prec z s
  let G := graphOf f.graph
  let zero := Formula.eq .zero .zero
  obtain ⟨word, hWord⟩ := fixedCertificate (F := zero) rfl rfl (fun _ _ _ => rfl)
  let values := (Fn.zero : Fn k) :: (List.ofFn (fun i => Fn.var i) ++ [z])
  let premises : List (Formula × Fn k) := [(recZeroClause, InstProg.wordC word), (recInitial z, p)]
  have hLen : values.length = k + 2 := by simp [values, Nat.add_assoc]
  have hInputs (i : Fin k) : i.val + 1 < values.length := by rw [hLen]; omega
  have hOutput : k + 1 < values.length := by rw [hLen]; omega
  have hG := (graphOf_props f.graph).2
  have hShapes : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ values.reverse.length := by
    intro v hv
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h
    · rw [h, List.length_reverse, hLen]
      exact ⟨rfl, by change 1 ≤ k + 2; omega⟩
    · rw [h, List.length_reverse]
      exact graphAt_shape z _ _ hInputs hOutput
  obtain ⟨base, hCheck⟩ := implicationPrinter values.reverse premises
    ⟨hG.1, by simpa only [List.length_reverse, hLen] using hG.2⟩ hShapes
    (fun M _ _ ρ => recZero_rule z s (provOps M gsC) ρ)
  refine ⟨base, fun M _ _ ρ => ?_⟩
  let xs := (0 : M) :: (List.ofFn ρ ++ [z.eval ρ])
  have hXs : values.reverse.reverse.map (·.eval ρ) = xs := by
    simp only [List.reverse_reverse, values, List.map_cons, Fn.eval_zero, List.map_append, List.map_ofFn,
      List.map_nil, Function.comp_def, Fn.eval_var, xs]
  have hGEnd : instanceM (graphOf f.graph) xs = (graphEndP f).eval (0 :> ρ) := by
    rw [eval_graphEndP, List.ofFn_succ, Matrix.cons_val_zero, Fn.eval_prec_zero]
    simp only [xs, Matrix.cons_val_succ, List.cons_append]
  have hPremises : ∀ p ∈ premises, (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum verifier.encode : M), p.2.eval ρ, instanceM p.1 xs] = 1 := by
    intro v hv
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h
    · rw [h]
      have hZero : instanceM recZeroClause xs = (wordnum zero.encode : M) := by
        change instanceM (.eq (.var 0) .zero) xs = _
        rw [CertProg.instanceM_eq_closed_term (xs := xs) (i := 0) rfl rfl,
          InstProg.numcodeM_zero, TrialC.wcat_cast, TrialC.wcat_cast]
        rfl
      simp only [hZero, InstProg.eval_wordC]
      exact CertProg.accept_of_entry (Verifier.verifier_noParam false gsC)
        (Verifier.verifier_scope false gsC) (TrialC.isWord_cast word).1
        (TrialC.isWord_cast zero.encode).1 (CertProg.word_leaf hWord)
    · rw [h]
      have hArg (i : Fin k) : xs.getD (i.val + 1) 0 = ρ i :=
        getD_inputs ρ [z.eval ρ] 0 i
      have hOut : xs.getD (k + 1) 0 = z.eval ρ :=
        getD_extra ρ [z.eval ρ] 0 0
      have hEnd : instanceM (recInitial z) xs = (graphEndP z).eval ρ :=
        graphAt_end z _ _ xs (fun i => by simp [xs]) (by simp [xs]) ρ hArg hOut
      rw [hEnd, eval_graphEndP]
      simpa only [List.map_append, List.map_ofFn, Function.comp_def, Fn.eval_var, List.map_cons,
        List.map_nil] using hBase M ρ
  have hAccepted := hCheck M ρ (by simpa only [hXs] using hPremises)
  simpa only [hXs, hGEnd] using hAccepted

section RecursionPrinting

attribute [local irreducible] checkCP

set_option maxHeartbeats 600000 in
private theorem rec_step_printer {k : ℕ} (z : Fn k) (s : Fn (k + 2)) (p : Fn (k + 2))
    (hStep : PrintsGraph s p) (successor : Fn 1)
    (hSucc : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n : M,
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), successor.eval ![n],
        CertProg.at₂M (.eq (.succ (.var 0)) (.var 1)) n (n + 1)] = 1) :
    ∃ step : Fn (k + 2), ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ (ρ : Fin k → M) (n old : M),
      (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), old,
        (graphEndP (Fn.prec z s)).eval (n :> ρ)] = 1 →
      (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), step.eval (old :> n :> ρ),
          (graphEndP (Fn.prec z s)).eval ((n + 1) :> ρ)] = 1 := by
  let f := Fn.prec z s
  let G := graphOf f.graph
  let args (i : Fin k) := Fn.var i.succ.succ
  let counter : Fn (k + 2) := .var 1
  let previous := f.applyP (counter :> args)
  let next := s.applyP (previous :> counter :> args)
  let proof := p.applyP (previous :> counter :> args)
  let values := counter.add .one :: (List.ofFn args ++ [next, counter, previous])
  let premises : List (Formula × Fn (k + 2)) :=
    [(recCounter k, .call₁ successor counter), (recPrevious f, .var 0), (recStep s, proof)]
  have hLen : values.length = k + 4 := by simp [values]
  have hShapes : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ values.reverse.length := by
    intro v hv
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h
    · rw [h, List.length_reverse, hLen]
      exact ⟨rfl, by simp [recCounter, Formula.scope, Term.scope]⟩
    · rw [h, List.length_reverse, hLen]
      apply graphAt_shape
      · intro i
        cases i using Fin.cases with
        | zero => simp <;> omega
        | succ i => simp <;> omega
      · omega
    · rw [h, List.length_reverse, hLen]
      apply graphAt_shape
      · intro i
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          cases i using Fin.cases with
          | zero => simp <;> omega
          | succ i => simp <;> omega
      · omega
  have hG := (graphOf_props f.graph).2
  obtain ⟨step, hCheck⟩ := implicationPrinter values.reverse premises
    ⟨hG.1, by rw [List.length_reverse, hLen]; exact hG.2.trans (by omega)⟩ hShapes
    (fun M _ _ ρ => recStep_rule z s (provOps M gsC) ρ)
  refine ⟨step, fun M _ _ ρ n old hOld => ?_⟩
  let v := old :> n :> ρ
  let prev := f.eval (n :> ρ)
  let xs := (n + 1) :: (List.ofFn ρ ++ [s.eval (prev :> n :> ρ), n, prev])
  have hVar (i : Fin k) : (args i).eval v = ρ i := by
    simp only [args, v, Fn.eval_var, Matrix.cons_val_succ]
  have hPrevious : previous.eval v = prev := by
    change (f.applyP (counter :> args)).eval v = prev
    rw [Fn.eval_applyP]
    apply congrArg f.eval
    funext i
    exact Fin.cases rfl (fun j => hVar j) i
  have hStepArgs : (fun i => ((previous :> counter :> args) i).eval v) =
      (prev :> n :> ρ) := by
    funext i
    exact Fin.cases hPrevious (fun j => Fin.cases rfl hVar j) i
  have hc : counter.eval v = n := rfl
  have hXs : values.reverse.reverse.map (·.eval v) = xs := by
    simp only [values, List.reverse_reverse, List.map_cons, List.map_append, List.map_ofFn, List.map_nil,
      Function.comp_def, hVar, xs, next, hPrevious, Fn.eval_applyP, hStepArgs, Fn.eval_add, Fn.eval_one,
      hc]
  have hLenXs : xs.length = k + 4 := by simp [xs]
  have hHead : xs.getD 0 0 = n + 1 := rfl
  have hArg (i : Fin k) : xs.getD (i.val + 1) 0 = ρ i := getD_inputs ρ _ 0 i
  have hNew : xs.getD (k + 1) 0 = s.eval (prev :> n :> ρ) := getD_extra ρ _ 0 0
  have hCount : xs.getD (k + 2) 0 = n := getD_extra ρ _ 0 1
  have hOldVal : xs.getD (k + 3) 0 = prev := getD_extra ρ _ 0 2
  have hEnd : instanceM G xs = (graphEndP f).eval ((n + 1) :> ρ) := by
    rw [eval_graphEndP, List.ofFn_succ, Matrix.cons_val_zero, Fn.eval_prec_succ]
    have hList : xs = (List.ofFn ((n + 1) :> ρ) ++ [s.eval (prev :> n :> ρ)]) ++ [n, prev] := by
      simp only [xs, List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.cons_append,
        List.append_assoc, List.nil_append]
    rw [hList, CertProg.instanceM_append _ _ (by simpa using hG.2)]
    simp only [List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.cons_append]
    rfl
  have hPremises : ∀ p ∈ premises, (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum verifier.encode : M), p.2.eval v, instanceM p.1 xs] = 1 := by
    intro p hp
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]
      change (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), (Fn.call₁ successor counter).eval v, instanceM (recCounter k) xs] = 1
      have hCode : instanceM (recCounter k) xs = CertProg.at₂M (.eq (.succ (.var 0)) (.var 1)) n (n + 1) := by
        have hn : xs[k + 2]? = some n := by
          rw [List.getElem?_eq_getElem (by omega)]
          congr 1
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k + 2 < xs.length)] using hCount
        change instanceM (.eq (.succ (.var (k + 2))) (.var 0)) xs =
          instanceM (.eq (.succ (.var 0)) (.var 1)) [n, n + 1]
        rw [CertProg.instanceM_eq_succ hn rfl,
          CertProg.instanceM_eq_succ (xs := [n, n + 1]) (i := 0) (j := 1) rfl rfl]
      rw [hCode]
      simpa only [Fn.eval_call₁, hc] using hSucc M n
    · rw [h]
      change (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), old, instanceM (recPrevious f) xs] = 1
      have hCode : instanceM (recPrevious f) xs = (graphEndP f).eval (n :> ρ) := by
        refine graphAt_end f _ _ xs ?_ (by omega) (n :> ρ) ?_ hOldVal
        · intro i
          cases i using Fin.cases with
          | zero => simp <;> omega
          | succ i => simp <;> omega
        · intro i
          exact Fin.cases hCount hArg i
      rw [hCode]
      exact hOld
    · rw [h]
      change (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), proof.eval v, instanceM (recStep s) xs] = 1
      have hCode : instanceM (recStep s) xs = (graphEndP s).eval (prev :> n :> ρ) := by
        refine graphAt_end s _ _ xs ?_ (by omega) (prev :> n :> ρ) ?_ hNew
        · intro i
          cases i using Fin.cases with
          | zero => simp <;> omega
          | succ i =>
            cases i using Fin.cases with
            | zero => simp <;> omega
            | succ i => simp <;> omega
        · intro i
          exact Fin.cases hOldVal (fun j => Fin.cases hCount hArg j) i
      rw [hCode, eval_graphEndP]
      simpa only [proof, Fn.eval_applyP, hStepArgs, List.map_append, List.map_ofFn, Function.comp_def,
        Fn.eval_var, List.map_cons, List.map_nil] using hStep M (prev :> n :> ρ)
  have hAccepted := hCheck M v (fun p hp => by rw [hXs]; exact hPremises p hp)
  rw [hXs] at hAccepted
  change (checkCP false (TrProg.gsCode gsC)).eval
    ![(wordnum verifier.encode : M), step.eval v, instanceM G xs] = 1 at hAccepted
  rw [hEnd] at hAccepted
  exact hAccepted

/-- Primitive recursion on program values induces primitive recursion on the exact
graph certificates. Each step is checked at the current counter in the model. -/
theorem prec_printer {k : ℕ} (z : Fn k) (s : Fn (k + 2))
    (hZero : ∃ p, PrintsGraph z p) (hStep : ∃ p, PrintsGraph s p) :
    ∃ p, PrintsGraph (Fn.prec z s) p := by
  obtain ⟨zProof, hz⟩ := hZero
  obtain ⟨sProof, hs⟩ := hStep
  obtain ⟨successor, hSucc⟩ := NumeralCertificate.successor_printer
  obtain ⟨base, hBase⟩ := rec_base_printer z s zProof hz
  obtain ⟨step, hStepCheck⟩ := rec_step_printer z s sProof hs successor
    (by simpa only [NumeralCertificate.successorEq] using hSucc)
  refine ⟨Fn.prec base step, fun M _ _ v => ?_⟩
  let ρ : Fin k → M := fun i => v i.succ
  let n := v 0
  have hv : (n :> ρ) = v := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hRun := check_recursion base step (graphEndP (Fn.prec z s)) ρ n (hBase M ρ)
    (fun i old => hStepCheck M ρ i old)
  rw [hv, eval_graphEndP] at hRun
  simpa only [List.map_append, List.map_ofFn, Function.comp_def, Fn.eval_var, List.map_cons,
    List.map_nil] using hRun

end RecursionPrinting

end CDEBot.Install.GroundCertificate
