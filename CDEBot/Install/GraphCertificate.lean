import CDEBot.Arith.PackedProgram
import CDEBot.Install.GroundCertificate

/-! Checked instances of primitive-recursive program graphs. -/

namespace CDEBot.Install.GroundCertificate

open CDEBot.Arith CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open CertProg (checkCP instanceM)

private def graphSlots {n : ℕ} (inputs : Fin n → ℕ) (output : ℕ) : List ℕ :=
  List.ofFn inputs ++ [output]

/-- Select slots from a common assignment for a program's inputs and output. -/
def graphAt {n : ℕ} (f : Fn n) (inputs : Fin n → ℕ) (output : ℕ) : Formula :=
  (graphOf f.graph).many ((graphSlots inputs output).map Term.var)

/-- Print the exact graph end at the program's inputs and computed output. -/
def graphEndP {n : ℕ} (f : Fn n) : Fn n :=
  CertProg.numeralInstanceP (graphOf f.graph) ((List.ofFn (fun i => Fn.var i) ++ [f]).reverse)

private theorem graphSlots_getD {α : Type*} {n : ℕ} (inputs : Fin n → ℕ) (output : ℕ)
    (v : ℕ → α) (default : α) (i : Fin n) :
    ((graphSlots inputs output).map v).getD i default = v (inputs i) := by
  simp only [graphSlots, List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp),
    List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  rfl

theorem graphAt_shape {n cap : ℕ} (f : Fn n) (inputs : Fin n → ℕ) (output : ℕ)
    (hInputs : ∀ i, inputs i < cap) (hOutput : output < cap) :
    (graphAt f inputs output).noParam = true ∧ (graphAt f inputs output).scope ≤ cap := by
  have hShape := (graphOf_props f.graph).2
  have hArgs : (graphOf f.graph).scope ≤ ((graphSlots inputs output).map Term.var).length := by
    simpa [graphSlots] using hShape.2
  refine ⟨Formula.noParam_many hShape.1 ?_, Formula.scope_many_le hArgs ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    rfl
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    simp only [graphSlots, List.mem_append, List.mem_ofFn, List.mem_singleton] at hi
    rcases hi with ⟨j, rfl⟩ | rfl
    · exact Nat.succ_le_of_lt (hInputs j)
    · exact Nat.succ_le_of_lt hOutput

section Model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem sat_program_graph {n : ℕ} (f : Fn n) (o : Ops M) (ρ : ℕ → M) :
    sat o ρ (graphOf f.graph) ↔ ρ n = f.eval (fun i => ρ i) :=
  (sat_graphOf o f.graph ρ).trans ((f.eval_defined (V := M)).iff)

theorem eval_graphEndP {n : ℕ} (f : Fn n) (ρ : Fin n → M) :
    (graphEndP f).eval ρ = instanceM (graphOf f.graph) (List.ofFn ρ ++ [f.eval ρ]) := by
  let values := (List.ofFn (fun i => Fn.var i) ++ [f]).reverse
  have hShape := (graphOf_props f.graph).2
  have hScope : (graphOf f.graph).scope ≤ values.length := by simpa [values] using hShape.2
  rw [graphEndP, CertProg.eval_numeralInstanceP ρ values hShape.1 hScope]
  simp only [values, List.reverse_reverse, List.map_append, List.map_ofFn, List.map_cons,
    List.map_nil, Function.comp_def, Fn.eval_var]

theorem sat_graphAt {n : ℕ} (f : Fn n) (inputs : Fin n → ℕ) (output : ℕ)
    (o : Ops M) (ρ : ℕ → M) :
    sat o ρ (graphAt f inputs output) ↔ ρ output = f.eval (fun i => ρ (inputs i)) := by
  have hScope : (graphOf f.graph).scope ≤ ((graphSlots inputs output).map Term.var).length := by
    simpa [graphSlots] using (graphOf_props f.graph).2.2
  rw [graphAt, sat_many_env _ _ _ _ hScope]
  let args := (graphSlots inputs output).map ρ
  have hArgs : (((graphSlots inputs output).map Term.var).map (tval o ρ)) = args := by
    simp only [args, List.map_map, Function.comp_def, tval]
  rw [hArgs, sat_graphOf]
  have hValue : envM args n = ρ output := by
    simp [args, graphSlots, envM, List.getD_eq_getElem?_getD]
  have hInputs (i : Fin n) : envM args i = ρ (inputs i) := graphSlots_getD inputs output ρ 0 i
  rw [hValue]
  simp only [hInputs, (f.eval_defined (V := M)).iff]
  rfl

theorem instanceM_graphAt {n : ℕ} (f : Fn n) (inputs : Fin n → ℕ) (output : ℕ)
    (xs : List M) (hInputs : ∀ i, inputs i < xs.length) (hOutput : output < xs.length) :
    instanceM (graphAt f inputs output) xs = instanceM (graphOf f.graph)
      (List.ofFn (fun i => xs.getD (inputs i) 0) ++ [xs.getD output 0]) := by
  have hScope : (graphOf f.graph).scope ≤ (graphSlots inputs output).length := by
    simpa [graphSlots] using (graphOf_props f.graph).2.2
  rw [graphAt, CertProg.instanceM_many_vars _ _ hScope]
  · simp only [graphSlots, List.map_append, List.map_cons, List.map_nil,
      List.map_ofFn, Function.comp_def]
  · intro i hi
    simp only [graphSlots, List.mem_append, List.mem_ofFn, List.mem_singleton] at hi
    obtain ⟨j, rfl⟩ | rfl := hi
    · exact hInputs j
    · exact hOutput

theorem graphAt_end {n : ℕ} (f : Fn n) (inputs : Fin n → ℕ) (output : ℕ) (xs : List M)
    (hInputs : ∀ i, inputs i < xs.length) (hOutput : output < xs.length) (ρ : Fin n → M)
    (hArg : ∀ i, xs.getD (inputs i) 0 = ρ i) (hValue : xs.getD output 0 = f.eval ρ) :
    instanceM (graphAt f inputs output) xs = (graphEndP f).eval ρ := by
  rw [instanceM_graphAt f inputs output xs hInputs hOutput, eval_graphEndP, hValue]
  simp only [hArg]

end Model

/-- A graph certificate still has the required literal end when its inputs are selected from
a larger tuple of numerals. -/
theorem prints_graphAt {n k : ℕ} {f p : Fn n} (hp : PrintsGraph f p)
    (inputs : Fin n → ℕ) (output : ℕ) (values : List (Fn k))
    (hInputs : ∀ i, inputs i < values.length) (hOutput : output < values.length)
    (args : Fin n → Fn k)
    (hArg : ∀ i, values.getD (inputs i) .zero = args i)
    (hValue : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ ρ : Fin k → M,
      (values.getD output .zero).eval ρ = f.eval (fun i => (args i).eval ρ)) :
    Prints (graphAt f inputs output) values (p.applyP args) := by
  intro M _ _ ρ
  let xs := values.map (·.eval ρ)
  have hGet (i : ℕ) : xs.getD i 0 = (values.getD i .zero).eval ρ := by
    simp only [xs, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases values[i]? <;> rfl
  have hInputs' (i : Fin n) : inputs i < xs.length := by simpa [xs] using hInputs i
  have hOutput' : output < xs.length := by simpa [xs] using hOutput
  change (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
    (p.applyP args).eval ρ, instanceM (graphAt f inputs output) xs] = 1
  rw [Fn.eval_applyP, instanceM_graphAt f inputs output xs hInputs' hOutput']
  simp only [hGet, hArg, hValue M ρ]
  exact (by
    simpa only [PrintsGraph, Prints, List.map_append, List.map_ofFn, Function.comp_def, Fn.eval_var,
      List.map_cons, List.map_nil] using hp M (fun i => (args i).eval ρ))

section Composition

theorem getD_inputs {α : Type*} {k : ℕ} (inputs : Fin k → α) (ys : List α)
    (default : α) (i : Fin k) : (List.ofFn inputs ++ ys).getD i default = inputs i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp),
    List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

theorem getD_extra {α : Type*} {k : ℕ} (inputs : Fin k → α) (ys : List α)
    (default : α) (i : ℕ) : (List.ofFn inputs ++ ys).getD (k + i) default = ys.getD i default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn inputs).length ≤ k + i)]

end Composition

section BasicPrograms

private theorem constantGraph_printer {k : ℕ} (f : Fn k) (c : ℕ) (t : Term)
    (hGraph : graphOf f.graph = .eq (.var k) t)
    (hTerm : t.noParam = true ∧ t.scope = 0)
    (hValue : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ v : Fin k → M,
      f.eval v = (c : M))
    (hEval : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      tval (provOps M gsC) (fun _ => 0) t = (c : M)) : ∃ p, PrintsGraph f p := by
  let F := Formula.eq (Term.num c) t
  have hClosed : F.scope = 0 := by simp [F, Formula.scope, Term.scope_num, hTerm.2]
  have hNoParam : F.noParam = true := by simp [F, Formula.noParam, hTerm.1]
  obtain ⟨word, hWord⟩ := fixedCertificate hNoParam hClosed (fun M _ _ => by
    change tval (provOps M gsC) (fun _ => 0) (Term.num c) = tval (provOps M gsC) (fun _ => 0) t
    rw [tval_num, hEval M])
  refine ⟨InstProg.wordC word, fun M _ _ ρ => ?_⟩
  let xs := List.ofFn ρ ++ [(c : M)]
  have hc : xs[k]? = some (c : M) := by simp [xs]
  have hNum : InstProg.numcodeM (c : M) = (wordnum (Term.num c).encode : M) := by
    rw [show InstProg.numcodeM (c : M) = InstProg.numcodeP.eval ![(c : M)] from rfl,
      ← InstProg.eval_cast₁, InstProg.numcodeP_nat]
  have hEnd : instanceM (graphOf f.graph) xs = (wordnum F.encode : M) := by
    rw [hGraph, CertProg.instanceM_eq_closed_term hc hTerm.2, hNum, TrialC.wcat_cast, TrialC.wcat_cast]
    rfl
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def,
    Fn.eval_var, hValue M, InstProg.eval_wordC]
  change (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M),
    (wordnum word : M), instanceM (graphOf f.graph) xs] = 1
  rw [hEnd]
  exact CertProg.accept_of_entry (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC) (TrialC.isWord_cast word).1 (TrialC.isWord_cast F.encode).1
    (CertProg.word_leaf hWord)

theorem zero_printer (k : ℕ) : ∃ p, PrintsGraph (Fn.zero : Fn k) p :=
  constantGraph_printer .zero 0 .zero rfl ⟨rfl, rfl⟩ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

theorem one_printer (k : ℕ) : ∃ p, PrintsGraph (Fn.one : Fn k) p :=
  constantGraph_printer .one 1 (.succ .zero) rfl ⟨rfl, rfl⟩ (fun _ _ _ _ => by simp)
    (fun M _ _ => by simp [tval])

private theorem projection_graph {k : ℕ} (i : Fin k) :
    graphOf (Fn.var i).graph = .eq (.var k) (.var i.val) := by
  unfold graphOf
  change (Formula.eq (.var 0) (.var (i.val + 1))).many (.var k :: (List.range k).map Term.var) = _
  simp [Formula.many, Formula.bind, Term.bind, Formula.manyVar, i.isLt, Term.shift]

theorem projection_printer {k : ℕ} (i : Fin k) : ∃ p, PrintsGraph (Fn.var i) p := by
  let F := Formula.eq (.var 0) (.var 0)
  obtain ⟨p, hp⟩ := specializeCertificate (F := F) [Fn.var i] rfl (show F.scope ≤ 1 by decide)
    (fun _ _ _ _ => rfl)
  refine ⟨p, fun M _ _ ρ => ?_⟩
  let xs := List.ofFn ρ ++ [ρ i]
  have hLeft : xs[k]? = some (ρ i) := by simp [xs]
  have hRight : xs[i.val]? = some (ρ i) := by
    dsimp only [xs]
    rw [List.getElem?_append_left (by simpa using i.isLt), List.getElem?_ofFn, dite_eq_left i.isLt]
  have hEnd : instanceM (graphOf (Fn.var i).graph) xs = instanceM F [ρ i] := by
    rw [projection_graph, CertProg.instanceM_eq_vars hLeft hRight]
    exact (CertProg.instanceM_eq_vars (xs := [ρ i]) (i := 0) (j := 0) rfl rfl).symm
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil,
    Function.comp_def, Fn.eval_var]
  change (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), p.eval ρ,
    instanceM (graphOf (Fn.var i).graph) xs] = 1
  rw [hEnd]
  simpa only [List.reverse_singleton, List.map_cons, List.map_nil, Fn.eval_var] using hp M ρ

end BasicPrograms

/-- When two programs compute the same function in PA, checked instances of one graph
can be translated to checked instances of the other's literal graph. -/
theorem graph_printer_of_eval_eq {k : ℕ} {p q : Fn k} (h : ∃ printer, PrintsGraph p printer)
    (hEq : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ v : Fin k → M,
      p.eval v = q.eval v) : ∃ printer, PrintsGraph q printer := by
  obtain ⟨old, hOld⟩ := h
  let values := List.ofFn (fun i : Fin k => Fn.var i) ++ [q]
  let premises : List (Formula × Fn k) := [(graphOf p.graph, old)]
  have hCount : values.reverse.length = k + 1 := by simp [values]
  have hShapes : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ values.reverse.length := by
    intro v hv
    rw [List.mem_singleton.mp hv, hCount]
    exact (graphOf_props p.graph).2
  obtain ⟨printer, hCheck⟩ := implicationPrinter (F := graphOf q.graph) values.reverse premises
    ⟨(graphOf_props q.graph).2.1, hCount.symm ▸ (graphOf_props q.graph).2.2⟩ hShapes
    (by
      intro M _ _ ρ
      change sat (provOps M gsC) ρ (graphOf p.graph) → sat (provOps M gsC) ρ (graphOf q.graph)
      rw [sat_program_graph, sat_program_graph]
      exact fun h => h.trans (hEq M _))
  refine ⟨printer, fun M _ _ v => ?_⟩
  have hPremises : ∀ r ∈ premises, (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum verifier.encode : M), r.2.eval v, instanceM r.1 (values.map (·.eval v))] = 1 := by
    intro r hr
    rw [List.mem_singleton.mp hr]
    simpa only [values, List.map_append, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def,
      Fn.eval_var, hEq M v] using hOld M v
  have hAccepted := hCheck M v (by simpa only [List.reverse_reverse] using hPremises)
  simpa only [List.reverse_reverse, values] using hAccepted

private theorem sat_chain_iff {M : Type} [ORingStructure M] (o : Ops M) (ρ : ℕ → M)
    (F : Formula) (premises : List Formula) :
    sat o ρ (chain premises F) ↔ ((∀ P ∈ premises, sat o ρ P) → sat o ρ F) := by
  induction premises with
  | nil => simp [chain]
  | cons P ps ih =>
    change (sat o ρ P → sat o ρ (chain ps F)) ↔ _
    rw [ih]
    constructor
    · intro h hp
      exact h (hp P List.mem_cons_self) fun Q hQ => hp Q (List.mem_cons_of_mem P hQ)
    · intro h hp hps
      exact h fun Q hQ => (List.mem_cons.mp hQ).elim (fun e => e ▸ hp) (hps Q)

/-- The proofs of the argument graphs and the called graph certify the graph of a specified
composition, at any fixed arities. -/
theorem composition_printer {n k : ℕ} (f : Fn n) (args : Fin n → Fn k) (result : Fn k)
    (hf : ∃ printer, PrintsGraph f printer) (hArgs : ∀ i, ∃ printer, PrintsGraph (args i) printer)
    (hEval : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ v : Fin k → M,
      result.eval v = f.eval (fun i => (args i).eval v)) : ∃ printer, PrintsGraph result printer := by
  classical
  obtain ⟨pf, hpf⟩ := hf
  choose proofs hProof using hArgs
  let G := graphOf result.graph
  let input (i : Fin k) := Fn.var i
  let valueSlot (i : Fin n) := k + 1 + i.val
  let values := List.ofFn input ++ [result] ++ List.ofFn args
  let argument (i : Fin n) := graphAt (args i) Fin.val (valueSlot i)
  let called := graphAt f valueSlot k
  let entries (i : Fin n) := (argument i, proofs i)
  let calls : List (Formula × Fn k) := (called, pf.applyP args) :: List.ofFn entries
  have hCount : values.length = k + 1 + n := by simp [values]; omega
  have hInput (i : Fin k) : i.val < values.length := by rw [hCount]; omega
  have hSlot (i : Fin n) : valueSlot i < values.length := by dsimp [valueSlot]; rw [hCount]; omega
  have hResult : k < values.length := by rw [hCount]; omega
  have hMember {p : Formula × Fn k} (hp : p ∈ calls) :
      p = (called, pf.applyP args) ∨ ∃ i, p = entries i := by
    simp only [calls, List.mem_cons, List.mem_ofFn] at hp
    exact hp.elim Or.inl (fun ⟨i, hi⟩ => Or.inr ⟨i, hi.symm⟩)
  have hShapes : ∀ p ∈ calls, p.1.noParam = true ∧ p.1.scope ≤ values.reverse.length := by
    intro p hp
    rcases hMember hp with h | ⟨i, h⟩
    · rw [h, List.length_reverse]
      exact graphAt_shape f valueSlot k hSlot hResult
    · rw [h, List.length_reverse]
      exact graphAt_shape (args i) Fin.val (valueSlot i) hInput (hSlot i)
  have hRule (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ρ : ℕ → M) :
      sat (provOps M gsC) ρ (chain (calls.map Prod.fst) G) := by
    let o := provOps M gsC
    apply (sat_chain_iff o ρ G _).mpr
    intro hs
    have hCall : sat o ρ called := hs _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
    have hWitness (i : Fin n) : ρ (valueSlot i) = (args i).eval (fun j => ρ j) :=
      (sat_graphAt (args i) Fin.val (valueSlot i) o ρ).mp
        (hs _ (List.mem_map.mpr ⟨entries i, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩), rfl⟩))
    apply (sat_program_graph result o ρ).mpr
    rw [hEval M]
    exact ((sat_graphAt f valueSlot k o ρ).mp hCall).trans (congrArg f.eval (funext hWitness))
  have hG := (graphOf_props result.graph).2
  obtain ⟨printer, hp⟩ := implicationPrinter values.reverse calls
    ⟨hG.1, by rw [List.length_reverse, hCount]; exact hG.2.trans (by omega)⟩ hShapes hRule
  refine ⟨printer, fun M _ _ v => ?_⟩
  let computed (i : Fin n) := (args i).eval v
  let inputAndValue := List.ofFn v ++ [result.eval v]
  let xs := inputAndValue ++ List.ofFn computed
  have hVals : values.reverse.reverse.map (·.eval v) = xs := by
    simp only [values, List.reverse_reverse, List.map_append, List.map_cons, List.map_nil,
      List.map_ofFn, Function.comp_def, input, Fn.eval_var, inputAndValue, computed, xs]
  have hLen : xs.length = k + 1 + n := by simp [xs, inputAndValue]; omega
  have hIn (i : Fin k) : xs.getD i 0 = v i := by
    simpa only [xs, inputAndValue, List.append_assoc] using getD_inputs v _ 0 i
  have hGetResult : xs.getD k 0 = result.eval v := by
    simpa only [xs, inputAndValue, List.append_assoc, List.singleton_append, List.getD_cons_zero,
      Nat.add_zero] using
      getD_extra v (result.eval v :: List.ofFn computed) 0 0
  have hGetValue (i : Fin n) : xs.getD (valueSlot i) 0 = computed i := by
    have hShift : (k + 1 + i.val) = k + (i.val + 1) := by omega
    have hGet := getD_extra v (result.eval v :: List.ofFn computed) 0 (i.val + 1)
    rw [← hShift] at hGet
    rw [List.getD_cons_succ] at hGet
    have hi : (List.ofFn computed).getD i 0 = computed i := by
      simpa only [List.append_nil] using getD_inputs computed [] 0 i
    simpa only [xs, inputAndValue, valueSlot, List.append_assoc, List.singleton_append, List.append_nil] using
      hGet.trans hi
  have hPremises : ∀ p ∈ calls, (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum verifier.encode : M), p.2.eval v, instanceM p.1 xs] = 1 := by
    intro p hp
    rcases hMember hp with h | ⟨i, h⟩
    · rw [h]
      change (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), (pf.applyP args).eval v, instanceM called xs] = 1
      have hEnd : instanceM called xs = (graphEndP f).eval computed :=
        graphAt_end f valueSlot k xs (by intro i; rw [hLen]; exact Nat.add_lt_add_left i.isLt _)
          (by omega) computed hGetValue (hGetResult.trans (hEval M v))
      rw [hEnd, eval_graphEndP]
      simpa only [Fn.eval_applyP, List.map_append, List.map_ofFn, Function.comp_def, Fn.eval_var,
        List.map_cons, List.map_nil, computed] using hpf M computed
    · rw [h]
      change (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), (proofs i).eval v, instanceM (argument i) xs] = 1
      have hEnd : instanceM (argument i) xs = (graphEndP (args i)).eval v :=
        graphAt_end (args i) Fin.val (valueSlot i) xs (by intro j; omega)
          (by dsimp [valueSlot]; rw [hLen]; exact Nat.add_lt_add_left i.isLt _) v hIn (hGetValue i)
      rw [hEnd, eval_graphEndP]
      simpa only [List.map_append, List.map_ofFn, Function.comp_def, Fn.eval_var, List.map_cons,
        List.map_nil, entries] using hProof i M v
  have hAccepted := hp M v (by simpa only [hVals] using hPremises)
  rw [hVals, show instanceM (graphOf result.graph) xs = instanceM G inputAndValue from
    CertProg.instanceM_append _ _ (by simpa [inputAndValue] using hG.2)] at hAccepted
  simpa only [inputAndValue, List.map_append, List.map_ofFn, List.map_cons, List.map_nil,
    Function.comp_def, Fn.eval_var] using hAccepted

/-- A checked arithmetic relation which entails a program's graph can be used as a
certificate of that graph. -/
theorem graph_printer_of_relation {k : ℕ} (f : Fn k) {H : Formula}
    (hH : H.noParam = true ∧ H.scope ≤ k + 1)
    (hRule : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ ρ : ℕ → M,
      sat (provOps M gsC) ρ H → ρ k = f.eval (fun i => ρ i))
    (hCert : ∃ p, Prints H (List.ofFn (fun i => Fn.var i) ++ [f]) p) : ∃ p, PrintsGraph f p := by
  obtain ⟨proof, hProof⟩ := hCert
  let values := List.ofFn (fun i => Fn.var i) ++ [f]
  let premises : List (Formula × Fn k) := [(H, proof)]
  have hLen : values.reverse.length = k + 1 := by simp [values]
  have hF := (graphOf_props f.graph).2
  have hShapes : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ values.reverse.length := by
    intro p hp
    rw [List.mem_singleton.mp hp, hLen]
    exact hH
  obtain ⟨printer, hPrinter⟩ := implicationPrinter (F := graphOf f.graph) values.reverse premises
    ⟨hF.1, hLen.symm ▸ hF.2⟩ hShapes (by
      intro M _ _ ρ
      change sat (provOps M gsC) ρ H → sat (provOps M gsC) ρ (graphOf f.graph)
      rw [sat_program_graph]
      exact hRule M ρ)
  refine ⟨printer, fun M _ _ ρ => ?_⟩
  have hOut := hPrinter M ρ fun p hp => by
    rw [List.mem_singleton.mp hp, List.reverse_reverse]
    exact hProof M ρ
  simpa only [List.reverse_reverse, values] using hOut


/-- Compose a unary call and preserve the literal graph of the call. -/
theorem call₁_printer {k : ℕ} (f : Fn 1) (g : Fn k)
    (hf : ∃ p, PrintsGraph f p) (hg : ∃ p, PrintsGraph g p) :
    ∃ p, PrintsGraph (Fn.call₁ f g) p := by
  refine composition_printer f ![g] (Fn.call₁ f g) hf ?_ ?_
  · intro i
    exact Fin.cases hg (fun j => j.elim0) i
  · intro M _ _ ρ
    rw [Fn.eval_call₁]
    apply congrArg f.eval
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i

end CDEBot.Install.GroundCertificate
