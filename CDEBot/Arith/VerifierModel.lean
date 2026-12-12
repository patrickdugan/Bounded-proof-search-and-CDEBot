import CDEBot.Arith.Verifier

/-!
# The verifier inside a model of PA (M20b)

The bridge from the verifier formula to the checker program, in every model of PA and at every
value, standard or not:

* `sat_verG_iff`: the checker formula holds at `(c, x, y)` exactly when the checker program
  returns `1` there;
* `sat_verifier_iff`: **the verifier holds at `(x, y)` exactly when the checker program accepts
  `(⌜V⌝, x, y)`**. The code `⌜V⌝` stays a symbolic cast and is never computed (see M20c);
* `ConcreteOps`: registry entries `2`, `3` and `5` are the graphs of length, division and
  instantiation, as in the registry of M18; under it the ground symbols `len`, `quot` and
  `inst` read in a model as `wlen`, division and `instM` (`provOps_len`, `provOps_quot`,
  `provOps_inst`).
-/

namespace CDEBot.Arith.Verifier

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrProg (gsCode)

section Model

variable {gs : List Formula} {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- **The checker formula in a model of PA**, at any values: its truth is the value of the
checker program. -/
theorem sat_verG_iff (pad : Bool) (c : M) (ρ : ℕ → M) :
    sat (provOps M gs) (cons c ρ) (verG pad gs) ↔
      (CertProg.checkCP pad (gsCode gs)).eval ![c, ρ 0, ρ 1] = 1 := by
  have hs := (graphOf_props (CertProg.checkCP pad (gsCode gs)).graph).2.2
  rw [verG, sat_many_env _ _ _ _ (by simpa using hs), sat_graphOf, Fn.graph_iff]
  have e : (fun i : Fin 3 => (envM (List.map (tval (provOps M gs) (cons c ρ))
      [Term.var 0, Term.var 1, Term.var 2, Term.num 1])) ↑i) = ![c, ρ 0, ρ 1] := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) i <;>
      simp [envM, tval]
  have e1 : envM (List.map (tval (provOps M gs) (cons c ρ))
      [Term.var 0, Term.var 1, Term.var 2, Term.num 1]) 3 = 1 := by simp [envM, tval, tval_num]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at *
  rw [e1, e]
  exact eq_comm

/-- **The verifier in a model of PA**, at any values: it holds exactly when the checker program
accepts the pair under the code of the verifier. -/
theorem sat_verifier_iff (hP : GraphProvider gs) (pad : Bool) (ρ : ℕ → M) :
    sat (provOps M gs) ρ (verifier pad gs) ↔
      (CertProg.checkCP pad (gsCode gs)).eval
        ![((wordnum (verifier pad gs).encode : ℕ) : M), ρ 0, ρ 1] = 1 := by
  rw [verifier_def, sat_fixpt hP (verG_props pad gs).2.1 M ρ, ← verifier_def, sat_instantiate,
    tval_num, sat_verG_iff]

/-! ## Concrete ground symbols -/

/-- **Concrete ground symbols**: registry entries `2`, `3` and `5` are the graphs of length,
division and instantiation of M18. -/
structure ConcreteOps (gs : List Formula) : Prop where
  len : graphAt gs 2 = lenGraph
  quot : graphAt gs 3 = quotGraph
  inst : graphAt gs 5 = instGraph

variable (hP : GraphProvider gs) (hC : ConcreteOps gs)
include hP hC

/-- `len` reads as the length of a word. -/
theorem provOps_len {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    (provOps M gs).len x = TrialC.wlen x := by
  refine ((provOp_spec hP (n := 2) (by decide) [x] rfl (Ops.zero M) _).mp ?_).symm
  rw [hC.len, lenGraph, sat_graphOf_env _ _ _ rfl]
  exact ((TrialC.wlen_defined (V := M)).df _).mpr (by simp)

/-- `quot` reads as division. -/
theorem provOps_quot {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    (provOps M gs).quot x y = x / y := by
  refine ((provOp_spec hP (n := 3) (by decide) [x, y] rfl (Ops.zero M) _).mp ?_).symm
  rw [hC.quot, quotGraph, sat_graphOf_env _ _ _ rfl]
  exact ((div_defined (V := M)).df _).mpr (by simp)

/-- `inst` reads as the instance program. -/
theorem provOps_inst {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    (provOps M gs).inst x y = InstProg.instM x y := by
  refine ((provOp_spec hP (n := 5) (by decide) [x, y] rfl (Ops.zero M) _).mp ?_).symm
  rw [hC.inst, instGraph, sat_graphOf_env _ _ _ rfl]
  refine (Fn.graph_iff InstProg.instP _).mpr ?_
  simp only [InstProg.instM, Matrix.cons_val_zero]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i <;> rfl

end Model

end CDEBot.Arith.Verifier
