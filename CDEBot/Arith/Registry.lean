import CDEBot.Arith.BetaProg
import CDEBot.Arith.GoodProg
import CDEBot.Arith.VerifierModel

/-!
# Registry entries `6` and `7`, and the completed registry (M21a)

The last two ground graphs, `β` (entry `6`) and `good` (entry `7`), are the entries of the graphs
of `betaP` and `goodP`, exactly as for `d` and `inst` (`InstModel.lean`). With entries `0` to `5`
(M17b, M18) they make the concrete registry `gsC`, in the order of `GroundSpec`:

* `groundSpec_gsC`: the eight graphs are correct in ℕ;
* `graphProvider_gsC`: `gsC` is a graph provider, so every law of `CertLaws` that M19 to M20e
  proved for a graph provider over PA holds for it;
* `concreteOps_gsC`: entries `2`, `3` and `5` are the graphs of M18, as `certLaws_uniform` (M20e)
  assumes;
* `provOps_gsC_cat`, …, `provOps_gsC_good`: in every model of PA, the ground symbols over `gsC`
  read as the model functions of their programs.

The registry entries are compared by `simp only` on `graphAt` (`graphAt_gsC_0` …), never by
`rfl`: the entries are large formulas, and a definitional check could unfold one of them.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open BetaProg (betaP betaP_nat)
open GoodProg (goodP goodP_nat)

/-! ## Registry entries `6` and `7` -/

/-- The graph of `β`, as a Σ₁ formula. -/
def betaDef : 𝚺ᴬ₁.Semisentence 2 := betaP.graph

/-- The graph of `good`, as a Σ₁ formula. -/
def goodDef : 𝚺ᴬ₁.Semisentence 5 := goodP.graph

theorem betaDefines : Defines betaDef (fun u => Guest.betaCode (u 0)) :=
  Defines.of_eval (fun M _ _ => ⟨betaP.eval, fun w => Fn.graph_iff betaP w⟩)
    (fun w => (Fn.graph_iff betaP w).trans (by
      have e : (fun i : Fin 1 => w i.succ) = ![w 1] := by
        funext i
        refine Fin.cases ?_ (fun j => j.elim0) i
        rfl
      rw [e, betaP_nat]
      rfl))

theorem goodDefines :
    Defines goodDef (fun u => if Guest.goodCode (u 0) (u 1) (u 2) (u 3) then 1 else 0) :=
  Defines.of_eval (fun M _ _ => ⟨goodP.eval, fun w => Fn.graph_iff goodP w⟩)
    (fun w => (Fn.graph_iff goodP w).trans (by
      have e : (fun i : Fin 4 => w i.succ) = ![w 1, w 2, w 3, w 4] := by
        funext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_
          (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) j) i <;> rfl
      rw [e, goodP_nat]
      rfl))

/-- Registry entry `6`: the graph of `β`. -/
def betaGraph : Formula := graphOf betaDef

/-- Registry entry `7`: the graph of `good`. -/
def goodGraph : Formula := graphOf goodDef

theorem betaGraph_spec (a v : ℕ) : betaGraph.Holds (env [a, v]) ↔ v = Guest.betaCode a :=
  holds_graphOf betaDefines [a] rfl v

theorem goodGraph_spec (a b c e v : ℕ) :
    goodGraph.Holds (env [a, b, c, e, v]) ↔ v = if Guest.goodCode a b c e then 1 else 0 :=
  holds_graphOf goodDefines [a, b, c, e] rfl v

theorem betaGraph_laws : EntryLaws 6 betaGraph := entryLaws_graphOf rfl betaDefines

theorem goodGraph_laws : EntryLaws 7 goodGraph := entryLaws_graphOf rfl goodDefines

/-! ## The concrete registry -/

/-- **The concrete registry**: the eight ground graphs in the order of `GroundSpec`. -/
def gsC : List Formula :=
  [catGraph, decGraph, lenGraph, quotGraph, dGraph, instGraph, betaGraph, goodGraph]

theorem graphAt_gsC_0 : graphAt gsC 0 = catGraph := by
  simp only [graphAt, gsC, List.getD_cons_zero]

theorem graphAt_gsC_1 : graphAt gsC 1 = decGraph := by
  simp only [graphAt, gsC, List.getD_cons_succ, List.getD_cons_zero]

theorem graphAt_gsC_2 : graphAt gsC 2 = lenGraph := by
  simp only [graphAt, gsC, List.getD_cons_succ, List.getD_cons_zero]

theorem graphAt_gsC_3 : graphAt gsC 3 = quotGraph := by
  simp only [graphAt, gsC, List.getD_cons_succ, List.getD_cons_zero]

theorem graphAt_gsC_4 : graphAt gsC 4 = dGraph := by
  simp only [graphAt, gsC, List.getD_cons_succ, List.getD_cons_zero]

theorem graphAt_gsC_5 : graphAt gsC 5 = instGraph := by
  simp only [graphAt, gsC, List.getD_cons_succ, List.getD_cons_zero]

theorem graphAt_gsC_6 : graphAt gsC 6 = betaGraph := by
  simp only [graphAt, gsC, List.getD_cons_succ, List.getD_cons_zero]

theorem graphAt_gsC_7 : graphAt gsC 7 = goodGraph := by
  simp only [graphAt, gsC, List.getD_cons_succ, List.getD_cons_zero]

/-- The eight entries of `gsC` meet the laws of a graph provider. -/
theorem entryLaws_gsC : ∀ n < 8, EntryLaws n (graphAt gsC n) := by
  intro n hn
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  · rw [graphAt_gsC_0]; exact catGraph_laws
  · rw [graphAt_gsC_1]; exact decGraph_laws
  · rw [graphAt_gsC_2]; exact lenGraph_laws
  · rw [graphAt_gsC_3]; exact quotGraph_laws
  · rw [graphAt_gsC_4]; exact dGraph_laws
  · rw [graphAt_gsC_5]; exact instGraph_laws
  · rw [graphAt_gsC_6]; exact betaGraph_laws
  · rw [graphAt_gsC_7]; exact goodGraph_laws
  · omega

/-- **The ground graphs of `gsC` are correct in ℕ.** -/
theorem groundSpec_gsC : GroundSpec gsC := by
  refine ⟨fun n hn => (entryLaws_gsC n hn).scope, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [graphAt_gsC_0]; exact catGraph_spec
  · rw [graphAt_gsC_1]; exact decGraph_spec
  · rw [graphAt_gsC_2]; exact lenGraph_spec
  · rw [graphAt_gsC_3]; exact quotGraph_spec
  · rw [graphAt_gsC_4]; exact dGraph_spec
  · rw [graphAt_gsC_5]; exact instGraph_spec
  · rw [graphAt_gsC_6]; exact betaGraph_spec
  · rw [graphAt_gsC_7]; exact goodGraph_spec

/-- **The concrete registry is a graph provider.** -/
@[headline] theorem graphProvider_gsC : GraphProvider gsC :=
  graphProvider_of groundSpec_gsC entryLaws_gsC

/-- **The concrete registry has the ground operations of M18** at entries `2`, `3` and `5`. -/
theorem concreteOps_gsC : Verifier.ConcreteOps gsC :=
  ⟨graphAt_gsC_2, graphAt_gsC_3, graphAt_gsC_5⟩

/-! ## The ground symbols over `gsC` in every model of PA -/

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- `cat` reads as the concatenation of word codes. -/
theorem provOps_gsC_cat (x y : M) : (provOps M gsC).cat x y = TrialC.wcat x y := by
  refine ((provOp_spec graphProvider_gsC (n := 0) (by decide) [x, y] rfl (Ops.zero M) _).mp
    ?_).symm
  rw [graphAt_gsC_0, catGraph, sat_graphOf_env _ _ _ rfl]
  exact ((TrialC.wcat_defined (V := M)).df _).mpr (by simp)

/-- `dec` reads as the decimal print. -/
theorem provOps_gsC_dec (x : M) : (provOps M gsC).dec x = TrialC.dec x := by
  refine ((provOp_spec graphProvider_gsC (n := 1) (by decide) [x] rfl (Ops.zero M) _).mp
    ?_).symm
  rw [graphAt_gsC_1, decGraph, sat_graphOf_env _ _ _ rfl]
  exact ((TrialC.dec_defined (V := M)).df _).mpr (by simp)

/-- `d` reads as the diagonal instance program. -/
theorem provOps_gsC_d (x : M) : (provOps M gsC).d x = InstProg.dP.eval ![x] := by
  refine ((provOp_spec graphProvider_gsC (n := 4) (by decide) [x] rfl (Ops.zero M) _).mp
    ?_).symm
  rw [graphAt_gsC_4, dGraph, sat_graphOf_env _ _ _ rfl]
  refine (Fn.graph_iff InstProg.dP _).mpr ?_
  simp only [Matrix.cons_val_zero]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  rfl

/-- `β` reads as the program `betaP`. -/
theorem provOps_gsC_beta (x : M) : (provOps M gsC).beta x = betaP.eval ![x] := by
  refine ((provOp_spec graphProvider_gsC (n := 6) (by decide) [x] rfl (Ops.zero M) _).mp
    ?_).symm
  rw [graphAt_gsC_6, betaGraph, sat_graphOf_env _ _ _ rfl]
  refine (Fn.graph_iff betaP _).mpr ?_
  simp only [Matrix.cons_val_zero]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  rfl

/-- `good` reads as the program `goodP`. -/
theorem provOps_gsC_good (x y z w : M) :
    (provOps M gsC).good x y z w = goodP.eval ![x, y, z, w] := by
  refine ((provOp_spec graphProvider_gsC (n := 7) (by decide) [x, y, z, w] rfl (Ops.zero M)
    _).mp ?_).symm
  rw [graphAt_gsC_7, goodGraph, sat_graphOf_env _ _ _ rfl]
  refine (Fn.graph_iff goodP _).mpr ?_
  simp only [Matrix.cons_val_zero]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_
    (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) j) i <;> rfl

end Model

end CDEBot.Arith
