import CDEBot.Arith.RegisterArithmetic
import CDEBot.Arith.RegisterSource

/-! Execute the compiled program with the two input registers supplied by the source parser. -/

namespace CDEBot.Arith.RegisterProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)

/-- The two-input program laid out from address zero, returning the value in register two. -/
def compiledBlock (f : Fn 2) : Block := (Compiled.compile f).block ![0, 1] 2 3

def compiledProgram (f : Fn 2) : List RMInstr := (compiledBlock f).program 2

private theorem inputLayout : Layout (![0, 1] : Fin 2 → ℕ) 2 3 := by
  exact ⟨by decide, by decide, by decide⟩

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem initial_read (own other : M) (i : Fin 2) :
    read i.val (stackM [own, other]) = (![own, other] : Fin 2 → M) i := by
  rw [read, nthM_stackM]
  fin_cases i <;> rfl

/-- At its return instruction the compiled program retains both original input words. -/
@[headline] theorem compiled_inputs_preserved (f : Fn 2) (own other : M) (i : Fin 2) :
    read i.val ((compiledBlock f).result (stackM [own, other])) = (![own, other] : Fin 2 → M) i := by
  exact ((Compiled.compile f).result M inputLayout (stackM [own, other]) (i.isLt.trans (by decide))).trans
    ((ite_eq_right i.isLt.ne).trans (initial_read own other i))

/-- The literal register source terminates at the action selected by the arithmetic body,
with no restriction on the model budget. -/
@[headline] theorem compiled_halt (vf r : Formula) (gs : List Formula) (m : List Bytes) (f : Fn 2)
    (k other : M) {a : ℕ} (hPos : 0 < a) (hBound : a - 1 < m.length)
    (hEval : f.eval ![RegisterBenchmark.sourceM (compiledProgram f) k, other] = (a : M)) :
    ∃ n : M,
      let s := RegisterBenchmark.sourceM (compiledProgram f) k
      let ctx := returnDataM vf gs m (wordnum r.encode : M) s other
      RunProg.iterM .closed n ctx (pair 0 0) = pair 5 (Installed.aid m[a - 1] : M) := by
  let b := compiledBlock f
  let p : Machine M := ⟨vf, r, gs, m, compiledProgram f, k, other⟩
  let own := RegisterBenchmark.sourceM p.code k
  let mem := stackM [own, other]
  let output := b.result mem
  have hValid : b.Valid := (Compiled.compile f).valid inputLayout
  have hEntry : b.entry 0 b.width = 0 := by unfold Block.entry; split <;> simp_all
  have hCode : Block.Placed p.code (b.assemble 0 b.width) 0 := b.placed_program 2
  have hRun := p.executes b hValid 0 b.width hCode mem
  rw [hEntry, Nat.cast_zero] at hRun
  have hInputs : (fun i : Fin 2 => read ((![0, 1] : Fin 2 → ℕ) i) mem) = ![own, other] := by
    funext i
    have hi : (![0, 1] : Fin 2 → ℕ) i = i.val := by fin_cases i <;> rfl
    change read ((![0, 1] : Fin 2 → ℕ) i) (stackM [own, other]) = _
    rw [hi]
    exact initial_read own other i
  have hValue : read 2 output = (a : M) := by
    exact ((Compiled.compile f).result M inputLayout mem (j := 2) (by decide)).trans
      ((if_pos rfl).trans (by rw [hInputs]; exact hEval))
  have hOne (state : M) : RunProg.iterM .closed 1 p.context state = RunProg.stepM .closed p.context state := by
    simpa only [zero_add, RunProg.iterM_zero] using RunProg.iterM_succ .closed (0 : M) p.context state
  have hStart : RunProg.stepM .closed p.context (pair 0 0) = machineState 0 mem :=
    RegisterBenchmark.register_init vf r gs m p.code k other
  have hRetCode : p.code[b.width]? = some (.ret 2) := b.program_output 2
  refine ⟨1 + π₂ (b.run mem) + 1, ?_⟩
  change RunProg.iterM .closed (1 + π₂ (b.run mem) + 1) p.context (pair 0 0) = _
  rw [RunProg.iterM_succ, RunProg.iterM_add, hOne, hStart, hRun]
  exact p.ret_action hRetCode output hPos hValue hBound

end CDEBot.Arith.RegisterProg
