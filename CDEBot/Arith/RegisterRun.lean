import CDEBot.Arith.RegisterBenchmark
import CDEBot.Arith.Return

/-! The guest interpreter executes compiled register instructions at model-valued inputs. -/

namespace CDEBot.Arith.RegisterProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Surface CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open SubstProg (nthM nthP)
open MenuProg (wordsCode)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Write into a finite list of model-valued registers. Unallocated registers read as zero. -/
def writeRegs (regs : List M) (i : ℕ) (v : M) : List M :=
  (regs ++ List.replicate (i + 1 - regs.length) 0).set i v

theorem writeRegP_model (regs : List M) (i : ℕ) (v : M) :
    writeRegP.eval ![stackM regs, (i : M), v] = stackM (writeRegs regs i v) := by
  let s := regs ++ List.replicate (i + 1 - regs.length) 0
  let load : Fn 2 :=
    InstProg.ifEq₂ (.var 0) (.fst (.snd (.var 1))) (.snd (.snd (.var 1)))
      (.call₂ nthP (.var 0) (.fst (.var 1)))
  have hLen : s.length = max regs.length (i + 1) := by simp [s]; omega
  have hSize : (if (if (regs.length : M) < (i : M) + 1 then (1 : M) else 0) = 0 then
      (regs.length : M) else (i : M) + 1) = (s.length : M) := by
    rw [hLen]
    by_cases h : regs.length < i + 1
    · have hc : (regs.length : M) < (i : M) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_lt.mpr h :
          (regs.length : M) < ((i + 1 : ℕ) : M))
      rw [ite_eq_left hc, ite_eq_right _root_.one_ne_zero, max_eq_right h.le, Nat.cast_add, Nat.cast_one]
    · have hc : ¬ (regs.length : M) < (i : M) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (fun hc : (regs.length : M) < ((i + 1 : ℕ) : M) => h (Nat.cast_lt.mp hc))
      rw [ite_eq_right hc, ite_eq_left rfl, max_eq_left (Nat.le_of_not_gt h)]
  simp only [writeRegP, Fn.eval_call₂, Fn.eval_ite, InstProg.eval_ltP, Fn.eval_call₁,
    Fn.eval_pr, Fn.eval_add, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, lenLP_stackM, hSize]
  change (MenuProg.tabulateP load).eval ![(s.length : M), pair (stackM regs) (pair (i : M) v)] =
    stackM (s.set i v)
  rw [tabulateP_cast]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hLeft hRight
    have hj : j < s.length := by simpa using hRight
    simp only [List.getElem_map, List.getElem_range, List.getElem_set, load, InstProg.eval_ifEq₂,
      Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_call₂, Matrix.cons_val_zero,
      Matrix.cons_val_one, pi₁_pair, pi₂_pair, Nat.cast_inj]
    change (if j = i then v else nthM (j : M) (stackM regs)) = _
    rw [nthM_stackM]
    by_cases h : j = i
    · simp [h]
    · have hi : i ≠ j := Ne.symm h
      simp only [h, hi, ↓reduceIte]
      by_cases hl : j < regs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
        exact (List.getElem_append_left hl).symm
      · have hle : regs.length ≤ j := Nat.le_of_not_gt hl
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hle, Option.getD_none]
        simp [s, List.getElem_append_right hle]

/-- Incrementing writes the new value and jumps to the instruction's literal address. -/
theorem rmInstrStepP_inc (m : List Bytes) (regs : List M) (i j : ℕ) :
    StepProg.rmInstrStepP.eval ![(wordsCode m : M), stackM regs,
      (optRMInstr (some (.inc i j)) : M)] =
        pair 4 (pair (j : M) (stackM (writeRegs regs i (regs.getD i 0 + 1)))) := by
  have hCode : (optRMInstr (some (.inc i j)) : M) = pair 0 (pair (i : M) (j : M)) + 1 := by
    simp [optRMInstr, pair_model_cast]
  have hp : pair (0 : M) (pair (i : M) (j : M)) + 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [StepProg.rmInstrStepP, hCode, hp, StepProg.rmC, Fn.eval_ite, InstProg.eval_ifEq,
    Fn.eval_call₃, Fn.eval_call₂, Fn.eval_var, Fn.eval_add, Fn.eval_sub, Fn.eval_num,
    Fn.eval_one, Fn.eval_fst, Fn.eval_snd, Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_tsub_cancel_right, pi₁_pair,
    pi₂_pair, Nat.cast_zero, Nat.cast_ofNat, ↓reduceIte, writeRegP_model]
  change pair 4 (pair (j : M) (stackM (writeRegs regs i (nthM (i : M) (stackM regs) + 1)))) = _
  rw [nthM_stackM]

/-- A conditional jump reads a model-valued register and decrements it on the positive branch. -/
theorem rmInstrStepP_jz (m : List Bytes) (regs : List M) (i j h : ℕ) :
    StepProg.rmInstrStepP.eval ![(wordsCode m : M), stackM regs,
      (optRMInstr (some (.jz i j h)) : M)] =
        if regs.getD i 0 = 0 then pair 4 (pair (j : M) (stackM regs))
        else pair 4 (pair (h : M) (stackM (writeRegs regs i (regs.getD i 0 - 1)))) := by
  have hCode : (optRMInstr (some (.jz i j h)) : M) =
      pair 1 (pair (i : M) (pair (j : M) (h : M))) + 1 := by
    simp [optRMInstr, pair_model_cast]
  have hp : pair (1 : M) (pair (i : M) (pair (j : M) (h : M))) + 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [StepProg.rmInstrStepP, hCode, hp, StepProg.rmC, Fn.eval_ite, InstProg.eval_ifEq,
    Fn.eval_call₃, Fn.eval_call₂, Fn.eval_var, Fn.eval_sub, Fn.eval_num, Fn.eval_one, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, add_tsub_cancel_right, pi₁_pair, pi₂_pair,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, _root_.one_ne_zero, ↓reduceIte, writeRegP_model]
  change (if nthM (i : M) (stackM regs) = 0 then _ else
    pair 4 (pair (h : M) (stackM (writeRegs regs i (nthM (i : M) (stackM regs) - 1))))) = _
  rw [nthM_stackM]

/-- A return instruction reads its designated register and interprets it as a menu position. -/
theorem rmInstrStepP_ret (m : List Bytes) (regs : List M) (i : ℕ) :
    StepProg.rmInstrStepP.eval ![(wordsCode m : M), stackM regs,
      (optRMInstr (some (.ret i)) : M)] =
      StepProg.rmRetP.eval ![(wordsCode m : M), regs.getD i 0] := by
  have hCode : (optRMInstr (some (.ret i)) : M) = pair 2 (i : M) + 1 := by
    simp [optRMInstr, pair_model_cast]
  have hPos : pair 2 (i : M) + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [StepProg.rmInstrStepP, hCode, hPos, Fn.eval_ite, InstProg.eval_ifEq,
    Fn.eval_call₂, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_fst, Fn.eval_snd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, add_tsub_cancel_right, pi₁_pair, pi₂_pair, Nat.cast_zero, Nat.cast_one,
    show (2 : M) ≠ 0 by norm_num, show (2 : M) ≠ 1 by norm_num, ↓reduceIte]
  change StepProg.rmRetP.eval ![(wordsCode m : M), nthM (i : M) (stackM regs)] = _
  rw [nthM_stackM]

/-- A register containing a valid literal menu position halts with the installed action code. -/
theorem rmInstrStepP_ret_action (m : List Bytes) (regs : List M) (i a : ℕ) (hPos : 0 < a)
    (hMem : regs.getD i 0 = (a : M)) (hA : a - 1 < m.length) :
    StepProg.rmInstrStepP.eval ![(wordsCode m : M), stackM regs,
      (optRMInstr (some (.ret i)) : M)] = pair 5 (Installed.aid m[a - 1] : M) := by
  rw [rmInstrStepP_ret, hMem, ← InstProg.eval_cast₂]
  have hLen : TextProg.lenLP.eval ![wordsCode m] = m.length := by
    simp [wordsCode, TextProg.lenLP_nat]
  have hNth : nthP.eval ![a - 1, wordsCode m] = wordnum m[a - 1] := by
    simp [wordsCode, TableProg.nthP_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hA]
  have hRet : StepProg.rmRetP.eval ![wordsCode m, a] = pair 5 (Installed.aid m[a - 1]) := by
    simp only [StepProg.rmRetP, Fn.eval_var, Fn.eval_ite, Matrix.cons_val_one, Matrix.cons_val_zero,
      hPos.ne', ↓reduceIte, InstProg.eval_ltP_nat, StepProg.menuLen, Fn.eval_call₁, hLen,
      show ¬ m.length < a by omega, StepProg.haltC, Fn.eval_pr, InstProg.eval_num_nat,
      Fn.eval_call₂, Fn.eval_sub, Fn.eval_one, TrialC.fsub_nat, hNth, MenuProg.aidP_nat]
  rw [hRet, pair_model_cast] <;> norm_num

/-- The register interpreter fetches instructions from the compiled prefix, with no restriction
on the model's budget or the values in the registers. -/
theorem registerP_fetch_model (program : List RMInstr) (k : M) (pc : ℕ)
    (hpc : pc < program.length) (m regs : M) :
    StepProg.registerP.eval ![m, RegisterBenchmark.sourceM program k, pair (pc : M) regs] =
      StepProg.rmInstrStepP.eval ![m, regs, (optRMInstr program[pc]? : M)] := by
  let number := RegisterBenchmark.programNumberM program k
  let tail := TrialC.dec number
  have hPrefix := TrialC.isWord_cast (V := M) b!"RM:"
  have hDrop : (TextProg.dropWordP (.var 0) (.var 1) : Fn 2).eval
      ![RegisterBenchmark.sourceM program k, (3 : M)] = tail := by
    have hLen : TrialC.wlen (wordnum b!"RM:" : M) = 3 := by simpa using hPrefix.2
    rw [← hLen]
    exact TextModel.dropWordP_join hPrefix.1 (decimal_word number).1
  have hDecimal : DecProg.rdecP.eval ![tail] = number + 1 := by
    rw [DecProg.rdecP_eval]
    exact TrialC.rdec_dec number
  have hPositive : number + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [StepProg.registerP, TextProg.dropWordP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃,
    Fn.eval_call₂, Fn.eval_var, Fn.eval_len, Fn.eval_num, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair]
  have hTail : WireProg.sliceP.eval ![RegisterBenchmark.sourceM program k, (3 : M),
      TrialC.wlen (RegisterBenchmark.sourceM program k)] = tail := by
    simpa only [TextProg.dropWordP, Fn.eval_call₃, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hDrop
  rw [show ((3 : ℕ) : M) = 3 by norm_num, hTail, hDecimal, ite_eq_right hPositive,
    add_tsub_cancel_right]
  exact congrArg (fun code => StepProg.rmInstrStepP.eval ![m, regs, code])
    (RegisterBenchmark.prefix_fetch_model program k pc hpc)

theorem stepM_register_fetch (vf r : Formula) (gs : List Formula) (m : List Bytes)
    (program : List RMInstr) (k t regs : M) {pc : ℕ} (hpc : pc < program.length) :
    let ctx := returnDataM vf gs m (wordnum r.encode : M) (RegisterBenchmark.sourceM program k) t
    RunProg.stepM .closed ctx (pair 4 (pair (pc : M) regs)) =
      StepProg.rmInstrStepP.eval ![(wordsCode m : M), regs, (optRMInstr program[pc]? : M)] := by
  let ctx := returnDataM vf gs m (wordnum r.encode : M) (RegisterBenchmark.sourceM program k) t
  have hStep : RunProg.stepM .closed ctx (pair 4 (pair (pc : M) regs)) =
      StepProg.registerP.eval ![(wordsCode m : M), RegisterBenchmark.sourceM program k,
        pair (pc : M) regs] := by
    simp only [ctx, returnDataM, RunProg.stepM, StepProg.stepP, InstProg.eval_ifEq,
      Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, pi₁_pair, pi₂_pair, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  exact hStep.trans (registerP_fetch_model program k pc hpc _ regs)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem writeRegs_fixed {regs : List M} {i : ℕ} (hi : i < regs.length) (v : M) :
    writeRegs regs i v = regs.set i v := by
  have hLen : i + 1 - regs.length = 0 := by omega
  simp [writeRegs, hLen]

private theorem decrement_loop (ctx stop : M) (start : M → M)
    (hDef : 𝚺ᴬ₁-Function₁ start)
    (hStep : ∀ v, RunProg.stepM .closed ctx (start v) =
      if v = 0 then stop else start (v - 1)) (a : M) :
    RunProg.iterM .closed (a + 1) ctx (start a) = stop := by
  induction a using ISigma1.sigma1_succ_induction
  · definability
  · rw [RunProg.iterM_succ, RunProg.iterM_zero, hStep, ite_eq_left rfl]
  · rename_i n ih
    have hPositive : n + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
    have hSingle (state : M) : RunProg.iterM .closed 1 ctx state = RunProg.stepM .closed ctx state := by
      simpa only [zero_add, RunProg.iterM_zero] using RunProg.iterM_succ .closed (0 : M) ctx state
    rw [show n + 1 + 1 = 1 + (n + 1) by ring, RunProg.iterM_add, hSingle, hStep,
      ite_eq_right hPositive, add_tsub_cancel_right]
    exact ih

private theorem register_start_definable (code mem i : M) (write : M → M → M → M)
    (hWrite : 𝚺ᴬ₁-Function₃ write) :
    𝚺ᴬ₁-Function₁ (fun v : M => pair 4 (pair code (write mem i v))) := by
  definability

/-- A decrement loop that jumps back to itself clears its register and reaches the exit
after exactly one more step than the register's initial value, also at nonstandard values. -/
theorem clear_register_run (vf r : Formula) (gs : List Formula) (m : List Bytes)
    (program : List RMInstr) (k t : M) (pc out i : ℕ) (regs : List M) (hi : i < regs.length)
    (hpc : pc < program.length) (hInstruction : program[pc] = .jz i out pc) (a : M) :
    let ctx := returnDataM vf gs m (wordnum r.encode : M) (RegisterBenchmark.sourceM program k) t
    RunProg.iterM .closed (a + 1) ctx (pair 4 (pair (pc : M) (stackM (regs.set i a)))) =
      pair 4 (pair (out : M) (stackM (regs.set i 0))) := by
  let ctx := returnDataM vf gs m (wordnum r.encode : M) (RegisterBenchmark.sourceM program k) t
  let write (mem index value : M) := writeRegP.eval ![mem, index, value]
  have hWrite : 𝚺ᴬ₁-Function₃ write := (Fn.defined₃ writeRegP fun _ _ _ => rfl).to_definable
  let start (value : M) := pair 4 (pair (pc : M) (write (stackM regs) (i : M) value))
  let stop := pair 4 (pair (out : M) (stackM (regs.set i 0)))
  have hStart (value : M) : start value = pair 4 (pair (pc : M) (stackM (regs.set i value))) := by
    simp only [start, write, writeRegP_model, writeRegs_fixed hi]
  have hStep (value : M) : RunProg.stepM .closed ctx (start value) =
      if value = 0 then stop else start (value - 1) := by
    rw [hStart, stepM_register_fetch vf r gs m program k t _ hpc, List.getElem?_eq_getElem hpc,
      hInstruction, rmInstrStepP_jz]
    have hRead : (regs.set i value).getD i 0 = value := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]
    have hi' : i < (regs.set i value).length := by simpa using hi
    rw [hRead, writeRegs_fixed hi', List.set_set, hStart]
    by_cases hz : value = 0 <;> simp [stop, hz]
  have hDef : 𝚺ᴬ₁-Function₁ start := register_start_definable (pc : M) (stackM regs) (i : M) write hWrite
  have hRun := decrement_loop ctx stop start hDef hStep a
  simpa only [hStart, stop] using hRun

end CDEBot.Arith.RegisterProg
