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

end CDEBot.Arith.RegisterProg
