import CDEBot.Arith.CompileProg
import CDEBot.Arith.IterationModel
import CDEBot.Arith.ReverseModel

/-!
# The positive branch of a compiled model root (M22b)

After the compiler reads the first guard and leaf, later rows may add instructions but
cannot change the first two emitted instructions.
-/

namespace CDEBot.Arith.CompileProg

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CDEBot.Bytes
open TrialA (Fn)
open SubstProg (nthM dropM)
open TextProg (lenLP)
open LadderProg (iterateM iterateM_head iterateM_succ iterateM_zero)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def accLen (acc : V) : V := lenLP.eval ![acc]

private instance accLen_definable : 𝚺ᴬ₁-Function₁ (accLen : V → V) :=
  (Fn.defined₁ lenLP (fun _ => rfl)).to_definable

private def FirstTwo (first second acc : V) : Prop :=
  2 ≤ accLen acc ∧ nthM (accLen acc - 1) acc = first ∧ nthM (accLen acc - 1 - 1) acc = second

private theorem firstTwo_push {first second acc : V} (h : FirstTwo first second acc) (v : V) :
    FirstTwo first second (pair v acc + 1) := by
  obtain ⟨hl, hfirst, hsecond⟩ := h
  have he : accLen (pair v acc + 1) = accLen acc + 1 := lenLP_push v acc
  have hl₁ : 1 ≤ accLen acc := (by norm_num : (1 : V) ≤ 2).trans hl
  have ht₁ : accLen acc = (accLen acc - 1) + 1 := (tsub_add_cancel_of_le hl₁).symm
  have ht₂ : accLen acc - 1 = (accLen acc - 1 - 1) + 1 := by
    apply (tsub_add_cancel_of_le ?_).symm
    have h : (1 : V) + 1 ≤ accLen acc := by simpa only [one_add_one_eq_two] using hl
    obtain ⟨x, hx⟩ := le_iff_exists_add.mp h
    rw [hx, show (1 : V) + 1 + x = (x + 1) + 1 by ring, add_tsub_cancel_right]
    exact le_add_of_nonneg_left zero_le
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact hl.trans (le_add_of_nonneg_right zero_le)
  · rw [he, add_tsub_cancel_right]
    conv_lhs => enter [1]; rw [ht₁]
    rw [SubstProg.nthM_push_succ, hfirst]
  · rw [he, add_tsub_cancel_right]
    conv_lhs => enter [1]; rw [ht₂]
    rw [SubstProg.nthM_push_succ, hsecond]

private theorem instruction_step_keeps {first second cfg : V}
    (h : FirstTwo first second (π₂(π₂ cfg))) :
    FirstTwo first second (π₂ (π₂ (instructionStepP.eval ![cfg]))) := by
  unfold instructionStepP
  simp only [Fn.eval_ite, InstProg.eval_ifEq, Fn.eval_add, Fn.eval_pr, Fn.eval_sub, Fn.eval_var,
    Fn.eval_one, Fn.eval_zero, Fn.eval_fst, Fn.eval_snd, Fn.eval_call₂,
    Matrix.cons_val_zero, ReadProg.pushP]
  split
  · exact h
  split
  · simpa only [pi₂_pair] using h
  · simp only [pi₂_pair]
    exact firstTwo_push h _

private theorem iterate_keeps {first second cfg : V}
    (h : FirstTwo first second (π₂(π₂ cfg))) :
    ∀ n, FirstTwo first second (π₂ (π₂ (iterateM instructionStepP n cfg))) := by
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · unfold FirstTwo
    definability
  case zero => simpa using h
  case succ n ih => rw [iterateM_succ]; exact instruction_step_keeps ih

set_option maxHeartbeats 500000 in
-- Reducing the compiler and its two iterator steps uses more than the default budget.
/-- Compiling a guard followed by its positive leaf makes address zero an ask at the given
budget and address one the given return. -/
theorem compileP_positive (k q a tail : V) :
    let guard := pair 1 (pair 1 (pair k q))
    let leaf := pair 0 (pair 2 a)
    let rows := pair guard (pair leaf tail + 1) + 1
    ∃ fail, let code := compileP.eval ![(0 : V), rows]
      nthM 0 code = pair 1 (pair k (pair q fail)) + 1 ∧ nthM 1 code = pair 0 a + 1 := by
  let guard := pair 1 (pair 1 (pair k q))
  let leaf := pair 0 (pair 2 a)
  let rest := pair leaf tail + 1
  let rows := pair guard rest + 1
  let fail := 1 + elseCountP.eval ![rest, (1 : V)]
  let first := pair 1 (pair k (pair q fail)) + 1
  let second := pair 0 a + 1
  let s₀ := pair 0 (pair rows 0)
  let s₁ := pair 1 (pair rest (pair first 0 + 1))
  let s₂ := pair 2 (pair tail (pair second (pair first 0 + 1) + 1))
  have hstep₀ : instructionStepP.eval ![s₀] = s₁ := by
    simp [instructionStepP, ReadProg.pushP, s₀, s₁, rows, guard, rest, first, fail]
  have hstep₁ : instructionStepP.eval ![s₁] = s₂ := by
    simp [instructionStepP, ReadProg.pushP, s₁, s₂, rest, leaf, second, one_add_one_eq_two]
  have hlen : lenLP.eval ![rows] = (lenLP.eval ![tail] + 1) + 1 := by
    simp [rows, rest, lenLP_push]
  let cfg := iterateM instructionStepP (lenLP.eval ![tail]) s₂
  have hstart : FirstTwo first second (π₂ (π₂ s₂)) := by
    have hzero : lenLP.eval ![(0 : V)] = 0 := lenLP_stackM ([] : List V)
    let acc := pair second (pair first 0 + 1) + 1
    have hlen : accLen acc = (1 : V) + 1 := by simp [acc, accLen, lenLP_push, hzero]
    simp only [s₂, pi₂_pair]
    change FirstTwo first second acc
    unfold FirstTwo
    rw [hlen, add_tsub_cancel_right, tsub_self]
    refine ⟨by norm_num, ?_, by simp [acc]⟩
    have he := SubstProg.nthM_push_succ second (pair first 0 + 1) (0 : V)
    simpa only [zero_add, SubstProg.nthM_push_zero] using he
  have htwo : FirstTwo first second (π₂ (π₂ cfg)) := iterate_keeps hstart _
  have hdone : compileP.eval ![(0 : V), rows] = finishInstructionsP.eval ![cfg] := by
    simp only [compileP, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_pr, Fn.eval_var, Fn.eval_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, hlen]
    change finishInstructionsP.eval
      ![iterateM instructionStepP ((lenLP.eval ![tail] + 1) + 1) s₀] = _
    rw [iterateM_head, hstep₀, iterateM_head, hstep₁]
  let acc := π₂ (π₂ cfg)
  obtain ⟨hl, hf, hs⟩ := htwo
  have h1 : (1 : V) < accLen acc := lt_of_lt_of_le (by norm_num) hl
  refine ⟨fail, ?_, ?_⟩
  · rw [hdone]
    change nthM 0 (ReadProg.revP.eval ![accLen acc, acc]) = first
    rw [nthM_revP acc (lt_trans one_pos h1), tsub_zero, hf]
  · rw [hdone]
    change nthM 1 (ReadProg.revP.eval ![accLen acc, acc]) = second
    rw [nthM_revP acc h1, hs]

/-- The compiled root and both leaf addresses for a one-test benchmark. -/
theorem compileP_two_leaves (k q : V) (a b : Bytes) :
    let rows : List V := [pair 1 (pair 1 (pair k q)), pair 0 (pair 2 (wordnum a : V)),
      pair 2 1, pair 0 (pair 2 (wordnum b : V))]
    let code := compileP.eval ![(0 : V), stackM rows]
    nthM 0 code = pair 1 (pair k (pair q 2)) + 1 ∧
      nthM 1 code = pair 0 (wordnum a : V) + 1 ∧
      nthM 2 code = pair 0 (wordnum b : V) + 1 := by
  let ga := pair 1 (pair 1 (pair k q))
  let aa := pair (0 : V) (pair 2 (wordnum a : V))
  let bb := pair (0 : V) (pair 2 (wordnum b : V))
  let rest : List V := [aa, pair 2 1, bb]
  let ia := pair (0 : V) (wordnum a : V) + 1
  let ib := pair (0 : V) (wordnum b : V) + 1
  let ig := pair 1 (pair k (pair q 2)) + 1
  let state (o : V) (src acc : List V) := pair o (pair (stackM src) (stackM acc))
  have hCount : elseCountP.eval ![stackM rest, (1 : V)] = 1 := by
    let row := InstProg.encL ([Guest.Op.leaf 2 a, Guest.Op.els 1, Guest.Op.leaf 2 b].map
      CanonProg.opCode)
    have hRest : stackM rest = (row : V) := by
      simp [rest, aa, bb, row, CanonProg.opCode, stackM_cast, pair_model_cast]
    rw [hRest]
    simpa only [Nat.cast_one, row, elseCountP_two_leaves] using
      (InstProg.eval_cast₂ (V := V) elseCountP row 1).symm
  have hStep₀ : instructionStepP.eval ![state 0 (ga :: rest) []] = state 1 rest [ig] := by
    simp [instructionStepP, state, stackM, ga, hCount, ig, ReadProg.pushP, one_add_one_eq_two]
  have hStep₁ : instructionStepP.eval ![state 1 rest [ig]] = state 2 [pair 2 1, bb] [ia, ig] := by
    simp [instructionStepP, state, stackM, rest, aa, ia, ReadProg.pushP, one_add_one_eq_two]
  have hStep₂ : instructionStepP.eval ![state 2 [pair 2 1, bb] [ia, ig]] = state 2 [bb] [ia, ig] := by
    simp [instructionStepP, state, stackM, ReadProg.pushP]
  have hStep₃ : instructionStepP.eval ![state 2 [bb] [ia, ig]] = state (2 + 1) [] [ib, ia, ig] := by
    simp [instructionStepP, state, stackM, bb, ib, ReadProg.pushP]
  have hLen : lenLP.eval ![stackM (ga :: rest)] = (0 + 1 + 1 + 1 + 1 : V) := by
    rw [lenLP_stackM]
    norm_num [rest]
  have hCompile : compileP.eval ![(0 : V), stackM (ga :: rest)] =
      finishInstructionsP.eval ![state (2 + 1) [] [ib, ia, ig]] := by
    simp only [compileP, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_pr, Fn.eval_var, Fn.eval_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, hLen]
    change finishInstructionsP.eval
      ![iterateM instructionStepP (0 + 1 + 1 + 1 + 1) (state 0 (ga :: rest) [])] = _
    rw [iterateM_head, hStep₀, iterateM_head, hStep₁, iterateM_head, hStep₂,
      iterateM_head, hStep₃, iterateM_zero]
  change nthM 0 (compileP.eval ![(0 : V), stackM (ga :: rest)]) = ig ∧
    nthM 1 (compileP.eval ![(0 : V), stackM (ga :: rest)]) = ia ∧
    nthM 2 (compileP.eval ![(0 : V), stackM (ga :: rest)]) = ib
  rw [hCompile]
  let acc := stackM [ib, ia, ig]
  have hFinish : finishInstructionsP.eval ![state (2 + 1) [] [ib, ia, ig]] =
      ReadProg.revP.eval ![lenLP.eval ![acc], acc] := by simp [finishInstructionsP, state, acc]
  rw [hFinish]
  have hAcc : lenLP.eval ![acc] = 3 := by dsimp only [acc]; rw [lenLP_stackM]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [nthM_revP acc (by rw [hAcc]; norm_num : (0 : V) < lenLP.eval ![acc]), hAcc]
    rw [show (3 : V) = 2 + 1 by norm_num, add_tsub_cancel_right, tsub_zero,
      ← Nat.cast_ofNat, nthM_stackM]
    rfl
  · rw [nthM_revP acc (by rw [hAcc]; norm_num : (1 : V) < lenLP.eval ![acc]), hAcc]
    rw [show (3 : V) = (1 + 1) + 1 by norm_num, add_tsub_cancel_right, add_tsub_cancel_right,
      ← Nat.cast_one, nthM_stackM]
    rfl
  · rw [nthM_revP acc (by rw [hAcc]; norm_num : (2 : V) < lenLP.eval ![acc]), hAcc]
    rw [show (3 : V) - 1 - 2 = ((0 : ℕ) : V) by norm_num, nthM_stackM]
    rfl

end CDEBot.Arith.CompileProg
