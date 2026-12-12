import CDEBot.Arith.ReturnFunctional
import CDEBot.Arith.ScanModel

/-!
# The opaque source `RM:0` never returns (M24, Appendix C)

The fixed opponent `q_∞ = RM:0` has no ladder print and no tree view, so its return-label box
is the whole menu and every ladder search against it is enabled. Its register program is the
empty instruction list. In every model of arithmetic, and against every partner code of the
model, its run is the initial configuration, one register configuration, then the sink at each
later step count, including the nonstandard ones. No step count certifies a return.
-/

namespace CDEBot.Guest

open CDEBot.Bytes

private theorem splitOn_loop : splitOn newline b!"RM:0" = [b!"RM:0"] := by decide

/-- `RM:0` is not a ladder print. -/
theorem ladread_loop : ladread b!"RM:0" = none := by
  unfold ladread
  rw [splitOn_loop]

private theorem parseText_loop (m : List Bytes) : Canonical.parseText m b!"RM:0" = none := by
  unfold Canonical.parseText
  rw [splitOn_loop]
  simp

private theorem rawHeader_loop (m : List Bytes) : Literal.rawHeader m b!"RM:0" = none := by
  unfold Literal.rawHeader
  have h : stripPrefix b!"def" b!"RM:0" = none := by decide
  rw [h]
  rfl

private theorem rawRows_loop (m : List Bytes) :
    Literal.rawRows m none [0] [] [b!"RM:0"] = none := by
  have h1 : Literal.isRest b!"RM:0" = false := by decide
  have h2 : ((b!"RM:0").takeWhile Canonical.isBlank).length = 0 := by decide
  rw [Literal.rawRows.eq_def]
  simp only [h2, List.drop_zero]
  rw [h1, rawHeader_loop]
  simp

private theorem parseRaw_loop (m : List Bytes) : Literal.parseRaw m b!"RM:0" = none := by
  have h : Literal.stripCR b!"RM:0" = b!"RM:0" := by decide
  unfold Literal.parseRaw Literal.normrowsRaw
  rw [h, splitOn_loop, rawRows_loop]
  simp

/-- `RM:0` has no syntax view at any menu: it is an opaque source. -/
theorem treeview_loop (m : List Bytes) : treeview m b!"RM:0" = none := by
  unfold treeview
  rw [parseText_loop, parseRaw_loop]

/-- The return-label box of `RM:0` is the whole menu. -/
theorem ret_loop (m : List Bytes) : ret m b!"RM:0" = m := by
  unfold ret
  rw [treeview_loop]

end CDEBot.Guest

namespace CDEBot.Arith.RunProg

open CDEBot.Bytes CDEBot.Surface CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open MenuProg (wordsCode)
open InstProg (eval_cast₁ eval_cast₂)
open StepProg (Mode stepP)

/-- The program number of a register source (input source). -/
private def progNumP : Fn 1 := .call₁ DecProg.rdecP (TextProg.dropWordP (.var 0) (.num 3))

private theorem progNumP_loop : progNumP.eval ![wordnum b!"RM:0"] = 1 := by
  have h : readDecimal ((b!"RM:0").drop 3) = some 0 := by decide
  simp only [progNumP, Fn.eval_call₁]
  rw [TextProg.dropWordP_nat _ _ _ b!"RM:0" (by simp), DecProg.rdecP_nat, InstProg.eval_num_nat,
    h]
  rfl

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The return-label box of `RM:0` is the whole menu in every model. -/
theorem retP_loop (m : List Bytes) :
    LiteralProg.retP.eval ![(wordsCode m : V), (wordnum b!"RM:0" : V)] = (wordsCode m : V) := by
  rw [← eval_cast₂, LiteralProg.retP_nat, Guest.ret_loop]

/-- The first step on `RM:0` enters the register machine at address zero. -/
theorem stepM_loop_init (mode : Mode) (m : List Bytes) (c r t : V) :
    stepM mode (pair (pair (wordsCode m : V) c) (pair r (pair (wordnum b!"RM:0" : V) t)))
      (pair 0 0) = pair 4 (pair 0 (pair (wordnum b!"RM:0" : V) (pair t 0 + 1) + 1)) := by
  have hl : LadderProg.ladreadP.eval ![(wordnum b!"RM:0" : V)] = 0 := by
    rw [← eval_cast₁, LadderProg.ladreadP_nat, Guest.ladread_loop]
    simp [LadderProg.optLad]
  have ht : LiteralProg.treeviewP.eval ![(wordsCode m : V), (wordnum b!"RM:0" : V)] = 0 := by
    rw [← eval_cast₂, LiteralProg.treeviewP_nat, Guest.treeview_loop]
    simp [ParseProg.optPT]
  have hr : RegisterProg.rmProgramP.eval ![(wordnum b!"RM:0" : V)] = 1 := by
    rw [← eval_cast₁, RegisterProg.rmProgramP_nat, Guest.rmProgram_loop]
    simp [WireProg.optN]
  simp [stepM, stepP, StepProg.initP, StepProg.initTreeP, StepProg.rmC, ReadProg.pushP, hl, ht,
    hr, InstProg.eval_ifEq]

/-- The empty instruction list of `RM:0` sends the register machine to the sink. -/
theorem stepM_loop_rm (mode : Mode) (m : List Bytes) (c r t regs : V) :
    stepM mode (pair (pair (wordsCode m : V) c) (pair r (pair (wordnum b!"RM:0" : V) t)))
      (pair 4 (pair 0 regs)) = pair 6 0 := by
  have hd : progNumP.eval ![(wordnum b!"RM:0" : V)] = 1 := by
    rw [← eval_cast₁, progNumP_loop, Nat.cast_one]
  have hf : RegisterProg.rmFetchP.eval ![(0 : V), 0] = 0 := by
    have h0 : RegisterProg.rmFetchP.eval ![0, 0] = 0 := by
      have hu : Guest.unlist 0 = [] := Guest.unlist_listint []
      rw [RegisterProg.rmFetchP_nat]
      simp [hu, RegisterProg.optRMInstr]
    have h := eval_cast₂ (V := V) RegisterProg.rmFetchP 0 0
    rw [h0] at h
    simpa using h.symm
  simp only [progNumP, Fn.eval_call₁, TextProg.dropWordP, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_num, Fn.eval_len, Matrix.cons_val_zero, Nat.cast_ofNat] at hd
  simp [stepM, stepP, StepProg.registerP, StepProg.rmInstrStepP, StepProg.sinkC,
    TextProg.dropWordP, hd, hf, InstProg.eval_ifEq]

/-- From the second step on, the run of `RM:0` is at the sink. -/
theorem iterM_loop (mode : Mode) (m : List Bytes) (c r t n : V) :
    iterM mode (n + 2)
      (pair (pair (wordsCode m : V) c) (pair r (pair (wordnum b!"RM:0" : V) t))) (pair 0 0) =
      pair 6 0 := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rw [zero_add, show (2 : V) = 0 + 1 + 1 by norm_num, iterM_succ, iterM_succ, iterM_zero,
      stepM_loop_init, stepM_loop_rm]
  case succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by ring, iterM_succ, ih, stepM_sink]

/-- **`RM:0` never halts**: at no step count of the model, against no partner code. -/
theorem iterM_loop_ne_halt (mode : Mode) (m : List Bytes) (c r t n a : V) :
    iterM mode n (pair (pair (wordsCode m : V) c) (pair r (pair (wordnum b!"RM:0" : V) t)))
      (pair 0 0) ≠ pair 5 a := by
  intro h
  by_cases h2 : 2 ≤ n
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h2
    rw [add_comm, iterM_loop] at h
    have h' := (pair_ext_iff.mp h).1
    norm_num at h'
  · rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (lt_of_not_ge h2)) with rfl | rfl
    · rw [iterM_zero] at h
      have h' := (pair_ext_iff.mp h).1
      norm_num at h'
    · rw [show (1 : V) = 0 + 1 by norm_num, iterM_succ, iterM_zero, stepM_loop_init] at h
      have h' := (pair_ext_iff.mp h).1
      norm_num at h'

end Model

/-- **No return by `RM:0`** in a model of PA: no step count passes the trace check of either
checker, against any partner code and for any action identifier. -/
theorem trCP_loop {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (mode : Mode) (vf : Formula)
    (gs : List Formula) (m : List Bytes) (r t n a : M) :
    (trCP mode).eval ![returnDataM vf gs m r (wordnum b!"RM:0" : M) t, n, a] ≠ 1 := fun h =>
  iterM_loop_ne_halt mode m _ r t n a (halt_of_count mode h)

end CDEBot.Arith.RunProg
