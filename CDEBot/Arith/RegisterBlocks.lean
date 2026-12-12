import CDEBot.Arith.RegisterRun
import CDEBot.Arith.StackModel

/-! Structured blocks for the guest register machine. Their layouts use absolute jump
addresses. A block has one entry and one exit, and never executes a return instruction. -/

namespace CDEBot.Arith.RegisterProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open SubstProg (nthM nthP)

inductive Block where
  | skip
  | inc (i : ℕ)
  | dec (i : ℕ)
  | seq (a b : Block)
  | count (i : ℕ) (body : Block)
  | branch (i : ℕ) (zero positive : Block)

namespace Block

def width : Block → ℕ
  | .skip => 0
  | .inc _ | .dec _ => 1
  | .seq a b => a.width + b.width
  | .count _ b => 1 + b.width
  | .branch _ z p => 2 + z.width + p.width

/-- The entry of an empty block is its continuation. -/
def entry (b : Block) (base out : ℕ) : ℕ := if b.width = 0 then out else base

/-- Emit the guest instructions of a block starting at `base`, with continuation `out`. -/
def assemble : Block → ℕ → ℕ → List RMInstr
  | .skip, _, _ => []
  | .inc i, _, out => [.inc i out]
  | .dec i, _, out => [.jz i out out]
  | .seq a b, base, out =>
    a.assemble base (b.entry (base + a.width) out) ++ b.assemble (base + a.width) out
  | .count i body, base, out =>
    .jz i out (body.entry (base + 1) base) :: body.assemble (base + 1) base
  | .branch i z p, base, out =>
    .jz i (z.entry (base + 2) out) (base + 1) ::
      .inc i (p.entry (base + 2 + z.width) out) ::
      (z.assemble (base + 2) out ++ p.assemble (base + 2 + z.width) out)

@[simp] theorem length_assemble (b : Block) (base out : ℕ) :
    (b.assemble base out).length = b.width := by
  induction b generalizing base out <;> simp [assemble, width, *, Nat.add_comm] <;> omega

@[simp] theorem seq_entry (a b : Block) (base out : ℕ) :
    (Block.seq a b).entry base out = a.entry base (b.entry (base + a.width) out) := by
  by_cases h : a.width = 0 <;> simp [entry, width, h]

/-- A fragment's absolute addresses contain precisely its emitted instructions. -/
def Placed (program code : List RMInstr) (base : ℕ) : Prop :=
  ∀ i < code.length, program[base + i]? = code[i]?

private theorem placed_left {program a b : List RMInstr} {base : ℕ}
    (h : Placed program (a ++ b) base) : Placed program a base := by
  intro i hi
  exact (h i (by simp; omega)).trans (List.getElem?_append_left hi)

private theorem placed_right {program a b : List RMInstr} {base : ℕ}
    (h : Placed program (a ++ b) base) : Placed program b (base + a.length) := by
  intro i hi
  simpa only [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right a.length i),
    Nat.add_sub_cancel_left] using h (a.length + i) (by simp; omega)

private theorem placed_single {program : List RMInstr} {i : RMInstr} {pc : ℕ}
    (h : Placed program [i] pc) : program[pc]? = some i := by
  simpa using h 0 (by simp)

/-- Append a single return instruction to a block, reading the output register. -/
def program (b : Block) (out : ℕ) : List RMInstr := b.assemble 0 b.width ++ [.ret out]

theorem placed_program (b : Block) (out : ℕ) : Placed (b.program out) (b.assemble 0 b.width) 0 := by
  intro i hi
  simp [program, List.getElem?_append_left hi]

theorem program_output (b : Block) (out : ℕ) : getElem? (b.program out) b.width = some (.ret out) := by
  simp [program, List.getElem?_append_right]

end Block

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def read (i : ℕ) (mem : M) : M := nthM (i : M) mem
noncomputable def write (i : ℕ) (v mem : M) : M := writeRegP.eval ![mem, (i : M), v]

private theorem read_beyond (mem : M) (i : ℕ) (hi : TextProg.lenLP.eval ![mem] ≤ (i : M)) :
    read i mem = 0 := by
  rw [read, SubstProg.nthM_eq, (lenLP_le_iff_dropM_eq_zero _ _).mp hi]
  simp [SubstProg.pi₁_zero_model]

/-- Writing a register leaves all other lookups unchanged, even if it grows the vector. -/
theorem read_write (mem v : M) (i j : ℕ) :
    read j (write i v mem) = if j = i then v else read j mem := by
  let load : Fn 2 := InstProg.ifEq₂ (.var 0) (.fst (.snd (.var 1))) (.snd (.snd (.var 1)))
    (.call₂ nthP (.var 0) (.fst (.var 1)))
  let len := TextProg.lenLP.eval ![mem]
  let n := max len ((i : M) + 1)
  let data := pair mem (pair (i : M) v)
  have he : write i v mem = (MenuProg.tabulateP load).eval ![n, data] := by
    have hs : (if (if len < (i : M) + 1 then (1 : M) else 0) = 0 then len else (i : M) + 1) = n := by
      by_cases h : len < (i : M) + 1
      · rw [ite_eq_left h, ite_eq_right _root_.one_ne_zero, show n = _ from max_eq_right h.le]
      · rw [ite_eq_right h, ite_eq_left rfl, show n = _ from max_eq_left (le_of_not_gt h)]
    unfold write writeRegP
    simp only [Fn.eval_call₂, Fn.eval_ite, InstProg.eval_ltP, Fn.eval_call₁, Fn.eval_add, Fn.eval_one, Fn.eval_var,
      Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ← show len = TextProg.lenLP.eval ![mem] from rfl, hs,
      data]
    rfl
  by_cases hj : (j : M) < n
  · have hRead := congrArg (read j) he
    change read j (write i v mem) = nthM (j : M) ((MenuProg.tabulateP load).eval ![n, data]) at hRead
    refine hRead.trans ((nthM_tabulateP load hj).trans ?_)
    simp only [load, InstProg.eval_ifEq₂, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_call₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, pi₁_pair, pi₂_pair, data, Nat.cast_inj,
      nthP_eval_eq_nthM, read]
  · have hge := le_of_not_gt hj
    have hne : j ≠ i := by
      intro h
      subst j
      exact hj ((lt_add_one (i : M)).trans_le (le_max_right _ _))
    have hlen : TextProg.lenLP.eval ![write i v mem] = n := by rw [he, lenLP_tabulateP]
    rw [read_beyond _ _ (hlen.trans_le hge), if_neg hne, read_beyond _ _ ((le_max_left _ _).trans hge)]

private def loadP {k : ℕ} (i : ℕ) (mem : Fn k) : Fn k := .call₂ nthP (.num i) mem
private def storeP {k : ℕ} (i : ℕ) (v mem : Fn k) : Fn k := .call₃ writeRegP mem (.num i) v

private theorem eval_loadP {k : ℕ} (i : ℕ) (mem : Fn k) (ρ : Fin k → M) :
    (loadP i mem).eval ρ = read i (mem.eval ρ) := by
  rw [loadP, Fn.eval_call₂, Fn.eval_num]
  rfl

private theorem eval_storeP {k : ℕ} (i : ℕ) (v mem : Fn k) (ρ : Fin k → M) :
    (storeP i v mem).eval ρ = write i (v.eval ρ) (mem.eval ρ) := by
  rw [storeP, Fn.eval_call₃, Fn.eval_num]
  rfl

/-- The executable semantics pairs the resulting packed register vector with the step count. -/
private def loopP (i : ℕ) (b : Fn 1) : Fn 2 :=
  let mem := (Fn.var 0 : Fn 3).fst
  let next := Fn.call₁ b (storeP i ((loadP i mem).sub .one) mem)
  .prec (.pr (.var 0) .zero)
    (.call₁ (.pr (.fst (.var 0)) (.add (.snd (.var 0)) .one))
      (.call₂ (.pr (.fst (.var 1)) (.add (.snd (.var 0)) (.snd (.var 1)))) (.var 0) next))

def Block.runP : Block → Fn 1
  | .skip => .pr (.var 0) .zero
  | .inc i => .pr (storeP i ((loadP i (.var 0)).add .one) (.var 0)) .one
  | .dec i =>
    .pr (.ite (loadP i (.var 0)) (storeP i ((loadP i (.var 0)).sub .one) (.var 0)) (.var 0)) .one
  | .seq a b =>
    .call₂ (.pr (.fst (.var 1)) (.add (.snd (.var 0)) (.snd (.var 1))))
      (.call₁ a.runP (.var 0)) (.call₁ b.runP (.fst (.call₁ a.runP (.var 0))))
  | .count i b =>
    .call₁ (.pr (.fst (.var 0)) (.add (.snd (.var 0)) .one))
      (.call₂ (loopP i b.runP) (loadP i (.var 0)) (.var 0))
  | .branch i z p =>
    .ite (loadP i (.var 0))
      (.call₁ (.pr (.fst (.var 0)) (.add (.snd (.var 0)) (.num 2)))
        (.call₁ p.runP (storeP i (loadP i (.var 0))
          (storeP i ((loadP i (.var 0)).sub .one) (.var 0)))))
      (.call₁ (.pr (.fst (.var 0)) (.add (.snd (.var 0)) .one)) (.call₁ z.runP (.var 0)))

/-- Registers whose final values may change. The branch instruction restores its test register. -/
def Block.writes : Block → List ℕ
  | .skip => []
  | .inc i | .dec i => [i]
  | .seq a b => a.writes ++ b.writes
  | .count i b => i :: b.writes
  | .branch _ a b => a.writes ++ b.writes

/-- Counted bodies must preserve the loop counter. -/
def Block.Valid : Block → Prop
  | .skip | .inc _ | .dec _ => True
  | .seq a b | .branch _ a b => a.Valid ∧ b.Valid
  | .count i b => i ∉ b.writes ∧ b.Valid

noncomputable def Block.run (b : Block) (mem : M) : M := b.runP.eval ![mem]

noncomputable def Block.loop (i : ℕ) (b : Block) (n mem : M) : M :=
  (loopP i b.runP).eval ![n, mem]

noncomputable def decMem (i : ℕ) (mem : M) : M := write i (read i mem - 1) mem
noncomputable def restored (i : ℕ) (mem : M) : M := write i (read i mem) (decMem i mem)

theorem read_restored (i j : ℕ) (mem : M) : read j (restored i mem) = read j mem := by
  by_cases h : j = i
  · subst j
    simp [restored, read_write]
  · simp [restored, decMem, read_write, h]

theorem eval_loop_zero (i : ℕ) (b : Block) (mem : M) : b.loop i 0 mem = pair mem 0 := by
  simp [Block.loop, loopP]

theorem eval_loop_succ (i : ℕ) (b : Block) (n mem : M) :
    b.loop i (n + 1) mem =
      let last := b.loop i n mem
      let next := b.run (decMem i (π₁ last))
      pair (π₁ next) (π₂ last + π₂ next + 1) := by
  simp [Block.loop, Block.run, loopP, eval_storeP, eval_loadP, decMem]

@[simp] theorem Block.run_skip (mem : M) : Block.skip.run mem = pair mem 0 := by
  simp [run, runP]

@[simp] theorem Block.run_inc (i : ℕ) (mem : M) :
    (Block.inc i).run mem = pair (write i (read i mem + 1) mem) 1 := by
  simp [run, runP, eval_storeP, eval_loadP]

@[simp] theorem Block.run_dec (i : ℕ) (mem : M) :
    (Block.dec i).run mem = pair (if read i mem = 0 then mem else decMem i mem) 1 := by
  simp [run, runP, eval_storeP, eval_loadP, decMem]

theorem Block.run_seq (a b : Block) (mem : M) : (Block.seq a b).run mem =
    let x := a.run mem
    let y := b.run (π₁ x)
    pair (π₁ y) (π₂ x + π₂ y) := by
  simp [run, runP]

theorem Block.run_count (i : ℕ) (b : Block) (mem : M) : (Block.count i b).run mem =
    let last := b.loop i (read i mem) mem
    pair (π₁ last) (π₂ last + 1) := by
  simp [run, runP, Block.loop, eval_loadP]

theorem Block.run_branch (i : ℕ) (a b : Block) (mem : M) : (Block.branch i a b).run mem =
    if read i mem = 0 then pair (π₁ (a.run mem)) (π₂ (a.run mem) + 1)
    else pair (π₁ (b.run (restored i mem))) (π₂ (b.run (restored i mem)) + 2) := by
  simp [run, runP, eval_storeP, eval_loadP, restored, decMem, show ((2 : ℕ) : M) = 2 by norm_num]

instance read_definable (i : ℕ) : 𝚺ᴬ₁-Function₁ (read i : M → M) :=
  (Fn.defined₁ (loadP i (.var 0)) fun mem => by rw [eval_loadP, Fn.eval_var]; rfl).to_definable

instance block_loop_definable (i : ℕ) (b : Block) :
    𝚺ᴬ₁-Function₂ (b.loop i : M → M → M) :=
  (Fn.defined₂ (loopP i b.runP) fun _ _ => rfl).to_definable

theorem Block.preserves {b : Block} {j : ℕ} (hj : j ∉ b.writes) (mem : M) :
    read j (π₁ (b.run mem)) = read j mem := by
  induction b generalizing mem with
  | skip => simp
  | inc i => simp [writes] at hj; simp [read_write, hj]
  | dec i =>
    simp [writes] at hj
    rw [run_dec, pi₁_pair]
    split <;> simp [decMem, read_write, hj]
  | seq a b ha hb =>
    obtain ⟨hja, hjb⟩ : j ∉ a.writes ∧ j ∉ b.writes := by simpa [writes] using hj
    simp only [run_seq, pi₁_pair, hb hjb, ha hja]
  | count i b ih =>
    obtain ⟨hji, hjb⟩ : j ≠ i ∧ j ∉ b.writes := by simpa [writes] using hj
    have hLoop (n : M) : read j (π₁ (b.loop i n mem)) = read j mem := by
      induction n using ISigma1.sigma1_succ_induction
      · definability
      case zero => simp [eval_loop_zero]
      case succ n ihLoop =>
        simp only [eval_loop_succ, pi₁_pair, ih hjb, decMem, read_write, hji, if_false, ihLoop]
    simp only [run_count, pi₁_pair, hLoop]
  | branch i a b ha hb =>
    obtain ⟨hja, hjb⟩ : j ∉ a.writes ∧ j ∉ b.writes := by simpa [writes] using hj
    rw [run_branch]
    split <;> simp only [pi₁_pair, ha hja, hb hjb, read_restored]

private theorem loop_counter (i : ℕ) (b : Block) (h : i ∉ b.writes) (mem n : M) :
    read i (π₁ (b.loop i n mem)) = read i mem - n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [eval_loop_zero]
  case succ n ih =>
    simp only [eval_loop_succ, pi₁_pair, Block.preserves h, decMem, read_write,
      ite_true, ih, tsub_tsub]

/-- The register vector after a block, independent of its execution time. -/
noncomputable def Block.result (b : Block) (mem : M) : M := π₁ (b.run mem)

theorem Block.result_seq (a b : Block) (mem : M) :
    (Block.seq a b).result mem = b.result (a.result mem) := by
  rw [result, run_seq, pi₁_pair]
  rfl

theorem Block.result_branch (i : ℕ) (a b : Block) (mem : M) :
    (Block.branch i a b).result mem =
      if read i mem = 0 then a.result mem else b.result (restored i mem) := by
  unfold result
  rw [run_branch]
  split <;> exact pi₁_pair _ _

@[simp] theorem Block.read_inc (i j : ℕ) (mem : M) :
    read j ((Block.inc i).result mem) = if j = i then read j mem + 1 else read j mem := by
  simp only [result, run_inc, pi₁_pair, read_write]
  split <;> simp_all

@[simp] theorem Block.read_dec (i j : ℕ) (mem : M) :
    read j ((Block.dec i).result mem) = if j = i then read j mem - 1 else read j mem := by
  simp only [result, run_dec, pi₁_pair]
  by_cases hi : read i mem = 0
  · by_cases hj : j = i <;> simp [hi, hj]
  · by_cases hj : j = i <;> simp [decMem, read_write, hi, hj]

def Block.clear (i : ℕ) : Block := .count i .skip

@[simp] theorem Block.read_clear (i j : ℕ) (mem : M) :
    read j ((Block.clear i).result mem) = if j = i then 0 else read j mem := by
  by_cases h : j = i
  · subst j
    simp [clear, result, run_count, loop_counter i .skip (by simp [writes])]
  · rw [if_neg h]
    exact Block.preserves (show j ∉ (Block.clear i).writes by simpa [clear, writes] using h) mem

def Block.transfer (i j : ℕ) : Block := .count i (.inc j)

@[simp] theorem Block.read_transfer_src {i j : ℕ} (h : i ≠ j) (mem : M) :
    read i ((Block.transfer i j).result mem) = 0 := by
  simp [transfer, result, run_count, loop_counter i (.inc j) (by simpa [writes] using h)]

theorem Block.read_transfer_dst {i j : ℕ} (h : i ≠ j) (mem : M) :
    read j ((Block.transfer i j).result mem) = read j mem + read i mem := by
  have hLoop (n : M) : read j (π₁ ((Block.inc j).loop i n mem)) = read j mem + n := by
    induction n using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp [eval_loop_zero]
    case succ n ih =>
    simp only [eval_loop_succ, run_inc, pi₁_pair, decMem, read_write, ite_true,
        if_neg h.symm, ih, add_assoc]
  simp only [transfer, result, run_count, pi₁_pair, hLoop]

/-- Read the resulting values of a counted loop whose body preserves its control register. -/
theorem Block.count_result (i : ℕ) (b : Block) (mem : M) :
    (Block.count i b).result mem = π₁ (b.loop i (read i mem) mem) := by
  simp only [result, run_count, pi₁_pair]

/-- Copy a register by transferring it into two scratch registers and then restoring it. -/
def Block.copy (src dst spare : ℕ) : Block :=
  .seq (.clear dst) (.seq (.clear spare)
    (.seq (.count src (.seq (.inc dst) (.inc spare))) (.transfer spare src)))

theorem Block.copy_valid {src dst spare : ℕ} (hSD : src ≠ dst) (hST : src ≠ spare) :
    (Block.copy src dst spare).Valid := by
  simp [copy, clear, transfer, writes, Valid, hSD, hST, hST.symm]

theorem Block.not_writes_copy {src dst spare j : ℕ} (hs : j ≠ src) (hd : j ≠ dst)
    (ht : j ≠ spare) : j ∉ (Block.copy src dst spare).writes := by
  simp [copy, clear, transfer, writes, hs, hd, ht]

private theorem Block.copy_loop {src dst spare : ℕ}
    (hSD : src ≠ dst) (hST : src ≠ spare) (hDT : dst ≠ spare) (mem n : M) :
    let b := Block.seq (.inc dst) (.inc spare)
    let result := π₁ (b.loop src n mem)
    read dst result = read dst mem + n ∧ read spare result = read spare mem + n := by
  let b := Block.seq (.inc dst) (.inc spare)
  change read dst (π₁ (b.loop src n mem)) = read dst mem + n ∧
    read spare (π₁ (b.loop src n mem)) = read spare mem + n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [eval_loop_zero]
  case succ n ih =>
    simp only [eval_loop_succ, b, run_seq, run_inc, pi₁_pair, decMem, read_write, ite_true,
      if_neg hSD.symm, if_neg hST.symm, if_neg hDT, if_neg hDT.symm, ih.1, ih.2, add_assoc,
      and_self]

theorem Block.read_copy {src dst spare : ℕ} (hSD : src ≠ dst) (hST : src ≠ spare)
    (hDT : dst ≠ spare) (mem : M) (j : ℕ) (hj : j ≠ spare) :
    read j ((Block.copy src dst spare).result mem) = if j = dst then read src mem else read j mem := by
  let initial := (Block.clear spare).result ((Block.clear dst).result mem)
  let body := Block.seq (.inc dst) (.inc spare)
  let middle := (Block.count src body).result initial
  have hSrc : read src initial = read src mem := by simp [initial, hSD, hST]
  have hDst : read dst middle = read src mem := by
    dsimp only [middle]
    rw [count_result]
    have h := (copy_loop hSD hST hDT initial (read src initial)).1
    simpa [initial, hSD, hST, hDT] using h
  have hSpare : read spare middle = read src mem := by
    dsimp only [middle]
    rw [count_result]
    have h := (copy_loop hSD hST hDT initial (read src initial)).2
    simpa [initial, hSD, hST, hDT] using h
  have hSrcZero : read src middle = 0 := by
    dsimp only [middle]
    rw [count_result, loop_counter src body (by simp [body, writes, hSD, hST]), tsub_self]
  simp only [copy, result_seq]
  change read j ((Block.transfer spare src).result middle) = _
  by_cases hs : j = src
  · subst j
    rw [if_neg hSD, read_transfer_dst hST.symm, hSrcZero, hSpare, zero_add]
  have hTransfer : j ∉ (Block.transfer spare src).writes := by simp [transfer, writes, hj, hs]
  rw [show read j ((Block.transfer spare src).result middle) = read j middle from preserves hTransfer _]
  by_cases hd : j = dst
  · subst j
    simpa only [ite_true] using hDst
  · rw [if_neg hd]
    have hMiddle : j ∉ (Block.count src body).writes := by simp [body, writes, hs, hd, hj]
    exact (preserves hMiddle initial).trans (by simp [initial, hj, hd])

noncomputable def machineState (pc mem : M) : M := pair 4 (pair pc mem)

structure Machine (M : Type) where
  vf : Formula
  ret : Formula
  gs : List Formula
  menu : List Bytes
  code : List RMInstr
  budget : M
  other : M

namespace Machine

noncomputable def context (p : Machine M) : M :=
  returnDataM p.vf p.gs p.menu (wordnum p.ret.encode : M)
    (RegisterBenchmark.sourceM p.code p.budget) p.other

private theorem step_at (p : Machine M) {pc : ℕ} {instr : RMInstr}
    (h : p.code[pc]? = some instr) (mem : M) :
    RunProg.stepM .closed p.context (machineState (pc : M) mem) =
      StepProg.rmInstrStepP.eval ![(MenuProg.wordsCode p.menu : M), mem,
        (optRMInstr (some instr) : M)] := by
  have hpc := (List.getElem?_eq_some_iff.mp h).choose
  simpa only [context, machineState, h] using
    stepM_register_fetch p.vf p.ret p.gs p.menu p.code p.budget p.other mem hpc

theorem inc (p : Machine M) {pc i out : ℕ} (h : p.code[pc]? = some (.inc i out)) (mem : M) :
    RunProg.stepM .closed p.context (machineState (pc : M) mem) =
      machineState (out : M) (write i (read i mem + 1) mem) := by
  have hc : (optRMInstr (some (.inc i out)) : M) = pair 0 (pair (i : M) (out : M)) + 1 := by
    simp [optRMInstr, pair_model_cast]
  have hn : pair (0 : M) (pair (i : M) (out : M)) + 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  rw [p.step_at h]
  simp only [StepProg.rmInstrStepP, hc, hn, StepProg.rmC, Fn.eval_ite, InstProg.eval_ifEq,
    Fn.eval_call₃, Fn.eval_call₂, Fn.eval_var, Fn.eval_add, Fn.eval_sub, Fn.eval_num,
    Fn.eval_one, Fn.eval_fst, Fn.eval_snd, Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_tsub_cancel_right, pi₁_pair,
    pi₂_pair, Nat.cast_zero, Nat.cast_ofNat, ↓reduceIte, machineState, write, read, nthP_eval_eq_nthM]

theorem jz (p : Machine M) {pc i z pos : ℕ} (h : p.code[pc]? = some (.jz i z pos)) (mem : M) :
    RunProg.stepM .closed p.context (machineState (pc : M) mem) =
      if read i mem = 0 then machineState (z : M) mem
      else machineState (pos : M) (decMem i mem) := by
  have hc : (optRMInstr (some (.jz i z pos)) : M) =
      pair 1 (pair (i : M) (pair (z : M) (pos : M))) + 1 := by
    simp [optRMInstr, pair_model_cast]
  have hn : pair (1 : M) (pair (i : M) (pair (z : M) (pos : M))) + 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  rw [p.step_at h]
  simp only [StepProg.rmInstrStepP, hc, hn, StepProg.rmC, Fn.eval_ite, InstProg.eval_ifEq,
    Fn.eval_call₃, Fn.eval_call₂, Fn.eval_var, Fn.eval_sub, Fn.eval_num, Fn.eval_one, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, add_tsub_cancel_right, pi₁_pair, pi₂_pair,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, _root_.one_ne_zero, ↓reduceIte, machineState,
    decMem, write, read, nthP_eval_eq_nthM]
  first | rfl | split <;> split <;> simp_all

theorem ret_action (p : Machine M) {pc i a : ℕ} (h : p.code[pc]? = some (.ret i)) (mem : M)
    (hPos : 0 < a) (hRead : read i mem = (a : M)) (hA : a - 1 < p.menu.length) :
    RunProg.stepM .closed p.context (machineState (pc : M) mem) =
      pair 5 (Installed.aid p.menu[a - 1] : M) := by
  have hc : (optRMInstr (some (.ret i)) : M) = pair 2 (i : M) + 1 := by
    simp [optRMInstr, pair_model_cast]
  have hn : pair (2 : M) (i : M) + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  change nthM (i : M) mem = (a : M) at hRead
  have hr : StepProg.rmInstrStepP.eval ![(MenuProg.wordsCode p.menu : M), mem,
      (optRMInstr (some (.ret i)) : M)] =
      StepProg.rmRetP.eval ![(MenuProg.wordsCode p.menu : M), (a : M)] := by
    simpa only [StepProg.rmInstrStepP, hc, hn, Fn.eval_ite, InstProg.eval_ifEq,
      Fn.eval_call₂, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_fst, Fn.eval_snd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_tsub_cancel_right, pi₁_pair, pi₂_pair, Nat.cast_zero, Nat.cast_one,
      show (2 : M) ≠ 0 by norm_num, show (2 : M) ≠ 1 by norm_num, ↓reduceIte,
      nthP_eval_eq_nthM, hRead]
  let regs := List.replicate (i + 1) (a : M)
  have hReadList : regs.getD i 0 = (a : M) := by
    simp [regs, List.getD_eq_getElem?_getD]
  have hRet := rmInstrStepP_ret_action p.menu regs i a hPos hReadList hA
  rw [rmInstrStepP_ret, hReadList] at hRet
  exact (p.step_at h mem).trans (hr.trans hRet)

private instance state_definable : 𝚺ᴬ₁-Function₂ (machineState : M → M → M) := by
  unfold machineState
  definability

theorem executes (p : Machine M) (b : Block) (hValid : b.Valid) (base out : ℕ)
    (hCode : Block.Placed p.code (b.assemble base out) base) (mem : M) :
    RunProg.iterM .closed (π₂ (b.run mem)) p.context
      (machineState (b.entry base out : M) mem) =
      machineState (out : M) (π₁ (b.run mem)) := by
  induction b generalizing base out mem with
  | skip => simp [Block.entry, Block.width]
  | inc i =>
    have hOne (s : M) : RunProg.iterM .closed 1 p.context s = RunProg.stepM .closed p.context s := by
      simpa only [zero_add, RunProg.iterM_zero] using RunProg.iterM_succ .closed (0 : M) p.context s
    simp only [Block.run_inc, pi₁_pair, pi₂_pair, Block.entry, Block.width, Nat.one_ne_zero, ite_false, hOne]
    exact p.inc (Block.placed_single hCode) mem
  | dec i =>
    have h := p.jz (Block.placed_single hCode) mem
    have hOne (s : M) : RunProg.iterM .closed 1 p.context s = RunProg.stepM .closed p.context s := by
      simpa only [zero_add, RunProg.iterM_zero] using RunProg.iterM_succ .closed (0 : M) p.context s
    simp only [Block.run_dec, pi₁_pair, pi₂_pair, Block.entry, Block.width,
      Nat.one_ne_zero, ite_false, hOne, h]
    split <;> rfl
  | seq a b ha hb =>
    obtain ⟨hA, hB⟩ := hValid
    have hLeft : Block.Placed p.code (a.assemble base (b.entry (base + a.width) out)) base :=
      Block.placed_left hCode
    have hRight : Block.Placed p.code (b.assemble (base + a.width) out) (base + a.width) := by
      simpa only [Block.length_assemble] using Block.placed_right hCode
    simp only [Block.run_seq, pi₁_pair, pi₂_pair, Block.seq_entry, RunProg.iterM_add,
      ha hA base _ hLeft, hb hB _ out hRight]
  | count i b ih =>
    obtain ⟨hReg, hBody⟩ := hValid
    let again := b.entry (base + 1) base
    have hParts : Block.Placed p.code ([.jz i out again] ++ b.assemble (base + 1) base) base := hCode
    have hTest := Block.placed_single (Block.placed_left hParts)
    have hCodeBody : Block.Placed p.code (b.assemble (base + 1) base) (base + 1) :=
      Block.placed_right hParts
    let ctx := p.context
    let start := machineState (base : M) mem
    have hLoop (n : M) : n ≤ read i mem →
        RunProg.iterM .closed (π₂ (b.loop i n mem)) ctx start =
          machineState (base : M) (π₁ (b.loop i n mem)) := by
      induction n using ISigma1.sigma1_succ_induction
      · definability
      case zero => simp [eval_loop_zero, start]
      case succ n ihLoop =>
        intro hBound
        let last := b.loop i n mem
        let next := b.run (decMem i (π₁ last))
        have hStep : RunProg.stepM .closed ctx (machineState (base : M) (π₁ last)) =
            machineState (again : M) (decMem i (π₁ last)) := by
          rw [p.jz hTest, show read i (π₁ last) = read i mem - n from loop_counter i b hReg mem n,
            ite_eq_right (ne_of_gt (tsub_pos_of_lt (lt_of_lt_of_le (lt_add_one n) hBound)))]
        change RunProg.iterM .closed (π₂ (b.loop i (n + 1) mem)) ctx start = _
        rw [eval_loop_succ]
        change RunProg.iterM .closed (π₂ (pair (π₁ next) (π₂ last + π₂ next + 1))) ctx start =
          machineState (base : M) (π₁ (pair (π₁ next) (π₂ last + π₂ next + 1)))
        rw [pi₁_pair, pi₂_pair, add_right_comm (π₂ last), RunProg.iterM_add, RunProg.iterM_succ,
          ihLoop (le_self_add.trans hBound), hStep]
        exact ih hBody (base + 1) base hCodeBody _
    simp only [Block.run_count, pi₁_pair, pi₂_pair, Block.entry, Block.width,
      show 1 + b.width ≠ 0 by omega, ite_false]
    rw [RunProg.iterM_succ, hLoop _ le_rfl, p.jz hTest, loop_counter i b hReg, tsub_self, if_pos rfl]
  | branch i a b ha hb =>
    obtain ⟨hA, hB⟩ := hValid
    let left := a.entry (base + 2) out
    let right := b.entry (base + 2 + a.width) out
    have hParts : Block.Placed p.code
        ([.jz i left (base + 1), .inc i right] ++
          (a.assemble (base + 2) out ++ b.assemble (base + 2 + a.width) out)) base := hCode
    have hHeads := Block.placed_left hParts
    have hTest : p.code[base]? = some (.jz i left (base + 1)) := by simpa using hHeads 0 (by simp)
    have hInc : p.code[base + 1]? = some (.inc i right) := by simpa using hHeads 1 (by simp)
    have hTails := Block.placed_right hParts
    have hLeft : Block.Placed p.code (a.assemble (base + 2) out) (base + 2) :=
      Block.placed_left hTails
    have hRight : Block.Placed p.code (b.assemble (base + 2 + a.width) out) (base + 2 + a.width) := by
      simpa only [Block.length_assemble, List.length_cons, List.length_nil] using Block.placed_right hTails
    have hOne (s : M) : RunProg.iterM .closed 1 p.context s = RunProg.stepM .closed p.context s := by
      simpa only [zero_add, RunProg.iterM_zero] using RunProg.iterM_succ .closed (0 : M) p.context s
    have hPos : 2 + a.width + b.width ≠ 0 := by omega
    simp only [Block.run_branch, Block.entry, Block.width, hPos, if_false]
    by_cases hz : read i mem = 0
    · simp only [hz, if_pos, pi₁_pair, pi₂_pair]
      rw [add_comm _ (1 : M), RunProg.iterM_add, hOne, p.jz hTest, if_pos hz]
      exact ha hA (base + 2) out hLeft mem
    · simp only [hz, if_false, pi₁_pair, pi₂_pair]
      rw [add_comm _ (2 : M), RunProg.iterM_add, show (2 : M) = 1 + 1 by ring,
        RunProg.iterM_succ, hOne, p.jz hTest, if_neg hz, p.inc hInc]
      have he : read i (decMem i mem) + 1 = read i mem := by
        simp only [decMem, read_write, if_pos rfl]
        exact tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hz))
      rw [he]
      exact hb hB _ out hRight _

end Machine

end Model

end CDEBot.Arith.RegisterProg
