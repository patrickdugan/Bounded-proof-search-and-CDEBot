import CDEBot.Arith.PackedProgram
import CDEBot.Arith.RegisterBlocks

/-! Compile arithmetic programs into guest register blocks with a fresh temporary region. -/

namespace CDEBot.Arith.RegisterProg

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)

variable {k : ℕ}

structure Layout (inputs : Fin k → ℕ) (out next : ℕ) : Prop where
  output : out < next
  input : ∀ i, inputs i < next
  separate : ∀ i, inputs i ≠ out

/-- A block computes one value and preserves all other live registers below `next`.
A live input may be temporarily changed by the copy instruction sequence. -/
structure Compiled {k : ℕ} (f : Fn k) where
  block : (Fin k → ℕ) → ℕ → ℕ → Block
  valid : ∀ {inputs out next}, Layout inputs out next → (block inputs out next).Valid
  silent : ∀ {inputs out next}, Layout inputs out next → ∀ {j}, j < next → j ≠ out →
    (∀ i, j ≠ inputs i) → j ∉ (block inputs out next).writes
  result : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {inputs out next},
    Layout inputs out next → ∀ (mem : M) {j}, j < next →
      read j ((block inputs out next).result mem) =
        if j = out then f.eval (fun i => read (inputs i) mem) else read j mem

namespace Compiled

def zero : Compiled (Fn.zero : Fn k) where
  block _ out _ := .clear out
  valid _ := by simp [Block.clear, Block.Valid, Block.writes]
  silent := by
    intro inputs out next h j hj hd hs
    simp [Block.clear, Block.writes, hd]
  result := by
    intro M _ _ inputs out next h mem j hj
    simp

def one : Compiled (Fn.one : Fn k) where
  block _ out _ := .seq (.clear out) (.inc out)
  valid _ := by simp [Block.clear, Block.Valid, Block.writes]
  silent := by
    intro inputs out next h j hj hd hs
    simp [Block.clear, Block.writes, hd]
  result := by
    intro M _ _ inputs out next hLayout mem j hj
    by_cases h : j = out <;> simp [Block.result_seq, h]

def projection (i : Fin k) : Compiled (Fn.var i) where
  block inputs out next := .copy (inputs i) out next
  valid h := Block.copy_valid (h.separate i) (h.input i).ne
  silent := by
    intro inputs out next h j hj hd hs
    exact Block.not_writes_copy (hs i) hd hj.ne
  result := by
    intro M _ _ inputs out next h mem j hj
    rw [Block.read_copy (h.separate i) (h.input i).ne h.output.ne _ _ hj.ne, Fn.eval_var]

def convert {f g : Fn k} (fCode : Compiled f)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ ρ : Fin k → M,
      f.eval ρ = g.eval ρ) : Compiled g where
  block := fCode.block
  valid := fCode.valid
  silent := fCode.silent
  result := by
    intro M _ _ inputs out next hc mem j hj
    rw [fCode.result M hc mem hj, h M]

section Arguments

private structure Prepared {k n : ℕ} (args : Fin n → Fn k)
    (inputs : Fin k → ℕ) (start work : ℕ) where
  block : Block
  valid : block.Valid
  silent : ∀ {j}, j < start → (∀ i, j ≠ inputs i) → j ∉ block.writes
  outside : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (mem : M) {j},
    j < work → (j < start ∨ start + n ≤ j) → read j (block.result mem) = read j mem
  values : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (mem : M) (i : Fin n),
    read (start + i.val) (block.result mem) = (args i).eval (fun j => read (inputs j) mem)

private def prepare (n : ℕ) {k : ℕ} (args : Fin n → Fn k) (code : ∀ i, Compiled (args i))
    (inputs : Fin k → ℕ) (start work : ℕ) (hInputs : ∀ i, inputs i < start)
    (hSpace : start + n ≤ work) : Prepared args inputs start work := by
  cases n with
  | zero =>
    exact ⟨.skip, trivial, fun _ _ => List.not_mem_nil, fun M _ _ mem _ _ => by
      simp [Block.result], fun _ _ _ _ i => i.elim0⟩
  | succ n =>
    let head := code 0
    let tail := prepare n (fun i => args i.succ) (fun i => code i.succ) inputs (start + 1) work
      (fun i => (hInputs i).trans (Nat.lt_succ_self _)) (by omega)
    have hHead : Layout inputs start work :=
      ⟨by omega, fun i => (hInputs i).trans (by omega), fun i => (hInputs i).ne⟩
    let first := head.block inputs start work
    let block := Block.seq first tail.block
    refine ⟨block, ⟨head.valid hHead, tail.valid⟩, ?_, ?_, ?_⟩
    · intro j hj hn
      simp only [block, Block.writes, List.mem_append, not_or]
      exact ⟨head.silent hHead (by omega) hj.ne hn, tail.silent (by omega) hn⟩
    · intro M _ _ mem j hj hRange
      have hn : j ≠ start := by omega
      have hRangeTail : j < start + 1 ∨ start + 1 + n ≤ j := by omega
      simp only [block, Block.result_seq, tail.outside M _ hj hRangeTail,
        head.result M hHead mem hj, if_neg hn, first]
    · intro M _ _ mem i
      cases i using Fin.cases with
      | zero =>
        change read start (block.result mem) = _
        simp only [block, Block.result_seq, tail.outside M _ hHead.output (Or.inl (by omega)),
          first, head.result M hHead mem hHead.output, ite_true]
      | succ i =>
        change read (start + (i.val + 1)) (block.result mem) = _
        rw [show start + (i.val + 1) = start + 1 + i.val by omega]
        simp only [block, Block.result_seq, tail.values M _ i, first]
        congr 1
        funext j
        exact (head.result M hHead mem (hHead.input j)).trans (if_neg (hHead.separate j))
termination_by n

/-- Evaluate the argument blocks into successive temporary slots before invoking the callee. -/
def apply {n k : ℕ} {f : Fn n} {args : Fin n → Fn k}
    (callee : Compiled f) (code : ∀ i, Compiled (args i)) : Compiled (f.applyP args) := by
  let slots (start : ℕ) (i : Fin n) := start + i.val
  let stage (inputs : Fin k → ℕ) (start : ℕ) :=
    if h : ∀ i, inputs i < start then (prepare n args code inputs start (start + n) h le_rfl).block
    else Block.skip
  have hl {inputs : Fin k → ℕ} {out start : ℕ} (h : Layout inputs out start) :
      Layout (slots start) out (start + n) :=
    ⟨h.output.trans_le (Nat.le_add_right _ _), fun i => Nat.add_lt_add_left i.isLt _, fun i => by
      have ho := h.output
      simp [slots]
      omega⟩
  refine ⟨fun inputs out start => .seq (stage inputs start) (callee.block (slots start) out (start + n)),
    ?_, ?_, ?_⟩
  · intro inputs out start h
    simp only [stage, dif_pos h.input, Block.Valid]
    exact ⟨(prepare n args code inputs start (start + n) h.input le_rfl).valid, callee.valid (hl h)⟩
  · intro inputs out start h j hj hd hi
    simp only [stage, dif_pos h.input, Block.writes, List.mem_append, not_or]
    exact ⟨(prepare n args code inputs start (start + n) h.input le_rfl).silent hj hi,
      callee.silent (hl h) (hj.trans_le (Nat.le_add_right _ _)) hd fun i => by simp [slots]; omega⟩
  · intro M _ _ inputs out start h mem j hj
    let argsCode := prepare n args code inputs start (start + n) h.input le_rfl
    let mid := argsCode.block.result mem
    have hj' : j < start + n := hj.trans_le (Nat.le_add_right _ _)
    have hArgs : (fun i => read (slots start i) mid) =
        (fun i => (args i).eval (fun t => read (inputs t) mem)) :=
      funext (argsCode.values M mem)
    have hRead : read j mid = read j mem := argsCode.outside M mem hj' (Or.inl hj)
    simp only [stage, dif_pos h.input, Block.result_seq]
    change read j ((callee.block (slots start) out (start + n)).result mid) = _
    rw [callee.result M (hl h) mid hj', hArgs, Fn.eval_applyP, hRead]

end Arguments

def branch {c f g : Fn k} (test : Compiled c) (yes : Compiled f) (no : Compiled g) :
    Compiled (.ite c f g) := by
  have hTest {inputs : Fin k → ℕ} {out next : ℕ} (h : Layout inputs out next) :
      Layout inputs next (next + 1) :=
    ⟨Nat.lt_succ_self _, fun i => (h.input i).trans (Nat.lt_succ_self _), fun i => (h.input i).ne⟩
  have hBranch {inputs : Fin k → ℕ} {out next : ℕ} (h : Layout inputs out next) :
      Layout inputs out (next + 1) :=
    ⟨h.output.trans (Nat.lt_succ_self _), fun i => (h.input i).trans (Nat.lt_succ_self _), h.separate⟩
  refine ⟨fun inputs out next => .seq (test.block inputs next (next + 1))
    (.branch next (no.block inputs out (next + 1)) (yes.block inputs out (next + 1))), ?_, ?_, ?_⟩
  · intro inputs out next h
    exact ⟨test.valid (hTest h), no.valid (hBranch h), yes.valid (hBranch h)⟩
  · intro inputs out next h j hj hd hi
    have hj' := hj.trans (Nat.lt_succ_self _)
    simp only [Block.writes, List.mem_append, not_or]
    exact ⟨test.silent (hTest h) hj' hj.ne hi,
      no.silent (hBranch h) hj' hd hi, yes.silent (hBranch h) hj' hd hi⟩
  · intro M _ _ inputs out next h mem j hj
    let mid := (test.block inputs next (next + 1)).result mem
    have hj' := hj.trans (Nat.lt_succ_self _)
    have hMid (i : ℕ) (hi : i < next) : read i mid = read i mem := by
      exact (test.result M (hTest h) mem (hi.trans (Nat.lt_succ_self _))).trans (if_neg hi.ne)
    have hArgs : (fun i => read (inputs i) mid) = (fun i => read (inputs i) mem) :=
      funext fun i => hMid _ (h.input i)
    have hTestValue : read next mid = c.eval (fun i => read (inputs i) mem) :=
      (test.result M (hTest h) mem (Nat.lt_succ_self _)).trans (if_pos rfl)
    rw [Block.result_seq, Block.result_branch]
    change read j (if read next mid = 0 then (no.block inputs out (next + 1)).result mid
      else (yes.block inputs out (next + 1)).result (restored next mid)) = _
    rw [hTestValue, Fn.eval_ite]
    by_cases hz : c.eval (fun i => read (inputs i) mem) = 0
    · simp only [hz, ite_true, no.result M (hBranch h) mid hj', hArgs, hMid _ hj]
    · simp only [hz, ite_false, yes.result M (hBranch h) (restored next mid) hj', read_restored,
        hArgs, hMid _ hj]

/-- The register layout for primitive recursion reserves a counter, index, and next value. -/
private def recursionBody {k : ℕ} {s : Fn (k + 2)} (step : Compiled s)
    (inputs : Fin (k + 1) → ℕ) (out next : ℕ) : Block :=
  let args : Fin (k + 2) → ℕ := out :> (next + 1) :> (fun i => inputs i.succ)
  .seq (step.block args (next + 2) (next + 3))
    (.seq (.copy (next + 2) out (next + 3)) (.inc (next + 1)))

private theorem recursion_layout {inputs : Fin (k + 1) → ℕ} {out next : ℕ}
    (h : Layout inputs out next) :
    Layout (out :> (next + 1) :> (fun i : Fin k => inputs i.succ)) (next + 2) (next + 3) := by
  have ho := h.output
  have hi : ∀ i : Fin k, inputs i.succ < next := fun i => h.input i.succ
  refine ⟨by omega, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp only [Matrix.cons_val_zero]; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]; omega
      | succ i => simp only [Matrix.cons_val_succ]; exact (hi i).trans (by omega)
  · intro i
    cases i using Fin.cases with
    | zero => simp only [Matrix.cons_val_zero]; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]; omega
      | succ i => simp only [Matrix.cons_val_succ]; have hSmall := hi i; omega

private theorem recursion_body_read {k : ℕ} {s : Fn (k + 2)} (step : Compiled s)
    {inputs : Fin (k + 1) → ℕ} {out next : ℕ} (h : Layout inputs out next)
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (mem : M) {j : ℕ} (hj : j < next + 2) :
    read j ((recursionBody step inputs out next).result mem) =
      if j = out then s.eval (read out mem :> read (next + 1) mem :> fun i => read (inputs i.succ) mem)
      else if j = next + 1 then read j mem + 1 else read j mem := by
  let args : Fin (k + 2) → ℕ := out :> (next + 1) :> (fun i => inputs i.succ)
  let mid := (step.block args (next + 2) (next + 3)).result mem
  have ho := h.output
  have hEval : (fun i => read (args i) mem) =
      (read out mem :> read (next + 1) mem :> fun i => read (inputs i.succ) mem) := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i
  simp only [recursionBody, Block.result_seq, Block.read_inc]
  change (if j = next + 1 then read j ((Block.copy (next + 2) out (next + 3)).result mid) + 1
    else read j ((Block.copy (next + 2) out (next + 3)).result mid)) = _
  have hCopy := Block.read_copy (src := next + 2) (dst := out) (spare := next + 3)
    (by omega) (by omega) (by omega) mid j (by omega)
  have hMid : read j mid = read j mem :=
    (step.result M (recursion_layout h) mem (hj.trans (by omega))).trans (if_neg hj.ne)
  have hValue : read (next + 2) mid = s.eval (fun i => read (args i) mem) :=
    (step.result M (recursion_layout h) mem (by omega)).trans (if_pos rfl)
  simp only [hCopy, hMid, hValue, hEval]
  by_cases he : j = out <;> by_cases hi : j = next + 1 <;> simp_all <;> omega

private theorem recursion_body_fuel {k : ℕ} {s : Fn (k + 2)} (step : Compiled s)
    {inputs : Fin (k + 1) → ℕ} {out next : ℕ} (h : Layout inputs out next) :
    next ∉ (recursionBody step inputs out next).writes := by
  have ho := h.output
  have hArgs (i : Fin (k + 2)) : next ≠ (out :> (next + 1) :> (fun j : Fin k => inputs j.succ)) i := by
    cases i using Fin.cases with
    | zero => simp only [Matrix.cons_val_zero]; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]; omega
      | succ i => simp only [Matrix.cons_val_succ]; exact (h.input i.succ).ne'
  simp only [recursionBody, Block.writes, List.mem_append, not_or]
  exact ⟨step.silent (recursion_layout h) (by omega) (by omega) hArgs,
    Block.not_writes_copy (by omega) ho.ne' (by omega), by simp⟩

private theorem recursion_loop {k : ℕ} {z : Fn k} {s : Fn (k + 2)} (step : Compiled s)
    {inputs : Fin (k + 1) → ℕ} {out next : ℕ} (h : Layout inputs out next)
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (mem : M)
    (hZero : read out mem = z.eval (fun i => read (inputs i.succ) mem))
    (hIndex : read (next + 1) mem = 0) (n : M) {j : ℕ} (hj : j < next) :
    let body := recursionBody step inputs out next
    read j (π₁ (body.loop next n mem)) =
      if j = out then (Fn.prec z s).eval (n :> fun i => read (inputs i.succ) mem)
      else read j mem := by
  let body := recursionBody step inputs out next
  let args (i : Fin k) := read (inputs i.succ) mem
  let value (n : M) := (Fn.prec z s).eval (n :> args)
  let state (n : M) := π₁ (body.loop next n mem)
  have hValue : 𝚺ᴬ₁-Function₁ value := Fn.eval_head_definable (Fn.prec z s) args
  have hState : 𝚺ᴬ₁-Function₁ state := by unfold state; definability
  have hOther (reg : ℕ) (hr : reg < next) (hne : reg ≠ out) (n : M) :
      read reg (state n) = read reg mem := by
    induction n using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp [state, eval_loop_zero]
    case succ n ih =>
      change read reg (π₁ (body.loop next (n + 1) mem)) = _
      simp only [eval_loop_succ, pi₁_pair, ← show _ = state n from rfl]
      rw [← Block.result, recursion_body_read step h M _ (hr.trans (by omega)), if_neg hne,
        if_neg (show reg ≠ next + 1 by omega), decMem, read_write, if_neg hr.ne, ih]
  by_cases he : j = out
  · subst j
    have hAt n : read out (state n) = value n ∧ read (next + 1) (state n) = n := by
      have ho := h.output
      induction n using ISigma1.sigma1_succ_induction
      · definability
      case zero => simpa only [state, eval_loop_zero, pi₁_pair, value, Fn.eval_prec_zero] using ⟨hZero, hIndex⟩
      case succ n ih =>
        have hd (i : ℕ) (hn : i ≠ next) : read i (decMem next (state n)) = read i (state n) := by
          simp [decMem, read_write, hn]
        have hArgs : (fun i : Fin k => read (inputs i.succ) (decMem next (state n))) = args := by
          funext i
          exact (hd _ (h.input i.succ).ne).trans (hOther _ (h.input i.succ) (h.separate i.succ) n)
        have hNext : state (n + 1) = body.result (decMem next (state n)) := by
          simp only [state, eval_loop_succ, pi₁_pair, Block.result]
        refine ⟨?_, ?_⟩
        · rw [hNext, recursion_body_read step h M _ (show out < next + 2 by omega), if_pos rfl,
            hd _ ho.ne, hd _ (by omega), hArgs, ih.1, ih.2]
          exact (Fn.eval_prec_succ z s args n).symm
        · rw [hNext, recursion_body_read step h M _ (show next + 1 < next + 2 by omega),
            if_neg (show next + 1 ≠ out by omega), if_pos rfl, hd _ (by omega), ih.2]
    exact (hAt n).1.trans (if_pos rfl).symm
  · exact (hOther j hj he n).trans (if_neg he).symm

/-- Copy the recursion count, initialize the accumulator, and update it once per loop pass. -/
def recursion {k : ℕ} {z : Fn k} {s : Fn (k + 2)} (init : Compiled z) (step : Compiled s) :
    Compiled (Fn.prec z s) := by
  let prologue (inputs : Fin (k + 1) → ℕ) (out next : ℕ) :=
    Block.seq (.copy (inputs 0) next (next + 2))
      (.seq (.clear (next + 1)) (init.block (fun i => inputs i.succ) out (next + 3)))
  have hInit {inputs : Fin (k + 1) → ℕ} {out next : ℕ} (h : Layout inputs out next) :
      Layout (fun i : Fin k => inputs i.succ) out (next + 3) :=
    ⟨h.output.trans (by omega), fun i => (h.input i.succ).trans (by omega), fun i => h.separate i.succ⟩
  refine ⟨fun inputs out next => .seq (prologue inputs out next)
    (.count next (recursionBody step inputs out next)), ?_, ?_, ?_⟩
  · intro inputs out next h
    have h0 := h.input 0
    have ho := h.output
    exact ⟨⟨Block.copy_valid h0.ne (by omega),
      by simp [Block.clear, Block.Valid, Block.writes], init.valid (hInit h)⟩,
      recursion_body_fuel step h, step.valid (recursion_layout h),
      Block.copy_valid (by omega) (by omega), trivial⟩
  · intro inputs out next h j hj hd hi
    simp only [prologue, recursionBody, Block.writes, List.mem_append, List.mem_cons,
      List.mem_singleton, not_or]
    have ho := h.output
    have hArgs (i : Fin (k + 2)) : j ≠ (out :> (next + 1) :> (fun t : Fin k => inputs t.succ)) i := by
      cases i using Fin.cases with
      | zero => exact hd
      | succ i => exact Fin.cases (show j ≠ next + 1 by omega) (fun t => hi t.succ) i
    have hClear : j ∉ (Block.clear (next + 1)).writes := by
      simp [Block.clear, Block.writes, show j ≠ next + 1 by omega]
    have hCopy : j ∉ (Block.copy (next + 2) out (next + 3)).writes :=
      Block.not_writes_copy (by omega) hd (by omega)
    exact ⟨⟨Block.not_writes_copy (hi 0) hj.ne (by omega),
        ⟨hClear, init.silent (hInit h) (by omega) hd fun i => hi i.succ⟩⟩,
      ⟨hj.ne, step.silent (recursion_layout h) (by omega) (by omega) hArgs,
        hCopy, by simp [show j ≠ next + 1 by omega]⟩⟩
  · intro M _ _ inputs out next h mem j hj
    let body := recursionBody step inputs out next
    let before := (Block.clear (next + 1)).result ((Block.copy (inputs 0) next (next + 2)).result mem)
    let mid := (prologue inputs out next).result mem
    have ho := h.output
    have h0 := h.input 0
    have hBefore (reg : ℕ) (hr : reg < next + 2) : read reg before =
        if reg = next + 1 then 0 else if reg = next then read (inputs 0) mem else read reg mem := by
      simp only [before, Block.read_clear,
        Block.read_copy h0.ne (by omega) (by omega) _ _ hr.ne]
    have hRead (reg : ℕ) (hr : reg < next + 2) (hne : reg ≠ out) :
        read reg mid = read reg before := by
      simp only [mid, prologue, Block.result_seq, ← show _ = before from rfl]
      exact (init.result M (hInit h) before (hr.trans (by omega))).trans (if_neg hne)
    have hBeforeLive (reg : ℕ) (hr : reg < next) : read reg before = read reg mem := by
      rw [hBefore reg (hr.trans (by omega)), if_neg (show reg ≠ next + 1 by omega), if_neg hr.ne]
    have hArgs : (fun i : Fin k => read (inputs i.succ) before) =
        (fun i : Fin k => read (inputs i.succ) mid) := by
      funext i
      exact (hRead _ ((h.input i.succ).trans (by omega)) (h.separate i.succ)).symm
    have hz : read out mid = z.eval (fun i => read (inputs i.succ) mid) := by
      have hDone : mid = (init.block (fun i => inputs i.succ) out (next + 3)).result before := by
        simp only [mid, prologue, Block.result_seq, before]
      conv_lhs => rw [hDone]
      exact (init.result M (hInit h) before (hInit h).output).trans
        (by rw [if_pos rfl, hArgs])
    have hi : read (next + 1) mid = 0 := by
      rw [hRead _ (by omega) (by omega), hBefore _ (by omega), if_pos rfl]
    have hn : read next mid = read (inputs 0) mem := by
      rw [hRead _ (by omega) (by omega), hBefore _ (by omega), if_neg (by omega), if_pos rfl]
    have hSlots : (read next mid :> fun i : Fin k => read (inputs i.succ) mid) =
        (fun i => read (inputs i) mem) := by
      funext i
      cases i using Fin.cases with
      | zero => exact hn
      | succ t =>
        exact (hRead _ ((h.input t.succ).trans (by omega)) (h.separate t.succ)).trans
          (hBeforeLive _ (h.input t.succ))
    simp only [Block.result_seq, Block.count_result, ← show _ = mid from rfl]
    rw [recursion_loop step h M mid hz hi _ hj, hSlots]
    by_cases he : j = out
    · simp [he]
    · simp only [he, ite_false]
      exact (hRead j (hj.trans (by omega)) he).trans (hBeforeLive j hj)

end Compiled
end CDEBot.Arith.RegisterProg
