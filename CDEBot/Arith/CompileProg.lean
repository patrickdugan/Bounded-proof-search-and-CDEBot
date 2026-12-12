import CDEBot.Arith.CanonProg
import CDEBot.Arith.LadderProg
import CDEBot.Arith.IterationModel
import CDEBot.Arith.ParseModel
import CDEBot.Arith.ReverseModel

/-!
# Tree instructions from classified rows

A guard skips to the first instruction after the matching `else` on failure. Its target is
computed by counting the instruction rows between the guard and that `else`. Else rows mark this
boundary and occupy no instruction address.
-/

namespace CDEBot.Arith.CompileProg

open CDEBot.Bytes CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL ifEq ifEq₂ eval_ifEq_nat eval_ifEq₂_nat)
open CanonProg (opCode)
open TextProg (lenLP lenLP_nat)
open ReadProg (pushP revP revP_nat)
open SubstProg (nthP)
open TableProg (nthP_getD)
open LadderProg (iterateP iterateP_zero iterateP_head)
open TrialC (fsub_nat)

/-- Instructions in a stack are shifted by one, leaving zero for an out-of-bounds fetch. -/
noncomputable def instrCode : Instr Bytes Bytes → ℕ
  | .ret a => pair 0 (wordnum a) + 1
  | .ask d b f => pair 1 (pair d (pair (wordnum b) f)) + 1

private def isInstruction : Op Bytes Bytes → Bool
  | .els _ => false
  | _ => true

private def untilElse (j : ℕ) (ls : List (Op Bytes Bytes)) : ℕ :=
  ((ls.takeWhile (fun o => decide (o ≠ .els j))).filter isInstruction).length

private def linear (o : ℕ) : List (Op Bytes Bytes) → List (Instr Bytes Bytes)
  | [] => []
  | .leaf _ a :: ls => .ret a :: linear (o + 1) ls
  | .guard j d b :: ls => .ask d b (o + 1 + untilElse j ls) :: linear (o + 1) ls
  | .els _ :: ls => linear o ls

private theorem instructionCount (T : Tree Bytes Bytes) (j : ℕ) :
    ((ops j T).filter isInstruction).length = T.size := by
  induction T generalizing j with
  | leaf => rfl
  | node d b U V ihU ihV =>
    simp [ops, List.filter_cons, isInstruction, List.filter_append, ihU, ihV, Tree.size,
      Nat.add_comm]
    omega

private theorem level_ops (T : Tree Bytes Bytes) (j : ℕ) (a : Op Bytes Bytes) (h : a ∈ ops j T) :
    j ≤ a.level := by
  induction T generalizing j with
  | leaf b =>
    have : a = .leaf j b := by simpa [ops] using h
    rw [this]
    exact le_rfl
  | node d b U V ihU ihV =>
    simp only [ops, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | rfl | h
    · exact le_rfl
    · exact (Nat.le_succ j).trans (ihU (j + 1) h)
    · exact le_rfl
    · exact (Nat.le_succ j).trans (ihV (j + 1) h)

private theorem untilElse_tree (T : Tree Bytes Bytes) (j : ℕ) (ls : List (Op Bytes Bytes)) :
    untilElse j (ops (j + 1) T ++ .els j :: ls) = T.size := by
  have h (a : Op Bytes Bytes) (ha : a ∈ ops (j + 1) T) : decide (a ≠ .els j) = true := by
    apply decide_eq_true
    intro e
    have hx := level_ops T (j + 1) a ha
    rw [e] at hx
    simp [Op.level] at hx
  rw [untilElse, List.takeWhile_append_of_pos h]
  simpa using instructionCount T (j + 1)

private theorem linear_append_tree (T : Tree Bytes Bytes) (j o : ℕ)
    (ls : List (Op Bytes Bytes)) :
    linear o (ops j T ++ ls) = compile o T ++ linear (o + T.size) ls := by
  induction T generalizing j o ls with
  | leaf => rfl
  | node d b U V ihU ihV =>
    simp only [ops, List.cons_append, List.append_assoc, linear, untilElse_tree, compile,
      Tree.size]
    rw [ihU, linear, ihV]
    simp [Nat.add_assoc]

private def elseCountG : Fn 3 :=
  let ls : Fn 4 := .var 2
  let i : Fn 4 := .sub (.sub (.call₁ lenLP ls) .one) (.var 1)
  let a : Fn 4 := .call₂ nthP i ls
  .prec .zero (ifEq₂ a (.pr (.num 2) (.var 3)) .zero
    (.add (.var 0) (ifEq (.fst a) 2 .zero .one)))

/-- Count instruction rows before the matching else row. -/
def elseCountP : Fn 2 :=
  .call₃ elseCountG (.call₁ lenLP (.var 0)) (.var 0) (.var 1)

private theorem elseCountG_nat (ls : List (Op Bytes Bytes)) (j : ℕ) : ∀ n ≤ ls.length,
    elseCountG.eval ![n, encL (ls.map opCode), j] = untilElse j (ls.drop (ls.length - n))
  | 0, _ => by simp [elseCountG, untilElse]
  | n + 1, hn => by
    let i := ls.length - 1 - n
    have hi : i < ls.length := by dsimp [i]; omega
    have ha : nthP.eval ![i, encL (ls.map opCode)] = opCode ls[i] := by
      simp [nthP_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hstep : elseCountG.eval ![n + 1, encL (ls.map opCode), j] =
        if opCode ls[i] = opCode (.els j) then 0
        else elseCountG.eval ![n, encL (ls.map opCode), j] +
          if π₁ (opCode ls[i]) = 2 then 0 else 1 := by
      simp only [elseCountG, Fn.eval_prec_succ, eval_ifEq₂_nat, eval_ifEq_nat, Fn.eval_call₂,
        Fn.eval_call₁, Fn.eval_sub, Fn.eval_var, Fn.eval_one, Fn.eval_zero, Fn.eval_fst,
        Fn.eval_pr, Fn.eval_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, InstProg.eval_num_nat,
        lenLP_nat, List.length_map, fsub_nat]
      dsimp only [i] at ha
      rw [ha]
      rfl
    rw [hstep, elseCountG_nat ls j n (by omega),
      show ls.length - (n + 1) = i by dsimp [i]; omega, List.drop_eq_getElem_cons hi,
      show i + 1 = ls.length - n by dsimp [i]; omega]
    cases ls[i] with
    | leaf => simp [untilElse, opCode, pair_ext_iff, List.filter_cons, isInstruction]
    | guard => simp [untilElse, opCode, pair_ext_iff, List.filter_cons, isInstruction]
    | els k => by_cases h : k = j <;> simp [untilElse, opCode, pair_ext_iff, isInstruction, h]

private theorem elseCountP_nat (ls : List (Op Bytes Bytes)) (j : ℕ) :
    elseCountP.eval ![encL (ls.map opCode), j] = untilElse j ls := by
  simp [elseCountP, lenLP_nat, elseCountG_nat ls j _ le_rfl]

theorem elseCountP_two_leaves (a b : Bytes) :
    elseCountP.eval ![encL ([.leaf 2 a, .els 1, .leaf 2 b].map opCode), 1] = 1 := by
  rw [elseCountP_nat]
  simp [untilElse]
  rfl

/-- Compile one classified row, pushing emitted instructions onto the accumulator. -/
def instructionStepP : Fn 1 :=
  let cfg : Fn 1 := .var 0
  let o : Fn 1 := .fst cfg
  let ls : Fn 1 := .fst (.snd cfg)
  let stack : Fn 1 := .snd (.snd cfg)
  let a : Fn 1 := .fst (.sub ls .one)
  let rest : Fn 1 := .snd (.sub ls .one)
  let tag : Fn 1 := .fst a
  let level : Fn 1 := .fst (.snd a)
  let args : Fn 1 := .snd (.snd a)
  let next : Fn 1 := .add o .one
  let f : Fn 1 := .add next (.call₂ elseCountP rest level)
  let retCode : Fn 1 := .add (.pr .zero args) .one
  let askCode : Fn 1 := .add (.pr .one (.pr (.fst args) (.pr (.snd args) f))) .one
  .ite ls
    (ifEq tag 2 (.pr o (.pr rest stack))
      (.pr next (.pr rest (pushP (ifEq tag 0 retCode askCode) stack)))) cfg

private noncomputable def compileState (o : ℕ) (ls : List (Op Bytes Bytes)) (acc : List ℕ) : ℕ :=
  pair o (pair (encL (ls.map opCode)) (encL acc))

private theorem instructionStep_nil (o : ℕ) (acc : List ℕ) :
    instructionStepP.eval ![compileState o [] acc] = compileState o [] acc := by
  simp [instructionStepP, compileState, encL]

private theorem instructionStep_cons (o : ℕ) (a : Op Bytes Bytes) (ls : List (Op Bytes Bytes))
    (acc : List ℕ) :
    instructionStepP.eval ![compileState o (a :: ls) acc] =
      match a with
      | .leaf _ b => compileState (o + 1) ls (instrCode (.ret b) :: acc)
      | .guard j d b =>
        compileState (o + 1) ls (instrCode (.ask d b (o + 1 + untilElse j ls)) :: acc)
      | .els _ => compileState o ls acc := by
  cases a <;> simp [instructionStepP, compileState, opCode, encL, pushP,
    eval_ifEq_nat, instrCode, elseCountP_nat]

/-- Put accumulated instructions in execution order. -/
def finishInstructionsP : Fn 1 :=
  let s : Fn 1 := .snd (.snd (.var 0))
  .call₂ revP (.call₁ lenLP s) s

private theorem finishInstructions_nat (o : ℕ) (acc : List ℕ) :
    finishInstructionsP.eval ![compileState o [] acc] = encL acc.reverse := by
  simp [finishInstructionsP, compileState, lenLP_nat, revP_nat]

private theorem compileIter_nat (f o : ℕ) (ls : List (Op Bytes Bytes)) (acc : List ℕ)
    (h : ls.length ≤ f) :
    finishInstructionsP.eval ![(iterateP instructionStepP).eval ![f, compileState o ls acc]] =
      encL (acc.reverse ++ (linear o ls).map instrCode) := by
  induction f generalizing o ls acc with
  | zero =>
    obtain rfl : ls = [] := List.length_eq_zero_iff.1 (by omega)
    simp [iterateP_zero, finishInstructions_nat, linear]
  | succ f ih =>
    rw [iterateP_head]
    cases ls with
    | nil => simpa [instructionStep_nil] using ih o [] acc (by simp)
    | cons a ls =>
      rw [instructionStep_cons]
      have h' : ls.length ≤ f := by simpa using h
      cases a <;> simp [ih _ _ _ h', linear, List.append_assoc]

/-- Compile a recognized tree from its classified rows (inputs base address and rows). -/
def compileP : Fn 2 :=
  let ls : Fn 2 := .var 1
  .call₁ finishInstructionsP (.call₂ (iterateP instructionStepP) (.call₁ lenLP ls)
    (.pr (.var 0) (.pr ls .zero)))

theorem compileP_nat (o j : ℕ) (T : Tree Bytes Bytes) :
    compileP.eval ![o, encL ((ops j T).map opCode)] = encL ((compile o T).map instrCode) := by
  have h : linear o (ops j T) = compile o T := by
    simpa [linear] using linear_append_tree T j o []
  simpa [compileP, compileState, lenLP_nat, encL, h] using
    compileIter_nat (ops j T).length o (ops j T) [] le_rfl

/-- Fetch from a compiled instruction stack (inputs address and stack). -/
def fetchP : Fn 2 := nthP

theorem fetchP_nat (o i : ℕ) (T : Tree Bytes Bytes) :
    fetchP.eval ![i, encL ((compile o T).map instrCode)] =
      (let code := compile o T; (code[i]?.map instrCode).getD 0) := by
  simp [fetchP, nthP_getD, List.getD_eq_getElem?_getD]

section Model

open ParseProg (opCodeM)
open LadderProg (iterateM iterateM_head iterateM_zero)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Code a compiled instruction, interpreting the budget field in the model. -/
noncomputable def instrCodeM (budget : ℕ → V) : Instr Bytes Bytes → V
  | .ret a => pair 0 (wordnum a : V) + 1
  | .ask d b f => pair 1 (pair (budget d) (pair (wordnum b : V) (f : V))) + 1

private theorem elseCountG_model (budget : ℕ → V) (ls : List (Op Bytes Bytes)) (j n : ℕ)
    (hn : n ≤ ls.length) :
    elseCountG.eval ![(n : V), stackM (ls.map (opCodeM budget)), (j : V)] =
      (untilElse j (ls.drop (ls.length - n)) : V) := by
  induction n with
  | zero => simp [elseCountG, untilElse]
  | succ n ih =>
    let i := ls.length - 1 - n
    have hi : i < ls.length := by dsimp [i]; omega
    let rows := stackM (ls.map (opCodeM budget))
    have hlen : lenLP.eval ![rows] = (ls.length : V) := by simp [rows, lenLP_stackM]
    have ha : nthP.eval ![(i : V), rows] = opCodeM budget ls[i] := by
      rw [nthP_eval_eq_nthM, nthM_stackM]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hidx : (ls.length : V) - 1 - (n : V) = (i : V) := by
      simp [i, Nat.cast_sub]
    have hstep : elseCountG.eval ![(n : V) + 1, rows, (j : V)] =
        if opCodeM budget ls[i] = pair 2 (j : V) then 0
        else elseCountG.eval ![(n : V), rows, (j : V)] +
          if π₁ (opCodeM budget ls[i]) = 2 then 0 else 1 := by
      simp only [elseCountG, Fn.eval_prec_succ, InstProg.eval_ifEq₂, InstProg.eval_ifEq,
        Fn.eval_call₂, Fn.eval_call₁, Fn.eval_sub, Fn.eval_var, Fn.eval_one, Fn.eval_zero,
        Fn.eval_fst, Fn.eval_pr, Fn.eval_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fn.eval_num, Nat.cast_ofNat, hlen, hidx, ha]
    rw [Nat.cast_succ, hstep, ih (by omega),
      show ls.length - (n + 1) = i by dsimp [i]; omega, List.drop_eq_getElem_cons hi,
      show i + 1 = ls.length - n by dsimp [i]; omega]
    cases ls[i] with
    | leaf => simp [untilElse, opCodeM, pair_ext_iff, List.filter_cons, isInstruction]
    | guard => simp [untilElse, opCodeM, pair_ext_iff, List.filter_cons, isInstruction]
    | els l =>
      by_cases he : l = j <;> simp [untilElse, opCodeM, pair_ext_iff, isInstruction, he]

private theorem elseCountP_model (budget : ℕ → V) (ls : List (Op Bytes Bytes)) (j : ℕ) :
    elseCountP.eval ![stackM (ls.map (opCodeM budget)), (j : V)] = (untilElse j ls : V) := by
  simpa [elseCountP, lenLP_stackM] using elseCountG_model budget ls j ls.length le_rfl

private noncomputable def compileStateM (budget : ℕ → V) (o : ℕ)
    (ls : List (Op Bytes Bytes)) (acc : List V) : V :=
  pair (o : V) (pair (stackM (ls.map (opCodeM budget))) (stackM acc))

private theorem instructionStep_model (budget : ℕ → V) (o : ℕ) (a : Op Bytes Bytes)
    (ls : List (Op Bytes Bytes)) (acc : List V) :
    instructionStepP.eval ![compileStateM budget o (a :: ls) acc] =
      match a with
      | .leaf _ b => compileStateM budget (o + 1) ls (instrCodeM budget (.ret b) :: acc)
      | .guard j d b => compileStateM budget (o + 1) ls
          (instrCodeM budget (.ask d b (o + 1 + untilElse j ls)) :: acc)
      | .els _ => compileStateM budget o ls acc := by
  cases a <;> simp [instructionStepP, compileStateM, opCodeM, instrCodeM, pushP,
    InstProg.eval_ifEq, elseCountP_model, Nat.cast_add]

private theorem compileIter_model (budget : ℕ → V) (o : ℕ) (ls : List (Op Bytes Bytes))
    (acc : List V) :
    finishInstructionsP.eval ![iterateM instructionStepP (ls.length : V)
      (compileStateM budget o ls acc)] =
      stackM (acc.reverse ++ (linear o ls).map (instrCodeM budget)) := by
  induction ls generalizing o acc with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, iterateM_zero, linear, List.map_nil,
      List.append_nil, finishInstructionsP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_snd,
      Fn.eval_var, Matrix.cons_val_zero, compileStateM, pi₂_pair, lenLP_stackM]
    exact revP_stackM acc
  | cons a ls ih =>
    rw [List.length_cons, Nat.cast_succ, iterateM_head, instructionStep_model]
    cases a <;> simp [ih, linear, List.append_assoc]

/-- Compiling a fixed tree commutes with substituting arbitrary model budgets. -/
theorem compileP_model (budget : ℕ → V) (o j : ℕ) (T : Tree Bytes Bytes) :
    compileP.eval ![(o : V), stackM ((ops j T).map (opCodeM budget))] =
      stackM ((compile o T).map (instrCodeM budget)) := by
  have h : linear o (ops j T) = compile o T := by
    simpa [linear] using linear_append_tree T j o []
  simpa [compileP, compileStateM, lenLP_stackM, iterateM, h] using
    compileIter_model budget o (ops j T) []

end Model

end CDEBot.Arith.CompileProg
