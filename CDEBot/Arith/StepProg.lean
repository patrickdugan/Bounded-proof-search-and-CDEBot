import CDEBot.Arith.ElabProg
import CDEBot.Arith.LiteralProg
import CDEBot.Arith.CompileProg
import CDEBot.Arith.RegisterProg
import CDEBot.Arith.RankProg

/-!
# The transition on configuration codes

The immutable frame belongs to the arguments of the step program. The current configuration
has a tag and a payload; nested scans carry the codes of their continuations. Register vectors
and the compiled instruction list use the interpreter's encoded stacks.
-/

namespace CDEBot.Arith.StepProg

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL wordC ifEq ifEq₂ ltP b2n eval_ifEq_nat eval_ifEq₂_nat eval_ltP_nat
  eval_num_nat eval_wordC_nat b2n_true b2n_false)
open SubstProg (nthP)
open TableProg (nthP_getD)
open WireProg (optN optB)
open ReadProg (optW pushP)
open MenuProg (wordsCode aidP aidP_nat memP memP_words)
open TextProg (lenLP lenLP_nat dropWordP sliceP_end_nat)
open ElabProg (frameCode checkData)

private theorem frameCode_fst (x : Frame) : π₁ (frameCode x) = wordnum x.1 := pi₁_pair _ _
private theorem frameCode_snd (x : Frame) : π₂ (frameCode x) = wordnum x.2 := pi₂_pair _ _

/-- The three decoder modes share the same state machine. -/
inductive Mode where
  | closed
  | padded
  | contextual
  deriving DecidableEq

/-- The installation specified by a mode and its formulas. -/
def Mode.install (mode : Mode) (vf : Formula) (gs : List Formula) (r : Formula) : Installation :=
  match mode with
  | .closed => .closed vf gs r
  | .padded => .closed vf gs r true
  | .contextual => .contextual vf gs r

/-- The decoder of the selected mode (inputs word, checker data, frame). -/
noncomputable def Mode.decodeP : Mode → Fn 3
  | .closed => .call₂ (ElabProg.closedP false) (.var 0) (.var 1)
  | .padded => .call₂ (ElabProg.closedP true) (.var 0) (.var 1)
  | .contextual => ElabProg.elaborateP

theorem Mode.decodeP_nat (mode : Mode) (w : Bytes) (x : Frame) (vf r : Formula)
    (gs : List Formula) :
    mode.decodeP.eval ![wordnum w, checkData vf gs, frameCode x] =
      optW Formula.encode ((mode.install vf gs r).decode x w) := by
  cases mode <;> simp [Mode.decodeP, Mode.install, Installation.closed, Installation.contextual,
    ElabProg.closedP_nat, ElabProg.elaborateP_nat]

@[simp] theorem Mode.install_ret (mode : Mode) (vf : Formula) (gs : List Formula) (r : Formula) :
    (mode.install vf gs r).ret = r := by cases mode <;> rfl

/-- The configuration carried by the iterator. Tags are those listed at `Config`. -/
noncomputable def configCode : Config → ℕ
  | .init => pair 0 0
  | .stage i => pair 1 i
  | .pc i => pair 2 i
  | .scan q k j y n p =>
    pair 3 (pair (wordnum q) (pair k (pair j
      (pair (configCode y) (pair (configCode n) (wordnum p))))))
  | .rm i m => pair 4 (pair i (encL m))
  | .halt a => pair 5 a
  | .sink => pair 6 0

/-- Build the configuration for a ladder stage. -/
def stageC {k : ℕ} (i : Fn k) : Fn k := .pr .one i
/-- Build the configuration for a tree instruction address. -/
def pcC {k : ℕ} (i : Fn k) : Fn k := .pr (.num 2) i
/-- Build the configuration for a register-machine address and register vector. -/
def rmC {k : ℕ} (i m : Fn k) : Fn k := .pr (.num 4) (.pr i m)
/-- Build the configuration for a completed return. -/
def haltC {k : ℕ} (a : Fn k) : Fn k := .pr (.num 5) a
/-- Build the sink configuration. -/
def sinkC {k : ℕ} : Fn k := .pr (.num 6) .zero
/-- Build an encoded scan configuration within a program. -/
def scanC {r : ℕ} (q k j y n p : Fn r) : Fn r :=
  .pr (.num 3) (.pr q (.pr k (.pr j (.pr y (.pr n p)))))

private theorem nth_words (m : List Bytes) (i : ℕ) :
    nthP.eval ![i, wordsCode m] = (m[i]?.map wordnum).getD 0 := by
  simp [wordsCode, nthP_getD, List.getD_eq_getElem?_getD]

/-! ## Initialization and ladder stages -/

/-- Check inclusion of each action in a fixed prefix of the installed menu. -/
def allInG : Fn 3 :=
  .prec .one (.mul (.var 0)
    (.call₂ memP (.call₂ nthP (.var 1) (.var 2)) (.var 3)))

theorem allInG_nat (m order : List Bytes) (n : ℕ) (hn : n ≤ m.length) :
    allInG.eval ![n, wordsCode m, wordsCode order] =
      b2n ((m.take n).all fun a => decide (a ∈ order)) := by
  induction n with
  | zero => simp [allInG]
  | succ n ih =>
    have hi : n < m.length := by omega
    simp only [allInG, Fn.eval_prec_succ, Fn.eval_mul, Fn.eval_call₂, Fn.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, nth_words, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some, memP_words]
    change allInG.eval ![n, wordsCode m, wordsCode order] * _ = _
    rw [ih (by omega), List.take_succ_eq_append_getElem hi,
      List.all_append, MenuProg.b2n_and]
    simp

/-- Read the number of actions in a menu stack. -/
def menuLen {k : ℕ} (m : Fn k) : Fn k := .call₁ lenLP m

/-- Initialize a source through the tree or register reader. -/
def initTreeP : Fn 2 :=
  let m : Fn 2 := .var 0
  let x : Fn 2 := .var 1
  .ite (.call₂ LiteralProg.treeviewP m x.fst) (pcC .zero)
    (.ite (.call₁ RegisterProg.rmProgramP x.fst)
      (rmC .zero (pushP x.fst (pushP x.snd .zero))) sinkC)

private theorem initTreeP_nat (m : List Bytes) (x : Frame) :
    initTreeP.eval ![wordsCode m, frameCode x] = configCode (step.initTree m x) := by
  simp only [initTreeP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var,
    Fn.eval_fst, Matrix.cons_val_zero, Matrix.cons_val_one, frameCode,
    pi₁_pair, LiteralProg.treeviewP_nat, RegisterProg.rmProgramP_nat, step.initTree]
  rcases Guest.treeview m x.1 with _ | ⟨p, t⟩ <;> cases rmProgram x.1 <;>
    simp [ParseProg.optPT, optN, pcC, rmC, sinkC, configCode, pushP, encL]

/-- Initialize the ladder, tree, or register interpreter for a source. -/
def initP : Fn 2 :=
  let m : Fn 2 := .var 0
  let x : Fn 2 := .var 1
  let l := Fn.call₁ LadderProg.ladreadP x.fst
  let order := (l.sub .one).snd
  let t := Fn.call₂ initTreeP m x
  .ite l (ifEq₂ (menuLen order) (menuLen m)
    (.ite (.call₃ allInG (menuLen m) m order) (stageC .zero) t) t) t

private theorem initP_nat (I : Installation) (m : List Bytes) (x : Frame) :
    initP.eval ![wordsCode m, frameCode x] = configCode (step I m x .init) := by
  have hm : lenLP.eval ![wordsCode m] = m.length := by simp [wordsCode, lenLP_nat]
  simp only [initP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    frameCode_fst, LadderProg.ladreadP_nat, eval_ifEq₂_nat, menuLen, hm,
    TrialC.fsub_nat, step]
  rcases ladread x.1 with _ | ⟨k, order⟩
  · exact initTreeP_nat m x
  have ho : lenLP.eval ![wordsCode order] = order.length := by simp [wordsCode, lenLP_nat]
  simp only [LadderProg.optLad, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte,
    pi₂_pair, ho, allInG_nat m order _ le_rfl, List.take_length]
  by_cases h : order.length = m.length <;>
    cases m.all (fun a => decide (a ∈ order)) <;>
    simp [h, stageC, configCode, initTreeP_nat]


/-- Run a ladder stage after its budget and action order have been read. -/
def stageBodyP : Fn 3 :=
  let t : Fn 3 := .var 0
  let k : Fn 3 := (Fn.var 1).fst
  let order : Fn 3 := (Fn.var 1).snd
  let i : Fn 3 := .var 2
  let a := Fn.call₂ nthP i order
  let next := stageC (i.add .one)
  let h := haltC (.call₁ aidP a)
  let p := wordC b!"L_k"
  .ite (ltP i (menuLen order)) (ifEq₂ (i.add .one) (menuLen order) h
    (.ite (.call₂ memP a (.call₂ LiteralProg.retP order t))
      (scanC (GoalProg.jointQueryP p a) k .zero h next p) next)) sinkC

private theorem stageBodyP_nat (t : Bytes) (k : ℕ) (order : List Bytes) (i : ℕ) :
    stageBodyP.eval ![wordnum t, pair k (wordsCode order), i] =
      configCode
        (match order[i]? with
        | none => .sink
        | some a =>
          if i + 1 = order.length then .halt (Installed.aid a)
          else if a ∈ Guest.ret order t then
            .scan (jointQuery b!"L_k" a) k 0 (.halt (Installed.aid a)) (.stage (i + 1)) b!"L_k"
          else .stage (i + 1)) := by
  have hlen : lenLP.eval ![wordsCode order] = order.length := by simp [wordsCode, lenLP_nat]
  have hq (hi : i < order.length) :
      (GoalProg.jointQueryP (wordC b!"L_k")
        (.call₂ nthP (.var 2) (.snd (.var 1))) : Fn 3).eval
          ![wordnum t, pair k (wordsCode order), i] =
        wordnum (jointQuery b!"L_k" order[i]) :=
    GoalProg.jointQueryP_nat _ _ _ _ _ (by rw [eval_wordC_nat]) (by simp [nth_words, hi])
  simp only [stageBodyP, eval_ltP_nat, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_var, menuLen, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, hlen,
    eval_ifEq₂_nat, Fn.eval_add, Fn.eval_one, haltC, scanC, stageC, Fn.eval_pr, Fn.eval_zero,
    eval_num_nat, nth_words, LiteralProg.retP_nat, eval_wordC_nat]
  by_cases hi : i < order.length
  · simp only [hi, ↓reduceIte, Nat.one_ne_zero, hq hi, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, aidP_nat, memP_words]
    by_cases h : i + 1 = order.length <;> by_cases hm : order[i] ∈ Guest.ret order t <;>
      simp [h, hm, configCode]
  · simp [hi, sinkC, configCode]


/-- Read the ladder and run the requested stage. -/
def stageP : Fn 2 :=
  let x : Fn 2 := .var 0
  let l := Fn.call₁ LadderProg.ladreadP x.fst
  .ite l (.call₃ stageBodyP x.snd (l.sub .one) (.var 1)) sinkC

private theorem stageP_nat (I : Installation) (m : List Bytes) (x : Frame) (i : ℕ) :
    stageP.eval ![frameCode x, i] = configCode (step I m x (.stage i)) := by
  simp only [stageP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Fn.eval_one, Fn.eval_sub, TrialC.fsub_nat, Matrix.cons_val_zero,
    Matrix.cons_val_one, frameCode_fst, frameCode_snd, LadderProg.ladreadP_nat, step]
  rcases ladread x.1 with _ | ⟨k, order⟩
  · simp [LadderProg.optLad, sinkC, configCode]
  rcases h : order[i]? with _ | a <;>
    simpa [h, LadderProg.optLad] using stageBodyP_nat x.2 k order i

/-! ## Tree instructions and the scan -/

/-- Carry out a fetched tree instruction. -/
def treeInstrP : Fn 3 :=
  let o : Fn 3 := .var 0
  let name : Fn 3 := .var 1
  let c : Fn 3 := .var 2
  let p := (c.sub .one).snd
  .ite c (ifEq (c.sub .one).fst 0 (haltC (.call₁ aidP p))
    (scanC p.snd.fst p.fst .zero (pcC (o.add .one)) (pcC p.snd.snd) name)) sinkC

private theorem treeInstrP_nat (o : ℕ) (p : Bytes) (inst : Option (Instr Bytes Bytes)) :
    treeInstrP.eval ![o, wordnum p, (inst.map CompileProg.instrCode).getD 0] =
      configCode (match inst with
        | none => .sink
        | some (.ret a) => .halt (Installed.aid a)
        | some (.ask d q f) => .scan q d 0 (.pc (o + 1)) (.pc f) p) := by
  rcases inst with _ | i
  · simp [treeInstrP, sinkC, configCode]
  cases i <;>
    simp [treeInstrP, CompileProg.instrCode, scanC, pcC, haltC, configCode, aidP_nat]

/-- Compile the tree and execute the instruction at the requested address. -/
def treeP : Fn 3 :=
  let m : Fn 3 := .var 0
  let x : Fn 3 := .var 1
  let i : Fn 3 := .var 2
  let v := Fn.call₂ LiteralProg.treeviewP m x
  let u := v.sub .one
  let c := Fn.call₂ CompileProg.compileP .zero u.snd
  .ite v (.call₃ treeInstrP i u.fst (.call₂ CompileProg.fetchP i c)) sinkC

private theorem treeP_nat (I : Installation) (m : List Bytes) (x : Frame) (i : ℕ) :
    treeP.eval ![wordsCode m, wordnum x.1, i] = configCode (step I m x (.pc i)) := by
  simp only [treeP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, TrialC.fsub_nat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, LiteralProg.treeviewP_nat, step]
  rcases Guest.treeview m x.1 with _ | ⟨p, T⟩
  · simp [ParseProg.optPT, sinkC, configCode]
  rcases h : getElem? (compile 0 T) i with _ | c
  · simpa [ParseProg.optPT, CompileProg.compileP_nat, CompileProg.fetchP_nat, h] using
      treeInstrP_nat i p none
  cases c <;>
    simpa [ParseProg.optPT, CompileProg.compileP_nat, CompileProg.fetchP_nat, h] using
      treeInstrP_nat i p (getElem? (compile 0 T) i)

/-- The stable data of one run. -/
noncomputable def runData (m : List Bytes) (x : Frame) (vf : Formula) (gs : List Formula)
    (r : Formula) : ℕ :=
  pair (pair (wordsCode m) (checkData vf gs)) (pair (wordnum r.encode) (frameCode x))

/-- Perform one rank test, taking the selected continuation or advancing the scan. -/
noncomputable def scanP (mode : Mode) : Fn 2 :=
  let ctx : Fn 2 := .var 0
  let p : Fn 2 := .var 1
  let q := p.fst
  let k := p.snd.fst
  let j := p.snd.snd.fst
  let b := p.snd.snd.snd
  let w := Fn.call₂ RankProg.rankwordP k j
  let raw := w.sub .one
  let goal := Fn.call₃ GoalProg.eventgoalP ctx.snd ctx.fst.fst (.pr q b.snd.snd)
  let result := Fn.call₃ mode.decodeP raw ctx.fst.snd ctx.snd.snd
  let next := scanC q k (j.add .one) b.fst b.snd.fst b.snd.snd
  .ite w (.ite (ltP raw.len (.num 3)) next
    (.ite goal (ifEq₂ result goal b.fst next) next)) b.snd.fst

private theorem scanP_nat (mode : Mode) (m : List Bytes) (x : Frame) (vf r : Formula)
    (gs : List Formula) (hr : r.noParam = true) (q who : Bytes) (k j : ℕ) (y n : Config) :
    (scanP mode).eval ![runData m x vf gs r, π₂ (configCode (.scan q k j y n who))] =
      configCode (step (mode.install vf gs r) m x (.scan q k j y n who)) := by
  have hgoal :
      GoalProg.eventgoalP.eval ![pair (wordnum r.encode) (frameCode x), wordsCode m,
        pair (wordnum q) (wordnum who)] = optW Formula.encode (eventgoal r x q who m) :=
    GoalProg.eventgoalP_nat r hr x m q who
  simp only [scanP, runData, configCode, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_pr, Fn.eval_add,
    Fn.eval_len, Matrix.cons_val_zero, Matrix.cons_val_one, pi₁_pair, pi₂_pair, TrialC.fsub_nat,
    eval_ltP_nat, eval_ifEq₂_nat, eval_num_nat, RankProg.rankwordP_nat, hgoal, scanC,
    step, Mode.install_ret]
  cases Words.rankword k j with
  | none => simp [optB]
  | some w =>
    simp only [optB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, TrialC.wlen_wordnum]
    have hd := Mode.decodeP_nat mode w x vf r gs
    simp only [hd]
    by_cases h : 3 ≤ w.length
    · have hh : ¬ w.length < 3 := by omega
      rcases eventgoal r x q who m with _ | g
      · simp [optW, hh, configCode]
      rcases (mode.install vf gs r).decode x w with _ | e
      · simp [optW, h, hh, configCode]
      · by_cases he : e = g <;>
          simp [optW, h, hh, he, wordnum_injective.eq_iff, Syn.fencode_injective.eq_iff,
            configCode]
    · simp [h, show w.length < 3 by omega, configCode]

/-! ## Register instructions -/

/-- Return from the register machine: the menu action at a computed position, else the sink
(inputs menu, position plus one). -/
def rmRetP : Fn 2 :=
  let m : Fn 2 := .var 0
  let a : Fn 2 := .var 1
  .ite a (.ite (ltP (menuLen m) a) sinkC
    (haltC (.call₁ aidP (.call₂ nthP (.sub a .one) m)))) sinkC

private theorem rmRetP_nat (m : List Bytes) (a : ℕ) :
    rmRetP.eval ![wordsCode m, a] = configCode
      (if h : 0 < a ∧ a ≤ m.length then .halt (Installed.aid (m[a - 1]'(by omega)))
      else .sink) := by
  have hm : lenLP.eval ![wordsCode m] = m.length := by simp [wordsCode, lenLP_nat]
  simp only [rmRetP, Fn.eval_ite, Fn.eval_var, Matrix.cons_val_one, menuLen, Fn.eval_call₁,
    Matrix.cons_val_zero, eval_ltP_nat, hm]
  by_cases h : 0 < a ∧ a ≤ m.length
  · have ha : a - 1 < m.length := by omega
    have hh : ¬ m.length < a := by omega
    simp [h, h.1.ne', hh, haltC, configCode, nth_words, List.getElem?_eq_getElem ha, aidP_nat]
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [sinkC, configCode]
    · simp [ha.ne', show m.length < a by omega, h, sinkC, configCode]

/-- Carry out a fetched register instruction (inputs menu, registers, instruction code). -/
def rmInstrStepP : Fn 3 :=
  let m : Fn 3 := .var 0
  let regs : Fn 3 := .var 1
  let code : Fn 3 := .var 2
  let p := (code.sub .one).snd
  let i := p.fst
  let read := Fn.call₂ nthP i regs
  let write (v : Fn 3) := Fn.call₃ RegisterProg.writeRegP regs i v
  .ite code (ifEq (code.sub .one).fst 0 (rmC p.snd (write (read.add .one)))
    (ifEq (code.sub .one).fst 1
      (.ite read (rmC p.snd.snd (write (read.sub .one))) (rmC p.snd.fst regs))
      (.call₂ rmRetP m (.call₂ nthP p regs)))) sinkC

private theorem rmInstrStepP_nat (m : List Bytes) (mem : List ℕ) (i : Option RMInstr) :
    rmInstrStepP.eval ![wordsCode m, encL mem, RegisterProg.optRMInstr i] =
      configCode (match i with
      | some (.ret j) =>
        if h : 0 < mem.getD j 0 ∧ mem.getD j 0 ≤ m.length then
          .halt (Installed.aid (m[mem.getD j 0 - 1]'(by omega)))
        else .sink
      | some (.jz j p q) =>
        if mem.getD j 0 = 0 then .rm p mem else .rm q (writeReg mem j (mem.getD j 0 - 1))
      | some (.inc j p) => .rm p (writeReg mem j (mem.getD j 0 + 1))
      | none => .sink) := by
  rcases i with _ | i
  · simp [rmInstrStepP, RegisterProg.optRMInstr, sinkC, configCode]
  cases i <;> simp [rmInstrStepP, RegisterProg.optRMInstr, rmC,
    RegisterProg.writeRegP_nat, nthP_getD, rmRetP_nat, configCode]
  split <;> rfl

/-- Read the program number of an `RM:` source and execute the instruction at the requested
address (inputs menu, source, address and registers). -/
def registerP : Fn 3 :=
  let m : Fn 3 := .var 0
  let s : Fn 3 := .var 1
  let data : Fn 3 := .var 2
  let p := Fn.call₁ DecProg.rdecP (dropWordP s (.num 3))
  .ite p (.call₃ rmInstrStepP m data.snd
    (.call₂ RegisterProg.rmFetchP (p.sub .one) data.fst)) sinkC

private theorem registerP_nat (I : Installation) (m : List Bytes) (x : Frame) (o : ℕ)
    (mem : List ℕ) :
    registerP.eval ![wordsCode m, wordnum x.1, pair o (encL mem)] =
      configCode (step I m x (.rm o mem)) := by
  have h : (dropWordP (.var 1) (.num 3) : Fn 3).eval
      ![wordsCode m, wordnum x.1, pair o (encL mem)] = wordnum (x.1.drop 3) := by
    rw [TextProg.dropWordP_nat _ _ _ x.1 (by simp), eval_num_nat]
  simp only [registerP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_var,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, TrialC.fsub_nat, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair,
    h, DecProg.rdecP_nat, step, RegisterProg.rmFetchP_nat, rmInstrStepP_nat]
  rcases readDecimal (x.1.drop 3) with _ | p
  · simp [optN, sinkC, configCode]
  simp only [optN, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte]
  rcases getElem? (unlist p) o with _ | c
  · rfl
  cases RMInstr.decode c <;> rfl

/-- One interpreter transition (inputs stable run data and configuration). -/
noncomputable def stepP (mode : Mode) : Fn 2 :=
  let ctx : Fn 2 := .var 0
  let s : Fn 2 := .var 1
  let m := ctx.fst.fst
  let x := ctx.snd.snd
  let t := s.fst
  let p := s.snd
  ifEq t 0 (.call₂ initP m x)
    (ifEq t 1 (.call₂ stageP x p)
      (ifEq t 2 (.call₃ treeP m x.fst p)
        (ifEq t 3 (.call₂ (scanP mode) ctx p)
          (ifEq t 4 (.call₃ registerP m x.fst p) s))))

theorem stepP_nat (mode : Mode) (m : List Bytes) (x : Frame) (vf r : Formula)
    (gs : List Formula) (hr : r.noParam = true) (c : Config) :
    (stepP mode).eval ![runData m x vf gs r, configCode c] =
      configCode (step (mode.install vf gs r) m x c) := by
  have hf : π₁ (runData m x vf gs r) = pair (wordsCode m) (checkData vf gs) := pi₁_pair _ _
  have hg : π₂ (runData m x vf gs r) = pair (wordnum r.encode) (frameCode x) := pi₂_pair _ _
  have hs := scanP_nat mode m x vf r gs hr
  simp only [configCode, pi₂_pair] at hs
  cases c <;>
    simp only [stepP, eval_ifEq_nat, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var, Fn.eval_fst,
      Fn.eval_snd, Matrix.cons_val_zero, Matrix.cons_val_one, configCode, hf, hg,
      pi₁_pair, pi₂_pair, frameCode_fst, Nat.reduceEqDiff, ↓reduceIte]
  · exact initP_nat _ _ _
  · exact stageP_nat _ _ _ _
  · exact treeP_nat _ _ _ _
  · exact hs _ _ _ _ _ _
  · exact registerP_nat _ _ _ _ _
  · rfl
  · rfl

end CDEBot.Arith.StepProg
