import CDEBot.Arith.BoundedSearch
import CDEBot.Arith.GoalProg
import CDEBot.Arith.RegisterProg
import CDEBot.Arith.Registry
import CDEBot.Arith.Template
import CDEBot.Arith.TextFold
import CDEBot.Abstract.SelectorNames
import CDEBot.Statements.Guest.RegisterBenchmark

/-!
# The arithmetic program for a register benchmark

The first input is the benchmark's own source code and the second is its partner's code.
The goal therefore uses the two inputs in reverse order. The budget reader drops positive
instruction heads until it reaches the zero marker.
-/

namespace CDEBot.Arith.RegisterBenchmark

open CDEBot.Bytes CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open LadderProg (iterateP iterateP_head iterateP_succ iterateP_zero)

/-- Drop one instruction head, leaving a marked data suffix fixed. -/
private def dataStepP : Fn 1 :=
  let p : Fn 1 := .var 0
  let entry := Fn.call₁ RegisterProg.oddPartP p
  .ite entry.fst (.div entry.snd (.num 2)) p

/-- Read the budget from the register source. The encoded program number bounds the number
of head removals. -/
def budgetP : Fn 1 :=
  let program := Fn.call₁ RegisterProg.rmProgramP (.var 0)
  let p := program.sub .one
  let data := Fn.call₂ (iterateP dataStepP) p p
  .ite program (.div data (.num 2)) .zero

private theorem dataStepP_nat (p : ℕ) : dataStepP.eval ![p] =
    if (oddPart p).1 = 0 then p else (oddPart p).2 / 2 := by
  simp [dataStepP, RegisterProg.oddPartP_nat]

private theorem dataStepP_marker (k : ℕ) : dataStepP.eval ![2 * k + 1] = 2 * k + 1 := by
  have h := oddPart_pow_mul (u := 0) (v := k)
  have he : oddPart (2 * k + 1) = (0, 2 * k + 1) := by simpa using h
  simp [dataStepP_nat, he]

private theorem dataStepP_cons (i : RMInstr) (program : List RMInstr) (k : ℕ) :
    dataStepP.eval ![Guest.RegisterBenchmark.programNumber (i :: program) k] =
      Guest.RegisterBenchmark.programNumber program k := by
  simp only [dataStepP_nat, Guest.RegisterBenchmark.programNumber, oddPart_pow_mul]
  rw [if_neg (Nat.ne_of_gt (Guest.RegisterBenchmark.instr_code_pos i))]
  omega

private theorem dataIter_nat (program : List RMInstr) (k fuel : ℕ) (h : program.length ≤ fuel) :
    (iterateP dataStepP).eval ![fuel, Guest.RegisterBenchmark.programNumber program k] =
      2 * k + 1 := by
  induction program generalizing fuel with
  | nil =>
    clear h
    simp only [Guest.RegisterBenchmark.programNumber]
    induction fuel with
    | zero => rw [iterateP_zero]
    | succ i ih =>
      rw [iterateP_succ, ih, dataStepP_marker]
  | cons i program ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      rw [iterateP_head, dataStepP_cons]
      exact ih fuel (by simpa using h)

private theorem prefixLength_le_number (program : List RMInstr) (k : ℕ) :
    program.length ≤ Guest.RegisterBenchmark.programNumber program k := by
  induction program with
  | nil => simp
  | cons i program ih =>
    have h := Nat.le_mul_of_pos_left (2 * Guest.RegisterBenchmark.programNumber program k + 1)
      (Nat.two_pow_pos i.code)
    simp only [List.length_cons, Guest.RegisterBenchmark.programNumber]
    omega

theorem budgetP_nat (program : List RMInstr) (k : ℕ) :
    budgetP.eval ![wordnum (Guest.RegisterBenchmark.source program k)] = k := by
  have hd := RegisterProg.rmProgramP_nat (Guest.RegisterBenchmark.source program k)
  have hData := dataIter_nat program k _ (prefixLength_le_number program k)
  simp only [Guest.RegisterBenchmark.rmProgram_source, WireProg.optN] at hd
  simp only [budgetP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var, Fn.eval_num,
    Fn.eval_sub, Fn.eval_div, Fn.eval_one, Matrix.cons_val_zero, hd,
    Nat.add_one_ne_zero, ↓reduceIte, TrialC.fsub_nat, TrialC.fdiv_nat, Nat.add_sub_cancel, hData]
  omega

/-- In any model of PA the standard encoded source has the same decoded budget. -/
theorem budgetP_standard {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (program : List RMInstr) (k : ℕ) :
    budgetP.eval ![(wordnum (Guest.RegisterBenchmark.source program k) : M)] = (k : M) := by
  rw [← InstProg.eval_cast₁, budgetP_nat]

/-- At a fixed address, the actual register instruction fetch reads the compiled prefix
before the zero marker. This holds in every PA model for each standard packed source. -/
theorem prefix_fetch_standard {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (program : List RMInstr) (k pc : ℕ) (hpc : pc < program.length) :
    (RegisterProg.rmFetchP).eval ![(Guest.RegisterBenchmark.programNumber program k : M), (pc : M)] =
      (RegisterProg.optRMInstr program[pc]? : M) := by
  rw [← InstProg.eval_cast₂, RegisterProg.rmFetchP_nat]
  dsimp only
  rw [Guest.RegisterBenchmark.decode_programNumber_at program k pc hpc]

section Model

open RegisterProg (consM)
open LadderProg (iterateM iterateM_head iterateM_fixed)
open TrialC (IsWord dec wcat)
open Guest.RegisterBenchmark (appendBits prefixBits programNumber sourceTerm sourceGuard)

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The fixed instruction prefix followed by a zero marker and a model budget. -/
def programNumberM : List RMInstr → M → M
  | [], k => consM 0 k
  | i :: is, k => consM i.code (programNumberM is k)

/-- The literal `RM:` source of a fixed program at an arbitrary model budget. -/
noncomputable def sourceM (program : List RMInstr) (k : M) : M :=
  wcat (wordnum b!"RM:" : M) (dec (programNumberM program k))

theorem programNumberM_cast (program : List RMInstr) (k : ℕ) :
    programNumberM program (k : M) = (Guest.RegisterBenchmark.programNumber program k : M) := by
  induction program with
  | nil => simp [programNumberM, RegisterProg.consM_zero, Guest.RegisterBenchmark.programNumber,
      Nat.cast_add, Nat.cast_mul]
  | cons i is ih => simp [programNumberM, consM, Guest.RegisterBenchmark.programNumber, ih,
      Nat.cast_add, Nat.cast_mul]

theorem programNumberM_pos (program : List RMInstr) (k : M) : 0 < programNumberM program k := by
  cases program <;> exact RegisterProg.consM_pos _ _

/-- The fixed prefix gives an affine program number at any model budget. -/
theorem programNumberM_affine (program : List RMInstr) (k : M) :
    programNumberM program k = ((2 ^ prefixBits program : ℕ) : M) * k + (programNumber program 0 : M) := by
  induction program with
  | nil => simp [programNumberM, RegisterProg.consM_zero, prefixBits, programNumber, Nat.cast_ofNat]
  | cons i is ih =>
    simp only [programNumberM, consM, prefixBits, programNumber, ih, Nat.pow_add, Nat.pow_one,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

theorem rmProgramP_sourceM (program : List RMInstr) (k : M) :
    RegisterProg.rmProgramP.eval ![sourceM program k] = programNumberM program k + 1 := by
  let d := dec (programNumberM program k)
  have hD := (decimal_word (programNumberM program k)).1
  have hStrip : TextProg.stripPrefixP.eval ![(wordnum b!"RM:" : M), sourceM program k] = d + 1 :=
    TextModel.stripPrefixP_join (TrialC.isWord_cast (V := M) b!"RM:").1 hD
  have hNZ : d + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [RegisterProg.rmProgramP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var,
    Fn.eval_sub, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, InstProg.eval_wordC, hStrip,
    hNZ, ↓reduceIte, add_tsub_cancel_right]
  exact canonP_decimal _

private theorem dataStepP_marker_model (k : M) : dataStepP.eval ![consM 0 k] = consM 0 k := by
  simp [dataStepP, RegisterProg.oddPartP_consM]

private theorem dataStepP_cons_model (i : RMInstr) (tail : M) :
    dataStepP.eval ![consM i.code tail] = tail := by
  have hhead : (i.code : M) ≠ 0 := Nat.cast_ne_zero.mpr
    (Guest.RegisterBenchmark.instr_code_pos i).ne'
  simp [dataStepP, RegisterProg.oddPartP_consM, RegisterProg.oddPayload_div, hhead]

private theorem dataIter_model (program : List RMInstr) (k fuel : M) (h : (program.length : M) ≤ fuel) :
    iterateM dataStepP fuel (programNumberM program k) = consM 0 k := by
  induction program generalizing fuel with
  | nil => exact iterateM_fixed _ (dataStepP_marker_model k) fuel
  | cons i is ih =>
    have h' : (is.length : M) + 1 ≤ fuel := by simpa only [List.length_cons, Nat.cast_succ] using h
    obtain ⟨rest, he⟩ := le_iff_exists_add.mp h'
    rw [he, show (is.length : M) + 1 + rest = ((is.length : M) + rest) + 1 by ring,
      iterateM_head, programNumberM, dataStepP_cons_model]
    exact ih _ le_self_add

private theorem prefixLength_le_number_model (program : List RMInstr) (k : M) :
    (program.length : M) ≤ programNumberM program k := by
  induction program with
  | nil => exact zero_le
  | cons i is ih =>
    let tail := programNumberM is k
    have hf : (1 : M) ≤ ((2 ^ i.code : ℕ) : M) := by
      simpa only [Nat.cast_one] using
        (Nat.cast_le.mpr (Nat.two_pow_pos i.code) : ((1 : ℕ) : M) ≤ ((2 ^ i.code : ℕ) : M))
    have ht : tail ≤ tail + tail := le_self_add
    rw [List.length_cons, Nat.cast_succ, programNumberM]
    calc
      (is.length : M) + 1 ≤ tail + 1 := add_le_add_left ih 1
      _ ≤ 2 * tail + 1 := by rw [two_mul]; exact add_le_add_left ht 1
      _ = 1 * (2 * tail + 1) := (one_mul _).symm
      _ ≤ consM i.code tail := mul_le_mul_of_nonneg_right hf zero_le

/-- The budget reader recovers even a nonstandard budget from the marked suffix. -/
theorem budgetP_sourceM (program : List RMInstr) (k : M) :
    budgetP.eval ![sourceM program k] = k := by
  let p := programNumberM program k
  have hp : p + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [budgetP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_sub, Fn.eval_var,
    Fn.eval_num, Fn.eval_div, Fn.eval_one, Matrix.cons_val_zero, Nat.cast_ofNat,
    rmProgramP_sourceM, show programNumberM program k = p from rfl,
    hp, ↓reduceIte, add_tsub_cancel_right]
  change iterateM dataStepP p p / 2 = k
  rw [dataIter_model program k p (prefixLength_le_number_model program k), RegisterProg.consM_zero,
    RegisterProg.oddPayload_div]

private theorem rmDropP_programNumberM (program : List RMInstr) (k : M) (pc : ℕ)
    (hpc : pc ≤ program.length) :
    RegisterProg.rmDropP.eval ![(pc : M), programNumberM program k] =
      programNumberM (program.drop pc) k := by
  induction pc generalizing program with
  | zero => simp [RegisterProg.rmDropP]
  | succ pc ih =>
    cases program with
    | nil => simp at hpc
    | cons i is =>
      rw [Nat.cast_succ, programNumberM, RegisterProg.rmDropP_consM, List.drop_succ_cons]
      exact ih is (by simpa using hpc)

/-- Every fixed instruction position in the prefix fetches the intended guest instruction
for all model budgets. -/
theorem prefix_fetch_model (program : List RMInstr) (k : M) (pc : ℕ) (hpc : pc < program.length) :
    RegisterProg.rmFetchP.eval ![programNumberM program k, (pc : M)] =
      (RegisterProg.optRMInstr program[pc]? : M) := by
  have hTail := rmDropP_programNumberM program k pc hpc.le
  rw [List.drop_eq_getElem_cons hpc, programNumberM] at hTail
  let i := program[pc]
  let tail := programNumberM (program.drop (pc + 1)) k
  have hn := (RegisterProg.consM_pos i.code tail).ne'
  simp only [RegisterProg.rmFetchP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_fst,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, hTail, ← show i = program[pc] from rfl,
    ← show tail = programNumberM (program.drop (pc + 1)) k from rfl, hn, ↓reduceIte,
    RegisterProg.oddPartP_consM, pi₁_pair, List.getElem?_eq_getElem hpc]
  rw [← InstProg.eval_cast₁, RegisterProg.rmInstrP_nat, RMInstr.decode_code]

end Model

section SourceTerms

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Guest.RegisterBenchmark (appendBits prefixBits programNumber sourceTerm sourceGuard)

private theorem appendBits_value (o : Ops M) (ρ : ℕ → M) (t : Surface.Term) (n c : ℕ)
    (hc : c < 2 ^ n) :
    tval o ρ (appendBits t n c) = ((2 ^ n : ℕ) : M) * tval o ρ t + (c : M) := by
  induction n generalizing c with
  | zero =>
    have he : c = 0 := by simp at hc; omega
    simp [appendBits, he]
  | succ n ih =>
    have hlt : c / 2 < 2 ^ n := by rw [pow_succ] at hc; omega
    have hbit : tval o ρ (if c % 2 = 1 then .succ .zero else .zero) = ((c % 2 : ℕ) : M) := by
      rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h, tval, Nat.cast_one]
    have hC : (c : M) = 2 * ((c / 2 : ℕ) : M) + ((c % 2 : ℕ) : M) := by
      exact_mod_cast (Nat.div_add_mod c 2).symm
    simp only [appendBits, tval, Surface.Term.two, ih _ hlt, hbit, Nat.pow_succ, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [hC]
    ring

/-- The register source term evaluates to the literal packed source in every model of PA. -/
theorem sourceTerm_value (program : List RMInstr) (t : Surface.Term) (ρ : ℕ → M) :
    tval (provOps M gsC) ρ (sourceTerm program t) = sourceM program (tval (provOps M gsC) ρ t) := by
  have hPrefix : tval (provOps M gsC) ρ (Surface.name b!"RM:") = (wordnum b!"RM:" : M) := by
    rw [tval_ground graphProvider_gsC _ (Lob.Term.scope_name _) (Lob.Term.noParam_name _)]
    rw [show Surface.teval (Surface.name b!"RM:") = wordnum b!"RM:" from
      Abstract.value_name (fun _ => 0) b!"RM:"]
  simp only [sourceTerm, tval, provOps_gsC_cat, provOps_gsC_dec, hPrefix, sourceM,
    appendBits_value _ _ _ _ _ (Guest.RegisterBenchmark.programNumber_zero_lt program),
    programNumberM_affine]

/-- The registered guard requires a positive budget and the exact source of the prefix. -/
theorem sourceGuard_model (program : List RMInstr) (k u v : M) :
    sat (provOps M gsC) (cons v (cons u (cons k (fun _ => 0)))) (sourceGuard program) ↔
      0 < k ∧ v = sourceM program k := by
  simp only [sourceGuard, sat, sourceTerm_value, tval, cons_zero, cons_succ]

end SourceTerms

/-- The benchmark's primitive-recursive body before compilation to register instructions. -/
noncomputable def responseP (gs v r success fallback : ℕ) : Fn 2 :=
  let k := Fn.call₁ budgetP (.var 0)
  let goal : Fn 2 :=
    .call₃ GoalProg.queryXP (.num r) (.pr (.var 1) (.var 0)) (.num success)
  .ite (.call₃ (BoundedSearch.scanP gs) k (.num v) goal) (.num success) (.num fallback)

/-- The primitive-recursive body for one of the three named benchmarks. -/
noncomputable def benchmarkP (b : Guest.RegisterBenchmark.Benchmark) (gs v r : ℕ) : Fn 2 :=
  responseP gs v r b.success b.fallback

/-- At any model inputs with the given decoded budget, the arithmetic body responds to the
partner's individual hit and takes its fallback on exhaustion. -/
theorem responseP_model {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (gs v r success fallback : ℕ) (own partner k : M)
    (hk : budgetP.eval ![own] = k) :
    let hit := ∃ w, TrialC.wlen w ≤ k ∧ (CertProg.checkCP false gs).eval ![(v : M), w,
      GoalProg.queryXP.eval ![(r : M), pair partner own, (success : M)]] = 1
    let out := (responseP gs v r success fallback).eval ![own, partner]
    (hit → out = (success : M)) ∧ (¬hit → out = (fallback : M)) := by
  let code := GoalProg.queryXP.eval ![(r : M), pair partner own, (success : M)]
  have hs := BoundedSearch.scanP_hit gs k (v : M) code
  refine ⟨fun hit => ?_, fun miss => ?_⟩
  · have h := hs.mpr hit
    simp [responseP, hk, code, h]
  · have h : (BoundedSearch.scanP gs).eval ![k, (v : M), code] = 0 := by
      by_contra hn
      exact miss (hs.mp hn)
    simp [responseP, hk, code, h]

end CDEBot.Arith.RegisterBenchmark
