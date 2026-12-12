import CDEBot.Arith.LadderProg
import CDEBot.Arith.IterationModel
import CDEBot.Statements.Interpreter.Step

/-!
# Register-machine sources, instructions and register writes

The wire format uses the exponent of two and the odd part of a natural to encode a list cell.
The interpreter's register vector is a separate stack, encoded by `encL`.
-/

namespace CDEBot.Arith.RegisterProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL ifEq ifEq₂ ltP wordC eval_ifEq_nat eval_ifEq₂_nat eval_ltP_nat
  eval_wordC_nat eval_num_nat)
open TextProg (stripPrefixP stripPrefixP_nat lenLP lenLP_nat)
open WireProg (optB optN)
open MenuProg (tabulateP tabulateP_nat)
open LadderProg (iterateP iterateP_zero iterateP_succ iterateP_head)
open SubstProg (nthP)
open TableProg (nthP_getD)
open TrialC (fsub_nat fdiv_nat fmod_nat)

/-- The optional program number after the `RM:` prefix. -/
def rmProgramP : Fn 1 :=
  let s : Fn 1 := .call₂ stripPrefixP (wordC b!"RM:") (.var 0)
  .ite s (.call₁ DecProg.canonP (.sub s .one)) .zero

theorem rmProgramP_nat (s : Bytes) : rmProgramP.eval ![wordnum s] = optN (rmProgram s) := by
  simp only [rmProgramP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_sub,
    Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, eval_wordC_nat,
    stripPrefixP_nat, fsub_nat, rmProgram]
  cases stripPrefix b!"RM:" s <;> simp [optB, optN, DecProg.canonP_nat]

private def oddStepP : Fn 1 :=
  let s : Fn 1 := .var 0
  let n : Fn 1 := .snd s
  .ite n (.ite (.mod n (.num 2)) s (.pr (.add (.fst s) .one) (.div n (.num 2)))) s

private theorem oddStepP_nat (j n : ℕ) :
    oddStepP.eval ![pair j n] = if n ≠ 0 ∧ n % 2 = 0 then pair (j + 1) (n / 2) else pair j n := by
  by_cases h : n = 0 <;> by_cases h' : n % 2 = 0 <;> simp [oddStepP, h, h']

private theorem oddIter_nat (f j n : ℕ) (h : n ≤ f) :
    (iterateP oddStepP).eval ![f, pair j n] = pair (j + (oddPart n).1) (oddPart n).2 := by
  induction f generalizing j n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [iterateP_zero, oddPart]
    simp
  | succ f ih =>
    by_cases hn : n ≠ 0 ∧ n % 2 = 0
    · have he : oddPart n = ((oddPart (n / 2)).1 + 1, (oddPart (n / 2)).2) := by
        rw [oddPart, dite_eq_left hn]
      rw [iterateP_head, oddStepP_nat, ite_eq_left hn, ih (j + 1) (n / 2) (by omega), he]
      simp [Nat.add_assoc, Nat.add_comm 1]
    · have e : ∀ i, (iterateP oddStepP).eval ![i, pair j n] = pair j n := by
        intro i
        induction i with
        | zero => exact iterateP_zero _ _
        | succ i ih => rw [iterateP_succ, ih, oddStepP_nat, ite_eq_right hn]
      rw [e, oddPart, dite_eq_right hn]
      simp

/-- Exponent and odd part, paired. -/
def oddPartP : Fn 1 :=
  .call₂ (iterateP oddStepP) (.var 0) (.pr .zero (.var 0))

theorem oddPartP_nat (n : ℕ) :
    oddPartP.eval ![n] = pair (oddPart n).1 (oddPart n).2 := by
  simpa [oddPartP] using oddIter_nat n 0 n le_rfl

private def rmTailP : Fn 1 := .div (.snd (.call₁ oddPartP (.var 0))) (.num 2)

private theorem rmTailP_nat (n : ℕ) :
    rmTailP.eval ![n] = (oddPart n).2 / 2 := by simp [rmTailP, oddPartP_nat]

/-- Drop instructions from the front of a list in the register-machine wire format. -/
def rmDropP : Fn 2 := .prec (.var 0) (.call₁ rmTailP (.var 0))

theorem rmDropP_nat (k n : ℕ) : rmDropP.eval ![k, n] = listint ((unlist n).drop k) := by
  induction k with
  | zero => simp [rmDropP]
  | succ k ih =>
    have h : ∀ l : List ℕ, (oddPart (listint l)).2 / 2 = listint (l.drop 1) := by
      intro l
      cases l with
      | nil => simp [listint, oddPart]
      | cons a l =>
        simp only [listint, oddPart_pow_mul, List.drop_succ_cons, List.drop_zero]
        omega
    have e : rmDropP.eval ![k + 1, n] = (oddPart (rmDropP.eval ![k, n])).2 / 2 := by
      simp [rmDropP, rmTailP_nat]
    rw [e, ih, h, List.drop_drop]

/-- Get a list entry in the register-machine wire format, defaulting to zero. -/
def rmGetP : Fn 2 := .fst (.call₁ oddPartP (.call₂ rmDropP (.var 0) (.var 1)))

theorem rmGetP_nat (k n : ℕ) : rmGetP.eval ![k, n] = (unlist n).getD k 0 := by
  simp only [rmGetP, Fn.eval_fst, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, rmDropP_nat, oddPartP_nat, pi₁_pair]
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases (unlist n).drop k with
  | nil => simp [listint, oddPart]
  | cons a l => simp [listint, oddPart_pow_mul]

/-- The code of a decoded instruction, with zero denoting failure. -/
noncomputable def optRMInstr : Option RMInstr → ℕ
  | none => 0
  | some (.inc i j) => pair 0 (pair i j) + 1
  | some (.jz i j h) => pair 1 (pair i (pair j h)) + 1
  | some (.ret i) => pair 2 i + 1

/-- Decode an instruction code. -/
def rmInstrP : Fn 1 :=
  let entry (i : ℕ) : Fn 1 := .call₂ rmGetP (.num i) (.var 0)
  let rest (i : ℕ) : Fn 1 := .call₂ rmDropP (.num i) (.var 0)
  ifEq (entry 0) 0
    (.ite (rest 2) (ifEq (rest 3) 0 (.add (.pr .zero (.pr (entry 1) (entry 2))) .one) .zero) .zero)
    (ifEq (entry 0) 1
      (.ite (rest 3) (ifEq (rest 4) 0
        (.add (.pr .one (.pr (entry 1) (.pr (entry 2) (entry 3)))) .one) .zero) .zero)
      (ifEq (entry 0) 2
        (.ite (rest 1) (ifEq (rest 2) 0 (.add (.pr (.num 2) (entry 1)) .one) .zero) .zero)
        .zero))

private theorem listint_eq_zero (l : List ℕ) : listint l = 0 ↔ l = [] := by
  cases l with
  | nil => simp [listint]
  | cons a l =>
    simp [listint]

theorem rmInstrP_nat (n : ℕ) : rmInstrP.eval ![n] = optRMInstr (RMInstr.decode n) := by
  simp only [rmInstrP, eval_ifEq_nat, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var,
    Fn.eval_pr, Fn.eval_zero, Fn.eval_add, Fn.eval_one, Matrix.cons_val_zero,
    eval_num_nat, rmGetP_nat, rmDropP_nat, listint_eq_zero, RMInstr.decode]
  rcases unlist n with _ | ⟨t, _ | ⟨i, _ | ⟨j, _ | ⟨h, _ | ⟨x, l⟩⟩⟩⟩⟩
  · simp [RMInstr.ofList, optRMInstr]
  all_goals
    rcases t with _ | _ | _ | t <;> simp [RMInstr.ofList, optRMInstr]

/-- Fetch a decoded instruction at a program counter (inputs program, counter). -/
def rmFetchP : Fn 2 :=
  let tail : Fn 2 := .call₂ rmDropP (.var 1) (.var 0)
  .ite tail (.call₁ rmInstrP (.fst (.call₁ oddPartP tail))) .zero

theorem rmFetchP_nat (n pc : ℕ) :
    rmFetchP.eval ![n, pc] =
      (let ls := unlist n; optRMInstr (ls[pc]?.bind RMInstr.decode)) := by
  simp only [rmFetchP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_fst,
    Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, rmDropP_nat, oddPartP_nat, pi₁_pair,
    rmInstrP_nat, listint_eq_zero, ← List.head?_drop]
  cases (unlist n).drop pc <;> simp [optRMInstr, listint, oddPart_pow_mul]

section Model

open LadderProg (iterateM iterateM_head iterateM_fixed)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A register-language list cell with a fixed head and a model-valued tail. -/
def consM (h : ℕ) (tail : V) : V := ((2 ^ h : ℕ) : V) * (2 * tail + 1)

theorem consM_pos (h : ℕ) (tail : V) : 0 < consM h tail :=
  mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) (lt_of_lt_of_le one_pos le_add_self)

private theorem consM_succ (h : ℕ) (tail : V) :
    consM (h + 1) tail = 2 * consM h tail := by
  simp only [consM, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem consM_zero (tail : V) : consM 0 tail = 2 * tail + 1 := by simp [consM]

theorem oddPayload_div (tail : V) : (2 * tail + 1) / 2 = tail :=
  Arithmetic.div_mul_add' _ _ (by norm_num)

private theorem oddPayload_mod (tail : V) : (2 * tail + 1) % 2 = 1 := by
  rw [mul_comm (2 : V), Arithmetic.mod_mul_add_of_lt _ _ (by norm_num : (1 : V) < 2)]

private theorem oddIter_fixed_head (h : ℕ) (j fuel tail : V) (hf : (h : V) ≤ fuel) :
    iterateM oddStepP fuel (pair j (consM h tail)) = pair (j + (h : V)) (2 * tail + 1) := by
  induction h generalizing j fuel with
  | zero =>
    rw [consM_zero, Nat.cast_zero, add_zero]
    apply iterateM_fixed
    simp [oddStepP, oddPayload_mod, ne_of_gt (lt_of_lt_of_le one_pos le_add_self)]
  | succ h ih =>
    have hf' : (h : V) + 1 ≤ fuel := by simpa only [Nat.cast_succ] using hf
    obtain ⟨f, he⟩ := le_iff_exists_add.mp hf'
    have hCount : fuel = ((h : V) + f) + 1 := by rw [he]; ring
    have hstep : oddStepP.eval ![pair j (consM (h + 1) tail)] = pair (j + 1) (consM h tail) := by
      have hn := (consM_pos h tail).ne'
      simp [oddStepP, hn, consM_succ, Arithmetic.div_mul_right,
        show (0 : V) < 2 by norm_num]
    rw [hCount, iterateM_head, hstep, ih _ _ le_self_add, Nat.cast_succ]
    ring_nf

/-- A fixed head is decoded correctly even when the tail is nonstandard. -/
theorem oddPartP_consM (h : ℕ) (tail : V) :
    oddPartP.eval ![consM h tail] = pair (h : V) (2 * tail + 1) := by
  have hh : (h : V) ≤ consM h tail := by
    calc
      (h : V) ≤ ((2 ^ h : ℕ) : V) := Nat.cast_le.mpr h.lt_two_pow_self.le
      _ = ((2 ^ h : ℕ) : V) * 1 := (mul_one _).symm
      _ ≤ consM h tail := mul_le_mul_of_nonneg_left le_add_self zero_le
  change iterateM oddStepP (consM h tail) (pair 0 (consM h tail)) = _
  rw [oddIter_fixed_head h 0 _ tail hh, zero_add]

private theorem rmTailP_consM (h : ℕ) (tail : V) : rmTailP.eval ![consM h tail] = tail := by
  simp [rmTailP, oddPartP_consM, oddPayload_div]

theorem rmDropP_consM (n h : ℕ) (tail : V) :
    rmDropP.eval ![(n : V) + 1, consM h tail] = rmDropP.eval ![(n : V), tail] := by
  change iterateM rmTailP ((n : V) + 1) (consM h tail) = iterateM rmTailP (n : V) tail
  rw [iterateM_head, rmTailP_consM]

end Model

private def registerValueP : Fn 2 :=
  let cfg : Fn 2 := .var 1
  ifEq₂ (.var 0) (.fst (.snd cfg)) (.snd (.snd cfg))
    (.call₂ nthP (.var 0) (.fst cfg))

/-- Write into a register vector, extending it with zero registers when necessary. Inputs are
the vector, index, and value. -/
def writeRegP : Fn 3 :=
  let len : Fn 3 := .call₁ lenLP (.var 0)
  let size : Fn 3 := .add (.var 1) .one
  .call₂ (tabulateP registerValueP) (.ite (ltP len size) size len)
    (.pr (.var 0) (.pr (.var 1) (.var 2)))

theorem writeRegP_nat (m : List ℕ) (i v : ℕ) :
    writeRegP.eval ![encL m, i, v] = encL (writeReg m i v) := by
  let s := m ++ List.replicate (i + 1 - m.length) 0
  have hlen : s.length = max m.length (i + 1) := by simp [s]; omega
  have eh : (if (if m.length < i + 1 then 1 else 0 : ℕ) = 0 then m.length else i + 1) =
      s.length := by
    rw [hlen]
    by_cases h : m.length < i + 1
    · simp [h, Nat.max_eq_right h.le]
    · simp [h, Nat.max_eq_left (Nat.le_of_not_gt h)]
  simp only [writeRegP, Fn.eval_call₂, Fn.eval_ite, eval_ltP_nat, Fn.eval_call₁, Fn.eval_pr,
    Fn.eval_add, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, lenLP_nat, eh, tabulateP_nat, registerValueP, eval_ifEq₂_nat,
    Fn.eval_fst, Fn.eval_snd, pi₁_pair, pi₂_pair, nthP_getD, writeReg]
  change encL _ = encL (s.set i v)
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hs : j < s.length := by simpa using hj'
    simp only [List.getElem_map, List.getElem_range, List.getElem_set]
    by_cases h : j = i
    · simp [h]
    · have hi : i ≠ j := Ne.symm h
      simp only [h, hi, ↓reduceIte]
      by_cases hm : j < m.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
        simp [s, List.getElem_append_left, hm]
      · rw [List.getD_eq_default _ _ (by omega : m.length ≤ j)]
        simp [s, List.getElem_append_right (by omega : m.length ≤ j)]

end CDEBot.Arith.RegisterProg
