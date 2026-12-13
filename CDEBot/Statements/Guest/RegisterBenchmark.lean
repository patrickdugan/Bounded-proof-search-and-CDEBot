import CDEBot.Statements.Guest.RegisterMachine
import Mathlib.Tactic.Ring

/-!
# Budget data in a register program

The executable prefix uses positive instruction codes. A zero head marks the remainder of the
list code as the budget, including when that remainder is zero.
-/

namespace CDEBot.Guest.RegisterBenchmark

open Bytes

/-- The three benchmark response policies, in the installed `C, D, E` menu. -/
inductive Benchmark where
  | dupoc
  | eupod
  | cupod
  deriving DecidableEq, Repr

def Benchmark.success : Benchmark → ℕ
  | .dupoc => 1
  | .eupod | .cupod => 2

def Benchmark.fallback : Benchmark → ℕ
  | .dupoc => 2
  | .eupod => 3
  | .cupod => 1

/-- The program number with a fixed instruction prefix and a budget as its data suffix. -/
def programNumber : List RMInstr → ℕ → ℕ
  | [], k => 2 * k + 1
  | i :: is, k => 2 ^ i.code * (2 * programNumber is k + 1)

def source (program : List RMInstr) (k : ℕ) : Bytes :=
  b!"RM:" ++ decimal (programNumber program k)

@[simp] theorem rmProgram_source (program : List RMInstr) (k : ℕ) :
    rmProgram (source program k) = some (programNumber program k) := by
  simp only [source, rmProgram, stripPrefix_append, readCanonical_decimal]

theorem instr_code_pos (i : RMInstr) : 0 < i.code := by
  cases i <;> simp [RMInstr.code, RMInstr.toList, listint]

/-- The number of low bits contributed by the fixed prefix, including the zero marker. -/
def prefixBits : List RMInstr → ℕ
  | [] => 1
  | i :: is => i.code + 1 + prefixBits is

theorem programNumber_affine (program : List RMInstr) (k : ℕ) :
    programNumber program k = 2 ^ prefixBits program * k + programNumber program 0 := by
  induction program with
  | nil => simp [programNumber, prefixBits]
  | cons i is ih =>
    simp only [programNumber, prefixBits, Nat.pow_add, Nat.pow_one]
    rw [ih]
    ring

theorem programNumber_zero_lt (program : List RMInstr) :
    programNumber program 0 < 2 ^ prefixBits program := by
  induction program with
  | nil => decide
  | cons i is ih =>
    simp only [programNumber, prefixBits, Nat.pow_add, Nat.pow_one]
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

end CDEBot.Guest.RegisterBenchmark
