import CDEBot.Statements.Bytes

/-!
# The opaque register-machine language (Appendix A, M3)

A text beginning with `RM:` followed by a canonical decimal natural encodes an instruction list.
Lists of naturals are coded with the empty list as `0` and a cons cell as `2^u (2v + 1)` for head
`u` and tail `v` (`listint` and `unlist` in `definitions.py`). An instruction is a list of one of
the shapes `[0, i, j]` (increment register `i`, jump to `j`), `[1, i, j, h]` (jump to `j` on zero,
otherwise decrement `i` and jump to `h`) and `[2, i]` (return the action at the position held in
register `i`).

The machine's transitions belong to the interpreter (M5). This file fixes the syntax.

## Main results

* `unlist_listint`, `listint_unlist`: the list code is a bijection between `List ℕ` and `ℕ`.
* `rmProgram_rmText`: the program of the text of a program is that program.
-/

namespace CDEBot.Guest

open Bytes

/-- The list code: `[] ↦ 0` and `u :: v ↦ 2^u (2 ⌜v⌝ + 1)`. -/
def listint : List ℕ → ℕ
  | [] => 0
  | u :: v => 2 ^ u * (2 * listint v + 1)

/-- The exponent of `2` in a positive number and its odd part. -/
def oddPart (n : ℕ) : ℕ × ℕ :=
  if h : n ≠ 0 ∧ n % 2 = 0 then ((oddPart (n / 2)).1 + 1, (oddPart (n / 2)).2) else (0, n)
termination_by n
decreasing_by omega

theorem oddPart_spec {n : ℕ} (hn : n ≠ 0) :
    n = 2 ^ (oddPart n).1 * (oddPart n).2 ∧ (oddPart n).2 % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n % 2 = 0
    · have e : oddPart n = ((oddPart (n / 2)).1 + 1, (oddPart (n / 2)).2) := by
        rw [oddPart]; simp only [ne_eq, hn, not_false_eq_true, h, and_self, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := ih (n / 2) (by omega) (by omega)
      rw [e]
      refine ⟨?_, h2⟩
      generalize oddPart (n / 2) = q at h1 h2
      have hn2 : n = 2 * (n / 2) := by omega
      rw [hn2, h1, Nat.pow_succ]
      ac_rfl
    · have e : oddPart n = (0, n) := by
        rw [oddPart]; simp only [ne_eq, hn, not_false_eq_true, h, and_false, ↓reduceDIte]
      rw [e]
      simp only [Nat.pow_zero, Nat.one_mul, true_and]
      omega

theorem oddPart_le {n : ℕ} : (oddPart n).2 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [oddPart]
  · obtain ⟨h1, _⟩ := oddPart_spec (Nat.pos_iff_ne_zero.1 hn)
    conv_rhs => rw [h1]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem oddPart_pow_mul {u v : ℕ} : oddPart (2 ^ u * (2 * v + 1)) = (u, 2 * v + 1) := by
  induction u with
  | zero => rw [oddPart]; simp
  | succ u ih =>
    have e : 2 ^ (u + 1) * (2 * v + 1) = 2 * (2 ^ u * (2 * v + 1)) := by rw [Nat.pow_succ]; ac_rfl
    have hne : 2 ^ (u + 1) * (2 * v + 1) ≠ 0 :=
      Nat.mul_ne_zero (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _)) (by omega)
    have hev : 2 ^ (u + 1) * (2 * v + 1) % 2 = 0 := by rw [e]; exact Nat.mul_mod_right 2 _
    have hdiv : 2 ^ (u + 1) * (2 * v + 1) / 2 = 2 ^ u * (2 * v + 1) := by
      rw [e, Nat.mul_div_cancel_left _ (by omega)]
    rw [oddPart]
    simp only [ne_eq, hne, not_false_eq_true, hev, and_self, ↓reduceDIte, hdiv, ih]

/-- Decode a list code (`unlist` in `definitions.py`). -/
def unlist (n : ℕ) : List ℕ :=
  if h : n = 0 then [] else (oddPart n).1 :: unlist ((oddPart n).2 / 2)
termination_by n
decreasing_by
  have := @oddPart_le n
  omega

@[simp] theorem unlist_listint (l : List ℕ) : unlist (listint l) = l := by
  induction l with
  | nil => simp [listint, unlist]
  | cons u v ih =>
    have hne : listint (u :: v) ≠ 0 :=
      Nat.mul_ne_zero (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _)) (by omega)
    rw [unlist]
    simp only [hne, ↓reduceDIte]
    simp only [listint, oddPart_pow_mul, List.cons.injEq, true_and]
    rw [show (2 * listint v + 1) / 2 = listint v by omega, ih]

@[simp] theorem listint_unlist (n : ℕ) : listint (unlist n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [unlist]
    split
    · simp [listint, *]
    · rename_i hn
      obtain ⟨h1, h2⟩ := oddPart_spec hn
      have hlt : (oddPart n).2 / 2 < n := by have := @oddPart_le n; omega
      rw [listint, ih _ hlt]
      conv_rhs => rw [h1]
      congr 1
      omega

theorem listint_injective : Function.Injective listint := fun a b h => by
  simpa using congrArg unlist h

/-- A register-machine instruction. -/
inductive RMInstr where
  /-- `[0, i, j]`: increment register `i` and jump to `j`. -/
  | inc (i j : ℕ)
  /-- `[1, i, j, h]`: jump to `j` if register `i` is zero, else decrement it and jump to `h`. -/
  | jz (i j h : ℕ)
  /-- `[2, i]`: return the menu action whose position is in register `i`. -/
  | ret (i : ℕ)
  deriving DecidableEq, Repr

/-- The list of an instruction. -/
def RMInstr.toList : RMInstr → List ℕ
  | inc i j => [0, i, j]
  | jz i j h => [1, i, j, h]
  | ret i => [2, i]

/-- Read an instruction from its list; other shapes are invalid. -/
def RMInstr.ofList : List ℕ → Option RMInstr
  | [0, i, j] => some (inc i j)
  | [1, i, j, h] => some (jz i j h)
  | [2, i] => some (ret i)
  | _ => none

@[simp] theorem RMInstr.ofList_toList (c : RMInstr) : RMInstr.ofList c.toList = some c := by
  cases c <;> rfl

/-- The code of an instruction. -/
def RMInstr.code (c : RMInstr) : ℕ := listint c.toList

/-- Decode an instruction from its code. -/
def RMInstr.decode (n : ℕ) : Option RMInstr := RMInstr.ofList (unlist n)

@[simp] theorem RMInstr.decode_code (c : RMInstr) : RMInstr.decode c.code = some c := by
  simp [RMInstr.decode, RMInstr.code]

/-- The program number of an `RM:` text: the canonical decimal after the prefix. Its instruction
codes are `unlist` of it. -/
def rmProgram (t : Bytes) : Option ℕ :=
  match stripPrefix b!"RM:" t with
  | some w => readCanonical w
  | none => none

/-- The text of a program given by its instruction codes. -/
def rmText (prog : List ℕ) : Bytes := b!"RM:" ++ decimal (listint prog)

theorem rmProgram_rmText (prog : List ℕ) : rmProgram (rmText prog) = some (listint prog) := by
  simp only [rmProgram, rmText, stripPrefix_append, readCanonical_decimal]

theorem eq_rmText_of_rmProgram {t : Bytes} {n : ℕ} (h : rmProgram t = some n) :
    t = rmText (unlist n) := by
  unfold rmProgram at h
  split at h
  · rename_i w hw
    rw [eq_of_stripPrefix hw, rmText, listint_unlist, decimal_of_readCanonical h]
  · simp at h

/-- The program `q_∞ = RM:0`: the empty instruction list, which loops at once. -/
theorem rmProgram_loop : rmProgram b!"RM:0" = some 0 := by
  have h : rmText [] = b!"RM:0" := by simp only [rmText, listint, decimal_zero]; rfl
  rw [← h, rmProgram_rmText]; rfl

end CDEBot.Guest
