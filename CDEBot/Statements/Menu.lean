import CDEBot.Statements.Bytes

/-!
# Ordered menus (Definition 3.4)

An ordered menu is a list `m = (a_1, …, a_r)` of distinct actions; the default is `a_r`. The order
has mathematical content: it fixes the priorities and the default. Definition 3.4 takes `r ≥ 2`;
the test `menugood` asks only that the list be nonempty.

The installed menus use byte-string labels: the benchmark labels `C, D, E, F` (an initial segment,
in any order) or the tokens `act_j`. Each label has an immutable identifier `aid`, independent of
the order: `C, D, E, F` are `1, 2, 3, 4` and `act_j` is `j`. A menu is coded by the sentinel code
of its labels, each followed by a line feed, and decoded by `getmenu`.

## Main results

* `aid_injOn`, `aid_mem_Icc`: on a good menu the identifiers are distinct and lie in `1, …, r`, so
  they are a bijection onto `1, …, r` that does not depend on the order of the menu.
* `ident_of_menugood`: every label of a good menu is an ASCII identifier, as the printers need.
-/

namespace CDEBot

namespace Installed

open Bytes

/-- The benchmark labels, in their identifier order. -/
def bench : List Bytes := [b!"C", b!"D", b!"E", b!"F"]

/-- The number `j` of a token `act_j` with `j` a positive canonical decimal, and `0` otherwise. -/
def numbertag (a : Bytes) : ℕ :=
  match stripPrefix b!"act_" a with
  | some w =>
    match readDecimal w with
    | some n => if n ≠ 0 ∧ decimal n = w then n else 0
    | none => 0
  | none => 0

/-- The installed menus: distinct labels, at least one, which are
either an initial segment of `C, D, E, F` in some order or tokens `act_j` with `1 ≤ j ≤ r`. -/
def menugood (m : List Bytes) : Bool :=
  decide (m ≠ [] ∧ m.Nodup ∧
    ((m.length ≤ 4 ∧ ∀ a ∈ m, a ∈ bench.take m.length) ∨
      ∀ a ∈ m, 0 < numbertag a ∧ numbertag a ≤ m.length))

/-- The immutable identifier of a label. -/
def aid (a : Bytes) : ℕ :=
  if a = b!"C" then 1 else if a = b!"D" then 2 else if a = b!"E" then 3 else if a = b!"F" then 4
  else numbertag a

/-- Decode a menu code, failing unless it codes a good menu. -/
def getmenu (n : ℕ) : Option (List Bytes) :=
  match decodeWord n with
  | none => none
  | some w =>
    let a := splitOn newline w
    if a.getLast? = some [] ∧ menugood a.dropLast then some a.dropLast else none

theorem numbertag_spec {a : Bytes} (h : numbertag a ≠ 0) :
    a = b!"act_" ++ decimal (numbertag a) := by
  unfold numbertag at h ⊢
  split at h
  · rename_i w hw
    split at h
    · rename_i n _
      split at h
      · rename_i hn
        simp only [hn, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [eq_of_stripPrefix hw]
      · exact absurd rfl h
    · exact absurd rfl h
  · exact absurd rfl h

theorem ident_act (n : ℕ) : ident (b!"act_" ++ decimal n) = true := by
  have hd : (decimal n).all isIdentChar = true :=
    List.all_eq_true.2 fun c hc => by simp [isIdentChar, isDigit_of_mem_decimal hc]
  simp only [List.cons_append, List.nil_append, ident, List.all_cons, hd, Bool.and_true]
  decide

theorem numbertag_bench : ∀ a ∈ bench, numbertag a = 0 := by decide

theorem aid_bench : ∀ a ∈ bench, ∀ a' ∈ bench, aid a = aid a' → a = a' := by decide

theorem ident_bench : ∀ a ∈ bench, ident a = true := by decide

theorem aid_bench_take : ∀ n, n ≤ 4 → ∀ a ∈ bench.take n, 1 ≤ aid a ∧ aid a ≤ n := by decide

theorem aid_of_not_bench {a : Bytes} (h : a ∉ bench) : aid a = numbertag a := by
  simp only [bench, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [aid, h.1, h.2.1, h.2.2.1, h.2.2.2]

section Good

variable {m : List Bytes} (hm : menugood m = true)
include hm

theorem ne_nil_of_menugood : m ≠ [] := by
  simp only [menugood, decide_eq_true_eq] at hm; exact hm.1

theorem nodup_of_menugood : m.Nodup := by
  simp only [menugood, decide_eq_true_eq] at hm; exact hm.2.1

theorem ident_of_menugood {a : Bytes} (ha : a ∈ m) : ident a = true := by
  simp only [menugood, decide_eq_true_eq] at hm
  rcases hm.2.2 with ⟨_, hb⟩ | hn
  · exact ident_bench a (List.mem_of_mem_take (hb a ha))
  · have h := hn a ha
    rw [numbertag_spec (by omega : numbertag a ≠ 0)]
    exact ident_act _

theorem aid_mem_Icc {a : Bytes} (ha : a ∈ m) : 1 ≤ aid a ∧ aid a ≤ m.length := by
  simp only [menugood, decide_eq_true_eq] at hm
  rcases hm.2.2 with ⟨hl, hb⟩ | hn
  · exact aid_bench_take m.length ‹_› a (hb a ha)
  · have h := hn a ha
    have hnb : a ∉ bench := fun hb => by simp [numbertag_bench a hb] at h
    rw [aid_of_not_bench hnb]
    omega

theorem aid_injOn {a a' : Bytes} (ha : a ∈ m) (ha' : a' ∈ m) (h : aid a = aid a') : a = a' := by
  simp only [menugood, decide_eq_true_eq] at hm
  rcases hm.2.2 with ⟨_, hb⟩ | hn
  · exact aid_bench a (List.mem_of_mem_take (hb a ha)) a' (List.mem_of_mem_take (hb a' ha')) h
  · have h1 := hn a ha
    have h2 := hn a' ha'
    have hnb : ∀ x, 0 < numbertag x → x ∉ bench := fun x hx hb => by
      simp [numbertag_bench x hb] at hx
    rw [aid_of_not_bench (hnb a h1.1), aid_of_not_bench (hnb a' h2.1)] at h
    rw [numbertag_spec (by omega : numbertag a ≠ 0), numbertag_spec (by omega : numbertag a' ≠ 0),
      h]

end Good

end Installed

end CDEBot
