import CDEBot.Statements.Surface.Term

/-!
# The naming fold `Q` (1) (M3)

Write a byte string uniquely as its alternating maximal runs of ASCII digits and nondigits,
`s = c_1 ⋯ c_m`. With `ν` decimal evaluation, `δ` canonical decimal printing and `[c]` the sentinel
code, the name of `s` is the left fold

* `q(c) = digits₁₀(ν(c)‾)` if `c` is a digit run with `δ(ν(c)) = c`, and `q(c) = [c]‾` otherwise;
* `Q_0 = [ε]‾`, `Q_j = cat(Q_{j-1}, q(c_j))`, `Q(s) = Q_m`

(`name` in `definitions.py`). Here `n‾` is the binary Horner numeral `num n`.

## Main results

* `flatten_runs`: the runs of `s` concatenate to `s`.
* `evalWord_name`: the name of `s` evaluates to the sentinel code of `s`, which is the invariant
  `val(Q_j) = [c_1 ⋯ c_j]` of Proposition *Literal retraction and specialization*.
* `name_injective`, `unname_name`: `Q` is injective on literal byte strings and has a computable
  inverse on its image.
-/

namespace CDEBot.Surface

open Bytes Term

/-- The maximal runs of digits and of nondigits. -/
def runs : Bytes → List Bytes
  | [] => []
  | c :: w =>
    ((c :: w).takeWhile (fun x => isDigit x == isDigit c)) ::
      runs ((c :: w).drop ((c :: w).takeWhile (fun x => isDigit x == isDigit c)).length)
termination_by w => w.length
decreasing_by
  simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
    List.drop_succ_cons, List.length_drop]
  omega

theorem flatten_runs (s : Bytes) : (runs s).flatten = s := by
  match s with
  | [] => simp [runs]
  | c :: w =>
    rw [runs, List.flatten_cons, flatten_runs]
    have := List.take_append_drop
      ((c :: w).takeWhile (fun x => isDigit x == isDigit c)).length (c :: w)
    rwa [take_length_takeWhile] at this
termination_by s.length
decreasing_by
  simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
    List.drop_succ_cons, List.length_drop]
  omega

/-- The term `q(c)` of a run: decimal printing of its value for a canonical digit run, otherwise
the numeral of its sentinel code. -/
def chunk (c : Bytes) : Term :=
  match readCanonical c with
  | some n => dec (num n)
  | none => num (wordnum c)

/-- **The naming fold** `Q(s)` of (1). -/
def name (s : Bytes) : Term := (runs s).foldl (fun t c => cat t (chunk c)) (num 1)

theorem evalWord_chunk (c : Bytes) : (chunk c).evalWord = some (wordnum c) := by
  unfold chunk
  split
  · rename_i n hn
    simp [evalWord, decimal_of_readCanonical hn]
  · simp

theorem evalWord_foldl (cs : List Bytes) {t : Term} {v : Bytes}
    (ht : t.evalWord = some (wordnum v)) :
    (cs.foldl (fun t c => cat t (chunk c)) t).evalWord = some (wordnum (v ++ cs.flatten)) := by
  induction cs generalizing t v with
  | nil => simpa using ht
  | cons c cs ih =>
    rw [List.foldl_cons, ih (evalWord_cat_wordnum ht (evalWord_chunk c)), List.flatten_cons,
      List.append_assoc]

/-- **Literal retraction.** The name of `s` evaluates to the sentinel code of `s`. -/
theorem evalWord_name (s : Bytes) : (name s).evalWord = some (wordnum s) := by
  have h1 : (num 1).evalWord = some (wordnum []) := by simp [wordnum]
  rw [name, evalWord_foldl _ h1, List.nil_append, flatten_runs]

/-- `Q` is injective on literal byte strings. -/
theorem name_injective : Function.Injective name := fun s s' h => by
  have := evalWord_name s
  rw [h, evalWord_name s'] at this
  exact wordnum_injective (Option.some.inj this).symm

/-- The partial inverse of `Q`: evaluate, decode the byte string, and accept exactly when its name
is the given term. -/
def unname (t : Term) : Option Bytes :=
  match t.evalWord with
  | none => none
  | some n =>
    match decodeWord n with
    | none => none
    | some s => if name s = t then some s else none

@[simp] theorem unname_name (s : Bytes) : unname (name s) = some s := by
  simp [unname, evalWord_name]

theorem name_of_unname {t : Term} {s : Bytes} (h : unname t = some s) : name s = t := by
  unfold unname at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; assumption
      · simp at h

end CDEBot.Surface
