import CDEBot.Statements.Interpreter.Step

/-!
# Bounded search, the ladder map, and installation specifications

The scan at budget `k` tests the closed target `H` on the words `w_0, w_1, …` of shortlex rank
`j < N` and stops at the first acceptance. The ladder map `D_k` runs the stages
`h = 1, …, r - 1` in order: stage `h` is skipped when `a_h ∉ Ret(t)`, commits to `a_h` when the
scan for `J_{a_h}(x)` succeeds, and otherwise passes the frame on; a surviving frame returns the
default `a_r`. `Abstract.actionAdequacy` identifies `D_k` with the return at the ladder's own print.

The installation specifications are stated as predicates on candidate formulas, in their
standard-model reading. The PA counterparts are in `Arith/Verifier.lean` and `Arith/Return.lean`.

* `VerifierSpec` states `V(w, F) ↔ C(⌜V⌝, w, F) = 1`;
* `ReturnSpec` states `R(s, t, a) ↔ ∃z Tr_D(⌜R⌝, s, t, z, a)`, for the installation whose return
  formula is `R` itself.
-/

namespace CDEBot.Interpreter

open Bytes Surface Guest

/-- **The scan** `Search^D_k(x, H)`: the first word of rank `j < N` whose decoded end at `x`
is `H`, or `none` on exhaustion. -/
def search (I : Installation) (x : Frame) (k : ℕ) (H : Formula) : Option Bytes :=
  ((List.range (Words.searchSize 100 k)).filterMap (Words.rankword k)).find?
    fun w => I.decode x w = some H

/-- **The ladder map** `D_k` at the menu `m`: the first `a_h`, `h < r`, with `a_h ∈ Ret(t)`
and a successful scan for `J_{a_h}(x)`; otherwise the default `a_r`. -/
def ladderMap (I : Installation) (m : List Bytes) (k : ℕ) (x : Frame) : Bytes :=
  match m.dropLast.find? (fun a =>
      decide (a ∈ ret m x.2) && (search I x k (queryJ I.ret x (Installed.aid a))).isSome) with
  | some a => a
  | none => m.getLast?.getD []

/-- An assignment of the free slots `0, 1, …` from a list (later slots read `0`). -/
def env (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

/-- The standard-model verifier equation. The formula `V` has at most two free
slots, and `V(w, F)` holds exactly when `C(⌜V⌝, w, F) = 1`. -/
def VerifierSpec (pad : Bool) (gs : List Formula) (V : Formula) : Prop :=
  V.scope ≤ 2 ∧ ∀ w f : ℕ, V.Holds (env [w, f]) ↔ checkC pad gs (wordnum V.encode) w f = true

/-- The standard-model return equation. The formula `R` of `I` has at most three
free slots, and `R(s, t, a)` holds exactly when the interpreter of `I` (whose goals are built
from `R` itself) returns the action identifier `a` at the frame coded by `s, t`. -/
def ReturnSpec (I : Installation) (m : List Bytes) : Prop :=
  I.ret.scope ≤ 3 ∧ ∀ s t a : ℕ, I.ret.Holds (env [s, t, a]) ↔
    ∃ sb tb, decodeWord s = some sb ∧ decodeWord t = some tb ∧ Returns I m (sb, tb) a

end CDEBot.Interpreter
