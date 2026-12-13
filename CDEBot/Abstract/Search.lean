import CDEBot.Abstract.Checker
import CDEBot.Abstract.Ladder
import CDEBot.Abstract.Returns
import Mathlib.Data.List.Find

/-!
# The bounded search and the ladder map

Basic facts about `search` and `ladderMap` (Definitions 1.1 and 1.3).

* `search_spec`, `search_mem`: the word found by a search decodes to its target and is one of the
  searched words.
* `search_of_mem`: a searched word that decodes to the target makes the search succeed.
* `ladderMap_accepts`: a nondefault action of the ladder map is a return label of the opponent
  and comes with a successful search for its joint target.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Interpreter
  CDEBot.Claims

variable {I : Installation} {m : List Bytes}

theorem search_spec {x : Frame} {k : ℕ} {H : Formula} {w : Bytes}
    (h : search I x k H = some w) : I.decode x w = some H := by
  unfold search at h
  simpa using List.find?_some h

theorem search_mem {x : Frame} {k : ℕ} {H : Formula} {w : Bytes}
    (h : search I x k H = some w) : w ∈ searchWords k :=
  List.mem_of_find?_eq_some h

theorem search_of_mem {x : Frame} {k : ℕ} {H : Formula} {w : Bytes} (hw : w ∈ searchWords k)
    (h : I.decode x w = some H) : (search I x k H).isSome := by
  unfold search
  rw [← searchWords]
  cases hf : (searchWords k).find? fun w => I.decode x w = some H with
  | none => exact absurd (List.find?_eq_none.1 hf w hw) (by simpa using h)
  | some _ => rfl

theorem not_mem_dropLast_dflt (hm : Installed.menugood m = true) : dflt m ∉ m.dropLast := by
  have hne := Installed.ne_nil_of_menugood hm
  have hnd := Installed.nodup_of_menugood hm
  rw [dflt, List.getLast?_eq_some_getLast hne, Option.getD_some]
  intro h
  rw [← List.dropLast_append_getLast hne] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl

/-- A nondefault action of the ladder map at `x` comes with an accepted scan for its joint query
and lies in `Ret(t)`. -/
theorem ladderMap_accepts (hm : Installed.menugood m = true) {k : ℕ} {x : Frame} {a : Bytes}
    (ha : a ∈ m.dropLast) (h : ladderMap I m k x = a) :
    a ∈ ret m x.2 ∧ ∃ w, search I x k (queryJ I.ret x (Installed.aid a)) = some w := by
  rw [ladderMap_eq] at h
  cases hf : List.find? (fun a => decide (a ∈ ret m x.2) &&
      (search I x k (queryJ I.ret x (Installed.aid a))).isSome) m.dropLast with
  | none =>
    rw [hf, Option.getD_none] at h
    exact absurd (h ▸ ha) (not_mem_dropLast_dflt hm)
  | some b =>
    rw [hf, Option.getD_some] at h
    subst h
    have hb := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hb
    exact hb

end CDEBot.Abstract
