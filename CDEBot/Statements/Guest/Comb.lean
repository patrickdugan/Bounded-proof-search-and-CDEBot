import CDEBot.Statements.Guest.Canonical
import Mathlib.Data.List.Nodup

/-!
# The fallback combs of Section 8 (M3)

Fix `i < r`. For a bit string `u`, the fallback comb `T_u` is defined by: `T_ε` is a leaf
returning `a_r`; `T_{bv}` is a guard node whose positive arm returns `a_r` and whose negative arm
is `T_v`. The query labels `a_i` and `a_r` encode the bits `0` and `1`. The comb prepends the
standard root, which tests for `a_i` and returns `a_i` on success. It is printed with the canonical
printer and one fixed identifier.

## Main results

* `spineBits_combTail`: the labelled false spine recovers `u`.
* `parseText_combText`: the canonical parser reads back the comb from its text (an instance of
  (18)).
* `combText_injective`: **pairwise distinctness of comb texts**: distinct bit strings give distinct
  texts, at every budget.
* `nodup_combTexts`: the `2^m` combs of length `m` have `2^m` distinct texts.
-/

namespace CDEBot.Guest

variable {X : Type}

/-- The fallback comb `T_u` at budget `k`: bit `0` asks `a_i`, bit `1` asks `a_r`, every positive
arm and the last leaf return `a_r`. -/
def combTail (k : ℕ) (ai ar : X) : List Bool → Tree X X
  | [] => .leaf ar
  | bit :: u => .node k (if bit then ar else ai) (.leaf ar) (combTail k ai ar u)

/-- The comb: the root asks `a_i` and returns `a_i` on success, and falls back to `T_u`. -/
def comb (k : ℕ) (ai ar : X) (u : List Bool) : Tree X X :=
  .node k ai (.leaf ai) (combTail k ai ar u)

/-- The bits read from the guard labels along the false spine. -/
def spineBits [DecidableEq X] (ar : X) : Tree X X → List Bool
  | .leaf _ => []
  | .node _ b _ V => decide (b = ar) :: spineBits ar V

theorem spineBits_combTail [DecidableEq X] {k : ℕ} {ai ar : X} (h : ai ≠ ar) (u : List Bool) :
    spineBits ar (combTail k ai ar u) = u := by
  induction u with
  | nil => rfl
  | cons bit u ih => cases bit <;> simp [combTail, spineBits, h, ih]

theorem combTail_injective {k : ℕ} {ai ar : X} (h : ai ≠ ar) :
    Function.Injective (combTail k ai ar) := by
  classical
  intro u v huv
  rw [← spineBits_combTail h u, ← spineBits_combTail h v, huv]

theorem comb_injective {k : ℕ} {ai ar : X} (h : ai ≠ ar) : Function.Injective (comb k ai ar) := by
  intro u v huv
  simp only [comb, Tree.node.injEq, true_and] at huv
  exact combTail_injective h huv

theorem leaves_combTail (k : ℕ) (ai ar : X) (u : List Bool) :
    ∀ a ∈ (combTail k ai ar u).leaves, a = ar := by
  induction u with
  | nil => simp [combTail, Tree.leaves]
  | cons bit u ih =>
    intro a ha
    simp only [combTail, Tree.leaves, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · rfl
    · exact ih a ha

theorem guards_combTail (k : ℕ) (ai ar : X) (u : List Bool) :
    ∀ b ∈ (combTail k ai ar u).guards, b = ai ∨ b = ar := by
  induction u with
  | nil => simp [combTail, Tree.guards]
  | cons bit u ih =>
    intro b hb
    simp only [combTail, Tree.guards, List.mem_cons, List.nil_append] at hb
    rcases hb with rfl | hb
    · cases bit <;> simp
    · exact ih b hb

/-- All bit strings of length `m`, in lexicographic order with `false` first. -/
def bitStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (bitStrings m).map (false :: ·) ++ (bitStrings m).map (true :: ·)

theorem length_bitStrings (m : ℕ) : (bitStrings m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bitStrings, ih, Nat.pow_succ]; omega

theorem mem_bitStrings {m : ℕ} {u : List Bool} : u ∈ bitStrings m ↔ u.length = m := by
  induction m generalizing u with
  | zero => simp [bitStrings, List.length_eq_zero_iff]
  | succ m ih =>
    cases u with
    | nil => simp [bitStrings]
    | cons bit u => cases bit <;> simp [bitStrings, ih]

theorem nodup_bitStrings (m : ℕ) : (bitStrings m).Nodup := by
  induction m with
  | zero => simp [bitStrings]
  | succ m ih =>
    rw [bitStrings, List.nodup_append]
    refine ⟨List.Nodup.map List.cons_injective ih, List.Nodup.map List.cons_injective ih, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    simp

namespace Canonical

open Bytes

/-- The text of the comb for the bit string `u` at budget `k`, with identifier `p`, root label
`a_i` and fallback `a_r` (`tree_source(k, "Comb", root)` in Appendix G). -/
def combText (p : Bytes) (k : ℕ) (ai ar : Bytes) (u : List Bool) : Bytes := print p (comb k ai ar u)

theorem printed_comb {p : Bytes} {m : List Bytes} {ai ar : Bytes} (hp : validid p m = true)
    (hm : ∀ a ∈ m, ident a = true) (hai : ai ∈ m) (har : ar ∈ m) (k : ℕ) (u : List Bool) :
    Printed p m (comb k ai ar u) := by
  refine ⟨hp, hm, ?_, ?_⟩
  · intro a ha
    simp only [comb, Tree.leaves, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · exact hai
    · rw [leaves_combTail k ai ar u a ha]; exact har
  · intro b hb
    simp only [comb, Tree.guards, List.mem_cons, List.nil_append] at hb
    have hmem : b ∈ m := by
      rcases hb with rfl | hb
      · exact hai
      · rcases guards_combTail k ai ar u b hb with rfl | rfl
        · exact hai
        · exact har
    exact ⟨hmem, hm b hmem⟩

/-- The canonical parser reads back the identifier and the comb from its text. -/
theorem parseText_combText {p : Bytes} {m : List Bytes} {ai ar : Bytes} (hp : validid p m = true)
    (hm : ∀ a ∈ m, ident a = true) (hai : ai ∈ m) (har : ar ∈ m) (k : ℕ) (u : List Bool) :
    parseText m (combText p k ai ar u) = some (p, comb k ai ar u) :=
  parseText_print (printed_comb hp hm hai har k u)

/-- **Pairwise distinctness of comb texts.** For distinct labels `a_i ≠ a_r` of the menu and a valid
identifier, distinct bit strings (of any lengths) give distinct comb texts, at every budget. -/
theorem combText_injective {p : Bytes} {m : List Bytes} {ai ar : Bytes} (hp : validid p m = true)
    (hm : ∀ a ∈ m, ident a = true) (hai : ai ∈ m) (har : ar ∈ m) (hne : ai ≠ ar) (k : ℕ) :
    Function.Injective (combText p k ai ar) := by
  intro u v huv
  exact comb_injective hne
    (print_injective (printed_comb hp hm hai har k u) (printed_comb hp hm hai har k v) huv)

/-- On an installed menu with `1 ≤ i < r`, the combs for `a_i` and the default `a_r` have pairwise
distinct texts. -/
theorem combText_injective_of_menugood {p : Bytes} {m : List Bytes}
    (hm : Installed.menugood m = true) (hp : validid p m = true) {i : ℕ} (hi : 1 ≤ i)
    (hr : i < m.length) (k : ℕ) :
    Function.Injective
      (combText p k (m[i - 1]'(by omega)) (m.getLast (Installed.ne_nil_of_menugood hm))) := by
  refine combText_injective hp (fun a ha => Installed.ident_of_menugood hm ha) (List.getElem_mem _)
    (List.getLast_mem _) ?_ k
  rw [List.getLast_eq_getElem]
  intro h
  have := (List.Nodup.getElem_inj_iff (Installed.nodup_of_menugood hm)).1 h
  omega

/-- The `2^m` combs of length `m` have `2^m` pairwise distinct texts. -/
theorem nodup_combTexts {p : Bytes} {m : List Bytes} {ai ar : Bytes} (hp : validid p m = true)
    (hm : ∀ a ∈ m, ident a = true) (hai : ai ∈ m) (har : ar ∈ m) (hne : ai ≠ ar) (k n : ℕ) :
    ((bitStrings n).map (combText p k ai ar)).Nodup ∧
      ((bitStrings n).map (combText p k ai ar)).length = 2 ^ n :=
  ⟨List.Nodup.map (combText_injective hp hm hai har hne k) (nodup_bitStrings n), by
    simp [length_bitStrings]⟩

end Canonical

end CDEBot.Guest
