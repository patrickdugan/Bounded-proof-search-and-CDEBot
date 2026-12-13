import CDEBot.Abstract.Search
import CDEBot.Abstract.Names
import CDEBot.Abstract.Trees
import Mathlib.Data.Nat.Size

/-!
# Size bounds for instances, numerals and searched words

The bounds on sizes that the length estimates use:

* `encode_many_ge`: a substitution instance is at least as long as the argument of an occurring
  free slot, so a target is at least as long as each source name it contains;
* `two_pow_le_num_encode`: the numeral of a value `v ≥ 2 ^ e` has an encoding of at least
  `6 e + 7` bytes;
* `sq_lt_two_pow` and `two_pow_ell_le`: `L ^ 2 < 2 ^ (L - 1)` for `L ≥ 7`, and
  `2 ^ (ℓ(k) - 1) ≤ k` with `1 ≤ ℓ(k)` for `k > 0`, the numeric facts behind inequality (3);
* `length_le_of_mem_searchWords`: a word searched at budget `k` has length at most `k`.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

/-! ## The size of a substitution instance -/

section Size

variable {args : List Term} {j : ℕ} {u : Term}

theorem encode_bind_ge (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u) (n : ℕ)
    (π : ℕ → Term) : ∀ t : Term, t.anyVar (fun q => q == j + n) = true →
      u.encode.length ≤ (t.bind (Formula.manyVar args n) π).encode.length
  | .var i, h => by
    simp only [Term.anyVar, beq_iff_eq] at h
    subst h
    have e : Formula.manyVar args n (j + n) = u := by simp [Formula.manyVar, hj, hu]
    simp [Term.bind, e]
  | .zero, h | .param _, h => by simp [Term.anyVar] at h
  | .succ a, h | .dec a, h | .len a, h | .d a, h | .beta a, h => by
    simp only [Term.anyVar] at h
    have := encode_bind_ge hu hj n π a h
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    omega
  | .add a b, h | .mul a b, h | .cat a b, h | .quot a b, h | .inst a b, h => by
    simp only [Term.anyVar, Bool.or_eq_true] at h
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    rcases h with h | h
    · have := encode_bind_ge hu hj n π a h
      omega
    · have := encode_bind_ge hu hj n π b h
      omega
  | .good a b c e, h => by
    simp only [Term.anyVar, Bool.or_eq_true] at h
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    rcases h with ((h | h) | h) | h
    · have := encode_bind_ge hu hj n π a h
      omega
    · have := encode_bind_ge hu hj n π b h
      omega
    · have := encode_bind_ge hu hj n π c h
      omega
    · have := encode_bind_ge hu hj n π e h
      omega

theorem encode_fbind_ge (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u)
    (πt : ℕ → ℕ → Term) (πf : ℕ → ℕ → Formula) : ∀ (f : Formula) (n : ℕ),
      f.anyVar (fun n q => q == j + n) n = true →
        u.encode.length ≤ (f.bind (Formula.manyVar args) πt πf n).encode.length
  | .eq a b, n, h | .lt a b, n, h => by
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    rcases h with h | h
    · have := encode_bind_ge hu hj n (πt n) a h
      omega
    · have := encode_bind_ge hu hj n (πt n) b h
      omega
  | .falsum, _, h | .param _, _, h => by simp [Formula.anyVar] at h
  | .imp p q, n, h | .and p q, n, h | .or p q, n, h => by
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    rcases h with h | h
    · have := encode_fbind_ge hu hj πt πf p n h
      omega
    · have := encode_fbind_ge hu hj πt πf q n h
      omega
  | .all p, n, h | .ex p, n, h => by
    simp only [Formula.anyVar] at h
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    have := encode_fbind_ge hu hj πt πf p (n + 1) h
    omega

/-- A substitution instance is at least as long as the argument of an occurring free slot. -/
theorem encode_many_ge (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u) {f : Formula}
    (hf : f.frees j = true) : u.encode.length ≤ (f.many args).encode.length :=
  encode_fbind_ge hu hj _ _ f 0 hf

end Size

/-! ## The size of a numeral -/

theorem two_pow_le_num_encode : ∀ (e v : ℕ), 2 ^ e ≤ v → 6 * e + 7 ≤ (Term.num v).encode.length
  | 0, v, h => by
    have hv : v ≠ 0 := by omega
    have := List.length_pos_iff.2 (encode_ne_nil_term (Term.num (v / 2)))
    rw [Term.num]
    simp only [hv, ↓reduceIte, Term.encode, Term.two, List.length_append, List.length_cons,
      List.length_nil]
    split <;> simp [Term.encode] <;> omega
  | e + 1, v, h => by
    have hv : v ≠ 0 := by have := Nat.one_le_two_pow (n := e + 1); omega
    have h2 : 2 ^ e ≤ v / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [pow_succ] at h
      exact h
    have := two_pow_le_num_encode e (v / 2) h2
    rw [Term.num]
    simp only [hv, ↓reduceIte, Term.encode, Term.two, List.length_append, List.length_cons,
      List.length_nil]
    split <;> simp [Term.encode] <;> omega

/-! ## Numerics -/

theorem sq_lt_two_pow : ∀ L, 7 ≤ L → L ^ 2 < 2 ^ (L - 1) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have e : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := by
      rw [show L + 1 - 1 = L - 1 + 1 by omega, pow_succ]
      ring
    rw [e]
    nlinarith

theorem two_pow_ell_le {k : ℕ} (hk : 0 < k) : 2 ^ (ell k - 1) ≤ k ∧ 1 ≤ ell k := by
  have hs : 0 < Nat.size k := Nat.size_pos.2 hk
  have he : ell k = Nat.size k := by unfold ell; omega
  rw [he]
  exact ⟨Nat.lt_size.1 (by omega), hs⟩

/-! ## Words of the scan -/

theorem length_le_of_mem_searchWords {k : ℕ} {w : Bytes} (h : w ∈ searchWords k) :
    w.length ≤ k := by
  simp only [searchWords, List.mem_filterMap, List.mem_range] at h
  obtain ⟨j, -, hj⟩ := h
  simp only [Words.rankword, Option.map_eq_some_iff] at hj
  obtain ⟨v, hv, rfl⟩ := hj
  rw [Words.unrank_eq_some_iff] at hv
  simp only [Words.toBytes, List.length_map]
  split at hv
  · rw [hv.1]
    simp
  · exact hv.1.2

end CDEBot.Abstract
