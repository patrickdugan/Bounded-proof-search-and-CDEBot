import CDEBot.Statements.Bytes
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Shortlex
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submitted words and their shortlex enumeration (M2)

Each enabled search enumerates its supply of words in shortlex order (Definition 1). The proof of
*Action adequacy at the installed name* (Section 5) fixes the enumeration used by the scan (6):
with an ordered alphabet of size `b`, put `S_m = ∑_{d=1}^m b^d`, let `N = S_k` if `k > 0` and
`N = 1` if `k = 0`; for `j < N` the word `w_j` is `ε` at `k = 0`, and otherwise `j - S_{m-1}`
printed in exactly `m` base-`b` digits for the unique `m` with `S_{m-1} ≤ j < S_m`. Section 8
writes `N_b(k) = ∑_{j=1}^k b^j` for the number of candidate words at a positive budget.

Words are lists of letters `Fin b`, ordered by their index. The concrete alphabet has the 100
characters of Python's `string.printable`, in that order (`alphabet`).

## Main results

* `unrank_eq_some_iff`: `w_j` is the unique searched word of rank `j`.
* `rankEquiv`: the searched words at budget `k` are in bijection with `Fin N`.
* `card_nonemptyWord`: there are `N_b(k)` nonempty words of length at most `k`; with the empty word,
  `card_word` gives `|W_k| = 1 + N_b(k)` for the set `W_k` of Section 3.
* `shortlex_iff_rank_lt`: the rank is an order isomorphism from shortlex order on nonempty words.
* `rankword`: the enumeration over the concrete alphabet, as `rankword` in `definitions.py`.

## The zero-budget convention

A search at `k > 0` enumerates the nonempty words of length at most `k`; at `k = 0` it tests the
empty word alone (Section 1.2). `SearchWord b k` is this set.
-/

namespace CDEBot.Words

open Finset

/-- `N_b(k) = ∑_{j=1}^k b^j`, the number of nonempty words of length at most `k` (Section 8). It is
also `S_k` of the scan (6). -/
def wordCount (b k : ℕ) : ℕ := ∑ j ∈ Icc 1 k, b ^ j

/-- `N` of the scan (6): the number of words tried at budget `k`. -/
def searchSize (b k : ℕ) : ℕ := if k = 0 then 1 else wordCount b k

/-- `span b m n = b^m + b^(m+1) + ⋯ + b^(m+n-1)`. -/
def span (b m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b ^ m + span b (m + 1) n

theorem span_succ (b m n : ℕ) : span b m (n + 1) = span b m n + b ^ (m + n) := by
  induction n generalizing m with
  | zero => simp [span]
  | succ n ih =>
    rw [span, ih (m + 1), span]
    rw [show m + 1 + n = m + (n + 1) by omega]
    omega

theorem span_mono (b m : ℕ) {n n' : ℕ} (h : n ≤ n') : span b m n ≤ span b m n' := by
  induction h with
  | refl => rfl
  | step _ ih => rw [span_succ]; omega

theorem wordCount_eq_span (b k : ℕ) : wordCount b k = span b 1 k := by
  induction k with
  | zero => simp [wordCount, span]
  | succ k ih =>
    rw [wordCount, sum_Icc_succ_top (by omega), ← wordCount, ih, span_succ]
    rw [show 1 + k = k + 1 by omega]

theorem wordCount_zero (b : ℕ) : wordCount b 0 = 0 := by simp [wordCount]

theorem wordCount_succ (b k : ℕ) : wordCount b (k + 1) = wordCount b k + b ^ (k + 1) := by
  rw [wordCount_eq_span, wordCount_eq_span, span_succ, show 1 + k = k + 1 by omega]

/-! ## Fixed-width digit strings -/

/-- The value of a digit string, most significant digit first. -/
def value (b : ℕ) (w : List (Fin b)) : ℕ := w.foldl (fun n d => b * n + d.val) 0

/-- The shortlex rank of a nonempty word: the number of shorter nonempty words plus its value. -/
def rank (b : ℕ) (w : List (Fin b)) : ℕ := wordCount b (w.length - 1) + value b w

/-- `n` printed in exactly `m` base-`b` digits, most significant first. -/
def fixedDigits (b : ℕ) [NeZero b] : ℕ → ℕ → List (Fin b)
  | 0, _ => []
  | m + 1, n => fixedDigits b m (n / b) ++ [⟨n % b, Nat.mod_lt _ (NeZero.pos b)⟩]

variable {b : ℕ}

theorem foldl_value (w : List (Fin b)) (a : ℕ) :
    w.foldl (fun n d => b * n + d.val) a = a * b ^ w.length + value b w := by
  induction w generalizing a with
  | nil => simp [value]
  | cons d w ih =>
    simp only [List.foldl_cons, value, List.length_cons]
    rw [ih, ih (b * 0 + d.val), pow_succ]
    ring

theorem value_append_singleton (w : List (Fin b)) (d : Fin b) :
    value b (w ++ [d]) = b * value b w + d.val := by
  simp [value, List.foldl_append]

theorem value_cons (d : Fin b) (w : List (Fin b)) :
    value b (d :: w) = d.val * b ^ w.length + value b w := by
  simp only [value, List.foldl_cons]
  rw [foldl_value]
  simp [value]

theorem value_lt (w : List (Fin b)) : value b w < b ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [value]
  | append_singleton w d ih =>
    rw [value_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have := d.isLt
    nlinarith

@[simp] theorem length_fixedDigits [NeZero b] (m n : ℕ) : (fixedDigits b m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [fixedDigits, ih]

theorem value_fixedDigits [NeZero b] {m n : ℕ} (h : n < b ^ m) :
    value b (fixedDigits b m n) = n := by
  induction m generalizing n with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at h; simp [h, fixedDigits, value]
  | succ m ih =>
    have hb := NeZero.pos b
    have hdiv : n / b < b ^ m := by
      rw [Nat.div_lt_iff_lt_mul hb]; rw [pow_succ] at h; exact h
    rw [fixedDigits, value_append_singleton, ih hdiv]
    exact Nat.div_add_mod n b

theorem fixedDigits_value [NeZero b] (w : List (Fin b)) :
    fixedDigits b w.length (value b w) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w d ih =>
    have hb := NeZero.pos b
    have hd := d.isLt
    rw [List.length_append, List.length_singleton, fixedDigits, value_append_singleton]
    have hdiv : (b * value b w + d.val) / b = value b w := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd, zero_add]
    have hmod : (b * value b w + d.val) % b = d.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    rw [hdiv, ih]
    congr

theorem fixedDigits_injective [NeZero b] {m n n' : ℕ} (hn : n < b ^ m) (hn' : n' < b ^ m)
    (h : fixedDigits b m n = fixedDigits b m n') : n = n' := by
  rw [← value_fixedDigits hn, ← value_fixedDigits hn', h]

/-! ## Rank inversion -/

/-- Find the length class of rank `j`, trying lengths `m, m+1, …` for at most `fuel` steps. This
is the loop of `rankword` in `definitions.py`. -/
def locate (b : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, m, j => if j < b ^ m then some (m, j) else locate b fuel (m + 1) (j - b ^ m)

theorem locate_span {fuel m n v : ℕ} (hn : n < fuel) (hv : v < b ^ (m + n)) :
    locate b fuel m (span b m n + v) = some (m + n, v) := by
  induction fuel generalizing m n with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero => simp_all [locate, span]
    | succ n =>
      have hlt : ¬ span b m (n + 1) + v < b ^ m := by simp only [span]; omega
      simp only [locate, hlt, ↓reduceIte]
      have : span b m (n + 1) + v - b ^ m = span b (m + 1) n + v := by simp [span]; omega
      rw [this, ih (by omega) (by rwa [show m + 1 + n = m + (n + 1) by omega])]
      congr 2
      omega

theorem locate_sound {fuel m j m' r : ℕ} (h : locate b fuel m j = some (m', r)) :
    ∃ n < fuel, m' = m + n ∧ r < b ^ m' ∧ j = span b m n + r := by
  induction fuel generalizing m j with
  | zero => simp [locate] at h
  | succ fuel ih =>
    rw [locate] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by omega, by simp, by assumption, by simp [span]⟩
    · obtain ⟨n, hn, rfl, hr, hj⟩ := ih h
      refine ⟨n + 1, by omega, by omega, hr, ?_⟩
      simp only [span]
      omega

theorem locate_isSome {fuel m j : ℕ} (h : j < span b m fuel) : (locate b fuel m j).isSome := by
  induction fuel generalizing m j with
  | zero => simp [span] at h
  | succ fuel ih =>
    rw [locate]
    split
    · rfl
    · exact ih (by simp only [span] at h; omega)

/-- The searched word at rank `j` when the budget is positive. -/
def unrankPos (b : ℕ) [NeZero b] (k j : ℕ) : Option (List (Fin b)) :=
  (locate b k 1 j).map fun p => fixedDigits b p.1 p.2

/-- `w_j` of the scan (6) at budget `k`: the empty word at `k = 0` (rank `0` only), otherwise the
nonempty word of shortlex rank `j` among the words of length at most `k`. Ranks `j ≥ N` give
`none`. -/
def unrank (b : ℕ) [NeZero b] (k j : ℕ) : Option (List (Fin b)) :=
  if k = 0 then (if j = 0 then some [] else none) else unrankPos b k j

variable [NeZero b]

theorem unrankPos_eq_some_iff {k j : ℕ} {w : List (Fin b)} :
    unrankPos b k j = some w ↔ (0 < w.length ∧ w.length ≤ k) ∧ rank b w = j := by
  constructor
  · intro h
    simp only [unrankPos, Option.map_eq_some_iff] at h
    obtain ⟨⟨m, r⟩, hl, rfl⟩ := h
    obtain ⟨n, hn, rfl, hr, rfl⟩ := locate_sound hl
    refine ⟨⟨by simp, by simp; omega⟩, ?_⟩
    simp only [rank, length_fixedDigits, value_fixedDigits hr, wordCount_eq_span,
      show 1 + n - 1 = n by omega]
  · rintro ⟨⟨h0, hk⟩, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := ⟨w.length - 1, by omega⟩
    have hv : value b w < b ^ (1 + n) := by rw [show 1 + n = w.length by omega]; exact value_lt w
    simp only [unrankPos, rank, wordCount_eq_span, hn, Nat.add_sub_cancel]
    rw [locate_span (by omega) hv, Option.map_some, show 1 + n = w.length by omega,
      fixedDigits_value]

omit [NeZero b] in
theorem rank_lt_wordCount {k : ℕ} {w : List (Fin b)} (h0 : 0 < w.length) (hk : w.length ≤ k) :
    rank b w < wordCount b k := by
  obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := ⟨w.length - 1, by omega⟩
  have hv := value_lt w
  rw [rank, hn, Nat.add_sub_cancel, wordCount_eq_span, wordCount_eq_span]
  have := span_mono b 1 (show n + 1 ≤ k by omega)
  rw [span_succ, show 1 + n = n + 1 by omega] at this
  rw [hn] at hv
  omega

theorem unrankPos_isSome {k j : ℕ} (h : j < wordCount b k) : (unrankPos b k j).isSome := by
  rw [wordCount_eq_span] at h
  simp [unrankPos, locate_isSome h]

/-- **The rank-to-word bijection.** `w_j` is the unique searched word of rank `j` (rank `0` for
the empty word at budget zero). -/
theorem unrank_eq_some_iff {k j : ℕ} {w : List (Fin b)} :
    unrank b k j = some w ↔
      if k = 0 then w = [] ∧ j = 0 else (0 < w.length ∧ w.length ≤ k) ∧ rank b w = j := by
  unfold unrank
  split
  · split <;> simp_all [eq_comm]
  · exact unrankPos_eq_some_iff

/-- Every rank below `N` names a word; no rank from `N` on does. -/
theorem unrank_isSome_iff {k j : ℕ} : (unrank b k j).isSome ↔ j < searchSize b k := by
  unfold unrank searchSize
  split
  · split <;> simp_all
  · constructor
    · intro h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨⟨h0, hk⟩, rfl⟩ := unrankPos_eq_some_iff.1 hw
      exact rank_lt_wordCount h0 hk
    · exact unrankPos_isSome

/-! ## The bijection and the counts -/

/-- The words a search at budget `k` tries: the empty word at `k = 0`, otherwise the nonempty
words of length at most `k`. -/
def SearchWord (b k : ℕ) : Type :=
  {w : List (Fin b) // if k = 0 then w = [] else 0 < w.length ∧ w.length ≤ k}

/-- The rank of a searched word. -/
def searchRank {k : ℕ} (w : SearchWord b k) : ℕ := if k = 0 then 0 else rank b w.1

omit [NeZero b] in
theorem searchRank_lt {k : ℕ} (w : SearchWord b k) : searchRank w < searchSize b k := by
  obtain ⟨w, hw⟩ := w
  unfold searchRank searchSize
  split
  · simp
  · simp only [‹¬ k = 0›, ↓reduceIte] at hw; exact rank_lt_wordCount hw.1 hw.2

theorem unrank_searchRank {k : ℕ} (w : SearchWord b k) : unrank b k (searchRank w) = some w.1 := by
  obtain ⟨w, hw⟩ := w
  rw [unrank_eq_some_iff]
  unfold searchRank
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte] at hw ⊢; exact ⟨hw, trivial⟩
  · simp only [hk, ↓reduceIte] at hw ⊢; exact ⟨hw, trivial⟩

theorem unrank_get_spec {k : ℕ} (j : Fin (searchSize b k)) :
    if k = 0 then (unrank b k j).get (unrank_isSome_iff.2 j.2) = [] ∧ j.val = 0
    else (0 < ((unrank b k j).get (unrank_isSome_iff.2 j.2)).length ∧
        ((unrank b k j).get (unrank_isSome_iff.2 j.2)).length ≤ k) ∧
      rank b ((unrank b k j).get (unrank_isSome_iff.2 j.2)) = j :=
  unrank_eq_some_iff.1 (Option.some_get _).symm

/-- **The rank-to-word bijection** between the searched words at budget `k` and `Fin N`. -/
def rankEquiv (b k : ℕ) [NeZero b] : SearchWord b k ≃ Fin (searchSize b k) where
  toFun w := ⟨searchRank w, searchRank_lt w⟩
  invFun j :=
    ⟨(unrank b k j).get (unrank_isSome_iff.2 j.2), by
      have h := unrank_get_spec j
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte] at h ⊢; exact h.1
      · simp only [hk, ↓reduceIte] at h ⊢; exact h.1⟩
  left_inv w := by
    apply Subtype.ext
    apply Option.some_injective
    rw [Option.some_get]
    exact unrank_searchRank w
  right_inv j := by
    apply Fin.ext
    have h := unrank_get_spec j
    simp only [searchRank]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte] at h ⊢; exact h.2.symm
    · simp only [hk, ↓reduceIte] at h ⊢; exact h.2

instance (k : ℕ) : Fintype (SearchWord b k) := Fintype.ofEquiv _ (rankEquiv b k).symm

theorem card_searchWord (k : ℕ) : Fintype.card (SearchWord b k) = searchSize b k := by
  rw [Fintype.card_congr (rankEquiv b k), Fintype.card_fin]

/-- Nonempty words of length at most `k`. -/
def NonemptyWord (b k : ℕ) : Type := {w : List (Fin b) // 0 < w.length ∧ w.length ≤ k}

/-- The shortlex rank as a bijection from nonempty words of length at most `k` onto
`Fin (N_b(k))`. -/
def nonemptyRankEquiv (b k : ℕ) [NeZero b] : NonemptyWord b k ≃ Fin (wordCount b k) where
  toFun w := ⟨rank b w.1, rank_lt_wordCount w.2.1 w.2.2⟩
  invFun j :=
    ⟨(unrankPos b k j).get (unrankPos_isSome j.2),
      (unrankPos_eq_some_iff.1 (Option.some_get (unrankPos_isSome j.2)).symm).1⟩
  left_inv w := by
    apply Subtype.ext
    have : unrankPos b k (rank b w.1) = some w.1 := unrankPos_eq_some_iff.2 ⟨w.2, rfl⟩
    simp [this]
  right_inv j := by
    apply Fin.ext
    exact (unrankPos_eq_some_iff.1 (Option.some_get (unrankPos_isSome j.2)).symm).2

instance (k : ℕ) : Fintype (NonemptyWord b k) := Fintype.ofEquiv _ (nonemptyRankEquiv b k).symm

/-- **`N_b(k)` counts the candidate words.** There are `N_b(k) = ∑_{j=1}^k b^j` nonempty words of
length at most `k`. -/
theorem card_nonemptyWord (k : ℕ) : Fintype.card (NonemptyWord b k) = wordCount b k := by
  rw [Fintype.card_congr (nonemptyRankEquiv b k), Fintype.card_fin]

/-- `W_k = {w ∈ Σ* : |w| ≤ k}`, the finite wire of submitted words at grade `k` (Section 3). -/
def Word (b k : ℕ) : Type := {w : List (Fin b) // w.length ≤ k}

/-- A word of length at most `k` is empty or a nonempty word of length at most `k`. -/
def wordEquivOption (b k : ℕ) : Word b k ≃ Option (NonemptyWord b k) where
  toFun w := if h : w.1 = [] then none else some ⟨w.1, List.length_pos_iff.2 h, w.2⟩
  invFun o := match o with
    | none => ⟨[], by simp⟩
    | some w => ⟨w.1, w.2.2⟩
  left_inv w := by
    obtain ⟨w, hw⟩ := w
    apply Subtype.ext
    by_cases h : w = []
    · simp [h]
    · simp [h]
  right_inv o := by
    rcases o with _ | ⟨w, h0, hk⟩
    · simp
    · simp [List.length_pos_iff.1 h0]

instance (k : ℕ) : Fintype (Word b k) := Fintype.ofEquiv _ (wordEquivOption b k).symm

/-- `|W_k| = 1 + N_b(k)`: the empty word and the `N_b(k)` candidates. -/
theorem card_word (k : ℕ) : Fintype.card (Word b k) = wordCount b k + 1 := by
  rw [Fintype.card_congr (wordEquivOption b k), Fintype.card_option, card_nonemptyWord]

/-! ## Shortlex order -/

section Shortlex

omit [NeZero b] in
theorem value_lt_value_of_lex {v w : List (Fin b)} (hl : v.length = w.length)
    (h : List.Lex (· < ·) v w) : value b v < value b w := by
  induction h with
  | nil => simp at hl
  | @cons a v w h ih =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [value_cons, value_cons, hl]
    have := ih hl
    omega
  | @rel a v c w h =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [value_cons, value_cons, hl]
    have hv := value_lt v
    rw [hl] at hv
    have : (a.val + 1) * b ^ w.length ≤ c.val * b ^ w.length :=
      Nat.mul_le_mul_right _ (by simpa using h)
    have := value_lt w
    nlinarith

omit [NeZero b] in
theorem lex_trichotomy {v w : List (Fin b)} (hl : v.length = w.length) :
    v = w ∨ List.Lex (· < ·) v w ∨ List.Lex (· < ·) w v := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => simp at hl
    | cons c w =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rcases lt_trichotomy a c with h | rfl | h
      · exact Or.inr (Or.inl (List.Lex.rel h))
      · rcases ih hl with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.Lex.cons h))
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel h))

omit [NeZero b] in
theorem rank_lt_rank_of_length_lt {v w : List (Fin b)} (hv : v ≠ []) (h : v.length < w.length) :
    rank b v < rank b w := by
  have h0 : 0 < v.length := List.length_pos_iff.2 hv
  have := rank_lt_wordCount (b := b) h0 (show v.length ≤ w.length - 1 by omega)
  simp only [rank] at this ⊢
  omega

omit [NeZero b] in
/-- **The rank is the shortlex order.** On nonempty words, `v` precedes `w` in shortlex order
(shorter first, then lexicographic in the alphabet order) exactly when its rank is smaller. -/
theorem shortlex_iff_rank_lt {v w : List (Fin b)} (hv : v ≠ []) (hw : w ≠ []) :
    List.Shortlex (· < ·) v w ↔ rank b v < rank b w := by
  rw [List.shortlex_def]
  constructor
  · rintro (h | ⟨hl, h⟩)
    · exact rank_lt_rank_of_length_lt hv h
    · simp only [rank, hl]
      have := value_lt_value_of_lex hl h
      omega
  · intro h
    rcases lt_trichotomy v.length w.length with hl | hl | hl
    · exact Or.inl hl
    · refine Or.inr ⟨hl, ?_⟩
      rcases lex_trichotomy hl with rfl | h' | h'
      · omega
      · exact h'
      · have := value_lt_value_of_lex hl.symm h'
        simp only [rank, hl] at h
        omega
    · have := rank_lt_rank_of_length_lt hw hl
      omega

end Shortlex

/-! ## The concrete alphabet -/

/-- The 100 characters of Python's `string.printable`, in that order: digits, lowercase and
uppercase letters, punctuation, then space, tab, line feed, carriage return, vertical tab and form
feed (`rankword` in `definitions.py`). -/
def alphabet : Bytes :=
  b!"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ\
    !\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~ \t\n\r\x0b\x0c"

theorem alphabet_length : alphabet.length = 100 := by decide

theorem alphabet_nodup : alphabet.Nodup := by decide

/-- The byte of a letter. -/
def letter (i : Fin 100) : UInt8 := alphabet[i.val]'(by rw [alphabet_length]; exact i.isLt)

theorem letter_injective : Function.Injective letter := by
  intro i j h
  have := (List.Nodup.getElem_inj_iff alphabet_nodup).1 h
  exact Fin.ext this

/-- The bytes of a word. -/
def toBytes (w : List (Fin 100)) : Bytes := w.map letter

theorem toBytes_injective : Function.Injective toBytes :=
  List.map_injective_iff.2 letter_injective

/-- The searched word at rank `j` and budget `k`, as bytes (`rankword` in `definitions.py`). -/
def rankword (k j : ℕ) : Option Bytes := (unrank 100 k j).map toBytes

end CDEBot.Words
