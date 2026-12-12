import CDEBot.Arith.WordModel
import CDEBot.Arith.Wire

/-!
# Numerals inside a model (M20b)

The codes of numerals and the search `numer`, in an arbitrary model of `IΣ₁`:

* `isWord_numcodeM`: the code `num(n)` of the numeral `n̄` is a word;
* `le_wlen_numcodeM`, `wlen_numcodeM_le`: it has between `6‖n‖ + 1` and `7‖n‖ + 1` bytes, with
  `‖n‖` the binary length of `n`;
* `lt_numcodeM`: it bounds `n`;
* `numerM_spec`, `le_numerM`: `numer(a)` is `0`, or one more than a `j ≤ a` with `num(j) = a`,
  and then at least one more than every such `j`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC (IsWord wlen wcat pow256 isWord_cast isWord_wcat wlen_wcat)

namespace InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance numcodeM_defined : 𝚺ᴬ₁-Function₁ (numcodeM : V → V) via numcodeP.graph :=
  Fn.defined₁ numcodeP fun _ ↦ rfl

instance numcodeM_definable : 𝚺ᴬ₁-Function₁ (numcodeM : V → V) :=
  numcodeM_defined.to_definable

/-- The digit word of a bit: one or two bytes. -/
theorem digit_word (b : Prop) [Decidable b] :
    IsWord (if b then ((wordnum [49] : ℕ) : V) else ((wordnum [50, 49] : ℕ) : V)) ∧
      1 ≤ wlen (if b then ((wordnum [49] : ℕ) : V) else ((wordnum [50, 49] : ℕ) : V)) ∧
      wlen (if b then ((wordnum [49] : ℕ) : V) else ((wordnum [50, 49] : ℕ) : V)) ≤ 2 := by
  split_ifs
  · obtain ⟨h1, h2⟩ := isWord_cast (V := V) [49]
    refine ⟨h1, ?_, ?_⟩ <;> rw [h2] <;> simp
  · obtain ⟨h1, h2⟩ := isWord_cast (V := V) [50, 49]
    refine ⟨h1, ?_, ?_⟩ <;> rw [h2] <;> simp [one_add_one_eq_two]

/-- Horner's rule on the top `s` bits gives a word of `6s + 1` to `7s + 1` bytes. -/
theorem numGM_word (n : V) : ∀ s, IsWord (numGM s n) ∧ 6 * s + 1 ≤ wlen (numGM s n) ∧
    wlen (numGM s n) ≤ 7 * s + 1 := by
  intro s
  induction s using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    obtain ⟨h1, h2⟩ := isWord_cast (V := V) [49]
    rw [numGM_zero]
    refine ⟨h1, ?_, ?_⟩ <;> rw [h2] <;> simp
  case succ s ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨w1, w2⟩ := isWord_cast (V := V) [51, 52, 50, 50, 49]
    obtain ⟨d1, d2, d3⟩ := digit_word (V := V) (n / Exp.exp (‖n‖ - 1 - s) % 2 = 0)
    have hA := isWord_wcat w1 ih1
    rw [numGM_succ, wlen_wcat hA d1, wlen_wcat w1 ih1, w2]
    refine ⟨isWord_wcat hA d1, ?_, ?_⟩
    · have : ((([51, 52, 50, 50, 49] : Bytes).length : ℕ) : V) = 5 := by simp
      rw [this]
      calc 6 * (s + 1) + 1 = 5 + (6 * s + 1) + 1 := by ring
        _ ≤ _ := add_le_add (add_le_add_right ih2 _) d2
    · have : ((([51, 52, 50, 50, 49] : Bytes).length : ℕ) : V) = 5 := by simp
      rw [this]
      calc _ ≤ 5 + (7 * s + 1) + 2 := add_le_add (add_le_add_right ih3 _) d3
        _ = 7 * (s + 1) + 1 := by ring

/-- **The code of a numeral is a word.** -/
theorem isWord_numcodeM (n : V) : IsWord (numcodeM n) := by
  rw [numcodeM_eq]; exact (numGM_word n _).1

/-- The code of `n̄` has at least `6‖n‖ + 1` bytes. -/
theorem le_wlen_numcodeM (n : V) : 6 * ‖n‖ + 1 ≤ wlen (numcodeM n) := by
  rw [numcodeM_eq]; exact (numGM_word n _).2.1

/-- **The length of a numeral**: the code of `n̄` has at most `7‖n‖ + 1` bytes. -/
theorem wlen_numcodeM_le (n : V) : wlen (numcodeM n) ≤ 7 * ‖n‖ + 1 := by
  rw [numcodeM_eq]; exact (numGM_word n _).2.2

/-- **The code of a numeral bounds the numeral.** -/
theorem lt_numcodeM (n : V) : n < numcodeM n := by
  have h1 : n < Exp.exp ‖n‖ := lt_exp_len_self (exponential_exp _)
  have h2 : ‖n‖ ≤ 8 * wlen (numcodeM n) :=
    calc ‖n‖ ≤ 6 * ‖n‖ + 1 := le_trans (le_mul_of_one_le_left zero_le (by norm_num)) le_self_add
      _ ≤ wlen (numcodeM n) := le_wlen_numcodeM n
      _ ≤ 8 * wlen (numcodeM n) := le_mul_of_one_le_left zero_le (by norm_num)
  calc n < Exp.exp ‖n‖ := h1
    _ ≤ pow256 (wlen (numcodeM n)) := exp_monotone_le.mpr h2
    _ ≤ numcodeM n := (isWord_numcodeM n).bounds.1

end InstProg

namespace WireProg

open InstProg (numcodeM numcodeM_defined numcodeM_definable lt_numcodeM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The search for a numeral: one more than the last `j < m` with `num(j) = a`, else `0`. -/
noncomputable def numerGM (m a : V) : V := numerG.eval ![m, a]

/-- **`numer(a)`**, in a model. -/
noncomputable def numerM (a : V) : V := numerP.eval ![a]

instance numerGM_defined : 𝚺ᴬ₁-Function₂ (numerGM : V → V → V) via numerG.graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance numerGM_definable : 𝚺ᴬ₁-Function₂ (numerGM : V → V → V) :=
  numerGM_defined.to_definable

@[simp] theorem numerGM_zero (a : V) : numerGM 0 a = 0 := by simp [numerGM, numerG]

theorem numerGM_succ (m a : V) :
    numerGM (m + 1) a = if numcodeM m = a then m + 1 else numerGM m a := by
  by_cases h : numcodeM m = a
  · simp only [numcodeM] at h; simp [numerGM, numerG, numcodeM, h]
  · simp only [numcodeM] at h; simp [numerGM, numerG, numcodeM, h]

theorem numerM_eq (a : V) : numerM a = numerGM (a + 1) a := by
  simp [numerM, numerP, numerGM]

/-- What the search finds below `m`. -/
theorem numerGM_spec (a : V) : ∀ m, (numerGM m a = 0 ∧ ∀ j < m, numcodeM j ≠ a) ∨
    (∃ j < m, numerGM m a = j + 1 ∧ numcodeM j = a ∧ ∀ i < m, numcodeM i = a → i ≤ j) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction
  · definability
  case zero => left; simp
  case succ m ih =>
    rw [numerGM_succ]
    by_cases hm : numcodeM m = a
    · right
      refine ⟨m, lt_add_one m, by rw [ite_eq_left hm], hm, fun i hi _ => lt_succ_iff_le.mp hi⟩
    · rw [ite_eq_right hm]
      rcases ih with ⟨h0, hn⟩ | ⟨j, hj, h1, h2, h3⟩
      · left
        refine ⟨h0, fun j hj => ?_⟩
        rcases lt_succ_iff_le.mp hj |>.lt_or_eq with h | rfl
        · exact hn j h
        · exact hm
      · right
        refine ⟨j, lt_trans hj (lt_add_one m), h1, h2, fun i hi hia => ?_⟩
        rcases lt_succ_iff_le.mp hi |>.lt_or_eq with h | rfl
        · exact h3 i h hia
        · exact absurd hia hm

/-- **`numer` finds a numeral**: `numer(a)` is `0` or one more than some `j` with
`num(j) = a`. -/
theorem numerM_spec {a : V} (h : numerM a ≠ 0) : numcodeM (numerM a - 1) = a := by
  rw [numerM_eq] at h ⊢
  rcases numerGM_spec a (a + 1) with ⟨h0, _⟩ | ⟨j, _, h1, h2, _⟩
  · exact absurd h0 h
  · rw [h1, add_tsub_cancel_right]; exact h2

/-- **`numer` finds the largest numeral**: if `num(k) = a` then `numer(a) > k`. -/
theorem le_numerM {a k : V} (hk : numcodeM k = a) : k + 1 ≤ numerM a := by
  have hka : k < a + 1 := lt_succ_iff_le.mpr (hk ▸ le_of_lt (lt_numcodeM k))
  rw [numerM_eq]
  rcases numerGM_spec a (a + 1) with ⟨_, hn⟩ | ⟨j, _, h1, _, h3⟩
  · exact absurd hk (hn k hka)
  · rw [h1]; exact add_le_add_left (h3 k hka hk) 1

end WireProg

end CDEBot.Arith
