import CDEBot.Lob.Syntax
import CDEBot.Meta.Headline

/-!
# The length calculus (M13)

The external parts of Appendix B.2:

* `numeralBounds`: `ℓ(k) ≤ |k̄| ≤ 7 (1 + ℓ(k))` for the binary Horner printer;
* `lengthRecursion`: a printer expression prints at most `λ · (1, ℓ(k), |w|)` bytes (17);
* `thresholds`: `a + b ℓ(k) ≤ ⌊k/h⌋` for `k ≥ T_h(a, b)`;
* `formulaPrinter_eval`: the template printer prints the encoding of `F(k̄)`, and it has no
  hole.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

/-! ## Hexadecimal fields and numerals -/

@[simp] theorem Cost.add_a (c c' : Cost) : (c + c').a = c.a + c'.a := rfl
@[simp] theorem Cost.add_d (c c' : Cost) : (c + c').d = c.d + c'.d := rfl
@[simp] theorem Cost.add_m (c c' : Cost) : (c + c').m = c.m + c'.m := rfl

@[simp] theorem length_xfield (b : Bytes) : (xfield b).length = 2 * b.length + 1 := by
  induction b with
  | nil => simp [xfield]
  | cons c b ih =>
    simp only [xfield, List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem num_encode_succ {k : ℕ} (hk : k ≠ 0) :
    (Term.num k).encode.length + 0 =
      (Term.num (k / 2)).encode.length + (if k % 2 = 1 then 7 else 6) := by
  rw [Term.num]
  simp only [hk, ↓reduceIte]
  split <;> simp [Term.encode, Term.two]

theorem num_encode_le : ∀ (L k : ℕ), k < 2 ^ L → (Term.num k).encode.length ≤ 7 * L + 1 := by
  intro L
  induction L with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [Term.num, Term.encode]
  | succ L ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [Term.num, Term.encode]
    · have h := num_encode_succ (k := k) (by omega)
      have := ih (k / 2) (by rw [pow_succ] at hk; omega)
      split at h <;> omega

theorem lt_two_pow_ell (k : ℕ) : k < 2 ^ ell k :=
  lt_of_lt_of_le (Nat.lt_size_self k) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

theorem ell_le_num_encode (k : ℕ) : ell k ≤ (Term.num k).encode.length := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ell, Term.num, Term.encode]
  · have := two_pow_le_num_encode (ell k - 1) k (two_pow_ell_le hk).1
    omega

theorem num_encode_le_ell (k : ℕ) : (Term.num k).encode.length ≤ 7 * ell k + 1 :=
  num_encode_le (ell k) k (lt_two_pow_ell k)

/-- **The numeral bounds** `ℓ(k) ≤ |k̄| ≤ c_num (1 + ℓ(k))`. -/
@[headline] theorem numeralBounds : NumeralBounds := fun k =>
  ⟨ell_le_num_encode k, by have := num_encode_le_ell k; simp only [Printer.cnum]; omega⟩

/-! ## The length recursion -/

/-- **The length recursion (17).** -/
@[headline] theorem lengthRecursion : LengthRecursion := by
  intro U k w
  induction U with
  | str s => simp [Printer.eval, Printer.lam, Cost.bound]
  | numeral =>
    have := num_encode_le_ell k
    simp only [Printer.eval, Printer.lam, Cost.bound, Printer.cnum]
    nlinarith [le_max_left 1 (Nat.size k)]
  | hole => simp [Printer.eval, Printer.lam, Cost.bound]
  | cat U V ihU ihV =>
    simp only [Printer.eval, Printer.lam, Cost.bound, List.length_append, Cost.add_a,
      Cost.add_d, Cost.add_m] at ihU ihV ⊢
    nlinarith
  | hex U ih =>
    simp only [Printer.eval, Printer.lam, Cost.bound, length_xfield] at ih ⊢
    nlinarith

/-! ## The thresholds -/

theorem ell_sq_le {k : ℕ} (hk : 64 ≤ k) : ell k ^ 2 ≤ k := by
  have h1 := two_pow_ell_le (show 0 < k by omega)
  have h7 : 7 ≤ ell k := by
    by_contra h
    have := lt_two_pow_ell k
    have : 2 ^ ell k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := sq_lt_two_pow (ell k) h7
  omega

/-- **The thresholds `T_h(a, b)`** of Appendix B.2. -/
@[headline] theorem thresholds : Thresholds := by
  intro h a b k hh hT
  simp only [Scheme.thresh, max_le_iff] at hT
  obtain ⟨h64, h2a, h2b⟩ := hT
  have hl := ell_sq_le h64
  have hsq : (2 * h * b * ell k) ^ 2 ≤ k ^ 2 := by
    calc (2 * h * b * ell k) ^ 2 = (2 * h * b) ^ 2 * ell k ^ 2 := by ring
      _ ≤ k * k := Nat.mul_le_mul h2b hl
      _ = k ^ 2 := by ring
  have hb : 2 * h * b * ell k ≤ k := (Nat.pow_le_pow_iff_left (by norm_num)).1 hsq
  rw [Nat.le_div_iff_mul_le (by omega)]
  nlinarith

/-! ## The template printer -/

theorem termPrinter_eval (k : ℕ) (w : Bytes) (n : ℕ) : ∀ t : Term,
    (termPrinter n t).eval k w = (t.bind (Formula.substVar 0 (Term.num k) 1 n) .param).encode := by
  intro t
  induction t with
  | var i =>
    simp only [termPrinter, Term.bind, Formula.substVar]
    by_cases hin : i = n
    · subst hin; simp [Printer.eval]
    · by_cases hlt : i < n
      · simp [hin, hlt, Printer.eval]
      · have : n < i := by omega
        simp [hin, hlt, this, Printer.eval]
  | param j => rfl
  | zero => rfl
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    simp only [termPrinter, Printer.eval, Term.bind, Term.encode, ih]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu | inst t u iht ihu =>
    simp only [termPrinter, Printer.eval, Term.bind, Term.encode, iht, ihu]
  | good a b c e iha ihb ihc ihe =>
    simp only [termPrinter, Printer.eval, Term.bind, Term.encode, iha, ihb, ihc, ihe]

theorem formulaPrinter_eval' (k : ℕ) (w : Bytes) : ∀ (f : Formula) (n : ℕ),
    (formulaPrinter n f).eval k w =
      (f.bind (Formula.substVar 0 (Term.num k) 1) (fun _ j => .param j)
        (fun _ j => .param j) n).encode := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n; simp only [formulaPrinter, Printer.eval, Formula.bind, Formula.encode,
      termPrinter_eval]
  | falsum => intro n; rfl
  | param j => intro n; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n; simp only [formulaPrinter, Printer.eval, Formula.bind, Formula.encode, ihp, ihq]
  | all p ih | ex p ih =>
    intro n; simp only [formulaPrinter, Printer.eval, Formula.bind, Formula.encode, ih]

/-- **The template printer prints the instance**: `formulaPrinter 0 F` prints `F(k̄)`. -/
theorem formulaPrinter_eval (k : ℕ) (w : Bytes) (f : Formula) :
    (formulaPrinter 0 f).eval k w = (f.instantiate (Term.num k)).encode :=
  formulaPrinter_eval' k w f 0

theorem termPrinter_m (n : ℕ) : ∀ t : Term, (termPrinter n t).lam.m = 0 := by
  intro t
  induction t with
  | var i => simp only [termPrinter]; split <;> rfl
  | _ => simp_all [termPrinter, Printer.lam]

theorem formulaPrinter_m : ∀ (f : Formula) (n : ℕ), (formulaPrinter n f).lam.m = 0 := by
  intro f
  induction f <;> intro n <;>
    simp_all [formulaPrinter, Printer.lam, termPrinter_m]

end CDEBot.Lob
