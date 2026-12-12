import CDEBot.Arith.PrintModel
import CDEBot.Arith.WireModel
import CDEBot.Arith.NumeralModel
import CDEBot.Lob.Length

/-!
# Lengths of printed words inside a model (M20e)

The length calculus of Appendix B.2 inside an arbitrary model of `IΣ₁`, at a budget `k` that may
be nonstandard. The binary length `‖k‖` of the model takes the place of `ℓ(k)`: on ℕ it is at
most `ℓ(k)`, and only upper bounds are used. Beyond the cutoff of a scheme, the scheme printed
at the code of `k̄` and at an input word of at most `⌊k/D⌋` bytes has at most `⌊k/D'⌋` bytes.

* `length_sq_le`: `‖k‖² ≤ k` for `k ≥ 64`, the companion of `Lob.ell_sq_le`;
* `thresholdM`: `a + b‖k‖ ≤ ⌊k/h⌋` for `k ≥ T_h(a, b)`, the companion of `Lob.thresholds`;
* `grade_step`, `cost_le_div`: `x + m⌊k/D⌋ ≤ ⌊k/D'⌋` for `x ≤ ⌊k/(DD')⌋` when `mD' < D`, and
  the cost `a + d‖k‖ + m|w|` of a length vector beyond its threshold;
* `isWord_printerM`, `printerM_len`: **the length recursion (17) in a model**: at the code of
  `k̄`, a printer expression prints a word of at most `a + d‖k‖ + m|w|` bytes, the companion of
  `Lob.lengthRecursion`;
* `schemeM_len`: **the length bound of a scheme beyond its cutoff**.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialC

namespace InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Division and binary length -/

/-- `a c ≤ b` gives `a ≤ ⌊b/c⌋`. -/
theorem le_div_of_mul_le {a b c : V} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c :=
  (Arithmetic.div_mul_left a hc).symm.le.trans (Arithmetic.div_monotone h c)

theorem exp_six : Exp.exp (6 : V) = 64 := by
  have e : (6 : V) = 0 + 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
  rw [e, Arithmetic.exp_succ, Arithmetic.exp_succ, Arithmetic.exp_succ, Arithmetic.exp_succ,
    Arithmetic.exp_succ, Arithmetic.exp_succ, Arithmetic.exp_zero]
  norm_num

/-- `(y + 7)² ≤ 2^(y + 6)`, by induction inside the model. -/
theorem sq_add_seven_le_exp (y : V) : (y + 7) * (y + 7) ≤ Exp.exp (y + 6) := by
  induction y using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simp only [zero_add, exp_six]
    norm_num
  case succ y ih =>
    have e : y + 1 + 6 = y + 6 + 1 := by ring
    rw [e, Arithmetic.exp_succ]
    calc (y + 1 + 7) * (y + 1 + 7) ≤ (y + 1 + 7) * (y + 1 + 7) + (y * y + 12 * y + 34) :=
          le_self_add
      _ = 2 * ((y + 7) * (y + 7)) := by ring
      _ ≤ 2 * Exp.exp (y + 6) := mul_le_mul_of_nonneg_left ih zero_le

/-- **`‖k‖² ≤ k` for `k ≥ 64`**, the companion of `Lob.ell_sq_le`. -/
theorem length_sq_le {k : V} (hk : 64 ≤ k) : ‖k‖ ^ 2 ≤ k := by
  have hpos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have h6 : (6 : V) ≤ log k := (exp_le_iff_le_log hpos).mp (by rw [exp_six]; exact hk)
  obtain ⟨y, hy⟩ := le_iff_exists_add.mp h6
  have hlen : ‖k‖ = y + 7 := by rw [length_of_pos hpos, hy]; ring
  calc ‖k‖ ^ 2 = (y + 7) * (y + 7) := by rw [hlen, sq]
    _ ≤ Exp.exp (y + 6) := sq_add_seven_le_exp y
    _ = Exp.exp (log k) := by rw [hy, add_comm y 6]
    _ ≤ k := exp_log_le_self hpos

/-! ## Thresholds -/

/-- **The thresholds `T_h(a, b)` in a model**: `a + b‖k‖ ≤ ⌊k/h⌋` for `k ≥ T_h(a, b)`, the
companion of `Lob.thresholds`. -/
theorem thresholdM {h a b : ℕ} (hh : 1 ≤ h) {k : V}
    (hk : ((Claims.Scheme.thresh h a b : ℕ) : V) ≤ k) :
    (a : V) + (b : V) * ‖k‖ ≤ k / (h : V) := by
  have hT : 64 ≤ Claims.Scheme.thresh h a b ∧ 2 * h * a ≤ Claims.Scheme.thresh h a b ∧
      (2 * h * b) ^ 2 ≤ Claims.Scheme.thresh h a b := by
    unfold Claims.Scheme.thresh
    exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h64 : (64 : V) ≤ k := le_trans (by exact_mod_cast hT.1) hk
  have h2a : 2 * (h : V) * (a : V) ≤ k := le_trans (by exact_mod_cast hT.2.1) hk
  have h2b : (2 * (h : V) * (b : V)) ^ 2 ≤ k := le_trans (by exact_mod_cast hT.2.2) hk
  have hB : 2 * (h : V) * (b : V) * ‖k‖ ≤ k := by
    refine nonneg_le_nonneg_of_sq_le_sq zero_le ?_
    calc 2 * (h : V) * (b : V) * ‖k‖ * (2 * (h : V) * (b : V) * ‖k‖)
        = (2 * (h : V) * (b : V)) ^ 2 * ‖k‖ ^ 2 := by ring
      _ ≤ k * ‖k‖ ^ 2 := mul_le_mul_of_nonneg_right h2b zero_le
      _ ≤ k * k := mul_le_mul_of_nonneg_left (length_sq_le h64) zero_le
  apply le_div_of_mul_le (Nat.cast_pos.mpr hh)
  have h2 : 2 * (((a : V) + (b : V) * ‖k‖) * (h : V)) ≤ 2 * k :=
    calc 2 * (((a : V) + (b : V) * ‖k‖) * (h : V))
        = 2 * (h : V) * (a : V) + 2 * (h : V) * (b : V) * ‖k‖ := by ring
      _ ≤ k + k := add_le_add h2a hB
      _ = 2 * k := (two_mul k).symm
  exact (mul_le_mul_iff_right₀ (by norm_num)).mp h2

/-- **The grade step**: from `x ≤ ⌊k/(DD')⌋` and `lw ≤ ⌊k/D⌋`, `x + m lw ≤ ⌊k/D'⌋` when
`m D' < D`. -/
theorem grade_step {m D D' : ℕ} (hD' : 1 ≤ D') (hm : m * D' < D) {k x lw : V}
    (hx : x ≤ k / ((D * D' : ℕ) : V)) (hlw : lw ≤ k / (D : V)) :
    x + (m : V) * lw ≤ k / (D' : V) := by
  have hx' : x ≤ k / (D : V) / (D' : V) := by
    rw [← Arithmetic.div_mul, ← Nat.cast_mul]; exact hx
  have hm1 : m * D' + 1 ≤ D := hm
  have hmD : (m : V) * (D' : V) + 1 ≤ (D : V) := by exact_mod_cast hm1
  apply le_div_of_mul_le (Nat.cast_pos.mpr hD')
  calc (x + (m : V) * lw) * (D' : V) = x * (D' : V) + (m : V) * (D' : V) * lw := by ring
    _ ≤ k / (D : V) / (D' : V) * (D' : V) + (m : V) * (D' : V) * (k / (D : V)) :=
        add_le_add (mul_le_mul_of_nonneg_right hx' zero_le) (mul_le_mul_of_nonneg_left hlw zero_le)
    _ ≤ k / (D : V) + (m : V) * (D' : V) * (k / (D : V)) :=
        add_le_add (Arithmetic.div_mul_le _ _) le_rfl
    _ = ((m : V) * (D' : V) + 1) * (k / (D : V)) := by ring
    _ ≤ (D : V) * (k / (D : V)) := mul_le_mul_of_nonneg_right hmD zero_le
    _ ≤ k := Arithmetic.mul_div_le k (D : V)

/-- **The cost of a length vector beyond its threshold**: `a + d‖k‖ + m lw ≤ ⌊k/D'⌋`, with the
threshold at `h = D'` when `m = 0` and at `h = D D'` otherwise. -/
theorem cost_le_div (c : Claims.Cost) {D D' : ℕ} (hD' : 1 ≤ D') (hm : c.m * D' < D) {k lw : V}
    (hk : ((Claims.Scheme.thresh (if c.m = 0 then D' else D * D') c.a c.d : ℕ) : V) ≤ k)
    (hlw : c.m ≠ 0 → lw ≤ k / (D : V)) :
    (c.a : V) + (c.d : V) * ‖k‖ + (c.m : V) * lw ≤ k / (D' : V) := by
  by_cases h0 : c.m = 0
  · rw [ite_eq_left h0] at hk
    rw [h0, Nat.cast_zero, zero_mul, add_zero]
    exact thresholdM hD' hk
  · rw [ite_eq_right h0] at hk
    have hD : 1 ≤ D := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
    exact grade_step hD' hm (thresholdM (Nat.mul_le_mul hD hD') hk) (hlw h0)

/-! ## The length recursion in a model -/

private theorem printerM_hex (c w : V) (U : Claims.Printer) :
    printerM c w (.hex U) = HexProg.xfieldM (printerM c w U) := rfl

/-- A printer expression prints a word when the numeral code and the input are words. -/
theorem isWord_printerM {c w : V} (hc : IsWord c) (hw : IsWord w) (P : Claims.Printer) :
    IsWord (printerM c w P) := by
  induction P with
  | str s => simp only [printerM]; exact (isWord_cast s).1
  | numeral => simp only [printerM]; exact hc
  | hole => simp only [printerM]; exact hw
  | cat _ _ ih ih' => simp only [printerM]; exact isWord_wcat ih ih'
  | hex _ _ => rw [printerM_hex]; exact (HexProg.xfieldM_word _).1

/-- **The length recursion (17) in a model**: at the code of `k̄`, a printer expression prints at
most `a + d‖k‖ + m|w|` bytes for its length vector `(a, d, m)`, the companion of
`Lob.lengthRecursion`. -/
theorem printerM_len (k : V) {w : V} (hw : IsWord w) (P : Claims.Printer) :
    wlen (printerM (numcodeM k) w P) ≤
      (P.lam.a : V) + (P.lam.d : V) * ‖k‖ + (P.lam.m : V) * wlen w := by
  have hc := isWord_numcodeM k
  induction P with
  | str s => simp [printerM, Claims.Printer.lam, (isWord_cast s).2]
  | numeral =>
    simp only [printerM, Claims.Printer.lam, Claims.Printer.cnum, Nat.cast_ofNat, Nat.cast_zero,
      zero_mul, add_zero]
    calc wlen (numcodeM k) ≤ 7 * ‖k‖ + 1 := wlen_numcodeM_le k
      _ ≤ 7 * ‖k‖ + 7 := (add_le_add_iff_left _).mpr (by norm_num)
      _ = 7 + 7 * ‖k‖ := add_comm _ _
  | hole => simp [printerM, Claims.Printer.lam]
  | cat U U' ih ih' =>
    simp only [printerM, Claims.Printer.lam, Lob.Cost.add_a, Lob.Cost.add_d, Lob.Cost.add_m]
    rw [wlen_wcat (isWord_printerM hc hw U) (isWord_printerM hc hw U')]
    push_cast
    refine le_trans (add_le_add ih ih') (le_of_eq ?_)
    ring
  | hex _ ih =>
    rw [printerM_hex, (HexProg.xfieldM_word _).2]
    simp only [Claims.Printer.lam]
    push_cast
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ih zero_le) le_rfl) (le_of_eq ?_)
    ring

/-! ## Schemes beyond their cutoff -/

/-- **The length bound of a scheme beyond its cutoff**: for `k` past the cutoff and an input word
of at most `⌊k/D⌋` bytes when the scheme uses its input, the scheme prints at most `⌊k/D'⌋`
bytes at the code of `k̄`. -/
theorem schemeM_len {vf φ : Formula} {gs : List Formula} {D D' : ℕ} (S : Claims.Scheme)
    (hD' : 1 ≤ D') (hm : (S.printer vf gs φ D).lam.m * D' < D) {k w : V} (hw : IsWord w)
    (hk : ((S.cutoff vf gs φ D D' : ℕ) : V) < k)
    (hwk : (S.printer vf gs φ D).lam.m ≠ 0 → wlen w ≤ k / (D : V)) :
    wlen (printerM (numcodeM k) w (S.printer vf gs φ D)) ≤ k / (D' : V) := by
  have hc : Claims.Scheme.thresh (if (S.printer vf gs φ D).lam.m = 0 then D' else D * D')
      (S.printer vf gs φ D).lam.a (S.printer vf gs φ D).lam.d ≤ S.cutoff vf gs φ D D' :=
    le_max_right _ _
  exact (printerM_len k hw _).trans
    (cost_le_div (S.printer vf gs φ D).lam hD' hm (le_trans (Nat.cast_le.mpr hc) hk.le) hwk)

end InstProg

end CDEBot.Arith
