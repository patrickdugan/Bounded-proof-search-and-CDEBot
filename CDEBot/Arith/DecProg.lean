import CDEBot.Arith.Wire

/-!
# Decimal printing and reading as programs (M21a)

The ground operation `dec` and the reader `rdec` of the M17a trial are hand-written Σ₁
functions (`Trial/HandWritten.lean`). The parsers of M21 need them inside programs, so they are
written here as programs and identified with the hand-written functions in every model of `IΣ₁`.
The identification carries the internal round trip `rdec (dec n) = n + 1` (`TrialC.rdec_dec`)
over to the programs, for the M22 group.

* `ndigP`: the number of decimal digits, as `1` plus the number of `e ∈ [1, n]` with `10^e ≤ n`;
* `decP`: `dec n = decPre n (ndig n)`, from the trial program `decPreP`;
* `rdecP`: `rdec`, from the trial program `digSumP` and a loop that tests every byte;
* `canonP`: `readCanonical`, as `rdec` followed by a reprint test.

An optional numeric result is coded by `0` for `none` and `n + 1` for `some n` (`optN`).
-/

namespace CDEBot.Arith.DecProg

open CDEBot.Bytes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC wordTestP b2n)
open WireProg (optN)

/-! ## Programs -/

/-- The number of `e ∈ [1, i]` with `10^e ≤ n` (inputs `i`, `n`). -/
def ndigCntP : Fn 2 :=
  .prec .zero
    (.add (.var 0) (ltP (.call₁ TrialA.pow10P (.add (.var 1) .one)) (.add (.var 2) .one)))

/-- **`ndig`**: the number of decimal digits of `n` (input `n`). -/
def ndigP : Fn 1 := .add (.call₂ ndigCntP (.var 0) (.var 0)) .one

/-- **`dec`**: the code of the decimal print of `n` (input `n`). -/
def decP : Fn 1 := .call₂ TrialA.decPreP (.call₁ ndigP (.var 0)) (.var 0)

/-- `1` when the last `j` bytes of the word coded by `x` are ASCII digits, else `0` (inputs `j`,
`x`). -/
def digitsP : Fn 2 :=
  .prec .one
    (.mul (.var 0) (.mul (ltP (.num 47) (.call₂ TrialA.rdigP (.var 2) (.var 1)))
      (ltP (.call₂ TrialA.rdigP (.var 2) (.var 1)) (.num 58))))

/-- **`rdec`**: `n + 1` for a nonempty word of ASCII digits with value `n`, else `0`
(input `x`). -/
def rdecP : Fn 1 :=
  .ite (.len (.var 0))
    (.ite (.call₂ digitsP (.len (.var 0)) (.var 0))
      (.add (.call₂ TrialA.digSumP (.len (.var 0)) (.var 0)) .one) .zero)
    .zero

/-- **`readCanonical` on codes**: `n + 1` for the canonical print of `n`, else `0` (input `x`). -/
def canonP : Fn 1 :=
  .ite (.call₁ rdecP (.var 0))
    (ifEq₂ (.call₁ decP (.sub (.call₁ rdecP (.var 0)) .one)) (.var 0) (.call₁ rdecP (.var 0))
      .zero)
    .zero

/-! ## In every model of `IΣ₁` -/

section Model

open scoped FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Combinators -/

private theorem sub_add_sub_eq_zero' {a b : V} : a - b + (b - a) = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b = 0 := le_antisymm (h ▸ le_self_add) zero_le
    have h2 : b - a = 0 := le_antisymm (h ▸ le_add_self) zero_le
    exact le_antisymm (tsub_eq_zero_iff_le.mp h1) (tsub_eq_zero_iff_le.mp h2)
  · rintro rfl; simp

private theorem eval_ifEq₂' {k : ℕ} (f f' g h : Fn k) (v : Fin k → V) :
    (ifEq₂ f f' g h).eval v = if f.eval v = f'.eval v then g.eval v else h.eval v := by
  simp only [ifEq₂, Fn.eval_ite, Fn.eval_add, Fn.eval_sub, sub_add_sub_eq_zero']

private theorem eval_ltP' {k : ℕ} (f g : Fn k) (v : Fin k → V) :
    (ltP f g).eval v = if f.eval v < g.eval v then 1 else 0 := by
  simp only [ltP, Fn.eval_ite, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, tsub_eq_zero_iff_le]
  by_cases h : f.eval v < g.eval v
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

/-! ### The number of digits -/

/-- The count of `ndigCntP` in a model, recursion index second. -/
noncomputable def ndigCntA (n i : V) : V := ndigCntP.eval ![i, n]

instance ndigCntA_definable : 𝚺ᴬ₁-Function₂ (ndigCntA : V → V → V) :=
  (ndigCntP.defined₂' (f := ndigCntA) fun _ _ ↦ rfl).to_definable

theorem ndigCntA_zero (n : V) : ndigCntA n 0 = 0 := by simp [ndigCntA, ndigCntP]

theorem ndigCntA_succ (n i : V) :
    ndigCntA n (i + 1) = ndigCntA n i + if TrialC.pow10 (i + 1) ≤ n then 1 else 0 := by
  have h : TrialA.pow10P.eval ![i + 1] = TrialC.pow10 (i + 1) := TrialA.pow10A_eq (i + 1)
  simp [ndigCntA, ndigCntP, eval_ltP', h, lt_succ_iff_le]

/-- The count reaches `d - 1` for the number of digits `d`. -/
theorem ndigCntA_self {n d : V} (hd : TrialC.IsNdig n d) : ndigCntA n n = d - 1 := by
  obtain ⟨hd0, hdn, hdmin⟩ := hd
  have hlt : d - 1 < d := tsub_lt_self hd0 one_pos
  have hle : d - 1 ≤ n := by
    rcases eq_or_ne (d - 1) 0 with h | h
    · simp [h]
    · exact le_of_lt (lt_of_lt_of_le (TrialC.lt_pow10_self (d - 1))
        (hdmin (d - 1) hlt (pos_iff_ne_zero.mpr h)))
  have h1 : ∀ i, i ≤ d - 1 → ndigCntA n i = i := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => intro _; exact ndigCntA_zero n
    case succ i ih =>
      intro hi
      rw [ndigCntA_succ, ih (le_trans le_self_add hi),
        ite_eq_left (hdmin (i + 1) (lt_of_le_of_lt hi hlt) (lt_of_lt_of_le one_pos le_add_self))]
  have h2 : ∀ j, ndigCntA n (d - 1 + j) = d - 1 := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => rw [add_zero]; exact h1 _ le_rfl
    case succ j ih =>
      have hd' : d ≤ d - 1 + j + 1 := by
        rw [add_right_comm, tsub_add_cancel_of_le (pos_iff_one_le.mp hd0)]
        exact le_self_add
      rw [← add_assoc, ndigCntA_succ, ih,
        ite_eq_right (not_le.mpr (lt_of_lt_of_le hdn (TrialC.pow10_le_pow10 hd'))), add_zero]
  obtain ⟨j, hj⟩ := le_iff_exists_add.mp hle
  have := h2 j
  rwa [← hj] at this

/-- **`ndigP` computes `ndig`** in every model of `IΣ₁`. -/
theorem ndigP_eval (n : V) : ndigP.eval ![n] = TrialC.ndig n := by
  have hd := TrialC.ndig_spec n
  have h : ndigP.eval ![n] = ndigCntA n n + 1 := rfl
  rw [h, ndigCntA_self hd, tsub_add_cancel_of_le (pos_iff_one_le.mp hd.1)]

/-- **`decP` computes `dec`** in every model of `IΣ₁`. -/
theorem decP_eval (n : V) : decP.eval ![n] = TrialC.dec n := by
  have h : decP.eval ![n] = TrialA.decPreA n (ndigP.eval ![n]) := rfl
  rw [h, TrialA.decPreA_eq, ndigP_eval]
  rfl

/-! ### Reading decimals -/

/-- The digit test of `digitsP` in a model, recursion index second. -/
noncomputable def digitsA (x j : V) : V := digitsP.eval ![j, x]

instance digitsA_definable : 𝚺ᴬ₁-Function₂ (digitsA : V → V → V) :=
  (digitsP.defined₂' (f := digitsA) fun _ _ ↦ rfl).to_definable

theorem digitsA_zero (x : V) : digitsA x 0 = 1 := by simp [digitsA, digitsP]

private theorem lt47_iff {r : V} : (47 : V) < r ↔ 48 ≤ r := by
  rw [lt_iff_succ_le]; norm_num

private theorem lt58_iff {r : V} : r < (58 : V) ↔ r ≤ 57 := by
  rw [show (58 : V) = 57 + 1 by norm_num, lt_succ_iff_le]

theorem digitsA_succ (x j : V) : digitsA x (j + 1) =
    if 48 ≤ TrialC.rdig x j ∧ TrialC.rdig x j ≤ 57 then digitsA x j else 0 := by
  have h : TrialA.rdigP.eval ![x, j] = TrialC.rdig x j := TrialA.rdigA_eq x j
  by_cases h1 : 48 ≤ TrialC.rdig x j <;> by_cases h2 : TrialC.rdig x j ≤ 57 <;>
    simp [digitsA, digitsP, eval_ltP', h, lt47_iff, lt58_iff, h1, h2]

/-- Every byte a digit: the test stays `1`. -/
theorem digitsA_of_all {x : V} (h : TrialC.AllDigits x) :
    ∀ j ≤ TrialC.wlen x, digitsA x j = 1 := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; exact digitsA_zero x
  case succ j ih =>
    intro hj
    have hj' : j < TrialC.wlen x := succ_le_iff_lt.mp hj
    rw [digitsA_succ, ite_eq_left (h j hj'), ih (le_of_lt hj')]

/-- A byte that is not a digit: the test is `0` from there on. -/
theorem digitsA_of_bad {x i : V} (hi : ¬(48 ≤ TrialC.rdig x i ∧ TrialC.rdig x i ≤ 57)) :
    ∀ j, i < j → digitsA x j = 0 := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro h; simp at h
  case succ j ih =>
    intro hj
    rw [digitsA_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with h | h
    · rw [ih h, ite_self]
    · rw [← h, ite_eq_right hi]

/-- **`rdecP` computes `rdec`** in every model of `IΣ₁`. -/
theorem rdecP_eval (x : V) : rdecP.eval ![x] = TrialC.rdec x := by
  have hs : TrialA.digSumP.eval ![TrialC.wlen x, x] = TrialC.digSum x (TrialC.wlen x) :=
    TrialA.digSumA_eq x _
  by_cases hl : TrialC.wlen x = 0
  · have hn : ¬(TrialC.IsWord x ∧ 0 < TrialC.wlen x ∧ TrialC.AllDigits x) :=
      fun h => pos_iff_ne_zero.mp h.2.1 hl
    simp [rdecP, hl, TrialC.rdec_of_neg hn]
  · have hw : TrialC.IsWord x := by
      by_contra hw
      exact hl (ite_eq_right hw)
    by_cases ha : TrialC.AllDigits x
    · have hd : digitsP.eval ![TrialC.wlen x, x] = 1 := digitsA_of_all ha _ le_rfl
      simp [rdecP, hl, hd, hs, TrialC.rdec_of_pos ⟨hw, pos_iff_ne_zero.mpr hl, ha⟩]
    · obtain ⟨i, hi, hni⟩ : ∃ i < TrialC.wlen x,
          ¬(48 ≤ TrialC.rdig x i ∧ TrialC.rdig x i ≤ 57) := by
        by_contra hc
        exact ha fun i hi => by_contra fun hn => hc ⟨i, hi, hn⟩
      have hd : digitsP.eval ![TrialC.wlen x, x] = 0 := digitsA_of_bad hni _ hi
      simp [rdecP, hl, hd, TrialC.rdec_of_neg (fun h => ha h.2.2)]

/-- **`canonP` in every model of `IΣ₁`**: `rdec`, kept only when the value reprints to `x`. -/
theorem canonP_eval (x : V) :
    canonP.eval ![x] =
      if TrialC.rdec x ≠ 0 ∧ TrialC.dec (TrialC.rdec x - 1) = x then TrialC.rdec x else 0 := by
  have hr : rdecP.eval ![x] = TrialC.rdec x := rdecP_eval x
  have hd : decP.eval ![TrialC.rdec x - 1] = TrialC.dec (TrialC.rdec x - 1) := decP_eval _
  by_cases h0 : TrialC.rdec x = 0
  · simp [canonP, hr, h0]
  · by_cases h1 : TrialC.dec (TrialC.rdec x - 1) = x
    · simp [canonP, eval_ifEq₂', hr, hd, h0, h1]
    · simp [canonP, eval_ifEq₂', hr, hd, h0, h1]

end Model

/-! ## In ℕ -/

/-- **`decP` in ℕ**: the code of `decimal n`. -/
theorem decP_nat (n : ℕ) : decP.eval ![n] = wordnum (decimal n) := by
  rw [decP_eval (V := ℕ) n, TrialC.dec_nat]

/-- **`rdecP` in ℕ**: `readDecimal`. -/
theorem rdecP_nat (w : Bytes) : rdecP.eval ![wordnum w] = optN (readDecimal w) := by
  rw [rdecP_eval (V := ℕ), TrialC.rdec_wordnum]
  cases readDecimal w <;> rfl

/-- **`canonP` in ℕ**: `readCanonical`. -/
theorem canonP_nat (w : Bytes) : canonP.eval ![wordnum w] = optN (readCanonical w) := by
  rw [canonP_eval (V := ℕ), TrialC.rdec_wordnum]
  unfold readCanonical
  rcases readDecimal w with _ | n
  · simp [optN]
  · simp only [Option.elim, TrialC.fsub_nat, Nat.add_sub_cancel, TrialC.dec_nat]
    by_cases hdw : decimal n = w
    · simp [hdw, optN]
    · simp [hdw, optN, wordnum_injective.eq_iff]

end CDEBot.Arith.DecProg
