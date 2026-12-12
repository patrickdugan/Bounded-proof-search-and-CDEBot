import CDEBot.Arith.Subst
import CDEBot.Arith.InstModel

/-!
# The wire fields and `numer` as programs (M20a)

The field readers of the wire format, on word codes, with their values in ℕ:

* `sepP`: `sep`, by a scan from the right;
* `sliceP`: the bytes between two positions;
* `chunkP`, `numfieldP`, `hexbytesP`, `numFieldP`, `hexFieldP`: `chunk`, `numfield`, `hexbytes`,
  `numField`, `hexField`;
* `decodeP`: `decodeWord`, through the validity test `wordTestP` of M18;
* `numerP`: `numer`, by search: the code of a numeral bounds the numeral, and a term is the
  numeral `n̄` exactly when `numer` gives `n`.

An optional result is coded by `0` for `none` and by one more than the code of the value for
`some`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP c256 wordC byteP numcodeP wordTestP)

namespace WireProg

/-! ## Codes of optional results -/

/-- `none ↦ 0`, `some n ↦ n + 1`. -/
def optN : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

/-- The code of an optional word. -/
noncomputable def optB : Option Bytes → ℕ
  | none => 0
  | some b => wordnum b + 1

/-- The code of a numeric field result. -/
noncomputable def optNN : Option (ℕ × ℕ) → ℕ
  | none => 0
  | some (q, n) => pair q n + 1

/-- The code of a byte field result. -/
noncomputable def optNB : Option (ℕ × Bytes) → ℕ
  | none => 0
  | some (q, b) => pair q (wordnum b) + 1

/-! ## Programs -/

section Programs

variable {k : ℕ}

/-- The byte at `i` of the word coded by `a`. -/
def byteAt (a i : Fn k) : Fn k := .call₂ byteP a i

/-- The value of a hexadecimal digit, `16` for a non-digit. -/
def hdP (b : Fn k) : Fn k :=
  .ite (.mul (ltP (.num 47) b) (ltP b (.num 58))) (.sub b (.num 48))
    (.ite (.mul (ltP (.num 96) b) (ltP b (.num 103))) (.sub b (.num 87)) (.num 16))

/-- `sep` from the right (inputs `j`, `a`, `⟪p, c⟫`): after `j` steps, the first index at or
after `max p (|w| - j)` holding `c`, or `|w|`. -/
def sepG : Fn 3 :=
  let i : Fn 4 := .sub (.sub (.len (.var 2)) .one) (.var 1)
  .prec (.len (.var 0))
    (.ite (ltP (.fst (.var 3)) (.add i .one))
      (ifEq₂ (byteAt (.var 2) i) (.snd (.var 3)) i (.var 0)) (.var 0))

/-- **`sep`** (inputs `a`, `p`, `c`). -/
def sepP : Fn 3 := .call₃ sepG (.len (.var 0)) (.var 0) (.pr (.var 1) (.var 2))

/-- The slice from the left (inputs `j`, `a`, `⟪p, q⟫`). -/
def sliceG : Fn 3 :=
  .prec (wordC [])
    (.ite (.mul (ltP (.fst (.var 3)) (.add (.var 1) .one)) (ltP (.var 1) (.snd (.var 3))))
      (.cat (.var 0) (.add c256 (byteAt (.var 2) (.var 1)))) (.var 0))

/-- **The bytes from `p` to `q`** (inputs `a`, `p`, `q`). -/
def sliceP : Fn 3 := .call₃ sliceG (.len (.var 0)) (.var 0) (.pr (.var 1) (.var 2))

/-- **`chunk`** (inputs `a`, `p`). -/
def chunkP : Fn 2 :=
  let s : Fn 2 := .call₃ sepP (.var 0) (.var 1) (.num 46)
  ifEq₂ s (.len (.var 0)) .zero (.add (.pr (.add s .one) (.call₃ sliceP (.var 0) (.var 1) s)) .one)

/-- The binary digits from the left (inputs `j`, `c`). -/
def nfG : Fn 2 :=
  let d : Fn 3 := hdP (byteAt (.var 2) (.var 1))
  .prec .one
    (.ite (.var 0)
      (.ite (ltP d (.num 2)) (.add (.mul (.num 2) (.sub (.var 0) .one)) (.add d .one)) .zero)
      .zero)

/-- **`numfield`** (input `c`). -/
def numfieldP : Fn 1 :=
  .ite (.len (.var 0))
    (.ite (.mul (ltP .one (.len (.var 0))) (ifEq (byteAt (.var 0) .zero) 48 .one .zero)) .zero
      (.call₂ nfG (.len (.var 0)) (.var 0)))
    .zero

/-- The hexadecimal pairs from the left (inputs `j`, `c`). -/
def hbG : Fn 2 :=
  let x : Fn 3 := hdP (byteAt (.var 2) (.mul (.num 2) (.var 1)))
  let y : Fn 3 := hdP (byteAt (.var 2) (.add (.mul (.num 2) (.var 1)) .one))
  .prec (.num 2)
    (.ite (.var 0)
      (.ite (.mul (ltP x (.num 16)) (ltP y (.num 16)))
        (.add (.cat (.sub (.var 0) .one) (.add c256 (.add (.mul (.num 16) x) y))) .one) .zero)
      .zero)

/-- **`hexbytes`** (input `c`). -/
def hexbytesP : Fn 1 :=
  .ite (.mod (.len (.var 0)) (.num 2)) .zero (.call₂ hbG (.div (.len (.var 0)) (.num 2)) (.var 0))

/-- **`numField`** (inputs `a`, `p`). -/
def numFieldP : Fn 2 :=
  let ch : Fn 2 := .call₂ chunkP (.var 0) (.var 1)
  let n : Fn 2 := .call₁ numfieldP (.snd (.sub ch .one))
  .ite ch (.ite n (.add (.pr (.fst (.sub ch .one)) (.sub n .one)) .one) .zero) .zero

/-- **`hexField`** (inputs `a`, `p`). -/
def hexFieldP : Fn 2 :=
  let ch : Fn 2 := .call₂ chunkP (.var 0) (.var 1)
  let b : Fn 2 := .call₁ hexbytesP (.snd (.sub ch .one))
  .ite ch (.ite b (.add (.pr (.fst (.sub ch .one)) (.sub b .one)) .one) .zero) .zero

/-- **`decodeWord`** (input `n`). -/
def decodeP : Fn 1 := .ite (.call₁ wordTestP (.var 0)) (.add (.var 0) .one) .zero

/-- The search for a numeral (inputs `m`, `a`): the last `j < m` whose numeral has code `a`. -/
def numerG : Fn 2 :=
  .prec .zero (ifEq₂ (.call₁ numcodeP (.var 1)) (.var 2) (.add (.var 1) .one) (.var 0))

/-- **`numer`** (input `a`). -/
def numerP : Fn 1 := .call₂ numerG (.add (.var 0) .one) (.var 0)

end Programs

/-! ## Values in ℕ -/

section Nat

open TrialC InstProg

variable {k : ℕ}

theorem ite_true_of {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_false_of {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem byteAt_nat (w : Bytes) {i : ℕ} (hi : i < w.length) (a j : Fn k) (v : Fin k → ℕ)
    (ha : a.eval v = wordnum w) (hj : j.eval v = i) : (byteAt a j).eval v = (w[i]).toNat := by
  simp only [byteAt, Fn.eval_call₂, ha, hj, byteP_nat w hi]

theorem hdP_nat (b : Fn k) (v : Fin k → ℕ) (c : UInt8) (h : b.eval v = c.toNat) :
    (hdP b).eval v = hexDigit c := by
  have hc := UInt8.toNat_lt c
  simp only [hdP, Fn.eval_ite, Fn.eval_mul, eval_ltP_nat, Fn.eval_sub, eval_num_nat, h, fsub_nat,
    hexDigit, UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
  split_ifs <;> first | omega | simp_all

theorem sep_lt (w : Bytes) {i : ℕ} (hi : i < w.length) (c : UInt8) :
    sep w i c = if w[i] = c then i else sep w (i + 1) c := by
  unfold sep
  rw [ite_true_of hi, List.drop_eq_getElem_cons hi, List.takeWhile_cons]
  by_cases h : w[i] = c
  · simp [h]
  · have hb : (w[i] != c) = true := by simpa using h
    rw [ite_true_of hb, List.length_cons, ite_false_of h]
    rcases Nat.lt_or_ge (i + 1) w.length with h2 | h2
    · rw [ite_true_of h2]
      omega
    · rw [ite_false_of (by omega), List.drop_eq_nil_of_le h2]
      simp
      omega

theorem sepG_nat (w : Bytes) (p : ℕ) (c : UInt8) : ∀ j ≤ w.length,
    sepG.eval ![j, wordnum w, pair p c.toNat] = sep w (max p (w.length - j)) c
  | 0, _ => by
    simp only [sepG, Fn.eval_prec_zero, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero,
      wlen_wordnum, Nat.sub_zero]
    unfold sep
    rw [ite_false_of (by omega)]
  | j + 1, hj => by
    have h1 : sepG.eval ![j + 1, wordnum w, pair p c.toNat] =
        if p < w.length - 1 - j + 1 then
          (if (w[w.length - 1 - j]'(by omega)).toNat = c.toNat then w.length - 1 - j
            else sepG.eval ![j, wordnum w, pair p c.toNat])
        else sepG.eval ![j, wordnum w, pair p c.toNat] := by
      simp only [sepG, Fn.eval_prec_succ, Fn.eval_ite, eval_ltP_nat, Fn.eval_fst, Fn.eval_snd,
        Fn.eval_add, Fn.eval_sub, Fn.eval_len, Fn.eval_var, Fn.eval_one, eval_ifEq₂_nat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, wlen_wordnum, fsub_nat]
      rw [byteAt_nat w (i := w.length - 1 - j) (by omega) _ _ _ (by simp) (by simp [wlen_wordnum])]
      split_ifs <;> simp_all
    rw [h1, sepG_nat w p c j (by omega)]
    by_cases hp : p < w.length - 1 - j + 1
    · rw [ite_true_of hp, show max p (w.length - j) = w.length - 1 - j + 1 by omega,
        show max p (w.length - (j + 1)) = w.length - 1 - j by omega,
        sep_lt w (i := w.length - 1 - j) (by omega)]
      simp only [UInt8.toNat_inj]
    · rw [ite_false_of hp, show max p (w.length - j) = p by omega,
        show max p (w.length - (j + 1)) = p by omega]

theorem sepP_nat (w : Bytes) (p : ℕ) (c : UInt8) :
    sepP.eval ![wordnum w, p, c.toNat] = sep w p c := by
  simp only [sepP, Fn.eval_call₃, Fn.eval_len, Fn.eval_var, Fn.eval_pr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, wlen_wordnum]
  rw [sepG_nat w p c _ le_rfl, Nat.sub_self, Nat.max_zero]

theorem slice_take_succ (w : Bytes) {j : ℕ} (hj : j < w.length) (p q : ℕ) :
    ((w.take (j + 1)).drop p).take (q - p) =
      ((w.take j).drop p).take (q - p) ++ (if p ≤ j ∧ j < q then [w[j]] else []) := by
  rw [List.take_succ_eq_append_getElem hj]
  have hl : (w.take j).length = j := List.length_take_of_le hj.le
  by_cases hp : p ≤ j
  · rw [List.drop_append_of_le_length (by omega), List.take_append]
    have hl2 : ((w.take j).drop p).length = j - p := by simp [hl]
    rw [hl2]
    by_cases hq : j < q
    · rw [ite_true_of ⟨hp, hq⟩, List.take_of_length_le (l := (w.take j).drop p) (by omega),
        show q - p - (j - p) = (q - j - 1) + 1 by omega]
      simp
    · rw [ite_false_of (by omega), show q - p - (j - p) = 0 by omega]
      simp
  · rw [ite_false_of (by omega), List.drop_eq_nil_of_le (by simp; omega),
      List.drop_eq_nil_of_le (by omega)]
    simp

theorem sliceG_nat (w : Bytes) (p q : ℕ) : ∀ j ≤ w.length,
    sliceG.eval ![j, wordnum w, pair p q] = wordnum (((w.take j).drop p).take (q - p))
  | 0, _ => by simp [sliceG, eval_wordC_nat]
  | j + 1, hj => by
    have h1 : sliceG.eval ![j + 1, wordnum w, pair p q] =
        if p ≤ j ∧ j < q then wcat (sliceG.eval ![j, wordnum w, pair p q])
          (256 + (w[j]'(by omega)).toNat)
        else sliceG.eval ![j, wordnum w, pair p q] := by
      simp only [sliceG, Fn.eval_prec_succ, Fn.eval_ite, Fn.eval_mul, eval_ltP_nat, Fn.eval_fst,
        Fn.eval_snd, Fn.eval_add, Fn.eval_var, Fn.eval_one, Fn.eval_cat, eval_c256_nat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair]
      rw [byteAt_nat w (i := j) (by omega) _ _ _ (by simp) (by simp)]
      by_cases hp : p ≤ j <;> by_cases hq : j < q <;> simp [hp, hq]
    rw [h1, sliceG_nat w p q j (by omega), slice_take_succ w (by omega)]
    split_ifs
    · rw [wcat_nat, show 256 + (w[j]'(by omega)).toNat = wordnum [w[j]'(by omega)] by
        simp [wordnum], catCode_wordnum]
    · simp

theorem sliceP_nat (w : Bytes) (p q : ℕ) :
    sliceP.eval ![wordnum w, p, q] = wordnum ((w.drop p).take (q - p)) := by
  simp only [sliceP, Fn.eval_call₃, Fn.eval_len, Fn.eval_var, Fn.eval_pr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, wlen_wordnum]
  rw [sliceG_nat w p q _ le_rfl, List.take_length]

/-- **`chunk` in ℕ.** -/
theorem chunkP_nat (w : Bytes) (p : ℕ) : chunkP.eval ![wordnum w, p] = optNB (chunk w p) := by
  have hs : (Fn.call₃ sepP (.var 0) (.var 1) (.num 46) : Fn 2).eval ![wordnum w, p] =
      sep w p 46 := by
    simpa using sepP_nat w p 46
  simp only [chunkP, eval_ifEq₂_nat, Fn.eval_add, Fn.eval_pr, Fn.eval_call₃, Fn.eval_len,
    Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    hs, wlen_wordnum, sliceP_nat, Wire.chunk]
  split_ifs <;> rfl

theorem nfG_nat (u : Bytes) : ∀ j ≤ u.length, nfG.eval ![j, wordnum u] =
    optN ((u.take j).foldlM
      (fun n c => if hexDigit c < 2 then some (2 * n + hexDigit c) else none) 0)
  | 0, _ => by simp [nfG, optN]
  | j + 1, hj => by
    have hd := hdP_nat (k := 3) (byteAt (.var 2) (.var 1))
      ![nfG.eval ![j, wordnum u], j, wordnum u] (u[j]'(by omega))
      (byteAt_nat u (i := j) (by omega) _ _ _ (by simp) (by simp))
    have h1 : nfG.eval ![j + 1, wordnum u] =
        if nfG.eval ![j, wordnum u] = 0 then 0
        else if hexDigit (u[j]'(by omega)) < 2 then
          2 * (nfG.eval ![j, wordnum u] - 1) + (hexDigit (u[j]'(by omega)) + 1)
        else 0 := by
      simp only [nfG, Fn.eval_prec_succ, Fn.eval_ite, eval_ltP_nat, Fn.eval_add, Fn.eval_mul,
        Fn.eval_sub, Fn.eval_var, Fn.eval_one, Fn.eval_zero, eval_num_nat, Matrix.cons_val_zero,
        fsub_nat] at hd ⊢
      rw [hd]
      split_ifs <;> simp_all
    rw [h1, nfG_nat u j (by omega), List.take_succ_eq_append_getElem (by omega),
      List.foldlM_append]
    rcases (u.take j).foldlM
      (fun n c => if hexDigit c < 2 then some (2 * n + hexDigit c) else none) 0 with _ | n
    · simp [optN]
    · simp only [optN, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        List.foldlM_cons, List.foldlM_nil]
      split_ifs with h
      · simp
        omega
      · simp

/-- **`numfield` in ℕ.** -/
theorem numfieldP_nat (u : Bytes) : numfieldP.eval ![wordnum u] = optN (numfield u) := by
  rcases u with _ | ⟨x, u'⟩
  · simp [numfieldP, wlen_wordnum, numfield, optN]
  · have hb : (byteAt (.var 0) .zero : Fn 1).eval ![wordnum (x :: u')] = x.toNat :=
      byteAt_nat (x :: u') (i := 0) (by simp) _ _ _ (by simp) (by simp)
    simp only [numfieldP, Fn.eval_ite, Fn.eval_len, Fn.eval_var, Fn.eval_mul, eval_ltP_nat,
      Fn.eval_one, Fn.eval_zero, eval_ifEq_nat, Fn.eval_call₂, Matrix.cons_val_zero, hb,
      wlen_wordnum, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
    have hn := nfG_nat (x :: u') _ le_rfl
    rw [List.take_length] at hn
    simp only [List.length_cons] at hn
    rw [hn]
    simp only [numfield, List.isEmpty_cons, List.length_cons, List.head?_cons, Bool.false_or]
    by_cases h1 : 1 < u'.length + 1 <;> by_cases h2 : x.toNat = 48
    · have : x = 48 := UInt8.toNat_inj.mp h2
      simp [h1, this, optN]
    · have : x ≠ 48 := fun e => h2 (by simp [e])
      simp [h1, h2, this]
    · simp [h1]
    · simp [h1]

theorem hexbytes_odd : ∀ u : Bytes, u.length % 2 = 1 → hexbytes u = none
  | [], h => by simp at h
  | [_], _ => rfl
  | a :: b :: w, h => by
    have := hexbytes_odd w (by simp at h; omega)
    simp [hexbytes, this]

theorem hexbytes_append_pair (a b : UInt8) : ∀ u : Bytes, u.length % 2 = 0 →
    hexbytes (u ++ [a, b]) = (hexbytes u).bind fun r =>
      if hexDigit a < 16 ∧ hexDigit b < 16 then
        some (r ++ [UInt8.ofNat (16 * hexDigit a + hexDigit b)])
      else none
  | [], _ => by simp only [List.nil_append, hexbytes]; split_ifs <;> simp
  | [_], h => by simp at h
  | x :: y :: w, h => by
    have ih := hexbytes_append_pair a b w (by simp at h; omega)
    simp only [List.cons_append, hexbytes]
    rw [ih]
    split_ifs with h1 <;> cases hexbytes w <;> simp

theorem hbG_nat (u : Bytes) : ∀ j, 2 * j ≤ u.length →
    hbG.eval ![j, wordnum u] = optB (hexbytes (u.take (2 * j)))
  | 0, _ => by simp [hbG, optB, hexbytes, wordnum]
  | j + 1, hj => by
    have hx := hdP_nat (k := 3) (byteAt (.var 2) (.mul (.num 2) (.var 1)))
      ![hbG.eval ![j, wordnum u], j, wordnum u] (u[2 * j]'(by omega))
      (byteAt_nat u (i := 2 * j) (by omega) _ _ _ (by simp) (by simp))
    have hy := hdP_nat (k := 3) (byteAt (.var 2) (.add (.mul (.num 2) (.var 1)) .one))
      ![hbG.eval ![j, wordnum u], j, wordnum u] (u[2 * j + 1]'(by omega))
      (byteAt_nat u (i := 2 * j + 1) (by omega) _ _ _ (by simp) (by simp))
    have h1 : hbG.eval ![j + 1, wordnum u] =
        if hbG.eval ![j, wordnum u] = 0 then 0
        else if hexDigit (u[2 * j]'(by omega)) < 16 ∧ hexDigit (u[2 * j + 1]'(by omega)) < 16 then
          wcat (hbG.eval ![j, wordnum u] - 1)
            (256 + (16 * hexDigit (u[2 * j]'(by omega)) + hexDigit (u[2 * j + 1]'(by omega)))) + 1
        else 0 := by
      simp only [hbG, Fn.eval_prec_succ, Fn.eval_ite, eval_ltP_nat, Fn.eval_add, Fn.eval_mul,
        Fn.eval_sub, Fn.eval_var, Fn.eval_one, Fn.eval_zero, Fn.eval_cat, eval_num_nat,
        eval_c256_nat, Matrix.cons_val_zero, fsub_nat] at hx hy ⊢
      rw [hx, hy]
      by_cases h2 : hexDigit (u[2 * j]'(by omega)) < 16 <;>
        by_cases h3 : hexDigit (u[2 * j + 1]'(by omega)) < 16 <;> simp [h2, h3]
    have ht : u.take (2 * (j + 1)) =
        u.take (2 * j) ++ [u[2 * j]'(by omega), u[2 * j + 1]'(by omega)] := by
      have e1 : u.take (2 * j + 1 + 1) = u.take (2 * j + 1) ++ [u[2 * j + 1]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have e2 : u.take (2 * j + 1) = u.take (2 * j) ++ [u[2 * j]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, e1, e2, List.append_assoc]
      rfl
    rw [h1, hbG_nat u j (by omega), ht,
      hexbytes_append_pair _ _ _ (by rw [List.length_take_of_le (by omega)]; omega)]
    rcases hexbytes (u.take (2 * j)) with _ | r
    · simp [optB]
    · have hl : 16 * hexDigit (u[2 * j]'(by omega)) + hexDigit (u[2 * j + 1]'(by omega)) < 256 ∨
          ¬ (hexDigit (u[2 * j]'(by omega)) < 16 ∧ hexDigit (u[2 * j + 1]'(by omega)) < 16) := by
        by_cases h : hexDigit (u[2 * j]'(by omega)) < 16 ∧
          hexDigit (u[2 * j + 1]'(by omega)) < 16
        · left; omega
        · right; exact h
      simp only [optB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Option.bind_some]
      split_ifs with h
      · rw [wcat_nat, show 256 + (16 * hexDigit (u[2 * j]'(by omega)) +
            hexDigit (u[2 * j + 1]'(by omega))) = wordnum [UInt8.ofNat (16 *
              hexDigit (u[2 * j]'(by omega)) + hexDigit (u[2 * j + 1]'(by omega)))] by
          simp only [wordnum, List.foldl_cons, List.foldl_nil, UInt8.toNat_ofNat']
          rw [Nat.mod_eq_of_lt (by norm_num; omega)], catCode_wordnum]
      · rfl

/-- **`hexbytes` in ℕ.** -/
theorem hexbytesP_nat (u : Bytes) : hexbytesP.eval ![wordnum u] = optB (hexbytes u) := by
  simp only [hexbytesP, Fn.eval_ite, Fn.eval_mod, Fn.eval_div, Fn.eval_len, Fn.eval_var,
    Fn.eval_call₂, Fn.eval_zero, eval_num_nat, Matrix.cons_val_zero, wlen_wordnum, fmod_nat,
    fdiv_nat]
  by_cases h : u.length % 2 = 0
  · rw [ite_true_of h, hbG_nat u _ (by omega), show 2 * (u.length / 2) = u.length by omega,
      List.take_length]
  · rw [ite_false_of h, hexbytes_odd u (by omega)]
    rfl

/-- **`numField` in ℕ.** -/
theorem numFieldP_nat (w : Bytes) (p : ℕ) :
    numFieldP.eval ![wordnum w, p] = optNN (numField w p) := by
  have hc : (Fn.call₂ chunkP (.var 0) (.var 1) : Fn 2).eval ![wordnum w, p] =
      optNB (chunk w p) := by
    simpa using chunkP_nat w p
  simp only [numFieldP, Fn.eval_ite, Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_sub, Fn.eval_call₁, Fn.eval_one, Fn.eval_zero, hc, fsub_nat, numField,
    Option.bind_eq_bind]
  rcases Wire.chunk w p with _ | ⟨q, c⟩
  · simp [optNB, optNN]
  · simp only [optNB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pi₁_pair, pi₂_pair,
      numfieldP_nat, Option.bind_some]
    rcases numfield c with _ | n
    · simp [optN, optNN]
    · simp [optN, optNN]

/-- **`hexField` in ℕ.** -/
theorem hexFieldP_nat (w : Bytes) (p : ℕ) :
    hexFieldP.eval ![wordnum w, p] = optNB (hexField w p) := by
  have hc : (Fn.call₂ chunkP (.var 0) (.var 1) : Fn 2).eval ![wordnum w, p] =
      optNB (chunk w p) := by
    simpa using chunkP_nat w p
  simp only [hexFieldP, Fn.eval_ite, Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_sub, Fn.eval_call₁, Fn.eval_one, Fn.eval_zero, hc, fsub_nat, hexField,
    Option.bind_eq_bind]
  rcases Wire.chunk w p with _ | ⟨q, c⟩
  · simp [optNB]
  · simp only [optNB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pi₁_pair, pi₂_pair,
      hexbytesP_nat, Option.bind_some]
    rcases hexbytes c with _ | b
    · simp [optB]
    · simp [optB]

/-- **`decodeWord` in ℕ.** -/
theorem decodeP_nat (n : ℕ) : decodeP.eval ![n] = optB (decodeWord n) := by
  simp only [decodeP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_add, Fn.eval_var, Fn.eval_one,
    Fn.eval_zero, Matrix.cons_val_zero]
  rcases h : decodeWord n with _ | w
  · simp [(wordTestP_nat n).mpr h, optB]
  · have h0 : wordTestP.eval ![n] ≠ 0 := fun h0 => by rw [(wordTestP_nat n).mp h0] at h; cases h
    simp [h0, optB, wordnum_decodeWord h]

/-! ### `numer` -/

theorem num_succ_eq {n : ℕ} (hn : n ≠ 0) : Term.num n =
    .add (.mul Term.two (Term.num (n / 2))) (if n % 2 = 1 then .succ .zero else .zero) := by
  rw [Term.num]
  simp only [hn, ↓reduceIte]

/-- **`numer` gives `n` only at the numeral `n̄`.** -/
theorem num_of_numer (t : Term) : ∀ n, t.numer = some n → t = Term.num n := by
  induction t using Term.numer.induct with
  | case1 =>
    intro n h
    simp only [Term.numer, Option.some.injEq] at h
    subst h
    rw [Term.num]
    simp
  | case2 m inner digit hc ih =>
    intro n h
    rw [Term.numer, ite_true_of hc] at h
    obtain ⟨hm, hd, hnz⟩ := hc
    rcases hi : inner.numer with _ | j
    · simp [hi] at h
    · simp only [hi, Option.map_some, Option.some.injEq] at h
      have e := ih j hi
      subst hm e
      by_cases hn : n = 0
      · exfalso
        have hj : j = 0 := by omega
        have hdz : digit = .zero := by
          rcases hd with hd | hd
          · exact hd
          · simp [hd] at h; omega
        subst hj
        exact hnz ⟨by rw [Term.num]; simp, hdz⟩
      · rw [num_succ_eq hn]
        rcases hd with hd | hd
        · subst hd
          simp only [reduceCtorEq, ↓reduceIte, add_zero] at h
          subst h
          simp
        · subst hd
          simp only [↓reduceIte] at h
          subst h
          simp [show (2 * j + 1) / 2 = j by omega]
  | case3 m inner digit hc =>
    intro n h
    rw [Term.numer, ite_false_of hc] at h
    cases h
  | case4 t h1 h2 =>
    intro n h
    unfold Term.numer at h
    split at h
    · exact absurd rfl h1
    · exact absurd rfl (h2 _ _ _)
    · cases h

theorem lt_two_pow_num : ∀ n : ℕ, n < 2 ^ (Term.num n).encode.length := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      exact Nat.two_pow_pos _
    · have h := ih (n / 2) (by omega)
      rw [num_succ_eq hn]
      simp only [Term.encode, List.length_append]
      generalize (Term.num (n / 2)).encode.length = L at h ⊢
      have : 2 ^ (L + 1) ≤ 2 ^ (List.length b!"3" + (List.length b!"4" +
          ((Term.two).encode.length + L) + ((if n % 2 = 1 then Term.succ .zero else .zero :
            Term)).encode.length)) := Nat.pow_le_pow_right (by norm_num) (by simp; omega)
      rw [pow_succ] at this
      omega

theorem le_wordnum_num (n : ℕ) : n ≤ wordnum (Term.num n).encode :=
  calc n ≤ 2 ^ (Term.num n).encode.length := (lt_two_pow_num n).le
    _ ≤ 256 ^ (Term.num n).encode.length := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ wordnum (Term.num n).encode := (wordnum_bounds _).1

theorem numcode_eq_iff (t : Term) (m : ℕ) :
    wordnum (Term.num m).encode = wordnum t.encode ↔ t.numer = some m := by
  constructor
  · intro h
    rw [← Syn.tencode_injective (wordnum_injective h), Term.numer_num]
  · intro h
    rw [← num_of_numer t m h]

theorem numerG_nat (t : Term) : ∀ m, numerG.eval ![m, wordnum t.encode] =
    match t.numer with
    | some n => if n < m then n + 1 else 0
    | none => 0
  | 0 => by
    simp only [numerG, Fn.eval_prec_zero, Fn.eval_zero]
    split <;> simp
  | m + 1 => by
    have h1 : numerG.eval ![m + 1, wordnum t.encode] =
        if wordnum (Term.num m).encode = wordnum t.encode then m + 1
        else numerG.eval ![m, wordnum t.encode] := by
      simp only [numerG, Fn.eval_prec_succ, eval_ifEq₂_nat, Fn.eval_call₁, Fn.eval_var,
        Fn.eval_add, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, numcodeP_nat]
    rw [h1]
    simp only [numcode_eq_iff]
    rw [numerG_nat t m]
    rcases t.numer with _ | n
    · simp
    · by_cases hm : n = m
      · subst hm; simp
      · simp only [Option.some.injEq]
        rw [ite_false_of hm]
        by_cases hlt : n < m
        · simp [hlt, show n < m + 1 by omega]
        · simp [hlt, show ¬ n < m + 1 by omega]

/-- **`numer` in ℕ.** -/
theorem numerP_nat (t : Term) : numerP.eval ![wordnum t.encode] = optN t.numer := by
  simp only [numerP, Fn.eval_call₂, Fn.eval_add, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero]
  rw [numerG_nat]
  rcases h : t.numer with _ | n
  · rfl
  · have := le_wordnum_num n
    rw [← num_of_numer t n h] at this
    simp [optN, show n < wordnum t.encode + 1 by omega]

end Nat

end WireProg

end CDEBot.Arith
