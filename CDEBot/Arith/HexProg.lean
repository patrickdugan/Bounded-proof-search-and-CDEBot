import CDEBot.Arith.Wire

/-!
# The hexadecimal field as a program (M20b)

`xfieldP` prints the field `X(b)` of the wire format: two lowercase hexadecimal digits per byte,
then `.`. `xfieldP_nat` gives its value in ℕ. The printers of certificate schemes print every end
field with `X`, so inside a model of PA a scheme's certificate is assembled with this program.

* `hcP`: one digit (`hexChar`);
* `hpairP`: the two-byte word of the digits of one byte;
* `hexG`: the digits of the first `j` bytes;
* `xfieldP`: all digits, then `.`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ltP c256 wordC)
open WireProg (byteAt)

namespace HexProg

/-! ## Programs -/

section Programs

variable {k : ℕ}

/-- One lowercase hexadecimal digit, for a value below `16` (`hexChar`). -/
def hcP (n : Fn k) : Fn k := .ite (ltP n (.num 10)) (.add (.num 48) n) (.add (.num 87) n)

/-- The two-byte word of the hexadecimal digits of a byte. -/
def hpairP (b : Fn k) : Fn k :=
  .add (.mul (.add c256 (hcP (.div b (.num 16)))) c256) (hcP (.mod b (.num 16)))

/-- The digits of the first `j` bytes (inputs `j`, `u`). -/
def hexG : Fn 2 := .prec (wordC []) (.cat (.var 0) (hpairP (byteAt (.var 2) (.var 1))))

/-- **`X(b)`**: the hexadecimal field of the word coded by `u` (input `u`). -/
def xfieldP : Fn 1 := .cat (.call₂ hexG (.len (.var 0)) (.var 0)) (wordC [46])

end Programs

/-! ## Values in ℕ -/

section Nat

open TrialC InstProg

variable {k : ℕ}

/-- The digits of a byte, as bytes. -/
def hexPair (c : UInt8) : Bytes := [xfield.hexChar (c.toNat / 16), xfield.hexChar (c.toNat % 16)]

/-- A digit reads back its value and is never the terminator `.`. -/
theorem hexChar_digit : ∀ n, n < 16 → hexDigit (xfield.hexChar n) = n ∧ xfield.hexChar n ≠ 46 := by
  decide

theorem hexChar_toNat {m : ℕ} (hm : m < 16) :
    (xfield.hexChar m).toNat = if m < 10 then 48 + m else 87 + m := by
  unfold xfield.hexChar
  split_ifs <;> simp <;> omega

theorem hcP_nat (n : Fn k) (v : Fin k → ℕ) {m : ℕ} (h : n.eval v = m) (hm : m < 16) :
    (hcP n).eval v = (xfield.hexChar m).toNat := by
  rw [hexChar_toNat hm]
  simp only [hcP, Fn.eval_ite, eval_ltP_nat, Fn.eval_add, eval_num_nat, h]
  split_ifs <;> simp_all

theorem hpairP_nat (b : Fn k) (v : Fin k → ℕ) (c : UInt8) (h : b.eval v = c.toNat) :
    (hpairP b).eval v = wordnum (hexPair c) := by
  have hc := c.toNat_lt
  have h1 : (Fn.div b (Fn.num 16) : Fn k).eval v = c.toNat / 16 := by simp [h]
  have h2 : (Fn.mod b (Fn.num 16) : Fn k).eval v = c.toNat % 16 := by simp [h]
  simp only [hpairP, Fn.eval_add, Fn.eval_mul, eval_c256_nat,
    hcP_nat _ v h1 (by omega), hcP_nat _ v h2 (Nat.mod_lt _ (by norm_num))]
  simp [hexPair, wordnum]
  ring

theorem hexG_nat (b : Bytes) : ∀ j ≤ b.length,
    hexG.eval ![j, wordnum b] = wordnum ((b.take j).map hexPair).flatten
  | 0, _ => by simp [hexG, eval_wordC_nat]
  | j + 1, hj => by
    have h1 : hexG.eval ![j + 1, wordnum b] =
        wcat (hexG.eval ![j, wordnum b]) (wordnum (hexPair (b[j]'(by omega)))) := by
      simp only [hexG, Fn.eval_prec_succ, Fn.eval_cat, Fn.eval_var, Matrix.cons_val_zero]
      rw [hpairP_nat _ _ (b[j]'(by omega))
        (WireProg.byteAt_nat b (i := j) (by omega) _ _ _ (by simp) (by simp))]
    rw [h1, hexG_nat b j (by omega), wcat_nat, catCode_wordnum,
      List.take_succ_eq_append_getElem (by omega), List.map_append, List.flatten_append]
    simp

/-- **`X(b)` in ℕ.** -/
theorem xfieldP_nat (b : Bytes) : xfieldP.eval ![wordnum b] = wordnum (xfield b) := by
  simp only [xfieldP, Fn.eval_cat, Fn.eval_call₂, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero,
    eval_wordC_nat, wlen_wordnum]
  rw [hexG_nat b _ le_rfl, List.take_length, wcat_nat, catCode_wordnum]
  rfl

end Nat

end HexProg

end CDEBot.Arith
