import Foundation.FirstOrder.Arithmetic.HFS.PRF
import CDEBot.Statements.Bytes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# M17a trial, approach C: hand-written Σ₁ definitions in the style of Foundation

The trial benchmark of M17a, written by hand in the style of Foundation's bootstrapping: every
function is a function on an arbitrary model `V` of `IΣ₁`, defined from Foundation's division,
remainder, `exp` and `log` or by a primitive-recursion `PR.Construction`, with a Σ₁ graph written
in Foundation's formula notation and a `Defined` proof.

The functions are the word layer under the budget reader `β` (Section 9.1) and the ground
operations `len`, `cat` and `dec` (Appendix B):

* `pow256`, `pow10`: `256^i` and `10^i`;
* `IsWord`, `wlen`, `wcat`: sentinel word codes, word length and concatenation;
* `rdig`: the byte at position `j` from the right;
* `dec`: the code of the decimal print of `n`;
* `rdec`: `readDecimal` on codes, with `0` for `none` and `n + 1` for `some n`.

The round trip `rdec (dec n) = n + 1` is proved in every model of `IΣ₁`.
-/

namespace CDEBot.Arith.TrialC

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

section Model

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Powers of 256 and of 10 -/

/-- `256^i`. -/
noncomputable def pow256 (i : V) : V := Exp.exp (8 * i)

/-- The graph of `pow256`. -/
def pow256Def : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “y i. !expDef y (8 * i)”

instance pow256_defined : 𝚺ᴬ₀-Function₁ (pow256 : V → V) via pow256Def := .mk fun v ↦ by
  simp [pow256Def, pow256, numeral_eq_natCast]

instance pow256_definable : 𝚺ᴬ₀-Function₁ (pow256 : V → V) := pow256_defined.to_definable

@[simp] lemma pow256_zero : pow256 (0 : V) = 1 := by simp [pow256]

lemma pow256_succ (i : V) : pow256 (i + 1) = 256 * pow256 i := by
  have : 8 * (i + 1) = 8 * i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
  simp only [pow256, this, exp_succ]
  ring

lemma pow256_add (i j : V) : pow256 (i + j) = pow256 i * pow256 j := by
  simp [pow256, mul_add, exp_add]

@[simp] lemma pow256_pos (i : V) : 0 < pow256 i := by simp [pow256]

namespace Pow10

/-- The recursion of `10^i`. -/
def blueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 1”
  succ := .mkSigma “y z i. y = 10 * z”

/-- The recursion of `10^i` in `V`. -/
noncomputable def construction : PR.Construction V blueprint where
  zero _ := 1
  succ _ _ z := 10 * z
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, numeral_eq_natCast]

end Pow10

/-- `10^i`. -/
noncomputable def pow10 (i : V) : V := Pow10.construction.result ![] i

@[simp] lemma pow10_zero : pow10 (0 : V) = 1 := by simp [pow10, Pow10.construction]

@[simp] lemma pow10_succ (i : V) : pow10 (i + 1) = 10 * pow10 i := by
  simp [pow10, Pow10.construction]

/-- The graph of `pow10`. -/
def pow10Def : 𝚺ᴬ₁.Semisentence 2 := Pow10.blueprint.resultDef

instance pow10_defined : 𝚺ᴬ₁-Function₁ (pow10 : V → V) via pow10Def := .mk fun v ↦ by
  simp [Pow10.construction.result_defined_iff, pow10Def, pow10, Matrix.empty_eq]

instance pow10_definable : 𝚺ᴬ₁-Function₁ (pow10 : V → V) := pow10_defined.to_definable

lemma pow10_pos (i : V) : 0 < pow10 i := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ i ih => simpa using mul_pos (show (0 : V) < 10 by norm_num) ih

lemma pow10_add (a c : V) : pow10 (a + c) = pow10 a * pow10 c := by
  induction c using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ c ih => rw [← add_assoc, pow10_succ, pow10_succ, ih]; ring

lemma pow10_le_pow10 {a b : V} (h : a ≤ b) : pow10 a ≤ pow10 b := by
  rcases le_iff_exists_add.mp h with ⟨c, rfl⟩
  rw [pow10_add]
  exact le_mul_of_one_le_right (by simp) (pos_iff_one_le.mp (pow10_pos c))

lemma lt_pow10_self (n : V) : n < pow10 n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    rw [pow10_succ]
    have : 1 ≤ pow10 n := pos_iff_one_le.mp (pow10_pos n)
    calc n + 1 ≤ pow10 n := lt_iff_succ_le.mp ih
      _ < 10 * pow10 n := by
        have : 0 < pow10 n := pow10_pos n
        calc pow10 n = 1 * pow10 n := by ring
          _ < 10 * pow10 n := mul_lt_mul_of_pos_right (by norm_num) this

/-! ## Word codes -/

/-- `x` is a sentinel word code: `256^L ≤ x < 2·256^L` for some `L`. -/
def IsWord (x : V) : Prop := ∃ L ≤ x, pow256 L ≤ x ∧ x < 2 * pow256 L

/-- The predicate `IsWord`. -/
def isWordDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma “x. ∃ L <⁺ x, ∃ p <⁺ x, !pow256Def p L ∧ x < 2 * p”

instance isWord_defined : 𝚺ᴬ₀-Predicate (IsWord : V → Prop) via isWordDef := .mk fun v ↦ by
  simp [isWordDef, IsWord]

instance isWord_definable : 𝚺ᴬ₀-Predicate (IsWord : V → Prop) := isWord_defined.to_definable

lemma lt_pow256 (L : V) : L < pow256 L :=
  lt_of_le_of_lt (le_mul_of_one_le_left (by simp) (by norm_num)) (lt_exp (8 * L))

lemma isWord_of {x L : V} (h₁ : pow256 L ≤ x) (h₂ : x < 2 * pow256 L) : IsWord x :=
  ⟨L, le_of_lt (lt_of_lt_of_le (lt_pow256 L) h₁), h₁, h₂⟩

lemma log_of_word {x L : V} (h₁ : pow256 L ≤ x) (h₂ : x < 2 * pow256 L) : log x = 8 * L :=
  log_eq_of_pos (lt_of_lt_of_le (pow256_pos L) h₁) (exponential_exp (8 * L)) h₁ h₂

open Classical in
/-- The length of a word code, `0` on an invalid code (`len`). -/
noncomputable def wlen (x : V) : V := if IsWord x then log x / 8 else 0

/-- The graph of `wlen`. -/
def wlenDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “y x. (!isWordDef x ∧ ∃ l <⁺ x, !logDef l x ∧ !divDef y l 8) ∨ (¬!isWordDef x ∧ y = 0)”

instance wlen_defined : 𝚺ᴬ₀-Function₁ (wlen : V → V) via wlenDef := .mk fun v ↦ by
  by_cases h : IsWord (v 1) <;> simp [wlenDef, wlen, h, numeral_eq_natCast]

instance wlen_definable : 𝚺ᴬ₀-Function₁ (wlen : V → V) := wlen_defined.to_definable

lemma wlen_of {x L : V} (h₁ : pow256 L ≤ x) (h₂ : x < 2 * pow256 L) : wlen x = L := by
  simp only [wlen, isWord_of h₁ h₂, ↓reduceIte, log_of_word h₁ h₂]
  exact div_mul' L (show (0 : V) < 8 by norm_num)

lemma IsWord.bounds {x : V} (h : IsWord x) : pow256 (wlen x) ≤ x ∧ x < 2 * pow256 (wlen x) := by
  rcases h with ⟨L, _, h₁, h₂⟩
  rw [wlen_of h₁ h₂]
  exact ⟨h₁, h₂⟩

open Classical in
/-- Concatenation of word codes, `0` on an invalid code (`cat`). -/
noncomputable def wcat (a b : V) : V :=
  if IsWord a ∧ IsWord b then (a - 1) * pow256 (wlen b) + b else 0

/-- The graph of `wcat`. -/
def wcatDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “y a b. (!isWordDef a ∧ !isWordDef b ∧ ∃ l <⁺ b, !wlenDef l b ∧ ∃ p <⁺ b, !pow256Def p l ∧
      ∃ a' <⁺ a, !subDef a' a 1 ∧ y = a' * p + b) ∨
    (¬(!isWordDef a ∧ !isWordDef b) ∧ y = 0)”

instance wcat_defined : 𝚺ᴬ₀-Function₂ (wcat : V → V → V) via wcatDef := .mk fun v ↦ by
  by_cases h : IsWord (v 1) ∧ IsWord (v 2)
  · have hb := h.2.bounds.1
    have hl : wlen (v 2) ≤ v 2 := le_trans (le_of_lt (lt_pow256 _)) hb
    simp [wcatDef, wcat, h, hb, hl]
  · by_cases h1 : IsWord (v 1)
    · have h2 : ¬IsWord (v 2) := fun h2 ↦ h ⟨h1, h2⟩
      simp [wcatDef, wcat, h1, h2]
    · simp [wcatDef, wcat, h1]

instance wcat_definable : 𝚺ᴬ₀-Function₂ (wcat : V → V → V) := wcat_defined.to_definable

/-- The byte at position `j` from the right. -/
noncomputable def rdig (x j : V) : V := (x / pow256 j) % 256

/-- The graph of `rdig`. -/
def rdigDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y x j. ∃ p, !pow256Def p j ∧ ∃ q <⁺ x, !divDef q x p ∧ !remDef y q 256”

instance rdig_defined : 𝚺ᴬ₁-Function₂ (rdig : V → V → V) via rdigDef := .mk fun v ↦ by
  simp [rdigDef, rdig, numeral_eq_natCast]

instance rdig_definable : 𝚺ᴬ₁-Function₂ (rdig : V → V → V) := rdig_defined.to_definable

/-! ## Decimal printing -/

namespace DecPre

/-- The recursion of `decPre`. -/
def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y n. y = 1”
  succ := .mkSigma “y z i n. ∃ p, !pow10Def p i ∧ ∃ q, !pow256Def q i ∧
    ∃ a <⁺ n, !divDef a n p ∧ ∃ r <⁺ a, !remDef r a 10 ∧ y = z + (303 + r) * q”

/-- The recursion of `decPre` in `V`. -/
noncomputable def construction : PR.Construction V blueprint where
  zero _ := 1
  succ v i z := z + (303 + (v 0 / pow10 i) % 10) * pow256 i
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, numeral_eq_natCast]

end DecPre

/-- `decPre n i`: the code of the last `i` decimal digits of `n`, with leading zeros. -/
noncomputable def decPre (n i : V) : V := DecPre.construction.result ![n] i

@[simp] lemma decPre_zero (n : V) : decPre n 0 = 1 := by simp [decPre, DecPre.construction]

@[simp] lemma decPre_succ (n i : V) :
    decPre n (i + 1) = decPre n i + (303 + (n / pow10 i) % 10) * pow256 i := by
  simp [decPre, DecPre.construction]

/-- The graph of `decPre`. -/
def decPreDef : 𝚺ᴬ₁.Semisentence 3 := DecPre.blueprint.resultDef.rew (Rew.subst ![#0, #2, #1])

instance decPre_defined : 𝚺ᴬ₁-Function₂ (decPre : V → V → V) via decPreDef := .mk fun v ↦ by
  simp [DecPre.construction.result_defined_iff, decPreDef, decPre, Matrix.constant_eq_singleton]

instance decPre_definable : 𝚺ᴬ₁-Function₂ (decPre : V → V → V) := decPre_defined.to_definable

/-- `d` is the number of decimal digits of `n`. -/
def IsNdig (n d : V) : Prop := 0 < d ∧ n < pow10 d ∧ ∀ e < d, 0 < e → pow10 e ≤ n

lemma ndig_exists_unique (n : V) : ∃! d, IsNdig n d := by
  have hex : ∃ d, n < pow10 (d + 1) :=
    ⟨n, lt_of_lt_of_le (lt_pow10_self n) (pow10_le_pow10 (by simp))⟩
  rcases hex with ⟨x, hx⟩
  rcases InductionOnHierarchy.least_number_sigma 𝚺 1 (P := fun d ↦ n < pow10 (d + 1))
    (by definability) hx with ⟨d, hd, hmin⟩
  refine ⟨d + 1, ⟨by simp, hd, fun e he he0 ↦ ?_⟩, ?_⟩
  · rcases zero_or_succ e with (rfl | ⟨e', rfl⟩)
    · simp at he0
    · exact not_lt.mp (hmin e' (by simpa using he))
  · rintro d' ⟨hd'0, hd', hmin'⟩
    rcases lt_trichotomy d' (d + 1) with (h | h | h)
    · rcases zero_or_succ d' with (rfl | ⟨e, rfl⟩)
      · simp at hd'0
      · exact absurd hd' (hmin e (by simpa using h))
    · exact h
    · exact absurd (hmin' (d + 1) h (by simp)) (not_le.mpr hd)

/-- The number of decimal digits of `n` (at least one). -/
noncomputable def ndig (n : V) : V := Classical.choose! (ndig_exists_unique n)

lemma ndig_spec (n : V) : IsNdig n (ndig n) := Classical.choose!_spec (ndig_exists_unique n)

lemma ndig_eq_iff {n d : V} : d = ndig n ↔ IsNdig n d := Classical.choose!_eq_iff_right _

/-- The graph of `ndig`. -/
def ndigDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “d n. 0 < d ∧ (∃ p, !pow10Def p d ∧ n < p) ∧ ∀ e < d, 0 < e → ∃ q, !pow10Def q e ∧ q ≤ n”

instance ndig_defined : 𝚺ᴬ₁-Function₁ (ndig : V → V) via ndigDef := .mk fun v ↦ by
  simp [ndigDef, ndig_eq_iff, IsNdig]

instance ndig_definable : 𝚺ᴬ₁-Function₁ (ndig : V → V) := ndig_defined.to_definable

/-- The code of the decimal print of `n` (`dec`). -/
noncomputable def dec (n : V) : V := decPre n (ndig n)

/-- The graph of `dec`. -/
def decDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y n. ∃ d, !ndigDef d n ∧ !decPreDef y n d”

instance dec_defined : 𝚺ᴬ₁-Function₁ (dec : V → V) via decDef := .mk fun v ↦ by
  simp [decDef, dec]

instance dec_definable : 𝚺ᴬ₁-Function₁ (dec : V → V) := dec_defined.to_definable

/-! ## Reading decimals -/

namespace DigSum

/-- The recursion of `digSum`. -/
def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y x. y = 0”
  succ := .mkSigma “y z i x. ∃ d, !rdigDef d x i ∧ ∃ p, !pow10Def p i ∧
    ∃ e <⁺ d, !subDef e d 48 ∧ y = z + e * p”

/-- The recursion of `digSum` in `V`. -/
noncomputable def construction : PR.Construction V blueprint where
  zero _ := 0
  succ v i z := z + (rdig (v 0) i - 48) * pow10 i
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, numeral_eq_natCast]

end DigSum

/-- `digSum x i`: the value of the last `i` bytes of `x` read as decimal digits. -/
noncomputable def digSum (x i : V) : V := DigSum.construction.result ![x] i

@[simp] lemma digSum_zero (x : V) : digSum x 0 = 0 := by simp [digSum, DigSum.construction]

@[simp] lemma digSum_succ (x i : V) :
    digSum x (i + 1) = digSum x i + (rdig x i - 48) * pow10 i := by
  simp [digSum, DigSum.construction]

/-- The graph of `digSum`. -/
def digSumDef : 𝚺ᴬ₁.Semisentence 3 := DigSum.blueprint.resultDef.rew (Rew.subst ![#0, #2, #1])

instance digSum_defined : 𝚺ᴬ₁-Function₂ (digSum : V → V → V) via digSumDef := .mk fun v ↦ by
  simp [DigSum.construction.result_defined_iff, digSumDef, digSum, Matrix.constant_eq_singleton]

instance digSum_definable : 𝚺ᴬ₁-Function₂ (digSum : V → V → V) := digSum_defined.to_definable

/-- Every byte of `x` is an ASCII digit. -/
def AllDigits (x : V) : Prop := ∀ j < wlen x, 48 ≤ rdig x j ∧ rdig x j ≤ 57

open Classical in
/-- `readDecimal` on codes: `n + 1` for a nonempty word of ASCII digits with value `n`, and `0`
for anything else. -/
noncomputable def rdec (x : V) : V :=
  if IsWord x ∧ 0 < wlen x ∧ AllDigits x then digSum x (wlen x) + 1 else 0

/-- The graph of `rdec`, with the negative branch written positively (a Δ₁ form). -/
def rdecDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y x. ∃ l, !wlenDef l x ∧
    ((!isWordDef x ∧ 0 < l ∧ (∀ j < l, ∃ d, !rdigDef d x j ∧ 48 ≤ d ∧ d ≤ 57) ∧
        ∃ s, !digSumDef s x l ∧ y = s + 1) ∨
      ((¬!isWordDef x ∨ l = 0 ∨ ∃ j < l, ∃ d, !rdigDef d x j ∧ (d < 48 ∨ 57 < d)) ∧ y = 0))”

lemma rdec_of_pos {x : V} (h : IsWord x ∧ 0 < wlen x ∧ AllDigits x) :
    rdec x = digSum x (wlen x) + 1 := ite_eq_left h

lemma rdec_of_neg {x : V} (h : ¬(IsWord x ∧ 0 < wlen x ∧ AllDigits x)) : rdec x = 0 :=
  ite_eq_right h

set_option linter.flexible false in
instance rdec_defined : 𝚺ᴬ₁-Function₁ (rdec : V → V) via rdecDef := .mk fun v ↦ by
  simp [rdecDef, numeral_eq_natCast]
  by_cases h : IsWord (v 1) ∧ 0 < wlen (v 1) ∧ AllDigits (v 1)
  · rw [rdec_of_pos h]
    have hn : ¬(¬IsWord (v 1) ∨ wlen (v 1) = 0 ∨
        ∃ x < wlen (v 1), rdig (v 1) x < 48 ∨ 57 < rdig (v 1) x) := by
      rintro (h1 | h1 | ⟨x, hx, h1 | h1⟩)
      · exact h1 h.1
      · exact pos_iff_ne_zero.mp h.2.1 h1
      · exact not_le.mpr h1 (h.2.2 x hx).1
      · exact not_le.mpr h1 (h.2.2 x hx).2
    constructor
    · rintro (⟨_, _, _, hv⟩ | ⟨hd, _⟩)
      · exact hv
      · exact absurd hd hn
    · intro hv
      exact Or.inl ⟨h.1, h.2.1, h.2.2, hv⟩
  · rw [rdec_of_neg h]
    have hn : ¬IsWord (v 1) ∨ wlen (v 1) = 0 ∨
        ∃ x < wlen (v 1), rdig (v 1) x < 48 ∨ 57 < rdig (v 1) x := by
      by_cases h1 : IsWord (v 1)
      · by_cases h2 : wlen (v 1) = 0
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ?_)
          by_contra hc
          refine h ⟨h1, pos_iff_ne_zero.mpr h2, fun x hx ↦ ?_⟩
          by_contra hx'
          rw [not_and_or, not_le, not_le] at hx'
          exact hc ⟨x, hx, hx'⟩
      · exact Or.inl h1
    constructor
    · rintro (⟨h1, h2, h3, _⟩ | ⟨_, hv⟩)
      · exact absurd ⟨h1, h2, h3⟩ h
      · exact hv
    · intro hv
      exact Or.inr ⟨hn, hv⟩

/-! ## The round trip in every model -/

lemma le_nine_of_lt_ten {r : V} (h : r < 10) : r ≤ 9 :=
  lt_succ_iff_le.mp (by rwa [show (10 : V) = 9 + 1 by norm_num] at h)

lemma mod_ten_le_nine (a : V) : a % 10 ≤ 9 := le_nine_of_lt_ten (mod_lt _ (by norm_num))

lemma decPre_bounds (n i : V) : pow256 i ≤ decPre n i ∧ decPre n i < 2 * pow256 i := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ i ih =>
    rw [decPre_succ, pow256_succ]
    have hr' : 303 + (n / pow10 i) % 10 ≤ 312 := by
      calc 303 + (n / pow10 i) % 10 ≤ 303 + 9 := by gcongr; exact mod_ten_le_nine _
        _ = 312 := by norm_num
    constructor
    · calc 256 * pow256 i ≤ 303 * pow256 i := by gcongr; norm_num
        _ ≤ (303 + (n / pow10 i) % 10) * pow256 i := by gcongr; simp
        _ ≤ decPre n i + (303 + (n / pow10 i) % 10) * pow256 i := le_add_self
    · calc decPre n i + (303 + (n / pow10 i) % 10) * pow256 i
          < 2 * pow256 i + (303 + (n / pow10 i) % 10) * pow256 i := by gcongr; exact ih.2
        _ ≤ 2 * pow256 i + 312 * pow256 i := by gcongr
        _ ≤ 2 * (256 * pow256 i) := by
          have : (314 : V) ≤ 512 := by norm_num
          calc 2 * pow256 i + 312 * pow256 i = 314 * pow256 i := by ring
            _ ≤ 512 * pow256 i := by gcongr
            _ = 2 * (256 * pow256 i) := by ring

lemma decPre_div (n i : V) : decPre n i / pow256 i = 1 :=
  div_eq_of (by simpa using (decPre_bounds n i).1)
    (by simpa [mul_comm, one_add_one_eq_two] using (decPre_bounds n i).2)

lemma rdig_decPre (n i : V) : ∀ j < i, rdig (decPre n i) j = 48 + (n / pow10 j) % 10 := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ i ih =>
    intro j hj
    set r := (n / pow10 i) % 10 with hr
    have hr10 : r < 10 := mod_lt _ (by norm_num)
    rw [decPre_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hj | rfl
    · obtain ⟨c, hc⟩ : ∃ c, i = j + 1 + c := le_iff_exists_add.mp (succ_le_iff_lt.mpr hj)
      have he : decPre n i + (303 + r) * pow256 i =
          pow256 j * (256 * ((303 + r) * pow256 c)) + decPre n i := by
        rw [hc, pow256_add, pow256_succ]; ring
      rw [rdig, he, div_mul_add_self' _ _ (pow256_pos j), add_comm,
        mod_add_mul' _ _ (by norm_num)]
      exact ih j hj
    · have he : decPre n j + (303 + r) * pow256 j = pow256 j * (303 + r) + decPre n j := by ring
      rw [rdig, he, div_mul_add_self' _ _ (pow256_pos j), decPre_div]
      have h48 : 48 + r < 256 := by
        calc 48 + r < 48 + 10 := by gcongr
          _ ≤ 256 := by norm_num
      have : 303 + r + 1 = (48 + r) + 256 * 1 := by ring
      rw [this, mod_add_mul' _ _ (by norm_num), mod_eq_self_of_lt h48]

lemma mod_pow10_succ (n i : V) :
    n % pow10 (i + 1) = n % pow10 i + ((n / pow10 i) % 10) * pow10 i := by
  set a := pow10 i
  have ha : 0 < a := pow10_pos i
  have h1 := div_add_mod n a
  have h2 := div_add_mod (n / a) 10
  have hr : n % a < a := mod_lt _ ha
  have hr' : (n / a) % 10 ≤ 9 := mod_ten_le_nine _
  have hlt : n % a + (n / a) % 10 * a < 10 * a := by
    calc n % a + (n / a) % 10 * a < a + 9 * a :=
          add_lt_add_of_lt_of_le hr (mul_le_mul_of_nonneg_right hr' (by simp))
      _ = 10 * a := by ring
  have hn : n = n / a / 10 * (10 * a) + (n % a + (n / a) % 10 * a) := by
    calc n = a * (n / a) + n % a := h1.symm
      _ = a * (10 * (n / a / 10) + (n / a) % 10) + n % a := by rw [h2]
      _ = n / a / 10 * (10 * a) + (n % a + (n / a) % 10 * a) := by ring
  rw [pow10_succ]
  conv_lhs => rw [hn]
  exact mod_mul_add_of_lt _ _ hlt

lemma digSum_decPre (n D : V) : ∀ i ≤ D, digSum (decPre n D) i = n % pow10 i := by
  intro i
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ i ih =>
    intro hi
    have hiD : i < D := lt_iff_succ_le.mpr hi
    rw [digSum_succ, ih (le_of_lt hiD), rdig_decPre n D i hiD, mod_pow10_succ]
    simp

/-- **The round trip**: in every model of `IΣ₁`, reading the decimal print of `n` gives `n`. -/
theorem rdec_dec (n : V) : rdec (dec n) = n + 1 := by
  have hs := ndig_spec n
  have hb := decPre_bounds n (ndig n)
  have hw : IsWord (dec n) := isWord_of hb.1 hb.2
  have hl : wlen (dec n) = ndig n := wlen_of hb.1 hb.2
  have hall : AllDigits (dec n) := by
    intro j hj
    rw [hl] at hj
    rw [dec, rdig_decPre n (ndig n) j hj]
    refine ⟨by simp, ?_⟩
    have : (n / pow10 j) % 10 ≤ 9 := mod_ten_le_nine _
    calc 48 + (n / pow10 j) % 10 ≤ 48 + 9 := by gcongr
      _ = 57 := by norm_num
  have hcond : IsWord (dec n) ∧ 0 < wlen (dec n) ∧ AllDigits (dec n) := ⟨hw, hl ▸ hs.1, hall⟩
  rw [rdec_of_pos hcond, hl, dec, digSum_decPre n (ndig n) (ndig n) le_rfl,
    mod_eq_self_of_lt hs.2.1]

end Model

/-! ## Agreement with the frozen definitions in ℕ

At `V = ℕ` the functions above use Foundation's division, remainder, subtraction and `exp`, which
are defined by choice; the first lemmas identify them with Lean's operations on `ℕ`. -/

section Nat

open Bytes

/-- Foundation's `NatCast` on a model, at `ℕ` (the numerals of the model are `Nat.unaryCast`). -/
abbrev fcastInst : NatCast ℕ :=
  @AddMonoidWithOne.toNatCast ℕ (@AddCommMonoidWithOne.toAddMonoidWithOne ℕ
    (@NonAssocSemiring.toAddCommMonoidWithOne ℕ (@Semiring.toNonAssocSemiring ℕ
      (@CommSemiring.toSemiring ℕ instCommSemiring_foundation))))

lemma fcast_nat (m : ℕ) : @Nat.cast ℕ fcastInst m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change @Nat.unaryCast ℕ _ _ _ (m + 1) = m + 1
    rw [Nat.unaryCast]
    change @Nat.cast ℕ fcastInst m + 1 = m + 1
    rw [ih]

@[simp] lemma fofNat_nat (n : ℕ) [n.AtLeastTwo] :
    @OfNat.ofNat ℕ n (@instOfNatAtLeastTwo ℕ n fcastInst _) = n := fcast_nat n

@[simp] lemma fle_nat (a b : ℕ) : @LE.le ℕ instLE_foundation a b ↔ a ≤ b := by
  change a = b ∨ a < b ↔ a ≤ b
  omega

@[simp] lemma fdiv_nat (a b : ℕ) :
    @HDiv.hDiv ℕ ℕ ℕ (@instHDiv ℕ instDiv_foundation) a b = a / b := by
  rcases Nat.eq_zero_or_pos b with (rfl | hb)
  · simp
  · exact div_eq_of (V := ℕ) ((fle_nat _ _).mpr (Nat.mul_div_le a b)) (Nat.lt_mul_div_succ a hb)

@[simp] lemma fmod_nat (a b : ℕ) :
    @HMod.hMod ℕ ℕ ℕ (@instHMod ℕ instMod_foundation) a b = a % b := by
  have h := div_add_mod (V := ℕ) a b
  rw [fdiv_nat] at h
  generalize @HMod.hMod ℕ ℕ ℕ (@instHMod ℕ instMod_foundation) a b = m at h ⊢
  have h' := Nat.div_add_mod a b
  change b * (a / b) + m = a at h
  omega

@[simp] lemma fsub_nat (a b : ℕ) :
    @HSub.hSub ℕ ℕ ℕ (@instHSub ℕ instSub_foundation) a b = a - b := by
  rcases le_or_gt b a with (h | h)
  · have := sub_spec_of_ge (V := ℕ) ((fle_nat b a).mpr h)
    generalize @HSub.hSub ℕ ℕ ℕ (@instHSub ℕ instSub_foundation) a b = m at this ⊢
    change a = b + m at this
    omega
  · have := sub_spec_of_lt (V := ℕ) h
    generalize @HSub.hSub ℕ ℕ ℕ (@instHSub ℕ instSub_foundation) a b = m at this ⊢
    change m = 0 at this
    omega

lemma exp_nat (n : ℕ) : (Exp.exp n : ℕ) = 2 ^ n := by
  induction n with
  | zero => exact exp_zero
  | succ n ih =>
    have h := exp_succ (V := ℕ) n
    simp only [fofNat_nat] at h
    calc (Exp.exp (n + 1) : ℕ) = 2 * Exp.exp n := h
      _ = 2 ^ (n + 1) := by rw [ih, pow_succ, mul_comm]

@[simp] lemma pow256_nat (i : ℕ) : pow256 i = 256 ^ i := by
  have : pow256 i = (Exp.exp (8 * i) : ℕ) := by simp only [pow256, fofNat_nat]
  rw [this, exp_nat, pow_mul]
  norm_num

@[simp] lemma pow10_nat (i : ℕ) : pow10 i = 10 ^ i := by
  induction i with
  | zero => exact pow10_zero
  | succ i ih =>
    have h := pow10_succ (V := ℕ) i
    simp only [fofNat_nat] at h
    calc pow10 (i + 1) = 10 * pow10 i := h
      _ = 10 ^ (i + 1) := by rw [ih, pow_succ, mul_comm]

lemma rdig_nat (x j : ℕ) : rdig x j = x / 256 ^ j % 256 := by
  simp only [rdig, pow256_nat, fdiv_nat, fmod_nat, fofNat_nat]

/-! ### Word codes -/

lemma wordnum_bounds (w : Bytes) :
    256 ^ w.length ≤ wordnum w ∧ wordnum w < 2 * 256 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [wordnum]
  | append_singleton w c ih =>
    rw [wordnum_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have hc := UInt8.toNat_lt c
    generalize 256 ^ w.length = P at ih ⊢
    omega

lemma exists_wordnum {L x : ℕ} (h₁ : 256 ^ L ≤ x) (h₂ : x < 2 * 256 ^ L) :
    ∃ w : Bytes, wordnum w = x := by
  induction L generalizing x with
  | zero => exact ⟨[], by simp [wordnum]; omega⟩
  | succ L ih =>
    rw [pow_succ] at h₁ h₂
    obtain ⟨w, hw⟩ := ih (x := x / 256)
      (by rw [Nat.le_div_iff_mul_le (by norm_num)]; exact h₁)
      (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
    refine ⟨w ++ [UInt8.ofNat (x % 256)], ?_⟩
    rw [wordnum_append_singleton, hw, UInt8.toNat_ofNat']
    omega

lemma isWord_nat_iff {x : ℕ} : IsWord x ↔ ∃ w : Bytes, wordnum w = x := by
  constructor
  · rintro ⟨L, _, h₁, h₂⟩
    simp only [pow256_nat, fle_nat, fofNat_nat] at h₁ h₂
    exact exists_wordnum h₁ h₂
  · rintro ⟨w, rfl⟩
    exact isWord_of (L := w.length) (by simpa using (wordnum_bounds w).1)
      (by simpa using (wordnum_bounds w).2)

lemma wlen_wordnum (w : Bytes) : wlen (wordnum w) = w.length :=
  wlen_of (by simpa using (wordnum_bounds w).1) (by simpa using (wordnum_bounds w).2)

/-- **Ground operation `len`**: `wlen` agrees with the length of the decoded word. -/
theorem wlen_nat (x : ℕ) : wlen x = (numword x).length := by
  by_cases h : IsWord x
  · obtain ⟨w, rfl⟩ := isWord_nat_iff.mp h
    rw [wlen_wordnum, numword_wordnum]
  · have hd : decodeWord x = none := by
      rcases hx : decodeWord x with (_ | w)
      · rfl
      · exact absurd (isWord_nat_iff.mpr ⟨w, wordnum_decodeWord hx⟩) h
    rw [show wlen x = 0 from ite_eq_right h, numword, hd]
    rfl

/-! ### Decimal printing -/

lemma decPre_succ_nat (n i : ℕ) :
    decPre n (i + 1) = decPre n i + (303 + n / 10 ^ i % 10) * 256 ^ i := by
  have := decPre_succ (V := ℕ) n i
  simp only [pow10_nat, fdiv_nat, fmod_nat, pow256_nat, fofNat_nat] at this
  exact this

lemma decPre_zero_nat (n : ℕ) : decPre n 0 = 1 := decPre_zero (V := ℕ) n

lemma decPre_nat_cons (k : ℕ) :
    ∀ n : ℕ, decPre n (k + 1) = 256 * decPre (n / 10) k + (48 + n % 10) := by
  induction k with
  | zero =>
    intro n
    rw [decPre_succ_nat, decPre_zero_nat, decPre_zero_nat]
    simp only [pow_zero, Nat.div_one, mul_one]
    omega
  | succ k ih =>
    intro n
    rw [decPre_succ_nat, ih, decPre_succ_nat, Nat.div_div_eq_div_mul, ← pow_succ']
    ring

lemma wordnum_decimal (n : ℕ) : wordnum (decimal n) = decPre n (decimal n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decimal]
    split
    · rename_i hn
      have hw := wordnum_append_singleton [] (digitByte n)
      rw [List.nil_append, toNat_digitByte hn] at hw
      rw [hw, List.length_singleton, decPre_nat_cons, decPre_zero_nat, Nat.mod_eq_of_lt hn]
      rfl
    · rename_i hn
      rw [wordnum_append_singleton, toNat_digitByte (Nat.mod_lt _ (by norm_num)),
        ih (n / 10) (by omega), List.length_append, List.length_singleton, decPre_nat_cons]

lemma decimal_bounds (n : ℕ) :
    n < 10 ^ (decimal n).length ∧ ∀ e, 0 < e → e < (decimal n).length → 10 ^ e ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decimal]
    split
    · rename_i hn
      simp only [List.length_singleton, pow_one]
      exact ⟨hn, fun e he he' ↦ absurd he' (by omega)⟩
    · rename_i hn
      obtain ⟨ih₁, ih₂⟩ := ih (n / 10) (by omega)
      simp only [List.length_append, List.length_singleton]
      refine ⟨?_, fun e he he' ↦ ?_⟩
      · rw [pow_succ]
        omega
      · rcases Nat.lt_or_ge 1 e with (h | h)
        · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          have := ih₂ e' (by omega) (by omega)
          rw [pow_succ]
          omega
        · obtain rfl : e = 1 := by omega
          omega

lemma ndig_nat (n : ℕ) : ndig n = (decimal n).length := by
  symm
  apply ndig_eq_iff.mpr
  obtain ⟨h₁, h₂⟩ := decimal_bounds n
  refine ⟨List.length_pos_of_ne_nil (decimal_ne_nil n), by rw [pow10_nat]; exact h₁,
    fun e he he0 ↦ by rw [pow10_nat, fle_nat]; exact h₂ e he0 he⟩

/-- **Ground operation `dec`**: `dec` is the code of the decimal print. -/
theorem dec_nat (n : ℕ) : dec n = wordnum (decimal n) := by
  rw [dec, ndig_nat, wordnum_decimal]

/-! ### Reading decimals -/

lemma rdig_cons_zero (a c : ℕ) (hc : c < 256) : rdig (256 * a + c) 0 = c := by
  rw [rdig_nat]
  omega

lemma rdig_cons_succ (a c j : ℕ) (hc : c < 256) : rdig (256 * a + c) (j + 1) = rdig a j := by
  rw [rdig_nat, rdig_nat, pow_succ', ← Nat.div_div_eq_div_mul]
  congr 2
  omega

lemma digSum_succ_nat (x i : ℕ) :
    digSum x (i + 1) = digSum x i + (rdig x i - 48) * 10 ^ i := by
  have := digSum_succ (V := ℕ) x i
  simp only [pow10_nat, fsub_nat, fofNat_nat] at this
  exact this

lemma digSum_zero_nat (x : ℕ) : digSum x 0 = 0 := digSum_zero (V := ℕ) x

lemma digSum_cons (a c : ℕ) (hc : c < 256) :
    ∀ k, digSum (256 * a + c) (k + 1) = (c - 48) + 10 * digSum a k := by
  intro k
  induction k with
  | zero =>
    rw [digSum_succ_nat, rdig_cons_zero a c hc, digSum_zero_nat, digSum_zero_nat]
    simp
  | succ k ih =>
    rw [digSum_succ_nat, ih, rdig_cons_succ a c k hc, digSum_succ_nat, pow_succ']
    ring

lemma digSum_wordnum (w : Bytes) : digSum (wordnum w) w.length = evalDigits w := by
  induction w using List.reverseRecOn with
  | nil => exact digSum_zero_nat _
  | append_singleton w c ih =>
    rw [wordnum_append_singleton, List.length_append, List.length_singleton,
      digSum_cons _ _ (UInt8.toNat_lt c), ih, evalDigits_append_singleton, digitVal]
    ring

lemma allDigits_nat (x : ℕ) :
    AllDigits x ↔ ∀ j < wlen x, 48 ≤ rdig x j ∧ rdig x j ≤ 57 := by
  simp only [AllDigits, fle_nat, fofNat_nat]

lemma allDigits_wordnum (w : Bytes) : AllDigits (wordnum w) ↔ w.all isDigit = true := by
  rw [allDigits_nat, wlen_wordnum]
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w c ih =>
    simp only [wordnum_append_singleton, List.length_append, List.length_singleton,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, ← ih]
    have hc := UInt8.toNat_lt c
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have := h (j + 1) (by omega)
        rwa [rdig_cons_succ _ _ _ hc] at this
      · have := h 0 (by omega)
        rw [rdig_cons_zero _ _ hc] at this
        simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
        exact this
    · rintro ⟨h, hd⟩ j hj
      rcases j with (_ | j)
      · rw [rdig_cons_zero _ _ hc]
        simpa only [isDigit, Bool.and_eq_true, decide_eq_true_eq] using hd
      · rw [rdig_cons_succ _ _ _ hc]
        exact h j (by omega)

/-- **`readDecimal` on codes**: `rdec` agrees with `readDecimal` on every word code. -/
theorem rdec_wordnum (w : Bytes) : rdec (wordnum w) = (readDecimal w).elim 0 (· + 1) := by
  have hw : IsWord (wordnum w) := isWord_nat_iff.mpr ⟨w, rfl⟩
  by_cases h : w ≠ [] ∧ w.all isDigit = true
  · have hc : IsWord (wordnum w) ∧ 0 < wlen (wordnum w) ∧ AllDigits (wordnum w) :=
      ⟨hw, by rw [wlen_wordnum]; exact List.length_pos_of_ne_nil h.1,
        (allDigits_wordnum w).mpr h.2⟩
    rw [rdec_of_pos hc, wlen_wordnum, digSum_wordnum, readDecimal, ite_eq_left h]
    rfl
  · have hc : ¬(IsWord (wordnum w) ∧ 0 < wlen (wordnum w) ∧ AllDigits (wordnum w)) := by
      rintro ⟨_, h₂, h₃⟩
      rw [wlen_wordnum] at h₂
      exact h ⟨List.ne_nil_of_length_pos h₂, (allDigits_wordnum w).mp h₃⟩
    rw [rdec_of_neg hc, readDecimal, ite_eq_right h]
    rfl

/-- The round trip in ℕ, recovered from the internal one: a check that the two readings agree. -/
example (n : ℕ) : readDecimal (decimal n) = some n := by
  have h := rdec_dec (V := ℕ) n
  rw [dec_nat, rdec_wordnum] at h
  rcases hr : readDecimal (decimal n) with (_ | m)
  · rw [hr] at h
    exact absurd h (by simp [Option.elim])
  · rw [hr] at h
    simp only [Option.elim] at h
    rw [show m = n by omega]

end Nat

end CDEBot.Arith.TrialC
