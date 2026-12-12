import CDEBot.Arith.HexProg
import CDEBot.Arith.WordModel

/-!
# The wire fields inside a model (M20b)

The field readers of the wire format on words of an arbitrary model of `IΣ₁`, where a field may
sit at a nonstandard position of a nonstandard word:

* `prefM`: the first `n` bytes of a word, with `prefM_succ` adding one byte;
* `HasAt W X p`: the word `X` sits in `W` at position `p`; `hasAt_wcat_left`,
  `hasAt_wcat_right`, `HasAt.trans`;
* `sliceM_hasAt`: `sliceP` cuts a word back out of a window;
* `sepM_eq`: `sepP` finds the first separator at or after a position;
* `hexFieldM_hasAt`: **a hexadecimal field reads back its bytes**, the model companion of
  `hexField_xfield`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)

namespace TrialC

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance byteM_defined : 𝚺ᴬ₁-Function₂ (byteM : V → V → V) via InstProg.byteP.graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance byteM_definable : 𝚺ᴬ₁-Function₂ (byteM : V → V → V) := byteM_defined.to_definable

theorem byteM_lt (a i : V) : byteM a i < 256 := by
  rw [byteM_eq]; exact mod_lt _ (by norm_num)

/-- The byte at a position of a standard word. -/
theorem byteM_cast (w : Bytes) {i : ℕ} (hi : i < w.length) :
    byteM ((wordnum w : ℕ) : V) (i : V) = ((w[i]).toNat : V) := by
  rw [byteM, ← InstProg.eval_cast₂, InstProg.byteP_nat w hi]

/-! ## Prefixes -/

/-- The first `n` bytes of a word. -/
noncomputable def prefM (a n : V) : V := a / pow256 (wlen a - n)

theorem prefM_spec {a n : V} (ha : IsWord a) (hn : n ≤ wlen a) :
    IsWord (prefM a n) ∧ wlen (prefM a n) = n := by
  obtain ⟨c, hc, hc'⟩ := ha.split
  obtain ⟨t, ht⟩ := le_iff_exists_add.mp hn
  have e : wlen a - n = t := by rw [ht, add_tsub_cancel_left]
  have hc2 : c < pow256 n * pow256 t := by rw [← pow256_add, ← ht]; exact hc'
  refine isWord_iff_split (c := c / pow256 t) ?_ (div_lt_of_lt_mul hc2)
  rw [prefM, e]
  conv_lhs => rw [hc, ht, pow256_add]
  exact div_mul_add_self _ _ (pow256_pos t)

theorem isWord_prefM {a n : V} (ha : IsWord a) (hn : n ≤ wlen a) : IsWord (prefM a n) :=
  (prefM_spec ha hn).1

theorem wlen_prefM {a n : V} (ha : IsWord a) (hn : n ≤ wlen a) : wlen (prefM a n) = n :=
  (prefM_spec ha hn).2

theorem prefM_zero {a : V} (ha : IsWord a) : prefM a 0 = 1 := by
  rw [prefM, tsub_zero, div_pow256_wlen ha]

theorem prefM_wlen (a : V) : prefM a (wlen a) = a := by
  rw [prefM, tsub_self, pow256_zero, Arithmetic.div_one]

theorem pow256_one : pow256 (1 : V) = 256 := by simpa using pow256_succ (0 : V)

/-- The one-byte word of a byte. -/
theorem byte_word {b : V} (hb : b < 256) : IsWord (256 + b) ∧ wlen (256 + b) = 1 :=
  isWord_iff_split (L := 1) (by rw [pow256_one]) (by rw [pow256_one]; exact hb)

/-- **A prefix grows by one byte.** -/
theorem prefM_succ {a n : V} (ha : IsWord a) (hn : n < wlen a) :
    prefM a (n + 1) = wcat (prefM a n) (256 + byteM a n) := by
  obtain ⟨t, ht, ht'⟩ := sub_one_sub_of_lt hn
  have e1 : wlen a - (n + 1) = t := by rw [ht, add_tsub_cancel_left]
  have e2 : wlen a - n = t + 1 := by
    rw [ht, show n + 1 + t = t + 1 + n by ring, add_tsub_cancel_right]
  set q := a / pow256 t with hq
  have hp : prefM a n = q / 256 := by
    rw [prefM, e2, pow256_succ, mul_comm, Arithmetic.div_mul]
  have hb : byteM a n = q % 256 := by rw [byteM_eq, ht']
  have hw := prefM_spec ha (le_of_lt hn)
  obtain ⟨hw1, hw2⟩ := byte_word (byteM_lt a n)
  rw [prefM, e1, ← hq, wcat_eq hw.1 hw1, hw2, hp, hb, pow256_one]
  have h1 : 1 ≤ q / 256 := by rw [← hp]; exact one_le_of_isWord hw.1
  calc q = 256 * (q / 256) + q % 256 := (div_add_mod q 256).symm
    _ = (q / 256 - 1) * 256 + (256 + q % 256) := by
      obtain ⟨r, hr⟩ : ∃ r, q / 256 = r + 1 := ⟨q / 256 - 1, (tsub_add_cancel_of_le h1).symm⟩
      rw [hr, add_tsub_cancel_right]; ring

/-! ## Windows -/

/-- The word `X` sits in the word `W` at position `p`. -/
def HasAt (W X p : V) : Prop := p + wlen X ≤ wlen W ∧ ∀ i < wlen X, byteM W (p + i) = byteM X i

theorem hasAt_self (X : V) : HasAt X X 0 := ⟨by simp, fun i _ => by simp⟩

theorem hasAt_wcat_left {a b : V} (ha : IsWord a) (hb : IsWord b) : HasAt (wcat a b) a 0 :=
  ⟨by rw [zero_add, wlen_wcat ha hb]; exact le_self_add,
    fun i hi => by rw [zero_add]; exact byteM_wcat_left ha hb hi⟩

theorem hasAt_wcat_right {a b : V} (ha : IsWord a) (hb : IsWord b) :
    HasAt (wcat a b) b (wlen a) :=
  ⟨by rw [wlen_wcat ha hb], fun _ hi => byteM_wcat_right ha hb hi⟩

theorem HasAt.trans {W X Y p q : V} (h1 : HasAt W X p) (h2 : HasAt X Y q) :
    HasAt W Y (p + q) := by
  refine ⟨le_trans (by rw [add_assoc]; exact (add_le_add_iff_left p).mpr h2.1) h1.1,
    fun i hi => ?_⟩
  rw [add_assoc, h1.2 _ (lt_of_lt_of_le ((add_lt_add_iff_left q).mpr hi) h2.1), h2.2 _ hi]

theorem HasAt.lt {W X p i : V} (h : HasAt W X p) (hi : i < wlen X) : p + i < wlen W :=
  lt_of_lt_of_le ((add_lt_add_iff_left p).mpr hi) h.1

end TrialC

namespace WireProg

open TrialC
open InstProg (eval_ifEq₂ eval_ltP eval_c256 sub_add_sub_eq_zero)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Slices -/

/-- The slice after `j` steps. -/
noncomputable def sliceGM (j a pq : V) : V := sliceG.eval ![j, a, pq]

/-- **The bytes from `p` to `q`**, in a model. -/
noncomputable def sliceM (a p q : V) : V := sliceP.eval ![a, p, q]

instance sliceGM_defined : 𝚺ᴬ₁-Function₃ (sliceGM : V → V → V → V) via sliceG.graph :=
  Fn.defined₃ _ fun _ _ _ ↦ rfl

instance sliceGM_definable : 𝚺ᴬ₁-Function₃ (sliceGM : V → V → V → V) :=
  sliceGM_defined.to_definable

instance prefM_definable : 𝚺ᴬ₁-Function₂ (prefM : V → V → V) := by
  unfold prefM; definability

@[simp] theorem sliceGM_zero (a pq : V) : sliceGM 0 a pq = 1 := by
  simp [sliceGM, sliceG, InstProg.eval_wordC, wordnum]

theorem sliceGM_succ (j a p q : V) : sliceGM (j + 1) a ⟪p, q⟫ =
    if p ≤ j ∧ j < q then wcat (sliceGM j a ⟪p, q⟫) (256 + byteM a j)
    else sliceGM j a ⟪p, q⟫ := by
  by_cases h1 : p ≤ j <;> by_cases h2 : j < q <;>
    simp [sliceGM, sliceG, byteAt, byteM, h1, h2, lt_succ_iff_le]

theorem sliceM_eq (a p q : V) : sliceM a p q = sliceGM (wlen a) a ⟪p, q⟫ := by
  simp [sliceM, sliceP, sliceGM]

/-- **A slice cuts a word back out of a window.** -/
theorem sliceM_hasAt {W X p : V} (hX : IsWord X) (h : HasAt W X p) :
    sliceM W p (p + wlen X) = X := by
  have key : ∀ j, j ≤ p + wlen X → sliceGM j W ⟪p, p + wlen X⟫ = prefM X (j - p) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => intro _; rw [sliceGM_zero, zero_tsub, prefM_zero hX]
    case succ j ih =>
      intro hj
      have hj' : j < p + wlen X := succ_le_iff_lt.mp hj
      rw [sliceGM_succ, ih (le_of_lt hj')]
      by_cases hp : p ≤ j
      · obtain ⟨i, rfl⟩ := le_iff_exists_add.mp hp
        have hi : i < wlen X := lt_of_add_lt_add_left hj'
        rw [ite_eq_left ⟨le_self_add, hj'⟩, add_tsub_cancel_left, add_assoc, add_tsub_cancel_left,
          h.2 i hi, prefM_succ hX hi]
      · have hjp : j + 1 ≤ p := succ_le_iff_lt.mpr (not_le.mp hp)
        rw [ite_eq_right (fun hh => hp hh.1), tsub_eq_zero_of_le (le_of_lt (not_le.mp hp)),
          tsub_eq_zero_of_le hjp]
  have key2 : ∀ j, sliceGM (p + wlen X + j) W ⟪p, p + wlen X⟫ = X := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => rw [add_zero, key _ le_rfl, add_tsub_cancel_left, prefM_wlen]
    case succ j ih =>
      rw [← add_assoc, sliceGM_succ, ite_eq_right (fun hh => not_lt.mpr le_self_add hh.2), ih]
  obtain ⟨j, hj⟩ := le_iff_exists_add.mp h.1
  rw [sliceM_eq, hj, key2]

/-! ## Separators -/

/-- The separator scan after `j` steps. -/
noncomputable def sepGM (j a pc : V) : V := sepG.eval ![j, a, pc]

/-- **`sep`**, in a model. -/
noncomputable def sepM (a p c : V) : V := sepP.eval ![a, p, c]

instance sepGM_defined : 𝚺ᴬ₁-Function₃ (sepGM : V → V → V → V) via sepG.graph :=
  Fn.defined₃ _ fun _ _ _ ↦ rfl

instance sepGM_definable : 𝚺ᴬ₁-Function₃ (sepGM : V → V → V → V) :=
  sepGM_defined.to_definable

@[simp] theorem sepGM_zero (a pc : V) : sepGM 0 a pc = wlen a := by simp [sepGM, sepG]

theorem sepGM_succ (j a p c : V) : sepGM (j + 1) a ⟪p, c⟫ =
    if p ≤ wlen a - 1 - j then
      (if byteM a (wlen a - 1 - j) = c then wlen a - 1 - j else sepGM j a ⟪p, c⟫)
    else sepGM j a ⟪p, c⟫ := by
  by_cases h1 : p ≤ wlen a - 1 - j <;> by_cases h2 : byteM a (wlen a - 1 - j) = c <;>
    simp only [byteM] at h2 <;> simp [sepGM, sepG, byteAt, byteM, h1, h2, lt_succ_iff_le]

theorem sepM_eq_sepGM (a p c : V) : sepM a p c = sepGM (wlen a) a ⟪p, c⟫ := by
  simp [sepM, sepP, sepGM]

/-- **The first separator**: if `t ≥ p` holds `c` and no byte from `p` to `t` does, `sep` finds
`t`. -/
theorem sepM_eq {W p c t : V} (hpt : p ≤ t) (ht : t < wlen W) (hc : byteM W t = c)
    (hne : ∀ i, p ≤ i → i < t → byteM W i ≠ c) : sepM W p c = t := by
  obtain ⟨s, hs⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr ht)
  have key : ∀ j, j ≤ wlen W → s + 1 ≤ j → sepGM j W ⟪p, c⟫ = t := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => intro _ h; exact absurd h (not_le.mpr (lt_of_lt_of_le one_pos le_add_self))
    case succ j ih =>
      intro hj hsj
      obtain ⟨i, hi⟩ := le_iff_exists_add.mp hj
      have hidx : wlen W - 1 - j = i := by
        rw [hi, show j + 1 + i = i + j + 1 by ring, add_tsub_cancel_right, add_tsub_cancel_right]
      have hij : i + j = t + s := by
        have : i + j + 1 = t + s + 1 :=
          calc i + j + 1 = j + 1 + i := by ring
            _ = wlen W := hi.symm
            _ = t + 1 + s := hs
            _ = t + s + 1 := by ring
        exact add_right_cancel this
      rw [sepGM_succ, hidx]
      rcases eq_or_lt_of_le (le_of_add_le_add_right hsj) with hsj' | hsj'
      · -- the scan reaches `t`
        have hit : i = t := by rw [← hsj'] at hij; exact add_right_cancel hij
        rw [hit, ite_eq_left hpt, ite_eq_left hc]
      · -- the scan is below `t`
        have hlt : i < t := by
          by_contra hh
          have := add_lt_add_of_le_of_lt (not_lt.mp hh) hsj'
          rw [hij] at this
          exact _root_.lt_irrefl _ this
        rw [ih (le_of_lt (succ_le_iff_lt.mp hj)) (succ_le_iff_lt.mpr hsj')]
        by_cases hpi : p ≤ i
        · rw [ite_eq_left hpi, ite_eq_right (hne i hpi hlt)]
        · rw [ite_eq_right hpi]
  have hsW : s + 1 ≤ wlen W := by rw [hs, show t + 1 + s = t + (s + 1) by ring]; exact le_add_self
  rw [sepM_eq_sepGM, key _ le_rfl hsW]

end WireProg

/-! ## Hexadecimal fields -/

namespace HexProg

open TrialC
open WireProg (sliceM sepM sliceM_hasAt sepM_eq hdP hbG hexbytesP chunkP hexFieldP sepP sliceP
  byteAt)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The digits of the first `j` bytes, in a model. -/
noncomputable def hexGM (j u : V) : V := hexG.eval ![j, u]

/-- **`X(u)`**, in a model. -/
noncomputable def xfieldM (u : V) : V := xfieldP.eval ![u]

/-- The digit of the high half of a byte. -/
noncomputable def hiM (b : V) : V := (hcP (.div (.var 0) (.num 16)) : Fn 1).eval ![b]

/-- The digit of the low half of a byte. -/
noncomputable def loM (b : V) : V := (hcP (.mod (.var 0) (.num 16)) : Fn 1).eval ![b]

/-- The value of a hexadecimal digit, `16` for a non-digit, in a model. -/
noncomputable def hdM (b : V) : V := (hdP (.var 0) : Fn 1).eval ![b]

/-- The hexadecimal pairs after `j` steps, in a model. -/
noncomputable def hbGM (j c : V) : V := hbG.eval ![j, c]

/-- **`hexbytes`**, in a model. -/
noncomputable def hexbytesM (c : V) : V := hexbytesP.eval ![c]

/-- **`chunk`**, in a model. -/
noncomputable def chunkM (a p : V) : V := chunkP.eval ![a, p]

/-- **`hexField`**, in a model. -/
noncomputable def hexFieldM (a p : V) : V := hexFieldP.eval ![a, p]

instance hexGM_defined : 𝚺ᴬ₁-Function₂ (hexGM : V → V → V) via hexG.graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance hexGM_definable : 𝚺ᴬ₁-Function₂ (hexGM : V → V → V) := hexGM_defined.to_definable

instance hiM_definable : 𝚺ᴬ₁-Function₁ (hiM : V → V) :=
  (Fn.defined₁ (hcP (.div (.var 0) (.num 16))) fun _ ↦ rfl).to_definable

instance loM_definable : 𝚺ᴬ₁-Function₁ (loM : V → V) :=
  (Fn.defined₁ (hcP (.mod (.var 0) (.num 16))) fun _ ↦ rfl).to_definable

instance hbGM_defined : 𝚺ᴬ₁-Function₂ (hbGM : V → V → V) via hbG.graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance hbGM_definable : 𝚺ᴬ₁-Function₂ (hbGM : V → V → V) := hbGM_defined.to_definable

/-! ### Standard bytes -/

/-- **Every byte is standard.** -/
theorem byteM_std (a i : V) : ∃ c : UInt8, byteM a i = ((c.toNat : ℕ) : V) := by
  have h := byteM_lt a i
  obtain ⟨m, hm⟩ := eq_nat_of_lt_nat (n := 256) (by simpa using h)
  rw [hm] at h
  have hm' : m < 256 := by exact_mod_cast h
  exact ⟨UInt8.ofNat m, by rw [hm, UInt8.toNat_ofNat']; norm_num [Nat.mod_eq_of_lt hm']⟩

theorem hiM_cast (c : UInt8) :
    hiM ((c.toNat : ℕ) : V) = (((xfield.hexChar (c.toNat / 16)).toNat : ℕ) : V) := by
  rw [hiM, ← InstProg.eval_cast₁, hcP_nat _ _ (m := c.toNat / 16) (by simp)
    (by have := c.toNat_lt; omega)]

theorem loM_cast (c : UInt8) :
    loM ((c.toNat : ℕ) : V) = (((xfield.hexChar (c.toNat % 16)).toNat : ℕ) : V) := by
  rw [loM, ← InstProg.eval_cast₁, hcP_nat _ _ (m := c.toNat % 16) (by simp)
    (Nat.mod_lt _ (by norm_num))]

theorem hdM_cast (c : UInt8) : hdM ((c.toNat : ℕ) : V) = ((hexDigit c : ℕ) : V) := by
  rw [hdM, ← InstProg.eval_cast₁, WireProg.hdP_nat (Fn.var 0) ![c.toNat] c (by simp)]

theorem hdM_hexChar {m : ℕ} (hm : m < 16) :
    hdM (((xfield.hexChar m).toNat : ℕ) : V) = (m : V) := by
  rw [hdM_cast, (hexChar_digit m hm).1]

theorem hexChar_toNat_ne {m : ℕ} (hm : m < 16) :
    (((xfield.hexChar m).toNat : ℕ) : V) ≠ ((46 : ℕ) : V) := by
  rw [Ne, nat_cast_inj]
  intro h
  exact (hexChar_digit m hm).2 (UInt8.toNat_inj.mp (by simpa using h))

/-! ### The digits of a word -/

@[simp] theorem hexGM_zero (u : V) : hexGM 0 u = 1 := by
  simp [hexGM, hexG, InstProg.eval_wordC, wordnum]

theorem hexGM_succ (j u : V) : hexGM (j + 1) u =
    wcat (hexGM j u) (((256 + hiM (byteM u j)) * 256 + loM (byteM u j))) := by
  simp [hexGM, hexG, hpairP, byteAt, byteM, hiM, loM, hcP]

/-- The pair of digits of a standard byte. -/
theorem hpair_cast (c : UInt8) :
    (256 + hiM ((c.toNat : ℕ) : V)) * 256 + loM ((c.toNat : ℕ) : V) =
      ((wordnum (hexPair c) : ℕ) : V) := by
  have h := InstProg.eval_cast₁ (V := V) (hpairP (.var 0)) c.toNat
  rw [hpairP_nat (Fn.var 0) ![c.toNat] c (by simp)] at h
  rw [h]
  simp [hpairP, hiM, loM]

theorem hexPair_length (c : UInt8) : (hexPair c).length = 2 := rfl

/-- The digits of the first `j` bytes form a word of `2j` bytes. -/
theorem hexGM_word (u : V) : ∀ j, IsWord (hexGM j u) ∧ wlen (hexGM j u) = 2 * j := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [isWord_one, wlen_one]
  case succ j ih =>
    obtain ⟨c, hc⟩ := byteM_std u j
    obtain ⟨w1, w2⟩ := isWord_cast (V := V) (hexPair c)
    rw [hexGM_succ, hc, hpair_cast]
    refine ⟨isWord_wcat ih.1 w1, ?_⟩
    rw [wlen_wcat ih.1 w1, ih.2, w2, hexPair_length]
    simp only [Nat.cast_ofNat]
    ring

theorem byteM_hexPair_zero (c : UInt8) :
    byteM ((wordnum (hexPair c) : ℕ) : V) 0 = (((xfield.hexChar (c.toNat / 16)).toNat : ℕ) : V) :=
  by simpa [hexPair] using byteM_cast (V := V) (hexPair c) (i := 0) (by simp [hexPair])

theorem byteM_hexPair_one (c : UInt8) :
    byteM ((wordnum (hexPair c) : ℕ) : V) 1 = (((xfield.hexChar (c.toNat % 16)).toNat : ℕ) : V) :=
  by simpa [hexPair] using byteM_cast (V := V) (hexPair c) (i := 1) (by simp [hexPair])

/-- **The digits of a byte sit at its two positions.** -/
theorem hexGM_bytes (u : V) : ∀ n, ∀ j < n, byteM (hexGM n u) (2 * j) = hiM (byteM u j) ∧
    byteM (hexGM n u) (2 * j + 1) = loM (byteM u j) := by
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro j hj; exact absurd hj (by simp)
  case succ n ih =>
    intro j hj
    obtain ⟨c, hc⟩ := byteM_std u n
    obtain ⟨w1, w2⟩ := isWord_cast (V := V) (hexPair c)
    have hX := hexGM_word u n
    have hP : wlen ((wordnum (hexPair c) : ℕ) : V) = 2 := by
      rw [w2, hexPair_length]; simp
    rw [hexGM_succ, hc, hpair_cast]
    rcases lt_succ_iff_le.mp hj |>.lt_or_eq with hjn | rfl
    · have h1 : 2 * j < wlen (hexGM n u) := by
        rw [hX.2]; exact (mul_lt_mul_iff_right₀ (by norm_num)).mpr hjn
      have h2 : 2 * j + 1 < wlen (hexGM n u) := by
        rw [hX.2]
        calc 2 * j + 1 < 2 * j + 2 := (add_lt_add_iff_left _).mpr one_lt_two
          _ = 2 * (j + 1) := by ring
          _ ≤ 2 * n := (mul_le_mul_iff_right₀ (by norm_num)).mpr (succ_le_iff_lt.mpr hjn)
      rw [byteM_wcat_left hX.1 w1 h1, byteM_wcat_left hX.1 w1 h2]
      exact ih j hjn
    · have e0 : 2 * j = wlen (hexGM j u) + 0 := by rw [hX.2, add_zero]
      have e1 : 2 * j + 1 = wlen (hexGM j u) + 1 := by rw [hX.2]
      rw [e1, e0, byteM_wcat_right hX.1 w1 (by rw [hP]; norm_num),
        byteM_wcat_right hX.1 w1 (by rw [hP]; norm_num), byteM_hexPair_zero, byteM_hexPair_one,
        hc, hiM_cast, loM_cast]
      exact ⟨rfl, rfl⟩

/-! ### Reading the digits back -/

theorem eval_hdP {k : ℕ} (f : Fn k) (v : Fin k → V) : (hdP f).eval v = hdM (f.eval v) := by
  simp [hdM, hdP]

@[simp] theorem hbGM_zero (c : V) : hbGM 0 c = 2 := by simp [hbGM, hbG]

theorem hbGM_succ (j c : V) : hbGM (j + 1) c =
    if hbGM j c = 0 then 0 else
      if hdM (byteM c (2 * j)) < 16 ∧ hdM (byteM c (2 * j + 1)) < 16 then
        wcat (hbGM j c - 1) (256 + (16 * hdM (byteM c (2 * j)) + hdM (byteM c (2 * j + 1)))) + 1
      else 0 := by
  by_cases h1 : hdM (byteM c (2 * j)) < 16 <;>
    by_cases h2 : hdM (byteM c (2 * j + 1)) < 16 <;>
    simp only [byteM] at h1 h2 <;>
    simp [hbGM, hbG, eval_hdP, byteAt, byteM, h1, h2]

/-- **The pairs of digits decode to the bytes**, one byte per step. -/
theorem hbGM_hexGM {u n : V} (hu : IsWord u) (hn : n ≤ wlen u) :
    ∀ j ≤ n, hbGM j (hexGM n u) = prefM u j + 1 := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; rw [hbGM_zero, prefM_zero hu, one_add_one_eq_two]
  case succ j ih =>
    intro hj
    have hjn : j < n := succ_le_iff_lt.mp hj
    obtain ⟨hb1, hb2⟩ := hexGM_bytes u n j hjn
    obtain ⟨c, hc⟩ := byteM_std u j
    have hc16 : c.toNat / 16 < 16 := by have := c.toNat_lt; omega
    have hc16' : c.toNat % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have hx : hdM (byteM (hexGM n u) (2 * j)) = ((c.toNat / 16 : ℕ) : V) := by
      rw [hb1, hc, hiM_cast, hdM_hexChar hc16]
    have hy : hdM (byteM (hexGM n u) (2 * j + 1)) = ((c.toNat % 16 : ℕ) : V) := by
      rw [hb2, hc, loM_cast, hdM_hexChar hc16']
    have hx' : ((c.toNat / 16 : ℕ) : V) < 16 := by exact_mod_cast hc16
    have hy' : ((c.toNat % 16 : ℕ) : V) < 16 := by exact_mod_cast hc16'
    have hsum : 16 * ((c.toNat / 16 : ℕ) : V) + ((c.toNat % 16 : ℕ) : V) = ((c.toNat : ℕ) : V) := by
      exact_mod_cast Nat.div_add_mod c.toNat 16
    have hne : prefM u j + 1 ≠ 0 := by simp
    rw [hbGM_succ, ih (le_of_lt hjn), ite_eq_right hne, hx, hy, ite_eq_left ⟨hx', hy'⟩,
      add_tsub_cancel_right, hsum, prefM_succ hu (lt_of_lt_of_le hjn hn), hc]

/-- **`hexbytes` decodes the digits of a word.** -/
theorem hexbytesM_hexGM {u : V} (hu : IsWord u) : hexbytesM (hexGM (wlen u) u) = u + 1 := by
  have hw := (hexGM_word u (wlen u)).2
  have h : hexbytesM (hexGM (wlen u) u) = hbGM (wlen u) (hexGM (wlen u) u) := by
    simp [hexbytesM, hexbytesP, hbGM, hw]
  rw [h, hbGM_hexGM hu le_rfl _ le_rfl, prefM_wlen]

/-! ### The field -/

theorem xfieldM_eq (u : V) : xfieldM u = wcat (hexGM (wlen u) u) ((wordnum [46] : ℕ) : V) := by
  simp [xfieldM, xfieldP, hexGM, InstProg.eval_wordC]

theorem dot_word : IsWord ((wordnum [46] : ℕ) : V) ∧ wlen ((wordnum [46] : ℕ) : V) = 1 := by
  simpa using isWord_cast (V := V) [46]

theorem xfieldM_word (u : V) : IsWord (xfieldM u) ∧ wlen (xfieldM u) = 2 * wlen u + 1 := by
  have hH := hexGM_word u (wlen u)
  rw [xfieldM_eq, wlen_wcat hH.1 dot_word.1, hH.2, dot_word.2]
  exact ⟨isWord_wcat hH.1 dot_word.1, rfl⟩

/-- The digits of a word hold no terminator. -/
theorem byteM_hexGM_ne (u : V) {i : V} (hi : i < 2 * wlen u) :
    byteM (hexGM (wlen u) u) i ≠ 46 := by
  have hj : i / 2 < wlen u := by
    by_contra hh
    have h1 : 2 * wlen u ≤ 2 * (i / 2) := (mul_le_mul_iff_right₀ (by norm_num)).mpr (not_lt.mp hh)
    exact absurd (lt_of_le_of_lt (le_trans h1 (mul_div_le i 2)) hi) (_root_.lt_irrefl _)
  obtain ⟨hb1, hb2⟩ := hexGM_bytes u (wlen u) (i / 2) hj
  obtain ⟨c, hc⟩ := byteM_std u (i / 2)
  have hc16 : c.toNat / 16 < 16 := by have := c.toNat_lt; omega
  have hi2 := div_add_mod i 2
  rcases mod_two i with h | h
  · rw [h, add_zero] at hi2
    rw [← hi2, hb1, hc, hiM_cast]
    simpa using hexChar_toNat_ne (V := V) hc16
  · rw [h] at hi2
    rw [← hi2, hb2, hc, loM_cast]
    simpa using hexChar_toNat_ne (V := V) (Nat.mod_lt c.toNat (by norm_num : 16 > 0))

/-- **`chunk` at a hexadecimal field**: the digits, and the position after the terminator. -/
theorem chunkM_hasAt {W u p : V} (h : HasAt W (xfieldM u) p) :
    chunkM W p = ⟪p + 2 * wlen u + 1, hexGM (wlen u) u⟫ + 1 := by
  have hH := hexGM_word u (wlen u)
  have hX := xfieldM_word u
  have hWH : HasAt W (hexGM (wlen u) u) p := by
    have := h.trans (by rw [xfieldM_eq]; exact hasAt_wcat_left hH.1 dot_word.1)
    rwa [add_zero] at this
  have hlt : 2 * wlen u < wlen (xfieldM u) := by rw [hX.2]; exact lt_add_one _
  have hsep : sepM W p 46 = p + 2 * wlen u := by
    refine sepM_eq le_self_add (h.lt hlt) ?_ ?_
    · rw [h.2 _ hlt, xfieldM_eq]
      have e : 2 * wlen u = wlen (hexGM (wlen u) u) + 0 := by rw [hH.2, add_zero]
      rw [e, byteM_wcat_right hH.1 dot_word.1 (by rw [dot_word.2]; exact one_pos)]
      simpa using byteM_cast (V := V) [46] (i := 0) (by simp)
    · intro i hpi hi
      obtain ⟨i', rfl⟩ := le_iff_exists_add.mp hpi
      have hi' : i' < 2 * wlen u := lt_of_add_lt_add_left hi
      have hi'' : i' < wlen (xfieldM u) := lt_trans hi' hlt
      rw [h.2 _ hi'', xfieldM_eq, byteM_wcat_left hH.1 dot_word.1 (by rw [hH.2]; exact hi')]
      exact byteM_hexGM_ne u hi'
  have hslice : sliceM W p (p + 2 * wlen u) = hexGM (wlen u) u := by
    have := sliceM_hasAt hH.1 hWH
    rwa [hH.2] at this
  have hne : p + 2 * wlen u ≠ wlen W := ne_of_lt (h.lt hlt)
  have hs' : sepP.eval ![W, p, 46] = p + 2 * wlen u := hsep
  have hl' : sliceP.eval ![W, p, p + 2 * wlen u] = hexGM (wlen u) u := hslice
  simp [chunkM, chunkP, hs', hl', hne]

/-- **A hexadecimal field reads back its bytes**, in a model: the companion of
`hexField_xfield`. -/
theorem hexFieldM_hasAt {W u p : V} (hu : IsWord u) (h : HasAt W (xfieldM u) p) :
    hexFieldM W p = ⟪p + (2 * wlen u + 1), u⟫ + 1 := by
  have hc : chunkP.eval ![W, p] = ⟪p + 2 * wlen u + 1, hexGM (wlen u) u⟫ + 1 := chunkM_hasAt h
  have hb : hexbytesP.eval ![hexGM (wlen u) u] = u + 1 := hexbytesM_hexGM hu
  simp [hexFieldM, hexFieldP, hc, hb, add_assoc]

end HexProg

end CDEBot.Arith
