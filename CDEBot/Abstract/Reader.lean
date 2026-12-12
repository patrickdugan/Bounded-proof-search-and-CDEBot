import CDEBot.Abstract.Base
import CDEBot.Abstract.Names

/-!
# The wire reader on encodings (M10)

Without declarations and template arguments the reader never produces a template argument, and
the syntax it reads is no longer than the bytes it consumes (`readTerm_spec`,
`readFormula_spec`). Conversely it reads every encoding of syntax without template arguments back
(`readFormulaAll_encode`). The checker needs both: an end read from a certificate has a correct
graph translation, and the verifier formula and a quoted formula are read back from their codes.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire

/-! ## Positions in a word -/

theorem getElem?_of_drop {w r : Bytes} {p : ℕ} {c : UInt8} (h : w.drop p = c :: r) :
    w[p]? = some c := by
  have := congrArg List.head? h
  rwa [List.head?_drop] at this

theorem drop_succ_of_drop {w r : Bytes} {p : ℕ} {c : UInt8} (h : w.drop p = c :: r) :
    w.drop (p + 1) = r := by
  have := congrArg (List.drop 1) h
  simpa [List.drop_drop] using this

theorem drop_add_of_drop {w u r : Bytes} {p : ℕ} (h : w.drop p = u ++ r) :
    w.drop (p + u.length) = r := by
  have := congrArg (List.drop u.length) h
  simpa [List.drop_drop, Nat.add_comm] using this

theorem takeWhile_ne_append {b r : Bytes} {c : UInt8} (hb : c ∉ b) :
    (b ++ c :: r).takeWhile (· != c) = b := by
  induction b with
  | nil => simp
  | cons a b ih =>
    have ha : a ≠ c := fun h => hb (h ▸ List.mem_cons_self)
    simp [ha, ih (fun h => hb (List.mem_cons_of_mem a h))]

/-- **A chunk is the bytes up to the next `.`.** -/
theorem chunk_eq_some {w : Bytes} {p q : ℕ} {b : Bytes} :
    Wire.chunk w p = some (q, b) ↔
      ∃ r, w.drop p = b ++ 46 :: r ∧ 46 ∉ b ∧ q = p + b.length + 1 := by
  constructor
  · intro h
    unfold Wire.chunk at h
    split_ifs at h with hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold sep at hs ⊢
    split_ifs at hs ⊢ with hp
    · set a := (w.drop p).takeWhile (· != 46) with ha
      have hsplit : w.drop p = a ++ (w.drop p).dropWhile (· != 46) :=
        List.takeWhile_append_dropWhile.symm
      have hne : (w.drop p).dropWhile (· != 46) ≠ [] := by
        intro h0
        rw [h0, List.append_nil] at hsplit
        apply hs
        have := congrArg List.length hsplit
        simp only [List.length_drop] at this
        omega
      obtain ⟨x, r, hxr⟩ := List.exists_cons_of_ne_nil hne
      have hx : x = 46 := by
        have := List.head_dropWhile_not (· != 46) hne
        simp only [hxr, List.head_cons, bne_eq_false_iff_eq] at this
        exact this
      subst hx
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [show p + a.length - p = a.length by omega, hsplit, hxr, List.take_left]
      · rw [show p + a.length - p = a.length by omega, hsplit, hxr, List.take_left]
        intro hm
        rw [ha] at hm
        have := pred_of_mem_takeWhile hm
        simp at this
      · simp only [Nat.add_sub_cancel_left]
        rw [hsplit, hxr, List.take_left]
    · exact absurd rfl hs
  · rintro ⟨r, hd, hb, rfl⟩
    have hp : p < w.length := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_append, List.length_cons] at this
      omega
    have hs : sep w p 46 = p + b.length := by
      simp only [sep, hp, ↓reduceIte, hd, takeWhile_ne_append hb]
    have hlen : w.length = p + b.length + 1 + r.length := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_append, List.length_cons] at this
      omega
    simp only [Wire.chunk, hs, show p + b.length ≠ w.length by omega, ↓reduceIte, hd,
      Nat.add_sub_cancel_left, List.take_left]

theorem numField_eq_some {w : Bytes} {p q n : ℕ} :
    numField w p = some (q, n) ↔ ∃ b, Wire.chunk w p = some (q, b) ∧ numfield b = some n := by
  simp only [numField, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨⟨q', b⟩, h1, n', h2, h3⟩
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨b, h1, h2⟩
  · rintro ⟨b, h1, h2⟩
    exact ⟨(q, b), h1, n, h2, rfl⟩

theorem hexField_eq_some {w : Bytes} {p q : ℕ} {b : Bytes} :
    hexField w p = some (q, b) ↔ ∃ c, Wire.chunk w p = some (q, c) ∧ hexbytes c = some b := by
  simp only [hexField, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨⟨q', c⟩, h1, b', h2, h3⟩
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨c, h1, h2⟩
  · rintro ⟨c, h1, h2⟩
    exact ⟨(q, c), h1, b, h2, rfl⟩

theorem length_of_hexbytes : ∀ {c b : Bytes}, hexbytes c = some b → c.length = 2 * b.length
  | [], b, h => by simp only [hexbytes, Option.some.injEq] at h; subst h; rfl
  | [_], _, h => by simp [hexbytes] at h
  | x :: y :: c, b, h => by
    simp only [hexbytes] at h
    split_ifs at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨b', hb', rfl⟩ := h
    simp only [List.length_cons, length_of_hexbytes hb']
    omega

/-! ## Binary numerals -/

theorem binary_eq (n : ℕ) : Term.binary n =
    if n < 2 then [UInt8.ofNat (48 + n)]
    else Term.binary (n / 2) ++ [UInt8.ofNat (48 + n % 2)] := by
  rw [Term.binary]

theorem hexDigit_bit {d : ℕ} (h : d < 2) : hexDigit (UInt8.ofNat (48 + d)) = d := by
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> decide

theorem binary_ne_nil (n : ℕ) : Term.binary n ≠ [] := by
  rw [binary_eq]; split <;> simp

theorem binary_digits (n : ℕ) : ∀ c ∈ Term.binary n, hexDigit c < 2 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [binary_eq]
    split
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      rw [hexDigit_bit (by omega)]; omega
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact ih _ (by omega) c hc
      · rw [hexDigit_bit (by omega)]; omega

theorem dot_not_mem_binary (n : ℕ) : (46 : UInt8) ∉ Term.binary n := fun h => by
  have := binary_digits n 46 h
  revert this; decide

theorem foldl_binary (n : ℕ) :
    (Term.binary n).foldl (fun a c => 2 * a + hexDigit c) 0 = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [binary_eq]
    split
    · simp only [List.foldl_cons, List.foldl_nil]
      rw [hexDigit_bit (by omega)]
      omega
    · rw [List.foldl_append, ih _ (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hexDigit_bit (by omega)]
      omega

theorem binary_head {n : ℕ} (hn : 1 ≤ n) : (Term.binary n).head? = some 49 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [binary_eq]
    split
    · simp [show n = 1 by omega]
    · rw [List.head?_append, ih _ (by omega) (by omega)]
      rfl

theorem length_binary_le : ∀ {n L : ℕ}, 1 ≤ L → n < 2 ^ L → (Term.binary n).length ≤ L := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro L hL hn
    rw [binary_eq]
    split
    · simpa using hL
    · have hL2 : 2 ≤ L := by
        by_contra h
        have : L = 1 := by omega
        subst this; omega
      have := ih (n / 2) (by omega) (L := L - 1) (by omega)
        (by
          have e : 2 ^ L = 2 * 2 ^ (L - 1) := by
            rw [← Nat.pow_succ']; congr 1; omega
          omega)
      simp only [List.length_append, List.length_singleton]
      omega

/-- The digit fold of `numfield`. -/
def bitStep (n : ℕ) (c : UInt8) : Option ℕ :=
  if hexDigit c < 2 then some (2 * n + hexDigit c) else none

theorem foldlM_bitStep_some : ∀ {l : Bytes} {a : ℕ}, (∀ c ∈ l, hexDigit c < 2) →
    l.foldlM bitStep a = some (l.foldl (fun a c => 2 * a + hexDigit c) a)
  | [], _, _ => rfl
  | c :: l, a, h => by
    rw [List.foldlM_cons]
    simp only [bitStep, h c List.mem_cons_self, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      List.foldl_cons]
    exact foldlM_bitStep_some fun x hx => h x (List.mem_cons_of_mem c hx)

theorem lt_of_foldlM_bitStep : ∀ {l : Bytes} {a r : ℕ}, l.foldlM bitStep a = some r →
    r < (a + 1) * 2 ^ l.length
  | [], a, r, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | c :: l, a, r, h => by
    rw [List.foldlM_cons] at h
    simp only [bitStep, Option.bind_eq_bind] at h
    split_ifs at h with hc
    swap
    · simp at h
    simp only [Option.bind_some] at h
    have := lt_of_foldlM_bitStep h
    simp only [List.length_cons, Nat.pow_succ]
    have e : (2 * a + hexDigit c + 1) * 2 ^ l.length ≤ (a + 1) * (2 ^ l.length * 2) := by
      have : 2 * a + hexDigit c + 1 ≤ (a + 1) * 2 := by omega
      calc (2 * a + hexDigit c + 1) * 2 ^ l.length ≤ ((a + 1) * 2) * 2 ^ l.length :=
            Nat.mul_le_mul_right _ this
        _ = (a + 1) * (2 ^ l.length * 2) := by ring
    omega

theorem numfield_binary (n : ℕ) : numfield (Term.binary n) = some n := by
  unfold numfield
  have hne := binary_ne_nil n
  have hc : ¬ ((Term.binary n).isEmpty || (1 < (Term.binary n).length &&
      (Term.binary n).head? == some 48)) = true := by
    simp only [Bool.or_eq_true, List.isEmpty_iff, hne, false_or, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, not_and]
    intro hl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [binary_eq] at hl
    · rw [binary_head hn]; decide
  simp only [hc]
  exact (foldlM_bitStep_some (binary_digits n)).trans (by rw [foldl_binary])

theorem length_binary_of_numfield {b : Bytes} {n : ℕ} (h : numfield b = some n) :
    (Term.binary n).length ≤ b.length := by
  unfold numfield at h
  split_ifs at h with hc
  simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hc
  have hb : 1 ≤ b.length := by
    rcases b with _ | _
    · exact absurd rfl hc.1
    · simp
  have := lt_of_foldlM_bitStep (l := b) (a := 0) (r := n) h
  exact length_binary_le hb (by simpa using this)

/-! ## Reading produces no template arguments and consumes at least the encoding -/

theorem encode_ne_nil_term (t : Term) : t.encode ≠ [] := by cases t <;> simp [Term.encode]

theorem encode_ne_nil (f : Formula) : f.encode ≠ [] := by cases f <;> simp [Formula.encode]

theorem readTerm_spec (w : Bytes) : ∀ (fuel p depth q : ℕ) (t : Term),
    Reader.readTerm w [] [] fuel p depth = some (q, t) → tNoParam t ∧ p + t.encode.length ≤ q := by
  intro fuel
  induction fuel with
  | zero => intro p depth q t h; simp [Reader.readTerm] at h
  | succ f ih =>
    intro p depth q t h
    unfold Reader.readTerm at h
    split at h
    · simp at h
    · split_ifs at h with h1 h2
      · simp at h
      · simp at h
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨q', i⟩, hn, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨b, hc, hb⟩ := numField_eq_some.1 hn
          obtain ⟨r, -, -, rfl⟩ := chunk_eq_some.1 hc
          have := length_binary_of_numfield hb
          refine ⟨trivial, ?_⟩
          simp only [Term.encode, List.length_append, List.length_cons, List.length_nil]
          omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨trivial, by simp [Term.encode]⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          exact ⟨hna, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          exact ⟨hna, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          exact ⟨hna, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          exact ⟨hna, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          exact ⟨hna, by simp [Term.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, ⟨q3, c⟩, hc, ⟨q4, e⟩, he', he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          obtain ⟨hnc, hlc⟩ := ih _ _ _ _ hc
          obtain ⟨hne, hle⟩ := ih _ _ _ _ he'
          exact ⟨⟨hna, hnb, hnc, hne⟩, by simp [Term.encode]; omega⟩
        · simp at h

theorem readFormula_spec (w : Bytes) : ∀ (fuel p depth q : ℕ) (f : Formula),
    Reader.readFormula w [] [] fuel p depth = some (q, f) →
      fNoParam f ∧ p + f.encode.length ≤ q := by
  intro fuel
  induction fuel with
  | zero => intro p depth q f h; simp [Reader.readFormula] at h
  | succ n ih =>
    intro p depth q f h
    unfold Reader.readFormula at h
    split at h
    · simp at h
    · split_ifs at h with h1 h2
      · simp at h
      · simp at h
      · split at h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := readTerm_spec w _ _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := readTerm_spec w _ _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Formula.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := readTerm_spec w _ _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := readTerm_spec w _ _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Formula.encode]; omega⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨trivial, by simp [Formula.encode]⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Formula.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Formula.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          obtain ⟨hnb, hlb⟩ := ih _ _ _ _ hb
          exact ⟨⟨hna, hnb⟩, by simp [Formula.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          exact ⟨hna, by simp [Formula.encode]; omega⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨⟨q1, a⟩, ha, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hna, hla⟩ := ih _ _ _ _ ha
          exact ⟨hna, by simp [Formula.encode]; omega⟩
        · simp at h

theorem readFormulaAll_spec {w : Bytes} {f : Formula} (h : readFormulaAll w = some f) :
    fNoParam f ∧ f.encode.length ≤ w.length := by
  unfold readFormulaAll at h
  split at h
  · rename_i q f' hr
    split_ifs at h with hq
    obtain rfl := Option.some.inj h
    have := readFormula_spec w _ _ _ _ _ hr
    exact ⟨this.1, by omega⟩
  · simp at h

/-! ## Reading an encoding back -/

theorem readTerm_encode (w : Bytes) : ∀ (t : Term), tNoParam t → ∀ (fuel p depth : ℕ) (r : Bytes),
    w.drop p = t.encode ++ r → t.encode.length < fuel →
      Reader.readTerm w [] [] fuel p depth = some (p + t.encode.length, t) := by
  intro t ht
  induction t with
  | param j => exact absurd ht id
  | var i =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc] at hd
    unfold Reader.readTerm
    rw [getElem?_of_drop hd]
    have hn : numField w (p + 1) = some (p + 1 + (Term.binary i).length + 1, i) :=
      numField_eq_some.2 ⟨_, chunk_eq_some.2 ⟨r, by rw [drop_succ_of_drop hd],
        dot_not_mem_binary i, rfl⟩, numfield_binary i⟩
    simp only [show ¬ ((48 : UInt8) = 63) by decide, show ¬ ((48 : UInt8) = 126) by decide,
      show hexDigit 48 = 0 by decide, ↓reduceIte, hn, Option.map_some, Term.encode,
      List.length_append, List.length_cons, List.length_nil]
    congr 2
    omega
  | zero =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append] at hd
    unfold Reader.readTerm
    rw [getElem?_of_drop hd]
    simp [show ¬ ((49 : UInt8) = 63) by decide, show ¬ ((49 : UInt8) = 126) by decide,
      show hexDigit 49 = 1 by decide, Term.encode]
  | succ a ih =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.length_cons] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((50 : UInt8) = 63) by decide,
      show ¬ ((50 : UInt8) = 126) by decide, show hexDigit 50 = 2 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    rw [ih ht f (p + 1) depth r ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 2
    omega
  | dec a ih =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.length_cons] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((54 : UInt8) = 63) by decide,
      show ¬ ((54 : UInt8) = 126) by decide, show hexDigit 54 = 6 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    rw [ih ht f (p + 1) depth r ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 2
    omega
  | len a ih =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.length_cons] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((55 : UInt8) = 63) by decide,
      show ¬ ((55 : UInt8) = 126) by decide, show hexDigit 55 = 7 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    rw [ih ht f (p + 1) depth r ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 2
    omega
  | d a ih =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.length_cons] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((57 : UInt8) = 63) by decide,
      show ¬ ((57 : UInt8) = 126) by decide, show hexDigit 57 = 9 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    rw [ih ht f (p + 1) depth r ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 2
    omega
  | beta a ih =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.length_cons] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((98 : UInt8) = 63) by decide,
      show ¬ ((98 : UInt8) = 126) by decide, show hexDigit 98 = 11 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    rw [ih ht f (p + 1) depth r ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 2
    omega
  | add a b iha ihb =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc, List.length_cons,
      List.length_append] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((51 : UInt8) = 63) by decide,
      show ¬ ((51 : UInt8) = 126) by decide, show hexDigit 51 = 3 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [iha ht.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb ht.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | mul a b iha ihb =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc, List.length_cons,
      List.length_append] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((52 : UInt8) = 63) by decide,
      show ¬ ((52 : UInt8) = 126) by decide, show hexDigit 52 = 4 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [iha ht.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb ht.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | cat a b iha ihb =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc, List.length_cons,
      List.length_append] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((53 : UInt8) = 63) by decide,
      show ¬ ((53 : UInt8) = 126) by decide, show hexDigit 53 = 5 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [iha ht.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb ht.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | quot a b iha ihb =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc, List.length_cons,
      List.length_append] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((56 : UInt8) = 63) by decide,
      show ¬ ((56 : UInt8) = 126) by decide, show hexDigit 56 = 8 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [iha ht.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb ht.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | inst a b iha ihb =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc, List.length_cons,
      List.length_append] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((97 : UInt8) = 63) by decide,
      show ¬ ((97 : UInt8) = 126) by decide, show hexDigit 97 = 10 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [iha ht.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb ht.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | good a b c e iha ihb ihc ihe =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc, List.length_cons,
      List.length_append] at hd hf ⊢
    unfold Reader.readTerm
    simp only [getElem?_of_drop hd, show ¬ ((99 : UInt8) = 63) by decide,
      show ¬ ((99 : UInt8) = 126) by decide, show hexDigit 99 = 12 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    have hc := drop_add_of_drop hb
    have he := drop_add_of_drop hc
    rw [iha ht.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb ht.2.1 f _ depth _ hb (by omega)]
    simp only [Option.bind_some]
    rw [ihc ht.2.2.1 f _ depth _ hc (by omega)]
    simp only [Option.bind_some]
    rw [ihe ht.2.2.2 f _ depth r he (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega

theorem readFormula_encode (w : Bytes) : ∀ (f : Formula), fNoParam f →
    ∀ (fuel p depth : ℕ) (r : Bytes), w.drop p = f.encode ++ r → f.encode.length < fuel →
      Reader.readFormula w [] [] fuel p depth = some (p + f.encode.length, f) := by
  intro f hfp
  induction f with
  | param j => exact absurd hfp id
  | falsum =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Formula.encode, List.cons_append, List.nil_append] at hd
    unfold Reader.readFormula
    rw [getElem?_of_drop hd]
    simp [show ¬ ((50 : UInt8) = 63) by decide, show ¬ ((50 : UInt8) = 126) by decide,
      show hexDigit 50 = 2 by decide, Formula.encode]
  | eq a b =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons,
      List.length_append, List.append_assoc] at hd hf ⊢
    unfold Reader.readFormula
    simp only [getElem?_of_drop hd, show ¬ ((48 : UInt8) = 63) by decide,
      show ¬ ((48 : UInt8) = 126) by decide, show hexDigit 48 = 0 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [readTerm_encode w a hfp.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readTerm_encode w b hfp.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | lt a b =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons,
      List.length_append, List.append_assoc] at hd hf ⊢
    unfold Reader.readFormula
    simp only [getElem?_of_drop hd, show ¬ ((49 : UInt8) = 63) by decide,
      show ¬ ((49 : UInt8) = 126) by decide, show hexDigit 49 = 1 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [readTerm_encode w a hfp.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readTerm_encode w b hfp.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | imp a b iha ihb =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons,
      List.length_append, List.append_assoc] at hd hf ⊢
    unfold Reader.readFormula
    simp only [getElem?_of_drop hd, show ¬ ((51 : UInt8) = 63) by decide,
      show ¬ ((51 : UInt8) = 126) by decide, show hexDigit 51 = 3 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [iha hfp.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb hfp.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | and a b iha ihb =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons,
      List.length_append, List.append_assoc] at hd hf ⊢
    unfold Reader.readFormula
    simp only [getElem?_of_drop hd, show ¬ ((52 : UInt8) = 63) by decide,
      show ¬ ((52 : UInt8) = 126) by decide, show hexDigit 52 = 4 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [iha hfp.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb hfp.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | or a b iha ihb =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons,
      List.length_append, List.append_assoc] at hd hf ⊢
    unfold Reader.readFormula
    simp only [getElem?_of_drop hd, show ¬ ((53 : UInt8) = 63) by decide,
      show ¬ ((53 : UInt8) = 126) by decide, show hexDigit 53 = 5 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    have hb := drop_add_of_drop ha
    rw [iha hfp.1 f (p + 1) depth _ ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihb hfp.2 f _ depth r hb (by omega)]
    simp only [Option.bind_some, Option.pure_def]
    congr 2
    omega
  | all a ih =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons] at hd hf ⊢
    unfold Reader.readFormula
    simp only [getElem?_of_drop hd, show ¬ ((54 : UInt8) = 63) by decide,
      show ¬ ((54 : UInt8) = 126) by decide, show hexDigit 54 = 6 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    rw [ih hfp f (p + 1) (depth + 1) r ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 2
    omega
  | ex a ih =>
    intro fuel p depth r hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons] at hd hf ⊢
    unfold Reader.readFormula
    simp only [getElem?_of_drop hd, show ¬ ((55 : UInt8) = 63) by decide,
      show ¬ ((55 : UInt8) = 126) by decide, show hexDigit 55 = 7 by decide, ↓reduceIte]
    have ha := drop_succ_of_drop hd
    rw [ih hfp f (p + 1) (depth + 1) r ha (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 2
    omega

/-- **The reader inverts the encoding** on formulas without template arguments. -/
theorem readFormulaAll_encode {f : Formula} (hf : fNoParam f) :
    readFormulaAll f.encode = some f := by
  unfold readFormulaAll
  rw [readFormula_encode f.encode f hf _ 0 0 [] (by simp) (by omega)]
  simp

/-! ## Template arguments survive substitution -/

theorem tNoParam_of_bind {σ : ℕ → Term} (t : Term) (h : tNoParam (t.bind σ .param)) :
    tNoParam t := by
  induction t with
  | var _ | zero => trivial
  | param _ => exact h
  | succ _ ih | dec _ ih | len _ ih | d _ ih | beta _ ih => exact ih h
  | add _ _ iha ihb | mul _ _ iha ihb | cat _ _ iha ihb | quot _ _ iha ihb | inst _ _ iha ihb =>
    exact ⟨iha h.1, ihb h.2⟩
  | good _ _ _ _ iha ihb ihc ihe => exact ⟨iha h.1, ihb h.2.1, ihc h.2.2.1, ihe h.2.2.2⟩

theorem fNoParam_of_bind {σ : ℕ → ℕ → Term} (f : Formula) : ∀ {n : ℕ},
    fNoParam (f.bind σ (fun _ j => .param j) (fun _ j => .param j) n) → fNoParam f := by
  induction f with
  | eq a b | lt a b => intro n h; exact ⟨tNoParam_of_bind a h.1, tNoParam_of_bind b h.2⟩
  | falsum => intros; trivial
  | param _ => intro n h; exact h
  | imp _ _ ihp ihq | and _ _ ihp ihq | or _ _ ihp ihq => intro n h; exact ⟨ihp h.1, ihq h.2⟩
  | all _ ih | ex _ ih => intro n h; exact ih h

theorem fNoParam_of_many {f : Formula} {args : List Term} (h : fNoParam (f.many args)) :
    fNoParam f :=
  fNoParam_of_bind f h

end CDEBot.Abstract

