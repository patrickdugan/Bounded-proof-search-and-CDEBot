import CDEBot.Abstract.Reader

/-!
# The reader consumes exactly an encoding (M18)

`Abstract/Reader.lean` shows that the reader, without declarations and template arguments, reads
syntax without template arguments and consumes at least its encoding, and that it reads every
such encoding back. The arithmetized reader of M18 needs the exact statement: a word that reads
as a formula is that formula's encoding (`readFormulaAll_eq_some_iff`).

The one new fact about fields is that a canonical binary numeral is the binary print of its value
(`numfield_eq_binary`).
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire

/-! ## Digits -/

theorem hexDigit_eq {c : UInt8} {d : ℕ} (h : hexDigit c = d) (hd : d < 16) :
    c = UInt8.ofNat (if d < 10 then 48 + d else 87 + d) := by
  apply UInt8.toNat_inj.mp
  have hc := c.toNat_lt
  rw [UInt8.toNat_ofNat']
  unfold hexDigit at h
  split_ifs at h with h1 h2
  · have e1 : 48 ≤ c.toNat := h1.1
    have e2 : c.toNat ≤ 57 := h1.2
    rw [show (if d < 10 then 48 + d else 87 + d) = 48 + d by simp only [ite_eq_left_iff]; omega]
    norm_num; omega
  · have e1 : 97 ≤ c.toNat := h2.1
    have e2 : c.toNat ≤ 102 := h2.2
    rw [show (if d < 10 then 48 + d else 87 + d) = 87 + d by simp only [ite_eq_right_iff]; omega]
    norm_num; omega
  · omega

theorem bit_eq {c : UInt8} (h : hexDigit c < 2) : c = UInt8.ofNat (48 + hexDigit c) := by
  have := hexDigit_eq (c := c) rfl (by omega)
  rwa [show (if hexDigit c < 10 then 48 + hexDigit c else 87 + hexDigit c) = 48 + hexDigit c by
    simp only [ite_eq_left_iff]; omega] at this

theorem foldlM_bitStep_eq : ∀ {l : Bytes} {a r : ℕ}, l.foldlM Abstract.bitStep a = some r →
    (∀ c ∈ l, hexDigit c < 2) ∧ r = l.foldl (fun a c => 2 * a + hexDigit c) a
  | [], a, r, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact ⟨by simp, by simp [h]⟩
  | c :: l, a, r, h => by
    rw [List.foldlM_cons] at h
    simp only [Abstract.bitStep, Option.bind_eq_bind] at h
    split_ifs at h with hc
    · simp only [Option.bind_some] at h
      obtain ⟨h1, h2⟩ := foldlM_bitStep_eq h
      refine ⟨fun x hx => ?_, by simp [h2]⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact h1 x hx
    · simp at h

theorem le_foldl_bits : ∀ (l : Bytes) (a : ℕ), a ≤ l.foldl (fun a c => 2 * a + hexDigit c) a
  | [], a => le_refl a
  | c :: l, a => by
    simp only [List.foldl_cons]
    exact le_trans (by omega) (le_foldl_bits l _)

theorem eq_binary_of_bits : ∀ (n : ℕ) (b : Bytes), b.length = n + 1 →
    (∀ c ∈ b, hexDigit c < 2) → (b.length = 1 ∨ b.head? = some 49) →
      b = Term.binary (b.foldl (fun a c => 2 * a + hexDigit c) 0) := by
  intro n
  induction n with
  | zero =>
    intro b hl hd _
    match b, hl with
    | [c], _ =>
      have hc := hd c (by simp)
      simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
      rw [Abstract.binary_eq]
      simp only [hc, ↓reduceIte, List.cons.injEq, and_true]
      exact bit_eq hc
  | succ n ih =>
    intro b hl hd hh
    obtain ⟨b', c, rfl⟩ : ∃ b' c, b = b' ++ [c] := by
      rcases List.eq_nil_or_concat' b with h | ⟨b', c, h⟩
      · subst h; simp at hl
      · exact ⟨b', c, h⟩
    have hl' : b'.length = n + 1 := by simp at hl; omega
    have hh' : b'.head? = some 49 := by
      rcases hh with h | h
      · simp only [List.length_append, List.length_singleton] at h; omega
      · rcases b' with _ | ⟨x, b'⟩
        · simp at hl'
        · simpa using h
    have hd' : ∀ x ∈ b', hexDigit x < 2 := fun x hx => hd x (by simp [hx])
    have hc := hd c (by simp)
    have ih' := ih b' hl' hd' (Or.inr hh')
    set v := b'.foldl (fun a c => 2 * a + hexDigit c) 0 with hv
    have hv1 : 1 ≤ v := by
      rcases b' with _ | ⟨x, b''⟩
      · simp at hl'
      · simp only [List.head?_cons, Option.some.injEq] at hh'
        subst hh'
        have := le_foldl_bits b'' (2 * 0 + hexDigit (49 : UInt8))
        simp only [hv, List.foldl_cons]
        have h49 : hexDigit (49 : UInt8) = 1 := by decide
        omega
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hv]
    have hge : ¬ 2 * v + hexDigit c < 2 := by omega
    have hq : (2 * v + hexDigit c) / 2 = v := by omega
    have hr : (2 * v + hexDigit c) % 2 = hexDigit c := by omega
    rw [Abstract.binary_eq]
    simp only [hge, ↓reduceIte, hq, hr]
    rw [← ih', ← bit_eq hc]

/-- **A canonical binary field is the binary print of its value.** -/
theorem numfield_eq_binary {b : Bytes} {n : ℕ} (h : numfield b = some n) : b = Term.binary n := by
  unfold numfield at h
  split_ifs at h with hc
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, not_or, not_and] at hc
  obtain ⟨hd, rfl⟩ := foldlM_bitStep_eq (l := b) h
  obtain ⟨m, hm⟩ : ∃ m, b.length = m + 1 :=
    ⟨b.length - 1, by have := List.length_pos_of_ne_nil hc.1; omega⟩
  refine eq_binary_of_bits m b hm hd ?_
  by_cases h1 : b.length = 1
  · exact Or.inl h1
  · right
    have hne := hc.2 (by omega)
    rcases b with _ | ⟨x, b⟩
    · simp at hc
    · have hx := hd x (by simp)
      have := bit_eq hx
      simp only [List.head?_cons, Option.some.injEq] at hne ⊢
      have h0 : hexDigit x ≠ 0 := fun h0 => hne (by rw [this, h0]; rfl)
      rw [this, show hexDigit x = 1 by omega]
      rfl

/-! ## Exact reading -/

theorem drop_eq_cons {w : Bytes} {p : ℕ} {c : UInt8} (h : w[p]? = some c) :
    w.drop p = c :: w.drop (p + 1) := by
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hp

theorem tag_eq {c : UInt8} {d : ℕ} (h : hexDigit c = d) (hd : d < 16) :
    c = UInt8.ofNat (if d < 10 then 48 + d else 87 + d) := hexDigit_eq h hd

/-- **The term reader consumes exactly an encoding.** -/
theorem readTerm_exact (w : Bytes) : ∀ (fuel p depth q : ℕ) (t : Term),
    Reader.readTerm w [] [] fuel p depth = some (q, t) → w.drop p = t.encode ++ w.drop q := by
  intro fuel
  induction fuel with
  | zero => intro p depth q t h; simp [Reader.readTerm] at h
  | succ f ih =>
    intro p depth q t h
    unfold Reader.readTerm at h
    split at h
    · simp at h
    · rename_i c hc
      have hd := drop_eq_cons hc
      split_ifs at h with h1 h2
      · simp at h
      · simp at h
      · split at h
        · rename_i hx
          have := tag_eq hx (by omega)
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨q', i⟩, hn, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨b, hch, hb⟩ := Abstract.numField_eq_some.1 hn
          obtain ⟨r, hr, -, rfl⟩ := Abstract.chunk_eq_some.1 hch
          have hq := Abstract.drop_add_of_drop (u := b ++ [46]) (r := r)
            (by simpa using hr)
          simp only [List.length_append, List.length_singleton] at hq
          rw [hd, hr, show p + 1 + b.length + 1 = p + 1 + (b.length + 1) by omega, hq,
            numfield_eq_binary hb, this]
          simp [Term.encode]
        all_goals first
          | (simp at h; done)
          | (rename_i hx
             have htag := tag_eq hx (by omega)
             simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
               Option.some.injEq, Prod.mk.injEq] at h
             first
             | (obtain ⟨rfl, rfl⟩ := h
                rw [hd, htag]; simp [Term.encode])
             | (obtain ⟨⟨q1, a⟩, ha, rfl, rfl⟩ := h
                rw [hd, ih _ _ _ _ ha, htag]; simp [Term.encode])
             | (obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, rfl, rfl⟩ := h
                rw [hd, ih _ _ _ _ ha, ih _ _ _ _ hb, htag]; simp [Term.encode])
             | (obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, ⟨q3, c'⟩, hc', ⟨q4, e⟩, he, rfl, rfl⟩ := h
                rw [hd, ih _ _ _ _ ha, ih _ _ _ _ hb, ih _ _ _ _ hc', ih _ _ _ _ he, htag]
                simp [Term.encode]))

/-- **The formula reader consumes exactly an encoding.** -/
theorem readFormula_exact (w : Bytes) : ∀ (fuel p depth q : ℕ) (f : Formula),
    Reader.readFormula w [] [] fuel p depth = some (q, f) → w.drop p = f.encode ++ w.drop q := by
  intro fuel
  induction fuel with
  | zero => intro p depth q f h; simp [Reader.readFormula] at h
  | succ n ih =>
    intro p depth q f h
    unfold Reader.readFormula at h
    split at h
    · simp at h
    · rename_i c hc
      have hd := drop_eq_cons hc
      split_ifs at h with h1 h2
      · simp at h
      · simp at h
      · split at h
        all_goals first
          | (simp at h; done)
          | (rename_i hx
             have htag := tag_eq hx (by omega)
             simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
               Option.some.injEq, Prod.mk.injEq] at h
             first
             | (obtain ⟨rfl, rfl⟩ := h
                rw [hd, htag]; simp [Formula.encode])
             | (obtain ⟨⟨q1, a⟩, ha, rfl, rfl⟩ := h
                rw [hd, ih _ _ _ _ ha, htag]; simp [Formula.encode])
             | (obtain ⟨⟨q1, a⟩, ha, ⟨q2, b⟩, hb, rfl, rfl⟩ := h
                first
                | (rw [hd, ih _ _ _ _ ha, ih _ _ _ _ hb, htag]; simp [Formula.encode])
                | (rw [hd, readTerm_exact w _ _ _ _ _ ha, readTerm_exact w _ _ _ _ _ hb, htag]
                   simp [Formula.encode])))

/-- **A word reads as a formula exactly when it is the encoding of a formula without template
arguments.** -/
theorem readFormulaAll_eq_some_iff {w : Bytes} {f : Formula} :
    readFormulaAll w = some f ↔ w = f.encode ∧ Abstract.fNoParam f := by
  constructor
  · intro h
    have hs := Abstract.readFormulaAll_spec h
    refine ⟨?_, hs.1⟩
    unfold readFormulaAll at h
    split at h
    · rename_i q f' hr
      split_ifs at h with hq
      obtain rfl := Option.some.inj h
      have := readFormula_exact w _ _ _ _ _ hr
      simpa [hq] using this
    · simp at h
  · rintro ⟨rfl, hf⟩
    exact Abstract.readFormulaAll_encode hf

end CDEBot.Arith
