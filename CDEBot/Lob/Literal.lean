import CDEBot.Lob.Dovetail
import CDEBot.Statements.Claims.Compared

/-!
# Literal quotation: the remarks of Appendix F.4 (M16)

The literal box `B^V_{m,φ}(k̄)` reads a word of length at most `m` with end `φ(k̄)`.

* **Genuine template** (`literalExpansion`): when the free slot of `φ` occurs, `φ(k̄)` contains
  `k̄`, so `|k̄| ≤ |w| ≤ m`; the quotation node then has `O(m)` bytes, since `|m̄| ≤ 7m + 1` and
  `|B^V_{m,φ}(k̄)| = O(|m̄| + |k̄| |V|)`.
* **Dummy slot** (`dummySlot`): when the slot does not occur, `φ(k̄) = φ(0̄)` for every `k`, so one
  fixed word `w₀` of length `m` is an input at every `k`. The literal boxes
  `B^V_{m,φ}(k̄)` are pairwise distinct when `V` reads its formula argument (`formulaSlot_many`),
  and a decoder is a function, so a uniform linear rule would put infinitely many distinct
  certificates within `e m` bytes.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

/-! ## Instantiation -/

/-- Instantiation is the substitution of a one-element list. -/
theorem Formula.instantiate_eq_many (f : Formula) (t : Term) : f.instantiate t = f.many [t] := by
  unfold Formula.instantiate Formula.subst Formula.many
  congr 1
  funext n q
  simp only [Formula.substVar, Formula.manyVar]
  rcases lt_trichotomy q n with h | rfl | h
  · simp [h]
  · simp
  · have h3 : [t][q - n]? = none := by simp; omega
    simp [show ¬ q < n by omega, show q ≠ n by omega, h3, h]

theorem Term.bind_congr_occ {σ σ' π : ℕ → Term} {P : ℕ → Bool}
    (h : ∀ i, P i = false → σ i = σ' i) : ∀ t : Term, t.anyVar P = false →
      t.bind σ π = t.bind σ' π := by
  intro t
  induction t <;> simp_all [Term.anyVar, Term.bind]

/-- A substitution only matters at the variables that occur. -/
theorem Formula.bind_congr_occ {σ σ' πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula}
    {P : ℕ → ℕ → Bool} (h : ∀ m i, P m i = false → σ m i = σ' m i) :
    ∀ (f : Formula) (n : ℕ), f.anyVar P n = false → f.bind σ πt πf n = f.bind σ' πt πf n := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n hf
    simp only [Formula.anyVar, Bool.or_eq_false_iff] at hf
    simp only [Formula.bind]
    rw [Term.bind_congr_occ (h n) a hf.1, Term.bind_congr_occ (h n) b hf.2]
  | falsum => intro _ _; rfl
  | param j => intro _ _; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n hf
    simp only [Formula.anyVar, Bool.or_eq_false_iff] at hf
    simp only [Formula.bind]
    rw [ihp n hf.1, ihq n hf.2]
  | all p ih | ex p ih =>
    intro n hf
    simp only [Formula.anyVar] at hf
    simp only [Formula.bind]
    rw [ih (n + 1) hf]

/-- On a dummy slot, instantiation does not depend on the argument. -/
theorem Formula.instantiate_dummy {φ : Formula} (h : φ.frees 0 = false) (t t' : Term) :
    φ.instantiate t = φ.instantiate t' := by
  unfold Formula.instantiate Formula.subst
  refine Formula.bind_congr_occ (P := fun n q => q == 0 + n) (fun m i hi => ?_) φ 0 h
  simp only [Nat.zero_add, beq_eq_false_iff_ne, ne_eq] at hi
  simp [Formula.substVar, hi]

/-! ## The size of a literal box -/

theorem binary_zero : Term.binary 0 = [UInt8.ofNat 48] := by
  rw [Term.binary]
  simp

theorem length_many_var0_le {vf : Formula} (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2)
    {b : Term} (hb : b.scope = 0) :
    (vf.many [.var 0, b]).encode.length ≤ (3 + b.encode.length) * vf.encode.length := by
  unfold Formula.many
  refine Formula.length_encode_bind_le (by omega) vf 0 hvf (fun m i _ hi => ?_)
  have hv := length_var_pos i
  simp only [Formula.manyVar]
  split_ifs with h
  · nlinarith
  · rcases (show i - m = 0 ∨ i - m = 1 by omega) with h0 | h0
    · obtain rfl : i = m := by omega
      simp only [Nat.sub_self, List.getElem?_cons_zero, Term.shift_var, le_refl, ↓reduceIte,
        Nat.zero_add]
      nlinarith
    · simp only [h0, List.getElem?_cons_succ, List.getElem?_cons_zero, Term.shift_closed hb]
      nlinarith

theorem length_boxend_le {vf : Formula} (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (φ : Formula) (k m : ℕ) :
    (boxend vf φ k (Term.num m)).encode.length ≤ 8 + (Term.num m).encode.length +
      (4 + (Term.num (wordnum φ.encode)).encode.length + (Term.num k).encode.length) *
        vf.encode.length := by
  have h := length_many_var0_le hvf hvs (b := .inst (Term.num (wordnum φ.encode)) (Term.num k))
    (by simp [Term.scope])
  have h' : (vf.many [.var 0, .inst (Term.num (wordnum φ.encode)) (Term.num k)]).encode.length ≤
      (4 + (Term.num (wordnum φ.encode)).encode.length + (Term.num k).encode.length) *
        vf.encode.length := by
    refine h.trans (le_of_eq ?_)
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil]
    ring
  simp only [boxend, Formula.encode, Term.encode, Term.num_shift, binary_zero,
    List.length_append, List.length_cons, List.length_nil]
  omega

theorem ell_le_self {m : ℕ} (hm : 1 ≤ m) : ell m ≤ m :=
  max_le hm (Nat.size_le.2 Nat.lt_two_pow_self)

/-! ## The remarks -/

/-- **Literal quotation is linear on a genuine template** (Appendix F.4). -/
@[headline] theorem literalExpansion : LiteralExpansion := by
  intro vf gs φ hvf hvs hφ hfr
  refine ⟨60 + 2 * φ.encode.length + 2 * ((5 + (Term.num (wordnum φ.encode)).encode.length) *
    vf.encode.length) + 2 * vf.encode.length, fun k m w hw hlen => ?_⟩
  have hφp := noParam_of_instantiate (end_of_decode hw).1
  refine ⟨_, decode_quotWord_lit hvf hvs hφ hφp hw hlen, ?_⟩
  rw [length_quotWord]
  have hB := length_boxend_le hvf hvs φ k m
  have hw2 := length_of_decode hw
  have hk : (Term.num k).encode.length ≤ m := by
    have h1 := encode_many_ge (args := [Term.num k]) (j := 0) (u := Term.num k)
      (fun n => Term.num_shift k n 0) rfl hfr
    rw [← Formula.instantiate_eq_many] at h1
    omega
  have hm1 : 1 ≤ m := by omega
  have hm : (Term.num m).encode.length ≤ 7 * m + 1 :=
    (num_encode_le_ell m).trans (by have := ell_le_self hm1; omega)
  simp only [List.length_append, List.length_cons, List.length_nil]
  generalize (Term.num (wordnum φ.encode)).encode.length = C at hB ⊢
  generalize (Term.num k).encode.length = K at hB hk ⊢
  generalize (Term.num m).encode.length = M at hB hm ⊢
  generalize vf.encode.length = V at hB ⊢
  generalize φ.encode.length = X
  have hKV : (4 + C + K) * V ≤ (5 + C) * V + V * m :=
    calc (4 + C + K) * V ≤ (5 + C + m) * V := Nat.mul_le_mul_right _ (by omega)
      _ = (5 + C) * V + V * m := by ring
  have hX : X ≤ X * m := Nat.le_mul_of_pos_right X hm1
  have hY : (5 + C) * V ≤ (5 + C) * V * m := Nat.le_mul_of_pos_right _ hm1
  have e : (60 + 2 * X + 2 * ((5 + C) * V) + 2 * V) * m =
      60 * m + 2 * (X * m) + 2 * ((5 + C) * V * m) + 2 * (V * m) := by ring
  rw [e]
  omega

/-- The literal boxes at a fixed bound are pairwise distinct when `V` reads its formula
argument. -/
theorem boxend_injective {vf : Formula} (h1 : vf.frees 1 = true) (φ : Formula) (m : ℕ) {k k' : ℕ}
    (h : boxend vf φ k (Term.num m) = boxend vf φ k' (Term.num m)) : k = k' := by
  simp only [boxend, Formula.ex.injEq, Formula.and.injEq, Term.num_shift, true_and] at h
  have hs := fun (k : ℕ) => formulaSlot_many (u := .inst (Term.num (wordnum φ.encode))
    (Term.num k)) (args := [.var 0, .inst (Term.num (wordnum φ.encode)) (Term.num k)]) (j := 1)
    (fun n => Term.shift_closed (by simp [Term.scope]) n 0) rfl vf
  have := (hs k).symm.trans (h ▸ hs k')
  simp only [h1, ↓reduceIte, Option.some.injEq, Term.inst.injEq, true_and] at this
  have hn := congrArg Term.numer this
  rw [Term.numer_num, Term.numer_num] at hn
  exact Option.some.inj hn

/-- **No linear rule on a dummy slot** (Appendix F.4). -/
@[headline] theorem dummySlot : DummySlot := by
  intro vf gs φ w₀ _ _ h1 _ h0 hw₀ ⟨e, he⟩
  have hk : ∀ k, ∃ q, decode q vf gs false = some (boxend vf φ k (Term.num w₀.length)) ∧
      q.length ≤ e * w₀.length := fun k =>
    he k w₀.length w₀ (by rw [Formula.instantiate_dummy h0 _ (Term.num 0)]; exact hw₀) le_rfl
  choose f hf using hk
  have hinj : Function.Injective f := fun k k' hkk' =>
    boxend_injective h1 φ w₀.length (Option.some.inj ((hf k).1.symm.trans (hkk' ▸ (hf k').1)))
  exact Set.infinite_range_of_injective hinj ((bytesUpTo (e * w₀.length)).finite_toSet.subset
    (by rintro _ ⟨k, rfl⟩; exact mem_bytesUpTo _ _ (hf k).2))

end CDEBot.Lob
