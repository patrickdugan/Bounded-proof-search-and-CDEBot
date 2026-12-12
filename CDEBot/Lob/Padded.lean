import CDEBot.Lob.Quotation
import CDEBot.Lob.Scan

/-!
# The padded checker (M16, Appendix C)

The padded checker follows every conjunction end `F` by `2^|⌜F⌝|` zero bytes. So an accepted
word whose end is a conjunction holds at least `2^|⌜F⌝|` bytes (`pow_le_length_of_padded`).
The paragraph of Appendix C follows:

* exact quotation stays linear when the verifier's outer connective is not a conjunction, since
  the end `V(⌜w⌝, ⌜F⌝)` of the quotation node is then not padded (`decode_exactWord_pad`);
* a conjunction whose encoding holds the numeral `k̄` needs more than `k` bytes, so logarithmic
  specialization fails for `(x = x) ∧ (0 = 0)` and the closed box at half budget is empty for
  `(x ≠ x) ∧ (0 = 0)`;
* the joint query `J_a(s_k, t)` is a conjunction holding the name of the ladder print, so no
  joint scan succeeds at a positive budget and `E_k = ∅` (`exceptions_padded`).
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract CDEBot.Interpreter CDEBot.Guest

/-! ## Padding -/

/-- **Padding.** An accepted padded word whose end is a conjunction holds at least `2^|⌜F⌝|`
bytes. -/
theorem pow_le_length_of_padded {w : Bytes} {vf : Formula} {gs : List Formula} {F : Formula}
    (h : decode w vf gs true = some F) (hF : isConj F = true) :
    2 ^ F.encode.length ≤ w.length := by
  have hc := cert_of_decode h
  rw [cert_succ] at hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨tag, -, hc⟩ := hc
  by_cases htg : tag < 48 ∨ 53 < tag
  · simp [htg] at hc
  simp only [htg, ↓reduceIte, Option.bind_eq_some_iff] at hc
  obtain ⟨⟨p1, raw⟩, -, fend, hfend, hc⟩ := hc
  by_cases hsc : fend.scope ≠ 0
  · simp [hsc] at hc
  simp only [hsc, ↓reduceIte] at hc
  have hb : RecBound w (cert w vf gs true w.length) := fun x y e hc => by
    have := cert_transport w vf gs true _ x y e hc
    exact ⟨by omega, this.2.1⟩
  split_ifs at hc with hpad
  · simp only [Option.bind_eq_some_iff] at hc
    obtain ⟨p2, hp2, hc⟩ := hc
    obtain ⟨rfl, -⟩ := certBody_transport hb hc
    have hle : 2 ^ F.encode.length ≤ 2 ^ raw.length :=
      Nat.pow_le_pow_right (by norm_num) (readFormulaAll_spec hfend).2
    unfold padTest at hp2
    split_ifs at hp2 with hl
    · omega
  · obtain ⟨rfl, -⟩ := certBody_transport hb hc
    simp [hF] at hpad

/-- A padded word for a conjunction whose encoding is at least `ℓ(k)` long has more than `k`
bytes. -/
theorem lt_length_of_padded {w : Bytes} {vf : Formula} {gs : List Formula} {F : Formula} {k : ℕ}
    (h : decode w vf gs true = some F) (hF : isConj F = true) (hk : ell k ≤ F.encode.length) :
    k < w.length :=
  (lt_two_pow_ell k).trans_le
    ((Nat.pow_le_pow_right (by norm_num) hk).trans (pow_le_length_of_padded h hF))

/-! ## Exact quotation -/

theorem isConj_many {f : Formula} (h : isConj f = false) (args : List Term) :
    isConj (f.many args) = false := by
  cases f <;> simp_all [isConj, Formula.many, Formula.bind]

section Nodes

variable {vf : Formula} {gs : List Formula}

/-- The head of a node whose end is not padded. -/
theorem cert_node_unpadded {W r : Bytes} {fuel : ℕ} {tag : UInt8} {E : Formula} {pad : Bool}
    (hW : W = tag :: (xfield E.encode ++ r)) (htag : ¬ (tag < 48 ∨ 53 < tag))
    (hE : E.scope = 0) (hEp : E.noParam = true) (hc : isConj E = false) :
    cert W vf gs pad (fuel + 1) 0 =
      certBody W vf gs (cert W vf gs pad fuel) tag E (1 + (2 * E.encode.length + 1)) := by
  have h0 : W[0]? = some tag := by rw [hW]; rfl
  have h1 : W.drop 1 = xfield E.encode ++ r := by rw [hW]; rfl
  rw [cert_succ, h0, Option.bind_some]
  simp only [htag, ↓reduceIte, hexField_xfield h1, Option.bind_some,
    readFormulaAll_encode ((Formula.noParam_iff E).1 hEp), hE, ne_eq, not_true_eq_false, hc,
    Bool.and_false, Bool.false_eq_true]

/-- **Exact quotation in the padded checker**: for a verifier whose outer connective is not a
conjunction, an accepted padded `u` of end `F` gives `V(⌜u⌝, ⌜F⌝)` by the unpadded node. -/
theorem decode_exactWord_pad {u : Bytes} {F : Formula} (hvf : vf.noParam = true)
    (hvs : vf.scope ≤ 2) (hcv : isConj vf = false) (hu : decode u vf gs true = some F) :
    decode (exactWord (vf.many [Term.num (wordnum u), Term.num (wordnum F.encode)]) u) vf gs
        true = some (vf.many [Term.num (wordnum u), Term.num (wordnum F.encode)]) := by
  set E := vf.many [Term.num (wordnum u), Term.num (wordnum F.encode)] with hEdef
  have hE : E.scope = 0 :=
    Nat.le_zero.1 (Formula.scope_many_le (by simpa using hvs) (by simp))
  have hEp : E.noParam = true := Formula.noParam_many hvf (by simp)
  have hW : exactWord E u = 53 :: (xfield E.encode ++ u) := by simp [exactWord]
  have hl : (exactWord E u).length = 1 + (2 * E.encode.length + 1) + u.length := by
    simp [exactWord]; omega
  have h0 : (exactWord E u).drop (1 + (2 * E.encode.length + 1)) = u ++ [] :=
    drop_of_eq_append (pre := 53 :: xfield E.encode) (by simp [exactWord]) (by simp; omega)
  have h1 := cert_at (fuel := (exactWord E u).length) hu h0 (by omega)
  have hs : slice (exactWord E u) (1 + (2 * E.encode.length + 1))
      (1 + (2 * E.encode.length + 1) + u.length) = u := by
    simp only [slice, Nat.add_sub_cancel_left, h0, List.append_nil, List.take_length]
  apply decode_of_cert
  rw [cert_node_unpadded hW (by decide) hE hEp (isConj_many hcv _)]
  simp only [certBody, show (53 : UInt8) ≠ 48 by decide, show (53 : UInt8) ≠ 49 by decide,
    ↓reduceIte, body53, h1, Option.bind_some, hs, ← hEdef]
  rw [hl]

end Nodes

/-! ## No nondefault return -/

/-- The joint query holds the name of the first source, through the partner slot of its second
conjunct. -/
theorem name_lt_queryJ {R : Formula} (hR : R.frees 1 = true) (x : Frame) (a : ℕ) :
    (name x.1).encode.length < (queryJ R x a).encode.length := by
  have := encode_many_ge (args := [name x.2, name x.1, Term.num a]) (j := 1)
    (fun n => Term.name_shift _ n 0) rfl (f := R) hR
  simp only [queryJ, queryY, queryX, Frame.swap, Formula.encode,
    List.length_append, List.length_cons, List.length_nil] at this ⊢
  omega

/-- **`E_k = ∅` for the padded checker**: no joint scan of the ladder succeeds at a positive
budget, since an accepted word for the conjunction `J_a(s_k, t)` has more than `k` bytes. -/
theorem exceptions_padded {m : List Bytes} {vf R : Formula} {gs : List Formula}
    (hs : StandardModel m true vf gs (.closed vf gs R true)) {k : ℕ} :
    exceptions (.closed vf gs R true) m k = ∅ := by
  ext t
  simp only [exceptions, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  by_contra hne
  rw [ladderMap_eq] at hne
  simp only [show (Installation.closed vf gs R true).ret = R from rfl] at hne
  cases hf : List.find? (fun a => decide (a ∈ ret m t) &&
      (search (.closed vf gs R true) (ladder k m, t) k
        (queryJ R (ladder k m, t) (Installed.aid a))).isSome) m.dropLast with
  | none => rw [hf] at hne; exact hne rfl
  | some b =>
    have hb := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hb
    obtain ⟨-, w, hw⟩ := hb
    have hd := search_spec hw
    have hwk := length_le_of_mem_searchWords (search_mem hw)
    have hsound := (checkerSoundness true vf R gs hs.ground hs.verifier).1
    obtain ⟨hx, -⟩ := returns_of_joint hs.ret (hsound _ _ _ hd)
    have h1 : R.frees 1 = true := frees_one hs.ret hx
    have hlen := lt_length_of_padded (k := k) hd rfl
      ((ell_lt_name_ladder k m).le.trans (name_lt_queryJ h1 (ladder k m, t) (Installed.aid b)).le)
    omega

/-- **Appendix C, the padded checker.** -/
@[headline] theorem paddedChecker : PaddedChecker := by
  intro m vf R gs
  refine ⟨fun hvf hvs hcv => ⟨340 * vf.encode.length + 2, fun w F hw => ?_⟩,
    fun k w hk hd => ?_, fun k w hk hw hd => ?_, fun hs k _ => exceptions_padded hs⟩
  · refine ⟨_, decode_exactWord_pad hvf hvs hcv hw, ?_⟩
    have hw2 := length_of_decode hw
    have h1 := length_num_wordnum_le w
    have h2 := length_num_wordnum_le F.encode
    have hE := length_many_two_le hvf hvs (Term.scope_num (wordnum w))
      (Term.scope_num (wordnum F.encode))
    set V := vf.encode.length
    set E := vf.many [Term.num (wordnum w), Term.num (wordnum F.encode)]
    have hM : 1 + (Term.num (wordnum w)).encode.length +
        (Term.num (wordnum F.encode)).encode.length ≤ 170 * w.length := by omega
    have hEV : E.encode.length ≤ 170 * w.length * V :=
      hE.trans (Nat.mul_le_mul_right V hM)
    simp only [exactWord, List.length_append, length_xfield]
    simp only [List.length_cons, List.length_nil]
    nlinarith
  · refine lt_length_of_padded hd rfl ?_
    have := ell_le_num_encode k
    simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil]
    omega
  · have := lt_length_of_padded hd rfl (k := k) (by
      have := ell_le_num_encode k
      simp only [Formula.neg, Formula.encode, List.length_append, List.length_cons,
        List.length_nil]
      omega)
    omega

end CDEBot.Lob
