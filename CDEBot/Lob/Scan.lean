import CDEBot.Lob.HalfBudget

/-!
# Certificates in the scan (M14)

The scan (6) at budget `k` tries the printable words of length `1, …, k` in shortlex order:

* `mem_searchWords`: a printable nonempty word of length at most `k` is tried;
* `tailWord_printable`: the instance words `tail(p, K, k)` are printable, since every payload sits
  in a hexadecimal field;
* `search_length_le`: the first accepted word is no longer than any accepted word of the scan;
* `ell_lt_name_ladder`, `name_le_queryX`: the joint queries at the ladder hold the name of the
  ladder, whose encoding holds the numeral `k̄`, so their certificates are longer than `ℓ(k)`.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract CDEBot.Interpreter CDEBot.Guest

/-! ## Printable words -/

theorem hexChar_mem_alphabet : ∀ n, n < 16 → xfield.hexChar n ∈ Words.alphabet := by
  decide

theorem xfield_printable (b : Bytes) : ∀ c ∈ xfield b, c ∈ Words.alphabet := by
  rw [xfield_eq, List.forall_mem_append]
  refine ⟨?_, by decide⟩
  induction b with
  | nil => simp [hexDigits]
  | cons c b ih =>
    rw [hexDigits_cons]
    have hc := UInt8.toNat_lt c
    simp only [List.forall_mem_cons]
    exact ⟨hexChar_mem_alphabet _ (by omega), hexChar_mem_alphabet _ (by omega), ih⟩

/-- **The instance words are printable.** -/
theorem tailWord_printable (F : Formula) (K : ℕ) (p : Bytes) (k : ℕ) :
    ∀ c ∈ tailWord F K p k, c ∈ Words.alphabet := by
  simp only [tailWord, mpWord, specWord, baseWord, cmpWord, List.forall_mem_append]
  repeat' constructor
  all_goals first | exact xfield_printable _ | decide

/-- **A printable word of length `1, …, k` is tried by the scan at budget `k`.** -/
theorem mem_searchWords {k : ℕ} {w : Bytes} (hk : 0 < k) (ha : ∀ c ∈ w, c ∈ Words.alphabet)
    (h0 : 0 < w.length) (hl : w.length ≤ k) : w ∈ searchWords k := by
  have hidx : ∀ c ∈ w, Words.alphabet.idxOf c < 100 := fun c hc => by
    rw [← Words.alphabet_length]
    exact List.idxOf_lt_length_iff.2 (ha c hc)
  set v : List (Fin 100) := w.attach.map fun c => ⟨Words.alphabet.idxOf c.1, hidx c.1 c.2⟩
  have hv : Words.toBytes v = w := by
    simp only [Words.toBytes, v, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val w]
    refine List.map_congr_left fun c _ => ?_
    simp [Words.letter, List.getElem_idxOf]
  have hvl : v.length = w.length := by simp [v]
  simp only [searchWords, List.mem_filterMap, List.mem_range]
  refine ⟨Words.rank 100 v, ?_, ?_⟩
  · simp only [Words.searchSize, show k ≠ 0 by omega, ↓reduceIte]
    exact Words.rank_lt_wordCount (by omega) (by omega)
  · simp only [Words.rankword, Option.map_eq_some_iff]
    exact ⟨v, Words.unrank_eq_some_iff.2 (by simp [show k ≠ 0 by omega, hvl]; omega), hv⟩

/-! ## The first accepted word is the shortest -/

theorem length_le_of_rankword {k j j' : ℕ} {w w' : Bytes} (hk : 0 < k) (hj : j < j')
    (h : Words.rankword k j = some w) (h' : Words.rankword k j' = some w') :
    w.length ≤ w'.length := by
  simp only [Words.rankword, Option.map_eq_some_iff] at h h'
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨v', hv', rfl⟩ := h'
  rw [Words.unrank_eq_some_iff] at hv hv'
  simp only [show k ≠ 0 by omega, ↓reduceIte] at hv hv'
  simp only [Words.toBytes, List.length_map]
  by_contra hlt
  push Not at hlt
  have := Words.rank_lt_rank_of_length_lt (b := 100) (List.ne_nil_of_length_pos hv'.1.1) hlt
  omega

theorem searchWords_pairwise {k : ℕ} (hk : 0 < k) :
    (searchWords k).Pairwise fun w w' => w.length ≤ w'.length := by
  unfold searchWords
  exact List.Pairwise.filterMap (R := fun j j' => j < j') (Words.rankword k)
    (fun j j' hjj' w hw w' hw' => length_le_of_rankword hk hjj' hw hw') List.pairwise_lt_range

/-- **The scan returns a shortest accepted word.** -/
theorem search_length_le {I : Installation} {x : Frame} {k : ℕ} {H : Formula} {w₁ w : Bytes}
    (hk : 0 < k) (h : search I x k H = some w₁) (hw : w ∈ searchWords k)
    (hd : I.decode x w = some H) : w₁.length ≤ w.length := by
  unfold search at h
  rw [List.find?_eq_some_iff_append] at h
  obtain ⟨-, as, bs, hl, has⟩ := h
  have hp := searchWords_pairwise hk
  unfold searchWords at hp hw
  rw [hl] at hp hw
  rw [List.pairwise_append, List.pairwise_cons] at hp
  rcases List.mem_append.1 hw with h1 | h1
  · have := has w h1
    simp [hd] at this
  · rcases List.mem_cons.1 h1 with rfl | h2
    · exact le_rfl
    · exact hp.2.1.1 w h2

/-! ## The name of the ladder holds the budget numeral -/

theorem nameFrom_encode_ge : ∀ (cs : List Bytes) (t : Term),
    t.encode.length ≤ (nameFrom t cs).encode.length
  | [], _ => le_rfl
  | c :: cs, t => by
    have := nameFrom_encode_ge cs (Term.cat t (chunk c))
    change t.encode.length ≤ (nameFrom (Term.cat t (chunk c)) cs).encode.length
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at this
    omega

theorem Term.plug_cat (a b : Term) (args : List Syn) :
    (Term.cat a b).plug args = .cat (a.plug args) (b.plug args) := rfl

/-- Count the independently printed budget fields in a source template. -/
def budgetFields : List Block → ℕ
  | [] => 0
  | .lit _ :: bs => budgetFields bs
  | .hole _ _ :: bs => 1 + budgetFields bs

private theorem template_encode_ge (k : ℕ) : ∀ (bs : List Block) (acc : Term) (pend : Bytes),
    (acc.plug [.inl (Term.num k)]).encode.length + budgetFields bs * ell k ≤
      ((tmpl acc pend bs).plug [.inl (Term.num k)]).encode.length
  | [], acc, pend => by
    simpa only [budgetFields, tmpl, plug_nameFrom, zero_mul, add_zero] using
      nameFrom_encode_ge (runs pend) (acc.plug [.inl (Term.num k)])
  | .lit w :: bs, acc, pend => template_encode_ge k bs acc (pend ++ w)
  | .hole u v :: bs, acc, pend => by
    have h := template_encode_ge k bs
      (.cat (nameFrom acc (runs (pend ++ u))) (.dec (.param 0))) v
    have hAcc := nameFrom_encode_ge (runs (pend ++ u)) (acc.plug [.inl (Term.num k)])
    have hNum := ell_le_num_encode k
    simp only [Term.plug_cat, plug_nameFrom, plug_hole, Term.encode, List.length_append,
      List.length_cons, List.length_nil] at h
    simp only [budgetFields, tmpl, Nat.add_mul, one_mul]
    omega

/-- Each separated budget field contributes a numeral to the literal source name. -/
theorem budgetFields_name_le (bs : List Block) (h : ∀ b ∈ bs, b.Ok) (k : ℕ) :
    budgetFields bs * ell k ≤ (name (bs.flatMap (Block.inst k))).encode.length := by
  rw [name_flatMap _ h]
  exact le_trans (Nat.le_add_left ..) (template_encode_ge k bs (Term.num 1) [])

theorem budgetFields_append (xs ys : List Block) :
    budgetFields (xs ++ ys) = budgetFields xs + budgetFields ys := by
  induction xs with
  | nil => simp [budgetFields]
  | cons a xs ih => cases a <;> simp [budgetFields, ih, Nat.add_assoc]

/-- **`ℓ(k) < |⌜Q(s_k)⌝|`**: the name of the ladder print holds `dec(k̄)`. -/
theorem ell_lt_name_ladder (k : ℕ) (m : List Bytes) :
    ell k < (name (ladder k m)).encode.length := by
  rw [ladder_eq, name_flatMap _ (ladderBlocks_ok m)]
  simp only [ladderBlocks, tmpl, List.nil_append, plug_nameFrom]
  refine lt_of_lt_of_le ?_ (nameFrom_encode_ge _ _)
  rw [Term.plug_cat, plug_hole]
  have := ell_le_num_encode k
  simp only [Term.encode, List.length_append, List.length_cons, List.length_nil]
  omega

/-- The query `X_a(s, t) = R(Q(s), Q(t), ā)` holds a copy of `Q(s)` when `R` uses slot `0`. -/
theorem name_le_queryX {R : Formula} (hR : R.frees 0 = true) (x : Frame) (a : ℕ) :
    (name x.1).encode.length ≤ (queryX R x a).encode.length :=
  encode_many_ge (args := [name x.1, name x.2, Term.num a]) (j := 0)
    (fun n => Term.name_shift _ n 0) rfl hR

end CDEBot.Lob
