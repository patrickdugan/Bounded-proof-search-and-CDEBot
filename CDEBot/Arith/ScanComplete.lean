import CDEBot.Arith.Scan
import CDEBot.Arith.MachineComplete
import CDEBot.Lob.Certs

/-!
# The scanner accepts exactly the encodings (M20a)

* `lang_of_accepts` (completeness): a word the scanner of `Arith/Scan.lean` accepts from a state
  is made of the encodings of the terms and formulas that state expects. So a word accepted from
  `initF n` encodes a formula (`encodesF_of_accepts`), and one accepted from `initT n` encodes a
  term (`encodesT_of_accepts`).
* `readFormulaAll_iff`, `readTermAll_iff`: the readers of the checker, without declarations or
  template arguments, succeed exactly when the scanner accepts with no template argument, and
  they return the formula or term the word encodes.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire

namespace Scan

/-! ## Completeness -/

theorem termOfTag_enc {x : ℕ} (hx : Machine.tArity x < 5) {cs : List Term}
    (hl : cs.length = Machine.tArity x) :
    (Machine.termOfTag x cs).encode = UInt8.ofNat x :: (cs.map Term.encode).flatten := by
  rcases Machine.tArity_lt hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, cs⟩⟩⟩⟩⟩ <;>
  simp [Machine.tArity] at hl <;>
  simp [Machine.termOfTag, Term.encode]

/-- Words made of the pending terms, then the pending formulas. -/
def Pending (tc nf : ℕ) (w : Bytes) : Prop :=
  ∃ (ts : List Term) (fs : List Formula), ts.length = tc ∧ fs.length = nf ∧
    w = (ts.map Term.encode).flatten ++ (fs.map Formula.encode).flatten

/-- **The words that lead a state to acceptance.** -/
def Lang (s : St) (w : Bytes) : Prop :=
  s.err = false ∧
    if s.iv then ∃ ds rest, w = ds ++ 46 :: rest ∧ Machine.FieldRest s.vl s.vf ds ∧
      Pending s.tc s.fs.length rest
    else Pending s.tc s.fs.length w

theorem fail_not_lang {s : St} {w : Bytes} : ¬ Lang s.fail w := by
  simp [Lang, St.fail]

theorem binary_of_fieldRest {ds : Bytes} (h : Machine.FieldRest 0 0 ds) :
    ds = Term.binary (ds.foldl (fun a c => 2 * a + hexDigit c) 0) := by
  obtain ⟨hd, hc⟩ := h
  simp only [↓reduceIte] at hc
  obtain ⟨m, hm⟩ : ∃ m, ds.length = m + 1 :=
    ⟨ds.length - 1, by have := List.length_pos_of_ne_nil hc.1; omega⟩
  exact eq_binary_of_bits m ds hm hd hc.2

/-- Entering a field from term position: the word read is a variable or template argument
followed by the pending words. -/
theorem lang_enter_term {tc td : ℕ} {fs : List ℕ} {k : ℕ} {o p : Bool} {w : Bytes}
    (x : UInt8) (mk : ℕ → Term) (hmk : ∀ j, (mk j).encode = x :: (Term.binary j ++ [46]))
    (h : Lang ⟨false, tc - 1, td, fs, true, k, 0, 0, 0, o, p⟩ w) (htc : 0 < tc) :
    Pending tc fs.length (x :: w) := by
  obtain ⟨-, hiv⟩ := h
  simp only [↓reduceIte] at hiv
  obtain ⟨ds, rest, rfl, hf, ts, fs', hts, hfs, rfl⟩ := hiv
  have hb := binary_of_fieldRest hf
  refine ⟨mk (ds.foldl (fun a c => 2 * a + hexDigit c) 0) :: ts, fs', by simp; omega, hfs, ?_⟩
  simp only [List.map_cons, List.flatten_cons, hmk, ← hb]
  simp

/-- **One step back**: a word that leads the next state to acceptance, preceded by the byte read,
leads the state to acceptance. -/
theorem lang_step (s : St) (b : UInt8) (w : Bytes) (h : Lang (step s b).1 w) :
    Lang s (b :: w) := by
  rcases s with ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩
  cases err
  swap
  · simp [step, Lang] at h
  cases iv
  · -- outside a binary field
    by_cases htc : 0 < tc
    · by_cases h48 : b.toNat = 48
      · have hs : step ⟨false, tc, td, fs, false, ik, va, vl, vf, ord, np⟩ b =
            (⟨false, tc - 1, td, fs, true, 0, 0, 0, 0, ord, np⟩, .lit []) := by
          simp [step, htc, h48]
        rw [hs] at h
        refine ⟨rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Machine.byte_eq h48 (by omega)]
        exact lang_enter_term _ Term.var (fun j => rfl) h htc
      by_cases h63 : b.toNat = 63
      · have hs : step ⟨false, tc, td, fs, false, ik, va, vl, vf, ord, np⟩ b =
            (⟨false, tc - 1, td, fs, true, 1, 0, 0, 0, false, false⟩, .lit []) := by
          simp [step, htc, h63]
        rw [hs] at h
        refine ⟨rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Machine.byte_eq h63 (by omega)]
        exact lang_enter_term _ Term.param (fun j => rfl) h htc
      by_cases hk : Machine.tArity b.toNat < 5
      · have hs : step ⟨false, tc, td, fs, false, ik, va, vl, vf, ord, np⟩ b =
            (⟨false, tc - 1 + Machine.tArity b.toNat, td, fs, false, ik, va, vl, vf,
              ord && tOrd b.toNat, np⟩, .lit [b]) := by
          simp [step, htc, h48, h63, hk]
        rw [hs] at h
        obtain ⟨-, hp⟩ := h
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨ts, fs', hts, hfs, rfl⟩ := hp
        refine ⟨rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hk' : (ts.take (Machine.tArity b.toNat)).length = Machine.tArity b.toNat := by
          simp; omega
        have he := termOfTag_enc hk hk'
        refine ⟨Machine.termOfTag b.toNat (ts.take (Machine.tArity b.toNat)) ::
          ts.drop (Machine.tArity b.toNat), fs', by simp; omega, hfs, ?_⟩
        simp only [List.map_cons, List.flatten_cons, he, List.cons_append]
        rw [show UInt8.ofNat b.toNat = b by simp]
        congr 1
        conv_rhs => rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
      · have hs : step ⟨false, tc, td, fs, false, ik, va, vl, vf, ord, np⟩ b =
            ((⟨false, tc, td, fs, false, ik, va, vl, vf, ord, np⟩ : St).fail, .lit []) := by
          simp [step, htc, h48, h63, hk]
        rw [hs] at h
        exact absurd h fail_not_lang
    · have htc0 : tc = 0 := by omega
      subst htc0
      rcases fs with _ | ⟨n, S⟩
      · have hs : step ⟨false, 0, td, [], false, ik, va, vl, vf, ord, np⟩ b =
            ((⟨false, 0, td, [], false, ik, va, vl, vf, ord, np⟩ : St).fail, .lit []) := by
          simp [step]
        rw [hs] at h
        exact absurd h fail_not_lang
      · refine ⟨rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        by_cases h1 : b.toNat = 48 ∨ b.toNat = 49
        · have hs : ∃ o, step ⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord, np⟩ b =
              (⟨false, 2, n, S, false, ik, va, vl, vf, o, np⟩, .lit [b]) := by
            rcases h1 with h1 | h1
            · exact ⟨ord, by simp [step, h1]⟩
            · exact ⟨false, by simp [step, h1]⟩
          obtain ⟨o, hs⟩ := hs
          rw [hs] at h
          obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, rfl⟩ := hp
          obtain ⟨a, c, rfl⟩ := List.length_eq_two.mp hts
          refine ⟨[], (if b.toNat = 48 then .eq a c else .lt a c) :: fs', rfl, by simp [hfs], ?_⟩
          rcases h1 with h1 | h1
          · simp only [List.map_cons, List.flatten_cons, Machine.byte_eq h1 (by omega)]
            simp [Formula.encode]
          · simp only [List.map_cons, List.flatten_cons, Machine.byte_eq h1 (by omega)]
            simp [Formula.encode]
        by_cases h2 : b.toNat = 50
        · have hs : step ⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord, np⟩ b =
              (⟨false, 0, td, S, false, ik, va, vl, vf, ord, np⟩, .lit [b]) := by
            simp [step, h2]
          rw [hs] at h
          obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, rfl⟩ := hp
          rw [List.length_eq_zero_iff] at hts; subst hts
          refine ⟨[], .falsum :: fs', rfl, by simp [hfs], ?_⟩
          simp [Formula.encode, Machine.byte_eq h2 (by omega)]
        by_cases h3 : b.toNat = 51 ∨ b.toNat = 52 ∨ b.toNat = 53
        · have hs : ∃ o, step ⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord, np⟩ b =
              (⟨false, 0, td, n :: n :: S, false, ik, va, vl, vf, o, np⟩, .lit [b]) := by
            rcases h3 with h3 | h3 | h3
            · exact ⟨ord, by simp [step, h3]⟩
            · exact ⟨false, by simp [step, h3]⟩
            · exact ⟨false, by simp [step, h3]⟩
          obtain ⟨o, hs⟩ := hs
          rw [hs] at h
          obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, rfl⟩ := hp
          rw [List.length_eq_zero_iff] at hts; subst hts
          match fs', hfs with
          | p :: q :: fs'', hfs =>
            refine ⟨[], (if b.toNat = 51 then .imp p q else if b.toNat = 52 then .and p q
              else .or p q) :: fs'', rfl, by simp at hfs ⊢; omega, ?_⟩
            rcases h3 with h3 | h3 | h3 <;>
              simp [Formula.encode, Machine.byte_eq h3 (by omega)]
        by_cases h4 : b.toNat = 54 ∨ b.toNat = 55
        · have hs : ∃ o, step ⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord, np⟩ b =
              (⟨false, 0, td, (n + 1) :: S, false, ik, va, vl, vf, o, np⟩, .lit [b]) := by
            rcases h4 with h4 | h4
            · exact ⟨ord, by simp [step, h4]⟩
            · exact ⟨false, by simp [step, h4]⟩
          obtain ⟨o, hs⟩ := hs
          rw [hs] at h
          obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, rfl⟩ := hp
          rw [List.length_eq_zero_iff] at hts; subst hts
          match fs', hfs with
          | p :: fs'', hfs =>
            refine ⟨[], (if b.toNat = 54 then .all p else .ex p) :: fs'', rfl,
              by simp at hfs ⊢; omega, ?_⟩
            rcases h4 with h4 | h4 <;>
              simp [Formula.encode, Machine.byte_eq h4 (by omega)]
        by_cases h63 : b.toNat = 63
        · have hs : step ⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord, np⟩ b =
              (⟨false, 0, n, S, true, 2, 0, 0, 0, false, false⟩, .lit []) := by
            simp [step, h63]
          rw [hs] at h
          obtain ⟨-, hiv⟩ := h
          simp only [↓reduceIte] at hiv
          obtain ⟨ds, rest, rfl, hf, ts, fs', hts, hfs, rfl⟩ := hiv
          rw [List.length_eq_zero_iff] at hts; subst hts
          have hb := binary_of_fieldRest hf
          refine ⟨[], .param (ds.foldl (fun a c => 2 * a + hexDigit c) 0) :: fs', rfl,
            by simp [hfs], ?_⟩
          rw [Machine.byte_eq h63 (by omega)]
          simp only [List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil,
            List.nil_append]
          rw [show (Formula.param (ds.foldl (fun a c => 2 * a + hexDigit c) 0)).encode =
            63 :: (Term.binary (ds.foldl (fun a c => 2 * a + hexDigit c) 0) ++ [46]) from rfl,
            ← hb]
          simp
        · have hs : step ⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord, np⟩ b =
              ((⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord, np⟩ : St).fail, .lit []) := by
            have h48 : b.toNat ≠ 48 := fun e => h1 (Or.inl e)
            have h49 : b.toNat ≠ 49 := fun e => h1 (Or.inr e)
            have h52 : b.toNat ≠ 52 := fun e => h3 (Or.inr (Or.inl e))
            have h53 : b.toNat ≠ 53 := fun e => h3 (Or.inr (Or.inr e))
            have h51 : b.toNat ≠ 51 := fun e => h3 (Or.inl e)
            have h54 : b.toNat ≠ 54 := fun e => h4 (Or.inl e)
            have h55 : b.toNat ≠ 55 := fun e => h4 (Or.inr e)
            simp [step, h48, h49, h2, h51, h52, h53, h54, h55, h63]
          rw [hs] at h
          exact absurd h fail_not_lang
  · -- inside a binary field
    by_cases h46 : b.toNat = 46
    · by_cases hvl : vl = 0
      · have hs : step ⟨false, tc, td, fs, true, ik, va, vl, vf, ord, np⟩ b =
            ((⟨false, tc, td, fs, true, ik, va, vl, vf, ord, np⟩ : St).fail, .lit []) := by
          simp [step, h46, hvl]
        rw [hs] at h
        exact absurd h fail_not_lang
      · have hs : step ⟨false, tc, td, fs, true, ik, va, vl, vf, ord, np⟩ b =
            (⟨false, tc, td, fs, false, 0, 0, 0, 0, ord, np⟩, .hole ik va td) := by
          simp [step, h46, hvl]
        rw [hs] at h
        obtain ⟨-, hp⟩ := h
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        refine ⟨rfl, ?_⟩
        simp only [↓reduceIte]
        refine ⟨[], w, by rw [Machine.byte_eq h46 (by omega)]; rfl, ⟨by simp, ?_⟩, hp⟩
        simp [hvl]
    · by_cases hb : b.toNat = 48 ∨ b.toNat = 49
      · by_cases hz : 0 < vl ∧ vf = 0
        · have hs : step ⟨false, tc, td, fs, true, ik, va, vl, vf, ord, np⟩ b =
              ((⟨false, tc, td, fs, true, ik, va, vl, vf, ord, np⟩ : St).fail, .lit []) := by
            simp [step, h46, hb, hz]
          rw [hs] at h
          exact absurd h fail_not_lang
        · have hs : step ⟨false, tc, td, fs, true, ik, va, vl, vf, ord, np⟩ b =
              (⟨false, tc, td, fs, true, ik, 2 * va + (b.toNat - 48), vl + 1,
                if vl = 0 then b.toNat - 48 else vf, ord, np⟩, .lit []) := by
            simp only [step, h46, hb, hz, ↓reduceIte, Bool.false_eq_true]
          rw [hs] at h
          obtain ⟨-, hp⟩ := h
          simp only [↓reduceIte] at hp
          obtain ⟨ds, rest, rfl, ⟨hd, hc⟩, hrest⟩ := hp
          simp only [Nat.add_one_ne_zero, ↓reduceIte] at hc
          have hbit := Machine.hexDigit_of_bit hb
          refine ⟨rfl, ?_⟩
          simp only [↓reduceIte]
          refine ⟨b :: ds, rest, rfl, ⟨?_, ?_⟩, hrest⟩
          · intro c hcm
            rcases List.mem_cons.mp hcm with rfl | hcm
            · exact hbit.1
            · exact hd c hcm
          · by_cases hvl : vl = 0
            · simp only [hvl, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
                List.length_cons, true_and] at hc ⊢
              rcases hb with hb' | hb'
              · have := hc (by omega)
                subst this
                left; rfl
              · right
                simp [Machine.byte_eq hb' (by omega)]
            · simp only [hvl, ↓reduceIte]
              intro hvf
              exact absurd ⟨Nat.pos_of_ne_zero hvl, hvf⟩ hz
      · have hs : step ⟨false, tc, td, fs, true, ik, va, vl, vf, ord, np⟩ b =
            ((⟨false, tc, td, fs, true, ik, va, vl, vf, ord, np⟩ : St).fail, .lit []) := by
          simp [step, h46, hb]
        rw [hs] at h
        exact absurd h fail_not_lang

/-- **Completeness by induction on the word.** -/
theorem lang_of_accepts : ∀ (w : Bytes) (s : St), accepts (runS s w) → Lang s w
  | [], s, h => by
    obtain ⟨he, hi, htc, hfs⟩ := h
    refine ⟨he, ?_⟩
    simp only [runS_nil] at hi htc hfs
    simp only [hi, Bool.false_eq_true, ↓reduceIte, htc, hfs, List.length_nil]
    exact ⟨[], [], rfl, rfl, rfl⟩
  | b :: w, s, h => lang_step s b w (lang_of_accepts w _ h)

/-- **A word accepted from a formula state encodes a formula.** -/
theorem encodesF_of_accepts {w : Bytes} {n : ℕ} (h : accepts (runS (initF n) w)) :
    ∃ f : Formula, w = f.encode := by
  obtain ⟨-, hp⟩ := lang_of_accepts w (initF n) h
  simp only [initF, Bool.false_eq_true, ↓reduceIte, List.length_singleton] at hp
  obtain ⟨ts, fs, hts, hfs, rfl⟩ := hp
  rw [List.length_eq_zero_iff] at hts; subst hts
  obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hfs
  exact ⟨f, by simp⟩

/-- **A word accepted from a term state encodes a term.** -/
theorem encodesT_of_accepts {w : Bytes} {n : ℕ} (h : accepts (runS (initT n) w)) :
    ∃ t : Term, w = t.encode := by
  obtain ⟨-, hp⟩ := lang_of_accepts w (initT n) h
  simp only [initT, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hp
  obtain ⟨ts, fs, hts, hfs, rfl⟩ := hp
  rw [List.length_eq_zero_iff] at hfs; subst hfs
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hts
  exact ⟨t, by simp⟩

/-! ## The readers of the checker -/

/-- A word is read as a formula exactly when the scanner accepts it with no template argument. -/
theorem readFormulaAll_iff (w : Bytes) (n : ℕ) :
    (∃ f, readFormulaAll w = some f) ↔
      accepts (runS (initF n) w) ∧ (runS (initF n) w).np = true := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨rfl, hnp⟩ := readFormulaAll_eq_some_iff.mp hf
    obtain ⟨h1, -, h3, -⟩ := run_initF (fun _ _ _ => []) f n
    exact ⟨h1, by rw [h3]; exact (Lob.Formula.noParam_iff f).2 hnp⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨f, rfl⟩ := encodesF_of_accepts h1
    obtain ⟨-, -, h3, -⟩ := run_initF (fun _ _ _ => []) f n
    rw [h3] at h2
    exact ⟨f, Abstract.readFormulaAll_encode ((Lob.Formula.noParam_iff f).1 h2)⟩

/-- A word reads as a term exactly when it is the encoding of a term without template
arguments. -/
theorem readTermAll_eq_some_iff {w : Bytes} {t : Term} :
    readTermAll w = some t ↔ w = t.encode ∧ t.noParam = true := by
  constructor
  · intro h
    unfold readTermAll at h
    split at h
    · rename_i q t' hr
      split_ifs at h with hq
      obtain rfl := Option.some.inj h
      have h1 := readTerm_exact w _ _ _ _ _ hr
      have h2 := Abstract.readTerm_spec w _ _ _ _ _ hr
      subst hq
      refine ⟨by simpa using h1, (Lob.Term.noParam_iff _).2 h2.1⟩
    · simp at h
  · rintro ⟨rfl, ht⟩
    exact Lob.readTermAll_encode ht

/-- A word is read as a term exactly when the scanner accepts it with no template argument. -/
theorem readTermAll_iff (w : Bytes) (n : ℕ) :
    (∃ t, readTermAll w = some t) ↔
      accepts (runS (initT n) w) ∧ (runS (initT n) w).np = true := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨rfl, hnp⟩ := readTermAll_eq_some_iff.mp ht
    obtain ⟨h1, -, h3, -⟩ := run_initT (fun _ _ _ => []) t n
    exact ⟨h1, by rw [h3]; exact hnp⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := encodesT_of_accepts h1
    obtain ⟨-, -, h3, -⟩ := run_initT (fun _ _ _ => []) t n
    rw [h3] at h2
    exact ⟨t, Lob.readTermAll_encode h2⟩

end Scan

end CDEBot.Arith
