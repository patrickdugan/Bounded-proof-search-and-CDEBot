import CDEBot.Arith.Machine

/-!
# The reading machine accepts exactly the encodings (M18)

* `lang_of_accepts` (completeness): a word the machine of `Arith/Machine.lean` accepts encodes a
  formula. With `run_formula` (soundness) this gives `accepts_iff`.
* `instcode_eq`: `instcode` is computed by the machine.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire

namespace Machine

/-! ## Completeness: the machine accepts only encodings -/

/-- The term with tag byte `x` and children `cs`. -/
def termOfTag : ℕ → List Term → Term
  | 50, [a] => .succ a
  | 54, [a] => .dec a
  | 55, [a] => .len a
  | 57, [a] => .d a
  | 98, [a] => .beta a
  | 51, [a, b] => .add a b
  | 52, [a, b] => .mul a b
  | 53, [a, b] => .cat a b
  | 56, [a, b] => .quot a b
  | 97, [a, b] => .inst a b
  | 99, [a, b, c, e] => .good a b c e
  | _, _ => .zero

theorem tArity_lt {x : ℕ} (h : tArity x < 5) :
    x = 49 ∨ x = 50 ∨ x = 54 ∨ x = 55 ∨ x = 57 ∨ x = 98 ∨ x = 51 ∨ x = 52 ∨ x = 53 ∨ x = 56 ∨
      x = 97 ∨ x = 99 := by
  unfold tArity at h
  split_ifs at h <;> omega

theorem termOfTag_spec {x : ℕ} (hx : tArity x < 5) {cs : List Term} (hl : cs.length = tArity x)
    (hn : ∀ t ∈ cs, Abstract.tNoParam t) :
    (termOfTag x cs).encode = UInt8.ofNat x :: (cs.map Term.encode).flatten ∧
      Abstract.tNoParam (termOfTag x cs) := by
  rcases tArity_lt hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : cs = [] := List.length_eq_zero_iff.mp hl
    exact ⟨rfl, trivial⟩
  all_goals first
    | (obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show cs.length = 1 from hl)
       exact ⟨by simp [termOfTag, Term.encode], hn a (by simp)⟩)
    | (obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (show cs.length = 2 from hl)
       exact ⟨by simp [termOfTag, Term.encode], hn a (by simp), hn b (by simp)⟩)
    | (obtain ⟨a, b, c, e, rfl⟩ := List.length_eq_four.mp (show cs.length = 4 from hl)
       exact ⟨by simp [termOfTag, Term.encode], hn a (by simp), hn b (by simp),
         hn c (by simp), hn e (by simp)⟩)

/-- Words made of the pending terms, then the pending formulas. -/
def Pending (tc nf : ℕ) (w : Bytes) : Prop :=
  ∃ (ts : List Term) (fs : List Formula), ts.length = tc ∧ fs.length = nf ∧
    (∀ t ∈ ts, Abstract.tNoParam t) ∧ (∀ f ∈ fs, Abstract.fNoParam f) ∧
    w = (ts.map Term.encode).flatten ++ (fs.map Formula.encode).flatten

/-- The rest of a binary field after `vl` digits whose first is `vf`. -/
def FieldRest (vl vf : ℕ) (ds : Bytes) : Prop :=
  (∀ c ∈ ds, hexDigit c < 2) ∧
    (if vl = 0 then ds ≠ [] ∧ (ds.length = 1 ∨ ds.head? = some 49) else (vf = 0 → ds = []))

/-- **The words that lead a state to acceptance.** -/
def Lang (s : St) (w : Bytes) : Prop :=
  s.err = false ∧
    if s.iv then ∃ ds rest, w = ds ++ 46 :: rest ∧ FieldRest s.vl s.vf ds ∧
      Pending s.tc s.fs.length rest
    else Pending s.tc s.fs.length w

theorem byte_eq {b : UInt8} {x : ℕ} (h : b.toNat = x) (hx : x < 256) : b = UInt8.ofNat x := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']; omega

theorem hexDigit_of_bit {b : UInt8} (h : b.toNat = 48 ∨ b.toNat = 49) :
    hexDigit b < 2 ∧ hexDigit b = b.toNat - 48 := by
  rcases h with h | h <;> rw [byte_eq h (by omega)] <;> decide

theorem fail_not_lang {s : St} {w : Bytes} : ¬ Lang s.fail w := by
  simp [Lang, St.fail]

/-- **One step back**: a word that leads the next state to acceptance, preceded by the byte read,
leads the state to acceptance. -/
theorem lang_step (s : St) (b : UInt8) (w : Bytes) (h : Lang (step s b).1 w) :
    Lang s (b :: w) := by
  rcases s with ⟨err, tc, td, fs, iv, va, vl, vf⟩
  cases err
  swap
  · simp [step, Lang] at h
  cases iv
  · -- outside a variable field
    by_cases htc : 0 < tc
    · by_cases h48 : b.toNat = 48
      · have hs : step ⟨false, tc, td, fs, false, va, vl, vf⟩ b =
            (⟨false, tc - 1, td, fs, true, 0, 0, 0⟩, some []) := by
          simp [step, htc, h48]
        rw [hs] at h
        obtain ⟨-, hiv⟩ := h
        simp only [↓reduceIte] at hiv
        obtain ⟨ds, rest, rfl, ⟨hd, hc⟩, ts, fs', hts, hfs, hnt, hnf, rfl⟩ := hiv
        simp only [↓reduceIte] at hc
        obtain ⟨m, hm⟩ : ∃ m, ds.length = m + 1 :=
          ⟨ds.length - 1, by have := List.length_pos_of_ne_nil hc.1; omega⟩
        have hb := eq_binary_of_bits m ds hm hd hc.2
        refine ⟨rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨.var (ds.foldl (fun a c => 2 * a + hexDigit c) 0) :: ts, fs', by simp; omega,
          hfs, ?_, hnf, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · trivial
          · exact hnt t ht
        · rw [byte_eq h48 (by omega)]
          simp only [List.map_cons, List.flatten_cons, Term.encode]
          rw [← hb]
          simp
      · by_cases hk : tArity b.toNat < 5
        · have hs : step ⟨false, tc, td, fs, false, va, vl, vf⟩ b =
              (⟨false, tc - 1 + tArity b.toNat, td, fs, false, va, vl, vf⟩, some [b]) := by
            simp [step, htc, h48, hk]
          rw [hs] at h
          obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, hnt, hnf, rfl⟩ := hp
          refine ⟨rfl, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hk' : (ts.take (tArity b.toNat)).length = tArity b.toNat := by
            simp; omega
          obtain ⟨he, hn⟩ := termOfTag_spec hk hk'
            (fun t ht => hnt t (List.mem_of_mem_take ht))
          refine ⟨termOfTag b.toNat (ts.take (tArity b.toNat)) :: ts.drop (tArity b.toNat), fs',
            by simp; omega, hfs, ?_, hnf, ?_⟩
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hn
            · exact hnt t (List.mem_of_mem_drop ht)
          · simp only [List.map_cons, List.flatten_cons, he, List.cons_append]
            rw [show UInt8.ofNat b.toNat = b by simp]
            congr 1
            conv_rhs => rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
        · have hs : step ⟨false, tc, td, fs, false, va, vl, vf⟩ b =
              ((⟨false, tc, td, fs, false, va, vl, vf⟩ : St).fail, some []) := by
            simp [step, htc, h48, hk]
          rw [hs] at h
          exact absurd h fail_not_lang
    · have htc0 : tc = 0 := by omega
      subst htc0
      rcases fs with _ | ⟨n, S⟩
      · have hs : step ⟨false, 0, td, [], false, va, vl, vf⟩ b =
            ((⟨false, 0, td, [], false, va, vl, vf⟩ : St).fail, some []) := by
          simp [step]
        rw [hs] at h
        exact absurd h fail_not_lang
      · have hst : step ⟨false, 0, td, n :: S, false, va, vl, vf⟩ b =
            if b.toNat = 48 ∨ b.toNat = 49 then (⟨false, 2, n, S, false, va, vl, vf⟩, some [b])
            else if b.toNat = 50 then (⟨false, 0, td, S, false, va, vl, vf⟩, some [b])
            else if b.toNat = 51 ∨ b.toNat = 52 ∨ b.toNat = 53 then
              (⟨false, 0, td, n :: n :: S, false, va, vl, vf⟩, some [b])
            else if b.toNat = 54 ∨ b.toNat = 55 then
              (⟨false, 0, td, (n + 1) :: S, false, va, vl, vf⟩, some [b])
            else ((⟨false, 0, td, n :: S, false, va, vl, vf⟩ : St).fail, some []) := by
          simp [step]
        rw [hst] at h
        refine ⟨rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        split_ifs at h with h1 h2 h3 h4
        · obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, hnt, hnf, rfl⟩ := hp
          obtain ⟨a, c, rfl⟩ := List.length_eq_two.mp hts
          refine ⟨[], (if b.toNat = 48 then .eq a c else .lt a c) :: fs', rfl, by simp [hfs],
            by simp, ?_, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · split_ifs <;> exact ⟨hnt a (by simp), hnt c (by simp)⟩
            · exact hnf f hf
          · rcases h1 with h1 | h1
            · simp only [List.map_cons, List.flatten_cons, byte_eq h1 (by omega)]
              simp [Formula.encode]
            · simp only [List.map_cons, List.flatten_cons, byte_eq h1 (by omega)]
              simp [Formula.encode]
        · obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, hnt, hnf, rfl⟩ := hp
          rw [List.length_eq_zero_iff] at hts; subst hts
          refine ⟨[], .falsum :: fs', rfl, by simp [hfs], by simp, ?_, ?_⟩
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · trivial
            · exact hnf f hf
          · simp [Formula.encode, byte_eq h2 (by omega)]
        · obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, hnt, hnf, rfl⟩ := hp
          rw [List.length_eq_zero_iff] at hts; subst hts
          match fs', hfs with
          | p :: q :: fs'', hfs =>
            have hp : Abstract.fNoParam p := hnf p (by simp)
            have hq : Abstract.fNoParam q := hnf q (by simp)
            refine ⟨[], (if b.toNat = 51 then .imp p q else if b.toNat = 52 then .and p q
              else .or p q) :: fs'', rfl, by simp at hfs ⊢; omega, by simp, ?_, ?_⟩
            · intro f hf
              rcases List.mem_cons.mp hf with rfl | hf
              · split_ifs <;> exact ⟨hp, hq⟩
              · exact hnf f (by simp [hf])
            · rcases h3 with h3 | h3 | h3 <;>
                simp [Formula.encode, byte_eq h3 (by omega)]
        · obtain ⟨-, hp⟩ := h
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨ts, fs', hts, hfs, hnt, hnf, rfl⟩ := hp
          rw [List.length_eq_zero_iff] at hts; subst hts
          match fs', hfs with
          | p :: fs'', hfs =>
            have hp : Abstract.fNoParam p := hnf p (by simp)
            refine ⟨[], (if b.toNat = 54 then .all p else .ex p) :: fs'', rfl,
              by simp at hfs ⊢; omega, by simp, ?_, ?_⟩
            · intro f hf
              rcases List.mem_cons.mp hf with rfl | hf
              · split_ifs <;> exact hp
              · exact hnf f (by simp [hf])
            · rcases h4 with h4 | h4 <;>
                simp [Formula.encode, byte_eq h4 (by omega)]
        · exact absurd h fail_not_lang
  · -- inside a variable field
    by_cases h46 : b.toNat = 46
    · by_cases hvl : vl = 0
      · have hs : step ⟨false, tc, td, fs, true, va, vl, vf⟩ b =
            ((⟨false, tc, td, fs, true, va, vl, vf⟩ : St).fail, some []) := by
          simp [step, h46, hvl]
        rw [hs] at h
        exact absurd h fail_not_lang
      · have hs : step ⟨false, tc, td, fs, true, va, vl, vf⟩ b =
            (⟨false, tc, td, fs, false, 0, 0, 0⟩, varPiece va td) := by
          simp [step, h46, hvl]
        rw [hs] at h
        obtain ⟨-, hp⟩ := h
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        refine ⟨rfl, ?_⟩
        simp only [↓reduceIte]
        refine ⟨[], w, by rw [byte_eq h46 (by omega)]; rfl, ⟨by simp, ?_⟩, hp⟩
        simp [hvl]
    · by_cases hb : b.toNat = 48 ∨ b.toNat = 49
      · by_cases hz : 0 < vl ∧ vf = 0
        · have hs : step ⟨false, tc, td, fs, true, va, vl, vf⟩ b =
              ((⟨false, tc, td, fs, true, va, vl, vf⟩ : St).fail, some []) := by
            simp [step, h46, hb, hz]
          rw [hs] at h
          exact absurd h fail_not_lang
        · have hs : step ⟨false, tc, td, fs, true, va, vl, vf⟩ b =
              (⟨false, tc, td, fs, true, 2 * va + (b.toNat - 48), vl + 1,
                if vl = 0 then b.toNat - 48 else vf⟩, some []) := by
            simp only [step, h46, hb, hz, ↓reduceIte, Bool.false_eq_true]
          rw [hs] at h
          obtain ⟨-, hp⟩ := h
          simp only [↓reduceIte] at hp
          obtain ⟨ds, rest, rfl, ⟨hd, hc⟩, hrest⟩ := hp
          simp only [Nat.add_one_ne_zero, ↓reduceIte] at hc
          have hbit := hexDigit_of_bit hb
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
                simp [byte_eq hb' (by omega)]
            · simp only [hvl, ↓reduceIte]
              intro hvf
              exact absurd ⟨Nat.pos_of_ne_zero hvl, hvf⟩ hz
      · have hs : step ⟨false, tc, td, fs, true, va, vl, vf⟩ b =
            ((⟨false, tc, td, fs, true, va, vl, vf⟩ : St).fail, some []) := by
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
    exact ⟨[], [], rfl, rfl, by simp, by simp, rfl⟩
  | b :: w, s, h => lang_step s b w (lang_of_accepts w _ h)

/-- **A word the machine accepts encodes a formula.** -/
theorem encodes_of_accepts {w : Bytes} (h : accepts (runS init w)) :
    ∃ f, Abstract.fNoParam f ∧ w = f.encode := by
  obtain ⟨-, hp⟩ := lang_of_accepts w init h
  simp only [init, Bool.false_eq_true, ↓reduceIte, List.length_singleton] at hp
  obtain ⟨ts, fs, hts, hfs, -, hnf, rfl⟩ := hp
  rw [List.length_eq_zero_iff] at hts; subst hts
  obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hfs
  exact ⟨f, hnf f (by simp), by simp⟩

/-! ## The machine computes `instcode` -/

theorem accepts_iff (w : Bytes) : accepts (runS init w) ↔ ∃ f, readFormulaAll w = some f := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := encodes_of_accepts h
    exact ⟨f, Abstract.readFormulaAll_encode hf⟩
  · rintro ⟨f, h⟩
    obtain ⟨rfl, hf⟩ := readFormulaAll_eq_some_iff.mp h
    obtain ⟨td, h1, -⟩ := run_formula [] f hf 0 0 []
    rw [show init = N 0 0 [0] from rfl, h1]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem render_of_read {w : Bytes} {f : Formula} (h : readFormulaAll w = some f) (c : Bytes) :
    render c (runP init w) = fEncodeAt c 0 f := by
  obtain ⟨rfl, hf⟩ := readFormulaAll_eq_some_iff.mp h
  obtain ⟨td, -, h2⟩ := run_formula c f hf 0 0 []
  exact h2

/-- **`instcode` is computed by the machine.** -/
theorem instcode_eq (a k : ℕ) : instcode a k =
    match decodeWord a with
    | some w => if accepts (runS init w) then wordnum (render (Term.num k).encode (runP init w))
      else 0
    | none => 0 := by
  unfold instcode
  rcases decodeWord a with _ | w
  · rfl
  · simp only
    rcases h : readFormulaAll w with _ | f
    · have : ¬ accepts (runS init w) := by
        rw [accepts_iff, h]; simp
      simp [this]
    · have : accepts (runS init w) := (accepts_iff w).mpr ⟨f, h⟩
      simp only [this, ↓reduceIte, render_of_read h, instantiate_encode (Term.scope_num k)]

end Machine

end CDEBot.Arith
