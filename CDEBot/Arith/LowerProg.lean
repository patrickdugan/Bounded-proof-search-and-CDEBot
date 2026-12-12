import CDEBot.Arith.ReadProg

/-!
# `lower` as a program, and tables of attributes (M20a)

`lower` and the graph translation `tr gs` (`Arith/TrProg.lean`) are computed by a table over the
positions of the input word (`TableProg`): the entry at position `P` and sort `s` holds the end
of the term (`s = 0`) or formula (`s = 1`) starting at `P`, and an attribute of it. An entry is
computed from the entries of its children (`AttrTable.attr_table`); at fuel `|w| + 1` the entry
at position `0` holds the attribute of the whole formula. The children of a term are read by one
loop (`AttrProg.chainG`).

## Main results

* `AttrTable.attr_table`: a table whose step computes each entry from the entries of the
  children holds the attribute of the whole formula.
* `AttrProg.lowerP_nat`: `lowerP` computes `lower` on codes; the attribute of a formula is the
  code of `lower` of it, and of a term its code.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL ifEq ifEq₂ ltP c256 wordC)
open SubstProg (nthP)
open TableProg

/-! ## Tables of attributes -/

namespace AttrTable

variable (w : Bytes) (aT : Term → ℕ) (aF : Formula → ℕ)

/-- The entries: at `2P` the end and attribute of a term starting at `P`, at `2P + 1` of a
formula, for terms and formulas shorter than the fuel. -/
def GoodA (f e v : ℕ) : Prop :=
  (∃ P t r, w.drop P = t.encode ++ r ∧ e = 2 * P ∧ t.encode.length < f ∧
    v = pair (P + t.encode.length) (aT t) + 1) ∨
  (∃ P g r, w.drop P = g.encode ++ r ∧ e = 2 * P + 1 ∧ g.encode.length < f ∧
    v = pair (P + g.encode.length) (aF g) + 1)

/-- The entries a table at fuel `f` holds. -/
def LooksA (f T : ℕ) : Prop := ∀ e v, GoodA w aT aF f e v → nthP.eval ![e, T] = v

theorem lookT {f T : ℕ} (h : LooksA w aT aF f T) {P : ℕ} {t : Term} {r : Bytes}
    (hd : w.drop P = t.encode ++ r) (hl : t.encode.length < f) :
    nthP.eval ![2 * P, T] = pair (P + t.encode.length) (aT t) + 1 :=
  h _ _ (Or.inl ⟨P, t, r, hd, rfl, hl, rfl⟩)

theorem lookF {f T : ℕ} (h : LooksA w aT aF f T) {P : ℕ} {g : Formula} {r : Bytes}
    (hd : w.drop P = g.encode ++ r) (hl : g.encode.length < f) :
    nthP.eval ![2 * P + 1, T] = pair (P + g.encode.length) (aF g) + 1 :=
  h _ _ (Or.inr ⟨P, g, r, hd, rfl, hl, rfl⟩)

/-- **A table of attributes.** If every entry of a term or formula is computed by `Step` from
the entries of the fuel below, the table at fuel `|w| + 1` holds the attribute of the formula
`w` at position `0`. -/
theorem attr_table (Step : Fn 3) (Size : Fn 1) (x : ℕ) (hE : Size.eval ![x] = 2 * (w.length + 1))
    (hT : ∀ f T, LooksA w aT aF f T → ∀ P t r, w.drop P = t.encode ++ r →
      t.encode.length < f + 1 → Step.eval ![2 * P, T, x] = pair (P + t.encode.length) (aT t) + 1)
    (hF : ∀ f T, LooksA w aT aF f T → ∀ P g r, w.drop P = g.encode ++ r →
      g.encode.length < f + 1 →
        Step.eval ![2 * P + 1, T, x] = pair (P + g.encode.length) (aF g) + 1)
    (g : Formula) (hw : w = g.encode) :
    nthP.eval ![1, (tableP Step Size).eval ![w.length + 1, x]] = pair w.length (aF g) + 1 := by
  refine table_spec Step Size x _ hE (GoodA w aT aF) ?_ ?_ ?_ (w.length + 1) 1 _
    (Or.inr ⟨0, g, [], by simp [hw], rfl, by simp [hw], by simp [hw]⟩)
  · rintro e v (⟨P, t, r, -, -, hl, -⟩ | ⟨P, g, r, -, -, hl, -⟩) <;> omega
  · rintro f e v (⟨P, t, r, hd, rfl, -, rfl⟩ | ⟨P, g, r, hd, rfl, -, rfl⟩) he
    · rw [List.drop_eq_nil_of_le (by omega)] at hd
      exact absurd (List.append_eq_nil_iff.mp hd.symm).1 (Abstract.encode_ne_nil_term t)
    · rw [List.drop_eq_nil_of_le (by omega)] at hd
      exact absurd (List.append_eq_nil_iff.mp hd.symm).1 (Abstract.encode_ne_nil g)
  · rintro f T ih e v (⟨P, t, r, hd, rfl, hl, rfl⟩ | ⟨P, g, r, hd, rfl, hl, rfl⟩) -
    · exact hT f T ih P t r hd hl
    · exact hF f T ih P g r hd hl

end AttrTable

/-! ## The step context -/

namespace AttrProg

open WireProg ReadProg AttrTable
open InstProg (tArityP)

section Programs

/-- The word code of the input (`x = ⟪a, extra⟫`). -/
def aX : Fn 3 := .fst (.var 2)
/-- The extra input. -/
def gX : Fn 3 := .snd (.var 2)
/-- The position of the entry. -/
def pX : Fn 3 := .div (.var 0) (.num 2)
/-- The tag at the position. -/
def cX : Fn 3 := byteAt aX pX
/-- The field after the tag. -/
def chX : Fn 3 := .call₂ chunkP aX (.add pX .one)
/-- Its end. -/
def chQ : Fn 3 := .fst (.sub chX .one)
/-- Its bytes. -/
def chB : Fn 3 := .snd (.sub chX .one)
/-- The code of the tag, the field and the dot. -/
def fieldCode : Fn 3 := .cat (.cat (.add c256 cX) chB) (wordC [46])
/-- The entry at position `q` and sort `s`. -/
def lk (q s : Fn 3) : Fn 3 := lookP (.var 1) (.add (.mul (.num 2) q) s)
/-- The first child, of sort `s`. -/
def e₁ (s : ℕ) : Fn 3 := lk (.add pX .one) (.num s)
/-- Its end. -/
def q₁ (s : ℕ) : Fn 3 := .fst (.sub (e₁ s) .one)
/-- Its attribute. -/
def c₁ (s : ℕ) : Fn 3 := .snd (.sub (e₁ s) .one)
/-- The second child, of sort `s`. -/
def e₂ (s : ℕ) : Fn 3 := lk (q₁ s) (.num s)
/-- Its end. -/
def q₂ (s : ℕ) : Fn 3 := .fst (.sub (e₂ s) .one)
/-- Its attribute. -/
def c₂ (s : ℕ) : Fn 3 := .snd (.sub (e₂ s) .one)

/-- The term children (inputs `j`, `T`, `q`): after `j` steps,
`⟪end, ⟪concatenated attributes, reversed stack of attributes⟫⟫`. -/
def chainG : Fn 3 :=
  .prec (.pr (.var 1) (.pr (wordC []) .zero))
    (.pr (.fst (.sub (lookP (.var 2) (.mul (.num 2) (.fst (.var 0)))) .one))
      (.pr (.cat (.fst (.snd (.var 0))) (.snd (.sub (lookP (.var 2) (.mul (.num 2) (.fst (.var 0))))
          .one)))
        (pushP (.snd (.sub (lookP (.var 2) (.mul (.num 2) (.fst (.var 0)))) .one))
          (.snd (.snd (.var 0))))))

/-- The children of the term at the position. -/
def chainT : Fn 3 := .call₃ chainG (tArityP cX) (.var 1) (.add pX .one)

/-- The size of the table, `2 (|w| + 1)`. -/
def sizeA : Fn 1 := .mul (.num 2) (.add (.len (.fst (.var 0))) .one)

end Programs

section Nat

open TrialC InstProg

variable (w : Bytes) (aT : Term → ℕ) (aF : Formula → ℕ)

/-- The concatenation of codes. -/
noncomputable def catN (l : List ℕ) : ℕ := l.foldl catCode 1

theorem flatten_split (cs : List Term) {j : ℕ} (hj : j < cs.length) :
    (cs.map Term.encode).flatten = ((cs.take j).map Term.encode).flatten ++
      (cs[j].encode ++ ((cs.drop (j + 1)).map Term.encode).flatten) := by
  calc (cs.map Term.encode).flatten = ((cs.take j ++ cs.drop j).map Term.encode).flatten := by
        rw [List.take_append_drop]
    _ = ((cs.take j).map Term.encode).flatten ++ ((cs.drop j).map Term.encode).flatten := by
        rw [List.map_append, List.flatten_append]
    _ = _ := by rw [List.drop_eq_getElem_cons hj, List.map_cons, List.flatten_cons]

theorem chainG_nat (f T q₀ : ℕ) (cs : List Term) (r : Bytes)
    (hd : w.drop q₀ = (cs.map Term.encode).flatten ++ r) (hl : ∀ t ∈ cs, t.encode.length < f)
    (hL : LooksA w aT aF f T) : ∀ j ≤ cs.length, chainG.eval ![j, T, q₀] =
      pair (q₀ + ((cs.take j).map Term.encode).flatten.length)
        (pair (catN ((cs.take j).map aT)) (encL ((cs.take j).reverse.map aT)))
  | 0, _ => by simp [chainG, eval_wordC_nat, catN, encL, wordnum]
  | j + 1, hj => by
    have hdj : w.drop (q₀ + ((cs.take j).map Term.encode).flatten.length) =
        cs[j].encode ++ (((cs.drop (j + 1)).map Term.encode).flatten ++ r) := by
      have := Abstract.drop_add_of_drop (u := ((cs.take j).map Term.encode).flatten)
        (r := cs[j].encode ++ (((cs.drop (j + 1)).map Term.encode).flatten ++ r))
        (by rw [hd, flatten_split cs (by omega : j < cs.length)]; simp)
      exact this
    have hlook := lookT w aT aF hL hdj (hl _ (List.getElem_mem _))
    have ih := chainG_nat f T q₀ cs r hd hl hL j (by omega)
    have h1 : chainG.eval ![j + 1, T, q₀] =
        pair (π₁ (nthP.eval ![2 * π₁ (chainG.eval ![j, T, q₀]), T] - 1))
          (pair (wcat (π₁ (π₂ (chainG.eval ![j, T, q₀])))
              (π₂ (nthP.eval ![2 * π₁ (chainG.eval ![j, T, q₀]), T] - 1)))
            (pair (π₂ (nthP.eval ![2 * π₁ (chainG.eval ![j, T, q₀]), T] - 1))
              (π₂ (π₂ (chainG.eval ![j, T, q₀]))) + 1)) := by
      simp [chainG, lookP, pushP]
    rw [h1, ih]
    simp only [pi₁_pair, pi₂_pair, hlook, Nat.add_sub_cancel, wcat_nat,
      List.take_succ_eq_append_getElem (by omega : j < cs.length), List.map_append,
      List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, encL, catN, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Nat.add_assoc]

theorem catN_wordnum (l : List Term) :
    catN (l.map fun t => wordnum t.encode) = wordnum (l.map Term.encode).flatten := by
  have : ∀ (u : Bytes) (l : List Term), (l.map fun t => wordnum t.encode).foldl catCode
      (wordnum u) = wordnum (u ++ (l.map Term.encode).flatten) := by
    intro u l
    induction l generalizing u with
    | nil => simp
    | cons t l ih => simp [catCode_wordnum, ih]
  simpa [catN, wordnum] using this [] l

/-- A term that is not a variable or parameter: its tag and its children. -/
theorem term_split (t : Term) (hv : ∀ i, t ≠ .var i) (hp : ∀ j, t ≠ .param j) :
    ∃ (c : UInt8) (cs : List Term), t.encode = c :: (cs.map Term.encode).flatten ∧
      Machine.tArity c.toNat = cs.length ∧ c.toNat ≠ 48 ∧ c.toNat ≠ 63 := by
  cases t with
  | var i => exact absurd rfl (hv i)
  | param j => exact absurd rfl (hp j)
  | zero => exact ⟨49, [], rfl, rfl, by decide, by decide⟩
  | succ a => exact ⟨50, [a], by simp [Term.encode], rfl, by decide, by decide⟩
  | add a b => exact ⟨51, [a, b], by simp [Term.encode], rfl, by decide, by decide⟩
  | mul a b => exact ⟨52, [a, b], by simp [Term.encode], rfl, by decide, by decide⟩
  | cat a b => exact ⟨53, [a, b], by simp [Term.encode], rfl, by decide, by decide⟩
  | dec a => exact ⟨54, [a], by simp [Term.encode], rfl, by decide, by decide⟩
  | len a => exact ⟨55, [a], by simp [Term.encode], rfl, by decide, by decide⟩
  | quot a b => exact ⟨56, [a, b], by simp [Term.encode], rfl, by decide, by decide⟩
  | d a => exact ⟨57, [a], by simp [Term.encode], rfl, by decide, by decide⟩
  | inst a b => exact ⟨97, [a, b], by simp [Term.encode], rfl, by decide, by decide⟩
  | beta a => exact ⟨98, [a], by simp [Term.encode], rfl, by decide, by decide⟩
  | good a b c e => exact ⟨99, [a, b, c, e], by simp [Term.encode], rfl, by decide, by decide⟩

/-- The input of an attribute table. -/
noncomputable def xA (G : ℕ) : ℕ := pair (wordnum w) G

theorem ctxA (P s T G : ℕ) (hs : s < 2) :
    aX.eval ![2 * P + s, T, xA w G] = wordnum w ∧ gX.eval ![2 * P + s, T, xA w G] = G ∧
    pX.eval ![2 * P + s, T, xA w G] = P ∧
    (Fn.mod (.var 0) (.num 2) : Fn 3).eval ![2 * P + s, T, xA w G] = s := by
  simp only [aX, gX, pX, xA, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_div, Fn.eval_mod,
    eval_num_nat, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    pi₁_pair, pi₂_pair, fdiv_nat, fmod_nat, true_and]
  omega

theorem sizeA_nat (G : ℕ) : sizeA.eval ![xA w G] = 2 * (w.length + 1) := by
  simp [sizeA, xA, wlen_wordnum]

section Ctx

variable {w} {v : Fin 3 → ℕ} {P T : ℕ}
variable (hA : aX.eval v = wordnum w) (hP : pX.eval v = P) (hT : v 1 = T)
include hA hP

theorem cX_nat {c : UInt8} {r : Bytes} (hd : w.drop P = c :: r) : cX.eval v = c.toNat := by
  have h := Abstract.getElem?_of_drop hd
  obtain ⟨hp, hc⟩ := List.getElem?_eq_some_iff.mp h
  rw [cX, byteAt_nat w hp _ _ _ hA hP, hc]

/-- A field after the tag: `c b .` with `b` free of dots. -/
theorem field_nat {c : UInt8} {b r : Bytes} (hd : w.drop P = c :: (b ++ 46 :: r))
    (hb : (46 : UInt8) ∉ b) :
    chQ.eval v = P + (c :: (b ++ [46])).length ∧
      fieldCode.eval v = wordnum (c :: (b ++ [46])) := by
  have hch : Wire.chunk w (P + 1) = some (P + 1 + b.length + 1, b) :=
    Abstract.chunk_eq_some.2 ⟨r, Abstract.drop_succ_of_drop hd, hb, rfl⟩
  have hX : chX.eval v = pair (P + 1 + b.length + 1) (wordnum b) + 1 := by
    simp only [chX, Fn.eval_call₂, Fn.eval_add, Fn.eval_one, hA, hP, chunkP_nat, hch, optNB]
  refine ⟨?_, ?_⟩
  · simp only [chQ, Fn.eval_fst, Fn.eval_sub, Fn.eval_one, hX, fsub_nat, Nat.add_sub_cancel,
      pi₁_pair, List.length_cons, List.length_append, List.length_nil]
    omega
  · simp only [fieldCode, Fn.eval_cat, Fn.eval_add, eval_c256_nat, chB, Fn.eval_snd, Fn.eval_sub,
      Fn.eval_one, hX, fsub_nat, Nat.add_sub_cancel, pi₂_pair, eval_wordC_nat, cX_nat hA hP hd,
      wcat_nat]
    rw [show 256 + c.toNat = wordnum [c] by simp [wordnum], catCode_wordnum, catCode_wordnum]
    rfl

omit hA in
include hT in
theorem e₁_nat (s : ℕ) : (e₁ s).eval v = nthP.eval ![2 * (P + 1) + s, T] := by
  simp only [e₁, lk, lookP, Fn.eval_call₂, Fn.eval_add, Fn.eval_mul, eval_num_nat, Fn.eval_one,
    Fn.eval_var, hP, hT]

omit hA hP in
include hT in
theorem e₂_nat (s : ℕ) : (e₂ s).eval v = nthP.eval ![2 * π₁ ((e₁ s).eval v - 1) + s, T] := by
  simp only [e₂, q₁, lk, lookP, Fn.eval_call₂, Fn.eval_add, Fn.eval_mul, eval_num_nat,
    Fn.eval_fst, Fn.eval_sub, Fn.eval_one, Fn.eval_var, hT, fsub_nat]

end Ctx

/-! ## `lower` -/

section LowerPrograms

/-- Shift a term code by one. -/
def shiftC (c : Fn 3) : Fn 3 := .call₃ SubstProg.tshiftP c .one .zero

/-- The entry of a term: its end and its code. -/
def lowerT : Fn 3 :=
  ifEq cX 48 (pushP chQ fieldCode)
    (ifEq cX 63 (pushP chQ fieldCode)
      (pushP (.fst chainT) (.cat (.add c256 cX) (.fst (.snd chainT)))))

/-- The entry of a formula: its end and the code of `lower` of it. -/
def lowerF : Fn 3 :=
  ifEq cX 48 (pushP (q₂ 0) (.cat (.cat (wordC [48]) (c₁ 0)) (c₂ 0)))
  (ifEq cX 49 (pushP (q₂ 0) (.cat (.cat (.cat (.cat (wordC [51, 54, 51, 48, 51]) (shiftC (c₁ 0)))
      (wordC [50, 48, 48, 46])) (shiftC (c₂ 0))) (wordC [50, 50])))
  (ifEq cX 50 (pushP (.add pX .one) (wordC [50]))
  (ifEq cX 51 (pushP (q₂ 1) (.cat (.cat (wordC [51]) (c₁ 1)) (c₂ 1)))
  (ifEq cX 52 (pushP (q₂ 1) (.cat (.cat (.cat (.cat (wordC [51, 51]) (c₁ 1)) (wordC [51])) (c₂ 1))
      (wordC [50, 50])))
  (ifEq cX 53 (pushP (q₂ 1) (.cat (.cat (.cat (wordC [51, 51]) (c₁ 1)) (wordC [50])) (c₂ 1)))
  (ifEq cX 54 (pushP (q₁ 1) (.cat (wordC [54]) (c₁ 1)))
  (ifEq cX 55 (pushP (q₁ 1) (.cat (.cat (wordC [51, 54, 51]) (c₁ 1)) (wordC [50, 50])))
  (pushP chQ fieldCode))))))))

/-- One entry of the table of `lower`. -/
def lowerStep : Fn 3 := .ite (.mod (.var 0) (.num 2)) lowerF lowerT

/-- **`lower`** (input `a`). -/
def lowerP : Fn 1 :=
  .snd (.sub (lookP (.call₂ (tableP lowerStep sizeA) (.add (.len (.var 0)) .one)
    (.pr (.var 0) .zero)) (.num 1)) .one)

end LowerPrograms

section Child

variable {v : Fin 3 → ℕ} {P T : ℕ} (hP : pX.eval v = P) (hT : v 1 = T)
include hP hT

theorem child₁ (s : ℕ) {Q C : ℕ} (h : nthP.eval ![2 * (P + 1) + s, T] = pair Q C + 1) :
    (q₁ s).eval v = Q ∧ (c₁ s).eval v = C := by
  have he : (e₁ s).eval v = pair Q C + 1 := by rw [e₁_nat hP hT, h]
  simp only [q₁, c₁, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, fsub_nat, he,
    Nat.add_sub_cancel, pi₁_pair, pi₂_pair, and_self]

theorem child₂ (s : ℕ) {Q C Q' C' : ℕ} (h : nthP.eval ![2 * (P + 1) + s, T] = pair Q C + 1)
    (h' : nthP.eval ![2 * Q + s, T] = pair Q' C' + 1) :
    (q₂ s).eval v = Q' ∧ (c₂ s).eval v = C' := by
  have he : (e₁ s).eval v = pair Q C + 1 := by rw [e₁_nat hP hT, h]
  have he' : (e₂ s).eval v = pair Q' C' + 1 := by
    rw [e₂_nat hT, he, Nat.add_sub_cancel, pi₁_pair, h']
  simp only [q₂, c₂, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, fsub_nat, he',
    Nat.add_sub_cancel, pi₁_pair, pi₂_pair, and_self]

end Child

theorem length_le_flatten {cs : List Term} {t : Term} (ht : t ∈ cs) :
    t.encode.length ≤ (cs.map Term.encode).flatten.length :=
  (List.sublist_flatten_of_mem (List.mem_map_of_mem ht)).length_le

theorem binary_zero : Term.binary 0 = [48] := by
  rw [Term.binary]; rfl

section LowerNat

/-- The entries of the table of `lower`. -/
abbrev LooksL (f T : ℕ) : Prop :=
  LooksA w (fun t => wordnum t.encode) (fun g => wordnum g.lower.encode) f T

theorem lowerT_nat {f T : ℕ} (hL : LooksL w f T) {P : ℕ} {t : Term} {r : Bytes}
    (hd : w.drop P = t.encode ++ r) (hl : t.encode.length < f + 1) :
    lowerT.eval ![2 * P, T, xA w 0] = pair (P + t.encode.length) (wordnum t.encode) + 1 := by
  obtain ⟨hA, -, hP, -⟩ := ctxA w P 0 T 0 (by norm_num)
  simp only [Nat.add_zero] at hA hP
  by_cases hv : ∃ i, t = .var i
  · obtain ⟨i, rfl⟩ := hv
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc] at hd ⊢
    obtain ⟨hq, hc⟩ := field_nat hA hP hd (Abstract.dot_not_mem_binary i)
    have hX : cX.eval ![2 * P, T, xA w 0] = 48 := by rw [cX_nat hA hP hd]; rfl
    simp only [lowerT, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      hq, hc]
  by_cases hp : ∃ j, t = .param j
  · obtain ⟨j, rfl⟩ := hp
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc] at hd ⊢
    obtain ⟨hq, hc⟩ := field_nat hA hP hd (Abstract.dot_not_mem_binary j)
    have hX : cX.eval ![2 * P, T, xA w 0] = 63 := by rw [cX_nat hA hP hd]; rfl
    simp only [lowerT, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      hq, hc, show (63 : ℕ) ≠ 48 by decide]
  obtain ⟨c, cs, he, har, h48, h63⟩ := term_split t (fun i h => hv ⟨i, h⟩) (fun j h => hp ⟨j, h⟩)
  rw [he] at hd hl ⊢
  simp only [List.cons_append] at hd
  have hX : cX.eval ![2 * P, T, xA w 0] = c.toNat := cX_nat hA hP hd
  have hd1 := Abstract.drop_succ_of_drop hd
  have hlc : ∀ u ∈ cs, u.encode.length < f := fun u hu => by
    have := length_le_flatten hu
    simp only [List.length_cons] at hl
    omega
  have hch := chainG_nat w _ _ f T (P + 1) cs r hd1 hlc hL cs.length le_rfl
  rw [List.take_length] at hch
  have hC : chainT.eval ![2 * P, T, xA w 0] = chainG.eval ![cs.length, T, P + 1] := by
    simp only [chainT, Fn.eval_call₃, eval_tArityP_nat, hX, har, Fn.eval_var, Fn.eval_add,
      Fn.eval_one, hP, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp only [lowerT, eval_ifEq_nat, hX, h48, h63, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr,
    Fn.eval_one, Fn.eval_fst, Fn.eval_snd, Fn.eval_cat, eval_c256_nat, hC, hch, pi₁_pair,
    pi₂_pair, wcat_nat, catN_wordnum]
  rw [show 256 + c.toNat = wordnum [c] by simp [wordnum], catCode_wordnum]
  simp only [List.length_cons, List.singleton_append]
  congr 2
  omega

theorem lowerF_nat {f T : ℕ} (hL : LooksL w f T) {P : ℕ} {g : Formula} {r : Bytes}
    (hd : w.drop P = g.encode ++ r) (hl : g.encode.length < f + 1) :
    lowerF.eval ![2 * P + 1, T, xA w 0] =
      pair (P + g.encode.length) (wordnum g.lower.encode) + 1 := by
  obtain ⟨hA, -, hP, -⟩ := ctxA w P 1 T 0 (by norm_num)
  have hT : (![2 * P + 1, T, xA w 0] : Fin 3 → ℕ) 1 = T := rfl
  cases g with
  | eq a b =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 48 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookT w _ _ hL ha (by omega)
    have l₂ := lookT w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 0 (by rw [Nat.add_zero]; exact l₁)
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 0 (by rw [Nat.add_zero]; exact l₁)
      (by rw [Nat.add_zero]; exact l₂)
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₂, hc₁, hc₂, wcat_nat, catCode_wordnum, Formula.lower,
      Formula.encode, List.cons_append, List.nil_append]
    congr 2
    omega
  | lt a b =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 49 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookT w _ _ hL ha (by omega)
    have l₂ := lookT w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 0 (by rw [Nat.add_zero]; exact l₁)
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 0 (by rw [Nat.add_zero]; exact l₁)
      (by rw [Nat.add_zero]; exact l₂)
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₂, hc₁, hc₂, wcat_nat, catCode_wordnum, shiftC,
      Fn.eval_call₃, Fn.eval_zero, SubstProg.tshiftP_nat, Formula.lower, Formula.neg,
      Formula.encode, Term.encode, binary_zero, List.cons_append, List.nil_append,
      List.append_assoc, show (49 : ℕ) ≠ 48 by decide]
    congr 2
    omega
  | falsum =>
    simp only [Formula.encode, List.cons_append, List.nil_append] at hd ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 50 := by rw [cX_nat hA hP hd]; rfl
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      eval_wordC_nat, hP, Formula.lower, Formula.encode, List.length_singleton,
      show (50 : ℕ) ≠ 48 by decide, show (50 : ℕ) ≠ 49 by decide]
  | imp p q =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 51 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookF w _ _ hL ha (by omega)
    have l₂ := lookF w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 1 l₁
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 1 l₁ l₂
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₂, hc₁, hc₂, wcat_nat, catCode_wordnum, Formula.lower,
      Formula.encode, List.cons_append, List.nil_append,
      show (51 : ℕ) ≠ 48 by decide, show (51 : ℕ) ≠ 49 by decide, show (51 : ℕ) ≠ 50 by decide]
    congr 2
    omega
  | and p q =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 52 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookF w _ _ hL ha (by omega)
    have l₂ := lookF w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 1 l₁
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 1 l₁ l₂
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₂, hc₁, hc₂, wcat_nat, catCode_wordnum, Formula.lower,
      Formula.lconj, Formula.neg, Formula.encode, List.cons_append, List.nil_append,
      List.append_assoc, show (52 : ℕ) ≠ 48 by decide, show (52 : ℕ) ≠ 49 by decide,
      show (52 : ℕ) ≠ 50 by decide, show (52 : ℕ) ≠ 51 by decide]
    congr 2
    omega
  | or p q =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 53 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookF w _ _ hL ha (by omega)
    have l₂ := lookF w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 1 l₁
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 1 l₁ l₂
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₂, hc₁, hc₂, wcat_nat, catCode_wordnum, Formula.lower,
      Formula.neg, Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      show (53 : ℕ) ≠ 48 by decide, show (53 : ℕ) ≠ 49 by decide, show (53 : ℕ) ≠ 50 by decide,
      show (53 : ℕ) ≠ 51 by decide, show (53 : ℕ) ≠ 52 by decide]
    congr 2
    omega
  | all p =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 54 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have l₁ := lookF w _ _ hL ha (by omega)
    obtain ⟨hq₁, hc₁⟩ := child₁ hP hT 1 l₁
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₁, hc₁, wcat_nat, catCode_wordnum, Formula.lower,
      Formula.encode, List.cons_append, List.nil_append,
      show (54 : ℕ) ≠ 48 by decide, show (54 : ℕ) ≠ 49 by decide, show (54 : ℕ) ≠ 50 by decide,
      show (54 : ℕ) ≠ 51 by decide, show (54 : ℕ) ≠ 52 by decide, show (54 : ℕ) ≠ 53 by decide]
    congr 2
    omega
  | ex p =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 55 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have l₁ := lookF w _ _ hL ha (by omega)
    obtain ⟨hq₁, hc₁⟩ := child₁ hP hT 1 l₁
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₁, hc₁, wcat_nat, catCode_wordnum, Formula.lower,
      Formula.neg, Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      show (55 : ℕ) ≠ 48 by decide, show (55 : ℕ) ≠ 49 by decide, show (55 : ℕ) ≠ 50 by decide,
      show (55 : ℕ) ≠ 51 by decide, show (55 : ℕ) ≠ 52 by decide, show (55 : ℕ) ≠ 53 by decide,
      show (55 : ℕ) ≠ 54 by decide]
    congr 2
    omega
  | param j =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc] at hd ⊢
    obtain ⟨hq, hc⟩ := field_nat hA hP hd (Abstract.dot_not_mem_binary j)
    have hX : cX.eval ![2 * P + 1, T, xA w 0] = 63 := by rw [cX_nat hA hP hd]; rfl
    simp only [lowerF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      hq, hc, Formula.lower, Formula.encode, List.cons_append, List.nil_append,
      show (63 : ℕ) ≠ 48 by decide, show (63 : ℕ) ≠ 49 by decide,
      show (63 : ℕ) ≠ 50 by decide, show (63 : ℕ) ≠ 51 by decide, show (63 : ℕ) ≠ 52 by decide,
      show (63 : ℕ) ≠ 53 by decide, show (63 : ℕ) ≠ 54 by decide, show (63 : ℕ) ≠ 55 by decide]

/-- **`lower` as a program.** -/
theorem lowerP_nat (g : Formula) : lowerP.eval ![wordnum g.encode] = wordnum g.lower.encode := by
  have h := attr_table g.encode (fun t => wordnum t.encode) (fun g => wordnum g.lower.encode)
    lowerStep sizeA (xA g.encode 0) (sizeA_nat _ 0)
    (fun f T hL P t r hd hl => by
      have hs := (ctxA g.encode P 0 T 0 (by norm_num)).2.2.2
      simp only [Nat.add_zero] at hs
      simp only [lowerStep, Fn.eval_ite, hs, ↓reduceIte]
      exact lowerT_nat _ hL hd hl)
    (fun f T hL P g' r hd hl => by
      have hs := (ctxA g.encode P 1 T 0 (by norm_num)).2.2.2
      simp only [lowerStep, Fn.eval_ite, hs, Nat.one_ne_zero, ↓reduceIte]
      exact lowerF_nat _ hL hd hl) g rfl
  simp only [lowerP, lookP, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_call₂, Fn.eval_add,
    Fn.eval_len, Fn.eval_var, Fn.eval_pr, Fn.eval_zero, eval_num_nat, Matrix.cons_val_zero,
    wlen_wordnum, fsub_nat]
  rw [show pair (wordnum g.encode) 0 = xA g.encode 0 from rfl, h, Nat.add_sub_cancel, pi₂_pair]

end LowerNat

end Nat

end AttrProg

end CDEBot.Arith
