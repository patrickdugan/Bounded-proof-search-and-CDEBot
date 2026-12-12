import CDEBot.Arith.GoodProg
import CDEBot.Arith.BetaProg
import CDEBot.Arith.EntryModel

/-!
# Ground evaluation of surface terms (M21b)

An entry of the table stores the position after a term and its value. The tags for the eight
ground operations use the same programs and arithmetic functions as the concrete registry.
-/

namespace CDEBot.Arith.ValueProg

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq byteP byteP_nat instP instP_nat)
open WireProg (byteAt chunkP chunkP_nat optNB)
open SubstProg (nthP)
open TableProg (tableP table_spec)
open TrialC (wlen_wordnum wlen_nat fsub_nat fdiv_nat)

/-- Argument entries of the term at slot zero, using the table at slot one. -/
private def argP : ℕ → Fn 3
  | 0 => .call₂ nthP (.add (.var 0) .one) (.var 1)
  | i + 1 => .call₂ nthP (.fst (argP i)) (.var 1)

private def unaryP (op : Fn 1) : Fn 3 :=
  .pr (.fst (argP 0)) (.call₁ op (.snd (argP 0)))

private def binaryP (op : Fn 2) : Fn 3 :=
  .pr (.fst (argP 1)) (.call₂ op (.snd (argP 0)) (.snd (argP 1)))

private def fieldValueP : Fn 3 :=
  let f : Fn 3 := .call₂ chunkP (.var 2) (.add (.var 0) .one)
  .pr (.fst (.sub f .one)) .zero

private def goodValueP : Fn 3 :=
  .pr (.fst (argP 3)) (.call₃ GoodProg.goodCore (.snd (argP 0)) (.snd (argP 1))
    (.pr (.snd (argP 2)) (.snd (argP 3))))

private def valueStepP : Fn 3 :=
  let tag := byteAt (.var 2) (.var 0)
  ifEq tag 48 fieldValueP
  (ifEq tag 49 (.pr (.add (.var 0) .one) .zero)
  (ifEq tag 50 (unaryP (.add (.var 0) .one))
  (ifEq tag 51 (binaryP (.add (.var 0) (.var 1)))
  (ifEq tag 52 (binaryP (.mul (.var 0) (.var 1)))
  (ifEq tag 53 (binaryP (.cat (.var 0) (.var 1)))
  (ifEq tag 54 (unaryP DecProg.decP)
  (ifEq tag 55 (unaryP (.len (.var 0)))
  (ifEq tag 56 (binaryP (.div (.var 0) (.var 1)))
  (ifEq tag 57 (unaryP InstProg.dP)
  (ifEq tag 97 (binaryP instP)
  (ifEq tag 98 (unaryP BetaProg.betaP)
  (ifEq tag 99 goodValueP
  (ifEq tag 63 fieldValueP .zero)))))))))))))

private def valueSizeP : Fn 1 := .len (.var 0)

private theorem tag_nat (w u r : Bytes) (b : UInt8) (table : ℕ) (h : w = u ++ b :: r) :
    (byteAt (.var 2) (.var 0) : Fn 3).eval ![u.length, table, wordnum w] = b.toNat := by
  subst w
  have hp : u.length < (u ++ b :: r).length := by simp
  have hb := byteP_nat (u ++ b :: r) hp
  simp [byteAt, hb, List.getElem_append_right (le_refl u.length)]

private theorem fieldValue_nat (w front suffix : Bytes) (tag : UInt8) (i table : ℕ)
    (h : w = front ++ tag :: (Term.binary i ++ 46 :: suffix)) :
    fieldValueP.eval ![front.length, table, wordnum w] =
      pair (front.length + 1 + (Term.binary i).length + 1) 0 := by
  have hc : Wire.chunk w (front.length + 1) =
      some (front.length + 1 + (Term.binary i).length + 1, Term.binary i) := by
    apply Abstract.chunk_eq_some.2
    refine ⟨suffix, ?_, Abstract.dot_not_mem_binary i, rfl⟩
    rw [h, ← List.drop_drop, List.drop_left]
    rfl
  simp [fieldValueP, chunkP_nat, hc, optNB]

private theorem valueStep_nat (w pre rest : Bytes) (term : Term) (f table : ℕ)
    (hw : w = pre ++ term.encode ++ rest) (hl : term.encode.length ≤ f + 1)
    (lookup : ∀ a : Term, ∀ left right : Bytes,
      w = left ++ a.encode ++ right → a.encode.length ≤ f →
      nthP.eval ![left.length, table] = pair (left.length + a.encode.length) (teval a)) :
    valueStepP.eval ![pre.length, table, wordnum w] =
      pair (pre.length + term.encode.length) (teval term) := by
  have tag (b : UInt8) (rest' : Bytes) (h : term.encode = b :: rest') :
      (byteAt (.var 2) (.var 0) : Fn 3).eval ![pre.length, table, wordnum w] = b.toNat :=
    tag_nat w pre (rest' ++ rest) b table (by simp [hw, h, List.append_assoc])
  have child (front suffix : Bytes) (u : Term)
      (hpre : w = (pre ++ front) ++ u.encode ++ suffix) (hu : u.encode.length ≤ f) :
      nthP.eval ![pre.length + front.length, table] =
        pair (pre.length + front.length + u.encode.length) (teval u) := by
    simpa only [List.length_append] using lookup u (pre ++ front) suffix hpre hu
  cases term with
  | var i =>
    have hb := tag 48 _ rfl
    have he := fieldValue_nat w pre rest 48 i table (by simpa [Term.encode] using hw)
    simp [valueStepP, hb, he, teval, Term.value, Term.encode, Nat.add_assoc,
      Nat.add_comm 1]
  | param i =>
    have hb := tag 63 _ rfl
    have he := fieldValue_nat w pre rest 63 i table (by simpa [Term.encode] using hw)
    simp [valueStepP, hb, he, teval, Term.value, Term.encode, Nat.add_assoc,
      Nat.add_comm 1]
  | zero =>
    have hb := tag 49 _ rfl
    simp [valueStepP, hb, teval, Term.value, Term.encode]
  | succ a =>
    have hb := tag 50 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([50]) (rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0
    simp [valueStepP, hb, unaryP, argP, h0, teval, Term.value,
      Term.encode]
  | add a b =>
    have hb := tag 51 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([51]) (b.encode ++ rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    have h1 := child ([51] ++ a.encode) (rest) b
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0 h1
    simp [valueStepP, hb, binaryP, argP, h0, h1, teval,
      Term.value, Term.encode, Nat.add_assoc]
  | mul a b =>
    have hb := tag 52 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([52]) (b.encode ++ rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    have h1 := child ([52] ++ a.encode) (rest) b
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0 h1
    simp [valueStepP, hb, binaryP, argP, h0, h1, teval,
      Term.value, Term.encode, Nat.add_assoc]
  | cat a b =>
    have hb := tag 53 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([53]) (b.encode ++ rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    have h1 := child ([53] ++ a.encode) (rest) b
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0 h1
    simp [valueStepP, hb, binaryP, argP, h0, h1, teval,
      Term.value, Term.encode, Nat.add_assoc, wcat_nat]
  | dec a =>
    have hb := tag 54 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([54]) (rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0
    simp [valueStepP, hb, unaryP, argP, h0, teval, Term.value,
      Term.encode, DecProg.decP_nat]
  | len a =>
    have hb := tag 55 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([55]) (rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0
    simp [valueStepP, hb, unaryP, argP, h0, teval, Term.value,
      Term.encode, wlen_nat]
  | quot a b =>
    have hb := tag 56 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([56]) (b.encode ++ rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    have h1 := child ([56] ++ a.encode) (rest) b
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0 h1
    simp [valueStepP, hb, binaryP, argP, h0, h1, teval,
      Term.value, Term.encode, Nat.add_assoc]
  | d a =>
    have hb := tag 57 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([57]) (rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0
    simp [valueStepP, hb, unaryP, argP, h0, teval, Term.value,
      Term.encode, InstProg.dP, instP_nat]
  | inst a b =>
    have hb := tag 97 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([97]) (b.encode ++ rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    have h1 := child ([97] ++ a.encode) (rest) b
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0 h1
    simp [valueStepP, hb, binaryP, argP, h0, h1, teval,
      Term.value, Term.encode, Nat.add_assoc, instP_nat]
  | beta a =>
    have hb := tag 98 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([98]) (rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0
    simp [valueStepP, hb, unaryP, argP, h0, teval, Term.value,
      Term.encode, BetaProg.betaP_nat]
  | good a b c d =>
    have hb := tag 99 _ rfl
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at hl
    have h0 := child ([99]) (b.encode ++ c.encode ++ d.encode ++ rest) a
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    have h1 := child ([99] ++ a.encode) (c.encode ++ d.encode ++ rest) b
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    have h2 := child ([99] ++ a.encode ++ b.encode) (d.encode ++ rest) c
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    have h3 := child ([99] ++ a.encode ++ b.encode ++ c.encode) (rest) d
      (by simpa [Term.encode, List.append_assoc] using hw) (by omega)
    simp [Nat.add_assoc, Nat.add_comm 1, teval] at h0 h1 h2 h3
    simp [valueStepP, hb, binaryP, argP, h0, h1, h2,
      h3, teval, Term.value, Term.encode, Nat.add_assoc, goodValueP,
      GoodProg.goodCore_nat]

private def ValueEntry (w : Bytes) (f e v : ℕ) : Prop :=
  ∃ (pre rest : Bytes) (t : Term),
    w = pre ++ t.encode ++ rest ∧ e = pre.length ∧ t.encode.length ≤ f ∧
      v = pair (e + t.encode.length) (teval t)

private theorem valueTable_nat (w : Bytes) (f e v : ℕ) (h : ValueEntry w f e v) :
    nthP.eval ![e, (tableP valueStepP valueSizeP).eval ![f, wordnum w]] = v := by
  have hz : valueSizeP.eval ![wordnum w] = w.length := by simp [valueSizeP, wlen_wordnum]
  apply table_spec valueStepP valueSizeP _ _ hz (ValueEntry w)
  · rintro p n ⟨pre, rest, t, hw, hp, ht, hn⟩
    have := List.length_pos_iff.2 (Abstract.encode_ne_nil_term t)
    omega
  · rintro g p n ⟨pre, rest, t, hw, hp, ht, hn⟩ hlarge
    have hpos := List.length_pos_iff.2 (Abstract.encode_ne_nil_term t)
    rw [hw] at hlarge
    simp only [List.length_append] at hlarge
    omega
  · rintro g table ih p n ⟨pre, rest, t, hw, rfl, ht, rfl⟩ _
    exact valueStep_nat w pre rest t g table hw ht
      (fun u l r he hu => ih _ _ ⟨l, r, u, he, rfl, hu, rfl⟩)
  · exact h

/-- Ground evaluation on the wire encoding of a term. -/
def tevalP : Fn 1 :=
  .snd (.call₂ nthP .zero
    (.call₂ (tableP valueStepP valueSizeP) (.len (.var 0)) (.var 0)))

theorem tevalP_nat (t : Term) : tevalP.eval ![wordnum t.encode] = teval t := by
  have h := valueTable_nat t.encode t.encode.length 0 (pair t.encode.length (teval t))
    ⟨[], [], t, by simp, rfl, le_rfl, by simp⟩
  simp [tevalP, wlen_wordnum, h]


/-! ## Evaluation inside a model -/

section Model

open scoped FFL.FirstOrder.Bounding
open TrialC (HasAt IsWord wlen wcat isWord_cast wlen_wcat isWord_wcat wcat_assoc wcat_cast
  hasAt_wcat_left hasAt_wcat_right hasAt_self byteM byteM_cast)
open TableProg (tableM nthM_tableM_succ)
open SubstProg (nthM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- One entry of the value table (inputs fuel, word, position). -/
private def valueAtP : Fn 3 :=
  .call₂ nthP (.var 2) (.call₂ (tableP valueStepP valueSizeP) (.var 0) (.var 1))

/-- One entry of the value table in a model. -/
noncomputable def valueAtM (f w p : V) : V := valueAtP.eval ![f, w, p]

instance valueAtM_definable : 𝚺ᴬ₁-Function₃ (valueAtM : V → V → V → V) :=
  (Fn.defined₃ valueAtP (fun _ _ _ => rfl)).to_definable

private theorem valueAtM_eq (f w p : V) :
    valueAtM f w p = nthM p (tableM valueStepP valueSizeP f w) := by
  simp [valueAtM, valueAtP, nthM, tableM]

/-- A term block carries its value into any containing word and any sufficient fuel. -/
def IsValueBlock (u a : V) : Prop :=
  IsWord u ∧ 0 < wlen u ∧ ∀ w p f, HasAt w u p → wlen u ≤ f →
    valueAtM f w p = pair (p + wlen u) a

instance valueWindow_definable :
    𝚺ᴬ₁-Relation₃ (HasAt : V → V → V → Prop) := by
  unfold HasAt
  definability

instance isValueBlock_definable :
    𝚷ᴬ₁.DefinableRel (IsValueBlock : V → V → Prop) := by
  unfold IsValueBlock
  definability

private theorem valueAtM_succ {w p : V} (h : p < wlen w) (f : V) :
    valueAtM (f + 1) w p = valueStepP.eval ![p, tableM valueStepP valueSizeP f w, w] := by
  rw [valueAtM_eq, nthM_tableM_succ valueStepP valueSizeP (by
    simpa [TableProg.sizeM, valueSizeP] using h)]
  rfl

private abbrev tagWord (b : UInt8) : V := ((wordnum [b] : ℕ) : V)

private theorem tagWord_isWord (b : UInt8) : IsWord (tagWord b : V) := (isWord_cast [b]).1
private theorem tagWord_len (b : UInt8) : wlen (tagWord b : V) = 1 := by
  simpa using (isWord_cast [b] (V := V)).2

private theorem tag_at {b : UInt8} {w p : V} (h : HasAt w (tagWord b) p) :
    byteM w p = (b.toNat : V) := by
  have he := h.2 0 (by rw [tagWord_len]; exact _root_.zero_lt_one)
  rw [add_zero] at he
  exact he.trans (by simpa using byteM_cast (V := V) [b] (i := 0) (by simp))

private theorem byteM_eval (w p : V) : byteP.eval ![w, p] = byteM w p := rfl

private theorem nthM_eval (p t : V) : nthP.eval ![p, t] = nthM p t := rfl

private theorem zeroBlock : IsValueBlock (tagWord 49 : V) 0 := by
  refine ⟨tagWord_isWord (V := V) 49, by rw [tagWord_len]; exact _root_.zero_lt_one,
    fun w p f ht hf => ?_⟩
  have hlen := tagWord_len (V := V) 49
  have hp' : p < wlen w := by
    simpa using ht.lt (i := (0 : V)) (by rw [hlen]; exact _root_.zero_lt_one)
  obtain ⟨f, rfl⟩ := exists_add_of_le (show 1 ≤ f by rwa [hlen] at hf)
  rw [add_comm (1 : V) f, valueAtM_succ hp', hlen]
  have h := tag_at ht
  simp [valueStepP, byteAt, byteM_eval, h]

private theorem unaryBlock (tag : UInt8) (op : Fn 1) {u a : V}
    (hU : IsValueBlock u a)
    (hStep : ∀ (p T w : V), byteM w p = (tag.toNat : V) →
      valueStepP.eval ![p, T, w] = (unaryP op).eval ![p, T, w]) :
    IsValueBlock (wcat (tagWord tag) u) (op.eval ![a]) := by
  have ht := tagWord_isWord (V := V) tag
  have hl : wlen (wcat (tagWord tag) u) = wlen u + 1 := by
    rw [wlen_wcat ht hU.1, tagWord_len, add_comm]
  refine ⟨isWord_wcat ht hU.1, by rw [hl]; exact lt_of_lt_of_le _root_.zero_lt_one le_add_self,
    fun w p f hW hf => ?_⟩
  have ht' := hW.of_wcat_left ht hU.1
  have hp : p < wlen w := by
    simpa using ht'.lt (i := (0 : V)) (by rw [tagWord_len]; exact _root_.zero_lt_one)
  have hone : (1 : V) ≤ wlen (wcat (tagWord tag) u) := by rw [hl]; exact le_add_self
  obtain ⟨f, rfl⟩ := exists_add_of_le (hone.trans hf)
  rw [add_comm (1 : V) f] at hf ⊢
  rw [valueAtM_succ hp, hStep _ _ _ (tag_at ht'), hl]
  have hchild := hW.of_wcat_right ht hU.1
  rw [tagWord_len] at hchild
  have hE := hU.2.2 w (p + 1) f hchild (by rwa [hl, add_le_add_iff_right] at hf)
  rw [valueAtM_eq] at hE
  simp [unaryP, argP, nthM_eval, hE, add_assoc, add_comm (1 : V)]

private theorem binaryBlock (tag : UInt8) (op : Fn 2) {u v a b : V}
    (hU : IsValueBlock u a) (hV : IsValueBlock v b)
    (hStep : ∀ (p T w : V), byteM w p = (tag.toNat : V) →
      valueStepP.eval ![p, T, w] = (binaryP op).eval ![p, T, w]) :
    IsValueBlock (wcat (wcat (tagWord tag) u) v) (op.eval ![a, b]) := by
  have ht := tagWord_isWord (V := V) tag
  have htu := isWord_wcat ht hU.1
  have hl₁ : wlen (wcat (tagWord tag) u) = 1 + wlen u := by rw [wlen_wcat ht hU.1, tagWord_len]
  have hl₂ : wlen (wcat (wcat (tagWord tag) u) v) = (wlen u + wlen v) + 1 := by
    rw [wlen_wcat htu hV.1, hl₁]
    ring
  refine ⟨isWord_wcat htu hV.1, by rw [hl₂]; exact lt_of_lt_of_le _root_.zero_lt_one le_add_self,
    fun w p f hW hf => ?_⟩
  have ht' := (hW.of_wcat_left htu hV.1).of_wcat_left ht hU.1
  have hp : p < wlen w := by
    simpa using ht'.lt (i := (0 : V)) (by rw [tagWord_len]; exact _root_.zero_lt_one)
  have hone : (1 : V) ≤ wlen (wcat (wcat (tagWord tag) u) v) := by
    rw [hl₂]
    exact le_add_self
  obtain ⟨f, rfl⟩ := exists_add_of_le (hone.trans hf)
  rw [add_comm (1 : V) f] at hf ⊢
  rw [valueAtM_succ hp, hStep _ _ _ (tag_at ht'), hl₂]
  have hfu : wlen u + wlen v ≤ f := by rwa [hl₂, add_le_add_iff_right] at hf
  have hu := (hW.of_wcat_left htu hV.1).of_wcat_right ht hU.1
  have hv := hW.of_wcat_right htu hV.1
  rw [tagWord_len] at hu
  rw [hl₁, ← add_assoc] at hv
  have h1 := hU.2.2 _ _ _ hu ((le_self_add : wlen u ≤ wlen u + wlen v).trans hfu)
  have h2 := hV.2.2 _ _ _ hv ((le_add_self : wlen v ≤ wlen u + wlen v).trans hfu)
  rw [valueAtM_eq] at h1 h2
  simp only [binaryP, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Fn.eval_call₂, argP,
    Fn.eval_add, Fn.eval_one, Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    nthM_eval, h1, h2, pi₁_pair, pi₂_pair]
  congr 1
  ring

private theorem succBlock {u a : V} (h : IsValueBlock u a) :
    IsValueBlock (wcat (tagWord 50) u) (a + 1) := by
  let op : Fn 1 := .add (.var 0) .one
  simpa [op] using unaryBlock 50 op h (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb, op])

private theorem addBlock {u v a b : V} (hu : IsValueBlock u a) (hv : IsValueBlock v b) :
    IsValueBlock (wcat (wcat (tagWord 51) u) v) (a + b) := by
  let op : Fn 2 := .add (.var 0) (.var 1)
  simpa [op] using binaryBlock 51 op hu hv (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb, op])

private theorem mulBlock {u v a b : V} (hu : IsValueBlock u a) (hv : IsValueBlock v b) :
    IsValueBlock (wcat (wcat (tagWord 52) u) v) (a * b) := by
  let op : Fn 2 := .mul (.var 0) (.var 1)
  simpa [op] using binaryBlock 52 op hu hv (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb, op])

/-- The concatenation of two values is evaluated by the ground symbol `cat`. -/
theorem IsValueBlock.cat {u v a b : V} (hu : IsValueBlock u a) (hv : IsValueBlock v b) :
    IsValueBlock (wcat (tagWord 53) (wcat u v)) (wcat a b) := by
  let op : Fn 2 := .cat (.var 0) (.var 1)
  rw [← wcat_assoc (tagWord_isWord _) hu.1 hv.1]
  simpa [op] using binaryBlock 53 op hu hv (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb, op])

/-- Decimal printing on a value block. -/
theorem IsValueBlock.dec {u a : V} (h : IsValueBlock u a) :
    IsValueBlock (wcat (tagWord 54) u) (TrialC.dec a) := by
  simpa only [DecProg.decP_eval] using unaryBlock 54 DecProg.decP h (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb])

/-- A `good` term whose four arguments carry their values computes the installed recognizer. -/
theorem IsValueBlock.good {A B C D a b c d : V} (hA : IsValueBlock A a)
    (hB : IsValueBlock B b) (hC : IsValueBlock C c) (hD : IsValueBlock D d) :
    IsValueBlock (wcat (tagWord 99 : V) (wcat A (wcat B (wcat C D))))
      (GoodProg.goodP.eval ![a, b, c, d]) := by
  let s := (tagWord 99 : V)
  let wCD := wcat C D
  let wBCD := wcat B wCD
  let args := wcat A wBCD
  let code := wcat s args
  have hS : IsWord s := tagWord_isWord _
  have hwCD : IsWord wCD := isWord_wcat hC.1 hD.1
  have hwBCD : IsWord wBCD := isWord_wcat hB.1 hwCD
  have hargs : IsWord args := isWord_wcat hA.1 hwBCD
  have hlen : wlen code = wlen A + wlen B + wlen C + wlen D + 1 := by
    simp only [code, args, wBCD, wCD, wlen_wcat hS hargs, wlen_wcat hA.1 hwBCD,
      wlen_wcat hB.1 hwCD, wlen_wcat hC.1 hD.1, s, tagWord_len]
    ring
  refine ⟨isWord_wcat hS hargs, ?_, fun w p f hw hf => ?_⟩
  · rw [hlen]; exact lt_of_lt_of_le _root_.zero_lt_one le_add_self
  have hs := hw.of_wcat_left hS hargs
  have hp : p < wlen w := by
    simpa using hs.lt (i := (0 : V)) (by rw [tagWord_len]; exact _root_.zero_lt_one)
  have hone : (1 : V) ≤ wlen code := by rw [hlen]; exact le_add_self
  obtain ⟨f, rfl⟩ := exists_add_of_le (hone.trans hf)
  rw [add_comm (1 : V) f] at hf ⊢
  have hf' : wlen A + wlen B + wlen C + wlen D ≤ f := by
    rwa [hlen, add_le_add_iff_right] at hf
  have hwArgs := hw.of_wcat_right hS hargs
  rw [show wlen s = 1 from tagWord_len 99] at hwArgs
  have hwRest := hwArgs.of_wcat_right hA.1 hwBCD
  have hwTail := hwRest.of_wcat_right hB.1 hwCD
  have ha := hA.2.2 _ _ _ (hwArgs.of_wcat_left hA.1 hwBCD)
    (le_self_add.trans (le_self_add.trans (le_self_add.trans hf')))
  have hb := hB.2.2 _ _ _ (hwRest.of_wcat_left hB.1 hwCD)
    (le_add_self.trans (le_self_add.trans (le_self_add.trans hf')))
  have hc := hC.2.2 _ _ _ (hwTail.of_wcat_left hC.1 hD.1)
    (le_add_self.trans (le_self_add.trans hf'))
  have hd := hD.2.2 _ _ _ (hwTail.of_wcat_right hC.1 hD.1) (le_add_self.trans hf')
  rw [valueAtM_eq] at ha hb hc hd
  let T := tableM valueStepP valueSizeP f w
  change nthM _ T = _ at ha hb hc hd
  have hstep : valueStepP.eval ![p, T, w] = goodValueP.eval ![p, T, w] := by
    simp [valueStepP, byteAt, byteM_eval, tag_at hs]
  rw [valueAtM_succ hp, hstep, hlen]
  simp only [goodValueP, argP, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Fn.eval_call₂,
    Fn.eval_call₃, Fn.eval_add, Fn.eval_one, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, nthM_eval, ha, hb, hc, hd, pi₁_pair, pi₂_pair, GoodProg.goodP]
  congr 1
  ring

/-- Horner numerals evaluate to their value in every model of `IΣ₁`. -/
theorem numcodeM_value : ∀ n : V, IsValueBlock (InstProg.numcodeM n) n := by
  apply ISigma1.pi1_order_induction
  · definability
  intro n ih
  rcases eq_zero_or_pos n with rfl | hn
  · rw [InstProg.numcodeM_zero]
    exact zeroBlock
  have hhalf : n / 2 < n := Arithmetic.div_lt_of_pos_of_one_lt hn (by norm_num)
  have h₁ : IsValueBlock (wcat (tagWord 50 : V) (tagWord 49)) 1 := by
    simpa using succBlock (zeroBlock (V := V))
  have h₂ : IsValueBlock (wcat (tagWord 50 : V) (wcat (tagWord 50) (tagWord 49))) 2 := by
    simpa only [one_add_one_eq_two] using succBlock h₁
  have hmul := mulBlock h₂ (ih (n / 2) hhalf)
  have ht := isWord_wcat (tagWord_isWord (V := V) 52) h₂.1
  have hC := InstProg.isWord_numcodeM (n / 2)
  have hL : wcat (tagWord 51 : V) (wcat (wcat (tagWord 52) (wcat (tagWord 50)
      (wcat (tagWord 50) (tagWord 49)))) (InstProg.numcodeM (n / 2))) =
      wcat ((wordnum [51, 52, 50, 50, 49] : ℕ) : V) (InstProg.numcodeM (n / 2)) := by
    rw [← wcat_assoc (tagWord_isWord _) ht hC]
    simp only [tagWord, wcat_cast]
    rfl
  have hD : wcat (tagWord 50 : V) (tagWord 49) = ((wordnum [50, 49] : ℕ) : V) :=
    wcat_cast [50] [49]
  have h := div_add_mod n 2
  rw [InstProg.numcodeM_horner hn, ← hL]
  rcases mod_two n with h₀ | h₁'
  · rw [h₀, ite_eq_left rfl]
    have hB := addBlock hmul (zeroBlock (V := V))
    rw [h₀, add_zero] at h
    simpa only [add_zero, h] using hB
  · rw [h₁', ite_eq_right (by norm_num : (1 : V) ≠ 0), ← hD]
    rw [h₁'] at h
    have hB := addBlock hmul h₁
    simpa only [h] using hB

/-! The remaining term symbols (M24). Each block lemma has the shape in which the printer
`tPrintM` writes the term: the tag, then the argument blocks. -/

/-- The term `0`. -/
theorem IsValueBlock.zero : IsValueBlock (tagWord 49 : V) 0 := zeroBlock

/-- A successor term. -/
theorem IsValueBlock.succ {u a : V} (h : IsValueBlock u a) :
    IsValueBlock (wcat (tagWord 50) u) (a + 1) := succBlock h

/-- A sum. -/
theorem IsValueBlock.add {u v a b : V} (hu : IsValueBlock u a) (hv : IsValueBlock v b) :
    IsValueBlock (wcat (tagWord 51) (wcat u v)) (a + b) := by
  rw [← wcat_assoc (tagWord_isWord _) hu.1 hv.1]
  exact addBlock hu hv

/-- A product. -/
theorem IsValueBlock.mul {u v a b : V} (hu : IsValueBlock u a) (hv : IsValueBlock v b) :
    IsValueBlock (wcat (tagWord 52) (wcat u v)) (a * b) := by
  rw [← wcat_assoc (tagWord_isWord _) hu.1 hv.1]
  exact mulBlock hu hv

/-- Word length on a value block. -/
theorem IsValueBlock.len {u a : V} (h : IsValueBlock u a) :
    IsValueBlock (wcat (tagWord 55) u) (wlen a) := by
  let op : Fn 1 := .len (.var 0)
  simpa [op] using unaryBlock 55 op h (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb, op])

/-- Integer quotient on value blocks. -/
theorem IsValueBlock.quot {u v a b : V} (hu : IsValueBlock u a) (hv : IsValueBlock v b) :
    IsValueBlock (wcat (tagWord 56) (wcat u v)) (a / b) := by
  let op : Fn 2 := .div (.var 0) (.var 1)
  rw [← wcat_assoc (tagWord_isWord _) hu.1 hv.1]
  simpa [op] using binaryBlock 56 op hu hv (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb, op])

/-- Formula self-substitution on a value block. -/
theorem IsValueBlock.d {u a : V} (h : IsValueBlock u a) :
    IsValueBlock (wcat (tagWord 57) u) (InstProg.dP.eval ![a]) :=
  unaryBlock 57 InstProg.dP h (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb])

/-- Numeral instantiation on value blocks. -/
theorem IsValueBlock.inst {u v a b : V} (hu : IsValueBlock u a) (hv : IsValueBlock v b) :
    IsValueBlock (wcat (tagWord 97) (wcat u v)) (instP.eval ![a, b]) := by
  rw [← wcat_assoc (tagWord_isWord _) hu.1 hv.1]
  exact binaryBlock 97 instP hu hv (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb])

/-- The budget reader on a value block. -/
theorem IsValueBlock.beta {u a : V} (h : IsValueBlock u a) :
    IsValueBlock (wcat (tagWord 98) u) (BetaProg.betaP.eval ![a]) :=
  unaryBlock 98 BetaProg.betaP h (by
    intro p T w hb
    simp [valueStepP, byteAt, byteM_eval, hb])

/-- The ground evaluator from M21b in an arbitrary model. -/
noncomputable def tevalM (u : V) : V := tevalP.eval ![u]

theorem IsValueBlock.teval {u a : V} (h : IsValueBlock u a) : tevalM u = a := by
  have he := h.2.2 u 0 (wlen u) (hasAt_self u) le_rfl
  rw [valueAtM_eq] at he
  change π₂ (nthM 0 (tableM valueStepP valueSizeP (wlen u) u)) = a
  rw [he, pi₂_pair]

end Model

end CDEBot.Arith.ValueProg
