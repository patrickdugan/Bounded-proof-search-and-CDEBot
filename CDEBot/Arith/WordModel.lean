import CDEBot.Arith.InstModel

/-!
# Words inside a model (M20b)

The algebra of sentinel word codes in an arbitrary model of `IΣ₁`, the ground floor of the
checker's run inside a model of PA:

* `IsWord.split`, `isWord_iff_split`: a word is its sentinel `256^|a|` plus a content below it;
* `IsWord.wcat`, `wcat_assoc`, `wcat_one_left`, `wcat_one_right`: concatenation is a monoid on
  words, with lengths adding up;
* `isWord_cast`, `wcat_cast`: the embedding of ℕ sends standard words to words of the same
  length and commutes with concatenation;
* `byteM_wcat_left`, `byteM_wcat_right`: the bytes of a concatenation are those of its parts;
* `eval_ifEq`, `eval_ifEq₂`, `eval_ltP`, `eval_c256`: the values of the combinators of M18 in a
  model, the companions of their `_nat` versions;
* `Fn.defined₂`, `Fn.defined₃`: a program of arity two or three as a named function, inputs in
  their natural order, for the definability side conditions of internal induction.
-/

namespace CDEBot.Arith.TrialC

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem one_le_of_isWord {a : V} (ha : IsWord a) : 1 ≤ a :=
  le_trans (one_le_exp _) ha.bounds.1

/-- A word is its sentinel plus its content. -/
theorem IsWord.split {a : V} (ha : IsWord a) :
    ∃ c, a = pow256 (wlen a) + c ∧ c < pow256 (wlen a) := by
  obtain ⟨h1, h2⟩ := ha.bounds
  obtain ⟨c, hc⟩ := le_iff_exists_add.mp h1
  refine ⟨c, hc, ?_⟩
  have : pow256 (wlen a) + c < pow256 (wlen a) + pow256 (wlen a) := by
    rw [← hc, ← two_mul]; exact h2
  exact lt_of_add_lt_add_left this

theorem isWord_iff_split {a L c : V} (h : a = pow256 L + c) (hc : c < pow256 L) :
    IsWord a ∧ wlen a = L := by
  have h1 : pow256 L ≤ a := h ▸ le_self_add
  have h2 : a < 2 * pow256 L := by
    rw [h, two_mul]; exact (add_lt_add_iff_left _).mpr hc
  exact ⟨isWord_of h1 h2, wlen_of h1 h2⟩

theorem wcat_eq {a b : V} (ha : IsWord a) (hb : IsWord b) :
    wcat a b = (a - 1) * pow256 (wlen b) + b := by
  simp [wcat, ha, hb]

/-- **Concatenation of words**: a word of the summed length. -/
theorem IsWord.wcat {a b : V} (ha : IsWord a) (hb : IsWord b) :
    IsWord (wcat a b) ∧ wlen (wcat a b) = wlen a + wlen b := by
  obtain ⟨ca, hca, hca'⟩ := ha.split
  obtain ⟨cb, hcb, hcb'⟩ := hb.split
  rw [wcat_eq ha hb]
  set La := wlen a
  set Lb := wlen b
  have hP : (0 : V) < pow256 La := pow256_pos La
  obtain ⟨d, hd⟩ : ∃ d, pow256 La = d + 1 := ⟨pow256 La - 1, (tsub_add_cancel_of_le
    (one_le_exp _)).symm⟩
  have ha1 : a - 1 = d + ca := by
    rw [hca, hd, add_right_comm, add_tsub_cancel_right]
  refine isWord_iff_split (c := ca * pow256 Lb + cb) ?_ ?_
  · rw [ha1, hcb, pow256_add, hd]; ring
  · calc ca * pow256 Lb + cb < ca * pow256 Lb + pow256 Lb := (add_lt_add_iff_left _).mpr hcb'
      _ = (ca + 1) * pow256 Lb := by ring
      _ ≤ pow256 La * pow256 Lb := by gcongr; exact succ_le_iff_lt.mpr hca'
      _ = pow256 (La + Lb) := (pow256_add La Lb).symm

theorem isWord_wcat {a b : V} (ha : IsWord a) (hb : IsWord b) : IsWord (wcat a b) :=
  (ha.wcat hb).1

theorem wlen_wcat {a b : V} (ha : IsWord a) (hb : IsWord b) :
    wlen (wcat a b) = wlen a + wlen b :=
  (ha.wcat hb).2

/-- **Associativity of concatenation.** -/
theorem wcat_assoc {a b c : V} (ha : IsWord a) (hb : IsWord b) (hc : IsWord c) :
    wcat (wcat a b) c = wcat a (wcat b c) := by
  have hab := isWord_wcat ha hb
  have hbc := isWord_wcat hb hc
  have hl := wlen_wcat hb hc
  rw [wcat_eq hab hc, wcat_eq ha hbc, hl, wcat_eq ha hb, wcat_eq hb hc, pow256_add]
  have hb1 := one_le_of_isWord hb
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, (tsub_add_cancel_of_le hb1).symm⟩
  have e : (a - 1) * pow256 (wlen (b' + 1)) + (b' + 1) - 1 =
      (a - 1) * pow256 (wlen (b' + 1)) + b' := by
    rw [← add_assoc, add_tsub_cancel_right]
  rw [e, add_tsub_cancel_right]
  ring

theorem isWord_one : IsWord (1 : V) := isWord_of (L := 0) (by simp) (by simp)

theorem wlen_one : wlen (1 : V) = 0 := wlen_of (L := 0) (by simp) (by simp)

@[simp] theorem wcat_one_left {b : V} (hb : IsWord b) : wcat 1 b = b := by
  rw [wcat_eq isWord_one hb]; simp

@[simp] theorem wcat_one_right {a : V} (ha : IsWord a) : wcat a 1 = a := by
  rw [wcat_eq ha isWord_one, wlen_one]
  simp only [pow256_zero, mul_one]
  exact tsub_add_cancel_of_le (one_le_of_isWord ha)

/-! ## Standard words -/

theorem pow256_cast (n : ℕ) : pow256 (n : V) = ((256 ^ n : ℕ) : V) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, pow256_succ, ih]; push_cast; ring

theorem isWord_cast (w : CDEBot.Bytes) :
    IsWord ((CDEBot.Bytes.wordnum w : ℕ) : V) ∧
      wlen ((CDEBot.Bytes.wordnum w : ℕ) : V) = (w.length : V) := by
  have h := wordnum_bounds w
  have h1 : pow256 (w.length : V) ≤ ((CDEBot.Bytes.wordnum w : ℕ) : V) := by
    rw [pow256_cast]; exact_mod_cast h.1
  have h2 : ((CDEBot.Bytes.wordnum w : ℕ) : V) < 2 * pow256 (w.length : V) := by
    rw [pow256_cast]; exact_mod_cast h.2
  exact ⟨isWord_of h1 h2, wlen_of h1 h2⟩

theorem wcat_cast (u v : CDEBot.Bytes) :
    wcat ((CDEBot.Bytes.wordnum u : ℕ) : V) ((CDEBot.Bytes.wordnum v : ℕ) : V) =
      ((CDEBot.Bytes.wordnum (u ++ v) : ℕ) : V) := by
  rw [wcat_eq (isWord_cast u).1 (isWord_cast v).1, (isWord_cast v).2, pow256_cast,
    wordnum_append]
  obtain ⟨A, hA⟩ : ∃ A, CDEBot.Bytes.wordnum u = A + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (CDEBot.Bytes.one_le_wordnum u)).symm⟩
  rw [hA, Nat.add_sub_cancel]
  push_cast
  rw [add_tsub_cancel_right]

/-! ## Bytes -/

/-- The byte at position `i` from the left. -/
noncomputable def byteM (a i : V) : V := InstProg.byteP.eval ![a, i]

theorem byteM_eq (a i : V) : byteM a i = (a / pow256 (wlen a - 1 - i)) % 256 := by
  simp [byteM, InstProg.byteP, InstProg.pow256P, InstProg.c256, pow256]
  norm_num

theorem sub_one_sub_of_lt {L i : V} (hi : i < L) : ∃ t, L = i + 1 + t ∧ L - 1 - i = t := by
  obtain ⟨t, ht⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr hi)
  refine ⟨t, ht, ?_⟩
  rw [ht, show i + 1 + t = t + i + 1 by ring, add_tsub_cancel_right, add_tsub_cancel_right]

theorem div_pow256_wlen {b : V} (hb : IsWord b) : b / pow256 (wlen b) = 1 :=
  div_eq_of (by simpa using hb.bounds.1) (by simpa [mul_comm, one_add_one_eq_two] using hb.bounds.2)

/-- A byte of the left part of a concatenation. -/
theorem byteM_wcat_left {a b : V} (ha : IsWord a) (hb : IsWord b) {i : V} (hi : i < wlen a) :
    byteM (wcat a b) i = byteM a i := by
  obtain ⟨t, ht, ht'⟩ := sub_one_sub_of_lt hi
  rw [byteM_eq, byteM_eq, wlen_wcat ha hb, wcat_eq ha hb, ht']
  have e : wlen a + wlen b - 1 - i = t + wlen b := by
    rw [ht, show i + 1 + t + wlen b = t + wlen b + i + 1 by ring, add_tsub_cancel_right,
      add_tsub_cancel_right]
  rw [e, pow256_add, mul_comm (pow256 t), Arithmetic.div_mul,
    div_mul_add_self _ _ (pow256_pos _), div_pow256_wlen hb,
    tsub_add_cancel_of_le (one_le_of_isWord ha)]

/-- A byte of the right part of a concatenation. -/
theorem byteM_wcat_right {a b : V} (ha : IsWord a) (hb : IsWord b) {i : V} (hi : i < wlen b) :
    byteM (wcat a b) (wlen a + i) = byteM b i := by
  obtain ⟨t, ht, ht'⟩ := sub_one_sub_of_lt hi
  rw [byteM_eq, byteM_eq, wlen_wcat ha hb, wcat_eq ha hb, ht']
  have e : wlen a + wlen b - 1 - (wlen a + i) = t := by
    rw [ht, show wlen a + (i + 1 + t) = t + (wlen a + i) + 1 by ring, add_tsub_cancel_right,
      add_tsub_cancel_right]
  have e2 : (a - 1) * pow256 (wlen b) + b = pow256 t * (256 * ((a - 1) * pow256 i)) + b := by
    rw [ht, show i + 1 + t = t + (i + 1) by ring, pow256_add, pow256_succ]; ring
  rw [e, e2, div_mul_add_self' _ _ (pow256_pos _), add_comm, mod_add_mul' _ _ (by norm_num)]

end CDEBot.Arith.TrialC

namespace CDEBot.Arith.InstProg

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Combinators in a model -/

theorem sub_add_sub_eq_zero {a b : V} : a - b + (b - a) = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b = 0 := le_antisymm (h ▸ le_self_add) zero_le
    have h2 : b - a = 0 := le_antisymm (h ▸ le_add_self) zero_le
    exact le_antisymm (tsub_eq_zero_iff_le.mp h1) (tsub_eq_zero_iff_le.mp h2)
  · rintro rfl; simp

variable {k : ℕ}

@[simp] theorem eval_c256 (v : Fin k → V) : (c256 : Fn k).eval v = 256 := by
  simp [c256]; norm_num

@[simp] theorem eval_ifEq (f : Fn k) (n : ℕ) (g h : Fn k) (v : Fin k → V) :
    (ifEq f n g h).eval v = if f.eval v = n then g.eval v else h.eval v := by
  simp only [ifEq, TrialA.Fn.eval_ite, TrialA.Fn.eval_add, TrialA.Fn.eval_sub,
    TrialA.Fn.eval_num, sub_add_sub_eq_zero]

@[simp] theorem eval_ifEq₂ (f f' g h : Fn k) (v : Fin k → V) :
    (ifEq₂ f f' g h).eval v = if f.eval v = f'.eval v then g.eval v else h.eval v := by
  simp only [ifEq₂, TrialA.Fn.eval_ite, TrialA.Fn.eval_add, TrialA.Fn.eval_sub,
    sub_add_sub_eq_zero]

@[simp] theorem eval_ltP (f g : Fn k) (v : Fin k → V) :
    (ltP f g).eval v = if f.eval v < g.eval v then 1 else 0 := by
  simp only [ltP, TrialA.Fn.eval_ite, TrialA.Fn.eval_sub, TrialA.Fn.eval_one,
    TrialA.Fn.eval_zero, tsub_eq_zero_iff_le]
  by_cases h : f.eval v < g.eval v
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

end CDEBot.Arith.InstProg

namespace CDEBot.Arith.TrialA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Named functions from programs, inputs in order -/

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma fin2_eta (v : Fin 3 → V) : (fun i : Fin 2 => v i.succ) = ![v 1, v 2] := by
  funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i <;> rfl

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma fin3_eta (v : Fin 4 → V) : (fun i : Fin 3 => v i.succ) = ![v 1, v 2, v 3] := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) i <;>
    rfl

/-- A program of arity two as a named function, inputs in order. -/
lemma Fn.defined₂ (p : Fn 2) {f : V → V → V} (h : ∀ x y, p.eval ![x, y] = f x y) :
    𝚺ᴬ₁-Function₂ f via p.graph := .mk fun v ↦ by simp [Fn.graph_iff, fin2_eta, h]

/-- A program of arity three as a named function, inputs in order. -/
lemma Fn.defined₃ (p : Fn 3) {f : V → V → V → V} (h : ∀ x y z, p.eval ![x, y, z] = f x y z) :
    𝚺ᴬ₁-Function₃ f via p.graph := .mk fun v ↦ by simp [Fn.graph_iff, fin3_eta, h]

end CDEBot.Arith.TrialA
