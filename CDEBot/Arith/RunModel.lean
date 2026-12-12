import CDEBot.Arith.NumeralModel

/-!
# The reading machine inside a model (M20d)

The instance machine of M18 (`Arith/Machine.lean`, programs in `Arith/Inst.lean`) read from an
arbitrary state over an arbitrary word of a model of `IΣ₁`, where the word may contain the code
of a nonstandard numeral:

* `runFP`, `outFP`: the state and the output after the first `p` bytes of a word read from the
  state `x`; `scanP` and `outP` are these programs from the initial state (`scanP_eq_runFM`,
  `outP_eq_outFM`);
* `runA_wcat`, `outA_wcat`: **reading a concatenation** reads its parts in turn;
* `runA_cast`, `outA_cast`: a standard word read from a standard state is read as in ℕ;
* `mstep_NM_term`: one step at a term state with a nonstandard counter of pending terms;
* `runA_numcodeM`, `outA_numcodeM`: **the numeral block**: from a state that expects a term,
  the code of any numeral `n̄` uses up exactly that term and is copied to the output. Inside the
  block the counter rises to about `‖n‖`, so this is proved by `Π₁` induction along Horner's
  rule.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC

namespace InstProg

/-! ## Programs -/

/-- **The state after the first `p` bytes** of the word `a`, read from the state `x`
(inputs `p`, `x`, `a`). -/
def runFP : Fn 3 := .prec (.var 0) (.call₂ stepP (.var 0) (.call₂ byteP (.var 3) (.var 1)))

/-- **The output of those `p` steps**, with `c` for the substituted term
(inputs `p`, `x`, `a`, `c`). -/
def outFP : Fn 4 :=
  .prec .one (.cat (.var 0) (.call₃ pieceP (.call₃ runFP (.var 1) (.var 2) (.var 3))
    (.call₂ byteP (.var 3) (.var 1)) (.var 4)))

/-! ## Values in ℕ -/

theorem runFP_nat (s : Machine.St) (w : Bytes) : ∀ p ≤ w.length,
    runFP.eval ![p, encS s, wordnum w] = encS (Machine.runS s (w.take p))
  | 0, _ => by simp [runFP]
  | p + 1, hp => by
    have h1 : runFP.eval ![p + 1, encS s, wordnum w] =
        stepP.eval ![runFP.eval ![p, encS s, wordnum w], byteP.eval ![wordnum w, p]] := by
      simp [runFP]
    rw [h1, runFP_nat s w p (by omega), byteP_nat w (by omega), stepP_nat,
      List.take_succ_eq_append_getElem (by omega), Machine.runS_append]
    rfl

/-! ## In a model -/

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- One step of the machine. -/
noncomputable def mstep (x b : V) : V := stepP.eval ![x, b]

/-- The piece one step emits, with `c` for the substituted term. -/
noncomputable def pieceM (x b c : V) : V := pieceP.eval ![x, b, c]

/-- The state after the first `p` bytes of `a`, read from `x`. -/
noncomputable def runFM (p x a : V) : V := runFP.eval ![p, x, a]

/-- The output of those `p` steps, with `c` for the substituted term. -/
noncomputable def outFM (p x a c : V) : V := outFP.eval ![p, x, a, c]

/-- The state after reading the whole word `a` from `x`. -/
noncomputable def runA (x a : V) : V := runFM (wlen a) x a

/-- The output of reading the whole word `a` from `x`, with `c` for the substituted term. -/
noncomputable def outA (x a c : V) : V := outFM (wlen a) x a c

/-- The initial state. -/
noncomputable def initM : V := ((encS Machine.init : ℕ) : V)

/-! ### Definability -/

instance runFM_defined : 𝚺ᴬ₁-Function₃ (runFM : V → V → V → V) via runFP.graph :=
  Fn.defined₃ _ fun _ _ _ ↦ rfl

instance runFM_definable : 𝚺ᴬ₁-Function₃ (runFM : V → V → V → V) := runFM_defined.to_definable

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma fin4_eta (v : Fin 5 → V) :
    (fun i : Fin 4 => v i.succ) = ![v 1, v 2, v 3, v 4] := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_
    (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) j) i <;> rfl

instance outFM_defined : 𝚺ᴬ₁-Function₄ (outFM : V → V → V → V → V) via outFP.graph :=
  .mk fun v ↦ by simp [Fn.graph_iff, fin4_eta, outFM]

instance outFM_definable : 𝚺ᴬ₁-Function₄ (outFM : V → V → V → V → V) :=
  outFM_defined.to_definable

instance runA_definable : 𝚺ᴬ₁-Function₂ (runA : V → V → V) := by
  unfold runA; definability

instance outA_definable : 𝚺ᴬ₁-Function₃ (outA : V → V → V → V) := by
  unfold outA; definability

/-! ### Equations -/

@[simp] theorem runFM_zero (x a : V) : runFM 0 x a = x := by
  simp [runFM, runFP]

theorem runFM_succ (p x a : V) : runFM (p + 1) x a = mstep (runFM p x a) (byteM a p) := by
  simp [runFM, runFP, mstep, byteM]

@[simp] theorem outFM_zero (x a c : V) : outFM 0 x a c = 1 := by
  simp [outFM, outFP]

theorem outFM_succ (p x a c : V) :
    outFM (p + 1) x a c = wcat (outFM p x a c) (pieceM (runFM p x a) (byteM a p) c) := by
  simp [outFM, outFP, pieceM, runFM, byteM]

/-! ### From the initial state -/

theorem initS_eval (a : V) : initS.eval ![a] = (initM : V) := by
  have h0 : initS.eval ![(0 : ℕ)] = encS Machine.init := by
    simp [initS, encS, encL, Machine.init]
  have hc : initS.eval ![a] = initS.eval ![((0 : ℕ) : V)] := by
    simp [initS]
  rw [hc, ← eval_cast₁, h0]
  rfl

/-- `scanP` as a function of the model. -/
noncomputable def scanPM (p a : V) : V := scanP.eval ![p, a]

instance scanPM_defined : 𝚺ᴬ₁-Function₂ (scanPM : V → V → V) via scanP.graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance scanPM_definable : 𝚺ᴬ₁-Function₂ (scanPM : V → V → V) := scanPM_defined.to_definable

theorem scanPM_succ (p a : V) : scanPM (p + 1) a = mstep (scanPM p a) (byteM a p) := by
  simp [scanPM, scanP, mstep, byteM]

theorem scanP_eq_runFM (p a : V) : scanP.eval ![p, a] = runFM p initM a := by
  change scanPM p a = _
  induction p using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [scanPM, scanP, initS_eval]
  case succ p ih => rw [scanPM_succ, runFM_succ, ih]

/-- `outP` as a function of the model. -/
noncomputable def outPM (p a c : V) : V := outP.eval ![p, a, c]

instance outPM_defined : 𝚺ᴬ₁-Function₃ (outPM : V → V → V → V) via outP.graph :=
  Fn.defined₃ _ fun _ _ _ ↦ rfl

instance outPM_definable : 𝚺ᴬ₁-Function₃ (outPM : V → V → V → V) := outPM_defined.to_definable

theorem outPM_succ (p a c : V) :
    outPM (p + 1) a c = wcat (outPM p a c) (pieceM (scanPM p a) (byteM a p) c) := by
  simp [outPM, outP, pieceM, scanPM, byteM]

theorem outP_eq_outFM (p a c : V) : outP.eval ![p, a, c] = outFM p initM a c := by
  change outPM p a c = _
  induction p using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [outPM, outP]
  case succ p ih =>
    rw [outPM_succ, outFM_succ, ih, show scanPM p a = runFM p initM a from scanP_eq_runFM p a]

theorem acceptAtP_eq (a : V) : acceptAtP.eval ![a] = acceptP.eval ![runA initM a] := by
  have h : scanP.eval ![wlen a, a] = runA initM a := scanP_eq_runFM (wlen a) a
  simp only [acceptAtP, lenP, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_len, Fn.eval_var,
    Matrix.cons_val_zero, h]

/-- `inst(a, k)` on a word that the machine accepts is its output with the numeral `k̄` for the
substituted term. -/
theorem instM_eq_outA {a : V} (ha : IsWord a) (hacc : acceptP.eval ![runA initM a] ≠ 0) (k : V) :
    instM a k = outA initM a (numcodeM k) := by
  have h1 : wordTestP.eval ![a] ≠ 0 := by
    simp only [wordTestP, Fn.eval_cat, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero,
      wcat_one_right ha]
    exact ne_of_gt (lt_of_lt_of_le _root_.zero_lt_one (one_le_of_isWord ha))
  have h2 : acceptAtP.eval ![a] ≠ 0 := by rw [acceptAtP_eq]; exact hacc
  have h3 : outP.eval ![wlen a, a, numcodeP.eval ![k]] = outA initM a (numcodeM k) :=
    outP_eq_outFM _ _ _
  simp only [instM, instP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, ↓reduceIte, lenP, Fn.eval_len, h3]

/-! ### Words -/

private theorem isWord_byte256 {b : V} (hb : b < 256) : IsWord (256 + b) := by
  have hp : pow256 (1 : V) = 256 := by simpa using pow256_succ (0 : V)
  exact (isWord_iff_split (L := 1) (by rw [hp]) (by rw [hp]; exact hb)).1

/-- The program `binDigits` as a function of the model. -/
noncomputable def binDigitsPM (j i : V) : V := binDigits.eval ![j, i]

instance binDigitsPM_defined : 𝚺ᴬ₁-Function₂ (binDigitsPM : V → V → V) via binDigits.graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance binDigitsPM_definable : 𝚺ᴬ₁-Function₂ (binDigitsPM : V → V → V) :=
  binDigitsPM_defined.to_definable

private theorem binDigitsPM_succ (j i : V) :
    binDigitsPM (j + 1) i = binDigitsPM j i + (48 + i / Exp.exp j % 2) * pow256 j := by
  simp [binDigitsPM, binDigits, bitP, pow256P, pow256]

private theorem binDigitsPM_lt (i : V) : ∀ j, binDigitsPM j i < pow256 j := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [binDigitsPM, binDigits]
  case succ j ih =>
    have hb : i / Exp.exp j % 2 ≤ 1 := by
      rcases mod_two (i / Exp.exp j) with h | h <;> simp [h]
    have h49 : (48 + i / Exp.exp j % 2) * pow256 j ≤ 49 * pow256 j := by
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      calc 48 + i / Exp.exp j % 2 ≤ 48 + 1 := (add_le_add_iff_left 48).mpr hb
        _ = 49 := by norm_num
    rw [binDigitsPM_succ, pow256_succ]
    calc binDigitsPM j i + (48 + i / Exp.exp j % 2) * pow256 j
        < pow256 j + 49 * pow256 j := add_lt_add_of_lt_of_le ih h49
      _ = 50 * pow256 j := by ring
      _ ≤ 256 * pow256 j := mul_le_mul_of_nonneg_right (by norm_num) zero_le

private theorem isWord_binCodeP (v : V) : IsWord (binCodeP.eval ![v]) := by
  have e : binCodeP.eval ![v] = pow256 ((binLen (.var 0) : Fn 1).eval ![v]) +
      binDigitsPM ((binLen (.var 0) : Fn 1).eval ![v]) v := by
    simp [binCodeP, pow256P, pow256, binDigitsPM]
  rw [e]
  exact (isWord_iff_split rfl (binDigitsPM_lt _ _)).1

private theorem isWord_varCodeP (v : V) : IsWord (varCodeP.eval ![v]) := by
  simp only [varCodeP, Fn.eval_cat, Fn.eval_call₁, eval_wordC, Fn.eval_var, Matrix.cons_val_zero]
  exact isWord_wcat (isWord_wcat (isWord_cast _).1 (isWord_binCodeP _)) (isWord_cast _).1

private theorem isWord_litCodeP (x : V) {b : V} (hb : b < 256) :
    IsWord (litCodeP.eval ![x, b]) := by
  have hbyte : IsWord (byteC.eval ![x, b]) := by
    simpa [byteC, bS] using isWord_byte256 hb
  simp only [litCodeP, Fn.eval_ite, eval_ifEq, Fn.eval_one, Fn.eval_call₁]
  split_ifs
  all_goals first | exact isWord_one | exact hbyte | exact isWord_varCodeP _

theorem isWord_pieceM (x : V) {b : V} (hb : b < 256) {c : V} (hc : IsWord c) :
    IsWord (pieceM x b c) := by
  simp only [pieceM, pieceP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  split_ifs
  · exact hc
  · exact isWord_litCodeP x hb

private theorem byteM_lt (a p : V) : byteM a p < 256 := by
  rw [byteM_eq]; exact mod_lt _ (by norm_num)

theorem isWord_outFM (p x a : V) {c : V} (hc : IsWord c) : IsWord (outFM p x a c) := by
  induction p using ISigma1.sigma1_succ_induction
  · definability
  case zero => rw [outFM_zero]; exact isWord_one
  case succ p ih => rw [outFM_succ]; exact isWord_wcat ih (isWord_pieceM _ (byteM_lt a p) hc)

theorem isWord_outA (x a : V) {c : V} (hc : IsWord c) : IsWord (outA x a c) :=
  isWord_outFM _ _ _ hc

/-! ### Concatenation -/

theorem runFM_wcat_left {u v : V} (hu : IsWord u) (hv : IsWord v) (x : V) :
    ∀ p ≤ wlen u, runFM p x (wcat u v) = runFM p x u := by
  intro p
  induction p using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp
  case succ p ih =>
    intro hp
    have hlt : p < wlen u := succ_le_iff_lt.mp hp
    rw [runFM_succ, runFM_succ, ih (le_of_lt hlt), byteM_wcat_left hu hv hlt]

theorem outFM_wcat_left {u v : V} (hu : IsWord u) (hv : IsWord v) (x c : V) :
    ∀ p ≤ wlen u, outFM p x (wcat u v) c = outFM p x u c := by
  intro p
  induction p using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp
  case succ p ih =>
    intro hp
    have hlt : p < wlen u := succ_le_iff_lt.mp hp
    rw [outFM_succ, outFM_succ, ih (le_of_lt hlt), runFM_wcat_left hu hv x p (le_of_lt hlt),
      byteM_wcat_left hu hv hlt]

/-- The steps on the right part of a concatenation continue from the state after the left
part. -/
theorem runFM_wcat_right {u v : V} (hu : IsWord u) (hv : IsWord v) (x : V) :
    ∀ q ≤ wlen v, runFM (wlen u + q) x (wcat u v) = runFM q (runA x u) v := by
  intro q
  induction q using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    rw [add_zero, runFM_zero, runFM_wcat_left hu hv x _ le_rfl]
    rfl
  case succ q ih =>
    intro hq
    have hlt : q < wlen v := succ_le_iff_lt.mp hq
    rw [← add_assoc, runFM_succ, runFM_succ, ih (le_of_lt hlt), byteM_wcat_right hu hv hlt]

theorem outFM_wcat_right {u v : V} (hu : IsWord u) (hv : IsWord v) (x : V) {c : V}
    (hc : IsWord c) : ∀ q ≤ wlen v,
      outFM (wlen u + q) x (wcat u v) c = wcat (outA x u c) (outFM q (runA x u) v c) := by
  intro q
  induction q using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    rw [add_zero, outFM_zero, wcat_one_right (isWord_outA x u hc),
      outFM_wcat_left hu hv x c _ le_rfl]
    rfl
  case succ q ih =>
    intro hq
    have hlt : q < wlen v := succ_le_iff_lt.mp hq
    rw [← add_assoc, outFM_succ, outFM_succ, ih (le_of_lt hlt),
      runFM_wcat_right hu hv x q (le_of_lt hlt), byteM_wcat_right hu hv hlt,
      wcat_assoc (isWord_outA x u hc) (isWord_outFM _ _ _ hc)
        (isWord_pieceM _ (byteM_lt _ _) hc)]

/-- **Reading a concatenation**: the state. -/
theorem runA_wcat {u v : V} (hu : IsWord u) (hv : IsWord v) (x : V) :
    runA x (wcat u v) = runA (runA x u) v := by
  change runFM (wlen (wcat u v)) x (wcat u v) = runFM (wlen v) (runA x u) v
  rw [wlen_wcat hu hv, runFM_wcat_right hu hv x _ le_rfl]

/-- **Reading a concatenation**: the output. -/
theorem outA_wcat {u v : V} (hu : IsWord u) (hv : IsWord v) (x : V) {c : V} (hc : IsWord c) :
    outA x (wcat u v) c = wcat (outA x u c) (outA (runA x u) v c) := by
  change outFM (wlen (wcat u v)) x (wcat u v) c = wcat (outA x u c) (outFM (wlen v) (runA x u) v c)
  rw [wlen_wcat hu hv, outFM_wcat_right hu hv x hc _ le_rfl]

theorem runA_one (x : V) : runA x 1 = x := by
  change runFM (wlen (1 : V)) x 1 = x
  rw [wlen_one, runFM_zero]

theorem outA_one (x c : V) : outA x 1 c = 1 := by
  change outFM (wlen (1 : V)) x 1 c = 1
  rw [wlen_one, outFM_zero]

private theorem byteM_cast (w : Bytes) {p : ℕ} (hp : p < w.length) :
    byteM ((wordnum w : ℕ) : V) (p : V) = (w[p].toNat : V) := by
  unfold byteM
  rw [← eval_cast₂, byteP_nat w hp]

private theorem byteM_cast_zero (b : UInt8) : byteM ((wordnum [b] : ℕ) : V) 0 = (b.toNat : V) := by
  have h := byteM_cast (V := V) [b] (p := 0) (by simp)
  simpa using h

private theorem byte_lt (b : UInt8) : (b.toNat : V) < 256 := by
  have h : b.toNat < 256 := by have := b.toNat_lt; omega
  exact_mod_cast h

private theorem wlen_byte (b : UInt8) : wlen ((wordnum [b] : ℕ) : V) = 0 + 1 := by
  rw [(isWord_cast [b]).2, zero_add]
  simp

/-- A one-byte word is one step. -/
theorem runA_byte (x : V) (b : UInt8) : runA x ((wordnum [b] : ℕ) : V) = mstep x (b.toNat : V) := by
  change runFM (wlen ((wordnum [b] : ℕ) : V)) x _ = _
  rw [wlen_byte, runFM_succ, runFM_zero, byteM_cast_zero]

theorem outA_byte (x : V) (b : UInt8) {c : V} (hc : IsWord c) :
    outA x ((wordnum [b] : ℕ) : V) c = pieceM x (b.toNat : V) c := by
  change outFM (wlen ((wordnum [b] : ℕ) : V)) x _ c = _
  rw [wlen_byte, outFM_succ, outFM_zero, runFM_zero, byteM_cast_zero,
    wcat_one_left (isWord_pieceM x (byte_lt b) hc)]

private theorem wcat_cast_cons (b : UInt8) (w : Bytes) :
    wcat ((wordnum [b] : ℕ) : V) ((wordnum w : ℕ) : V) = ((wordnum (b :: w) : ℕ) : V) :=
  wcat_cast [b] w

private theorem wordnum_nil_cast : ((wordnum ([] : Bytes) : ℕ) : V) = 1 := by
  rw [show wordnum ([] : Bytes) = 1 from rfl, Nat.cast_one]

/-- Reading a standard word byte by byte. -/
theorem runA_cons (x : V) (b : UInt8) (w : Bytes) :
    runA x ((wordnum (b :: w) : ℕ) : V) = runA (mstep x (b.toNat : V)) ((wordnum w : ℕ) : V) := by
  rw [← wcat_cast_cons, runA_wcat (isWord_cast _).1 (isWord_cast _).1, runA_byte]

theorem outA_cons (x : V) (b : UInt8) (w : Bytes) {c : V} (hc : IsWord c) :
    outA x ((wordnum (b :: w) : ℕ) : V) c =
      wcat (pieceM x (b.toNat : V) c) (outA (mstep x (b.toNat : V)) ((wordnum w : ℕ) : V) c) := by
  rw [← wcat_cast_cons, outA_wcat (isWord_cast _).1 (isWord_cast _).1 _ hc, outA_byte _ _ hc,
    runA_byte]

/-! ### Standard words from standard states -/

private theorem eval_cast_three (e : Fn 3) (a b c : ℕ) :
    ((e.eval ![a, b, c] : ℕ) : V) = e.eval ![(a : V), (b : V), (c : V)] := by
  rw [eval_cast]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) i <;>
    rfl

theorem runFM_cast (s : Machine.St) (w : Bytes) {p : ℕ} (hp : p ≤ w.length) :
    runFM (p : V) ((encS s : ℕ) : V) ((wordnum w : ℕ) : V) =
      ((encS (Machine.runS s (w.take p)) : ℕ) : V) := by
  unfold runFM
  rw [← eval_cast_three, runFP_nat s w p hp]

/-- A standard word read from a standard state is read as in ℕ. -/
theorem runA_cast (s : Machine.St) (w : Bytes) :
    runA ((encS s : ℕ) : V) ((wordnum w : ℕ) : V) = ((encS (Machine.runS s w) : ℕ) : V) := by
  change runFM (wlen ((wordnum w : ℕ) : V)) _ _ = _
  rw [(isWord_cast w).2, runFM_cast s w le_rfl, List.take_length]

/-- The output of a standard word read from a standard state: its pieces, with `c` for the
substituted term. -/
theorem outA_cast (s : Machine.St) (w : Bytes) (c : V) :
    outA ((encS s : ℕ) : V) ((wordnum w : ℕ) : V) c = joinM c (Machine.runP s w) := by
  have key : ∀ p ≤ w.length, outFM (p : V) ((encS s : ℕ) : V) ((wordnum w : ℕ) : V) c =
      joinM c (Machine.runP s (w.take p)) := by
    intro p
    induction p with
    | zero => intro _; simp [joinM]
    | succ p ih =>
      intro hp
      rw [Nat.cast_succ, outFM_succ, ih (by omega), runFM_cast s w (by omega : p ≤ w.length),
        byteM_cast w (by omega : p < w.length)]
      unfold pieceM
      rw [pieceP_cast, List.take_succ_eq_append_getElem (by omega), Machine.runP_append,
        Machine.runP_cons, Machine.runP_nil, joinM_append_singleton]
  change outFM (wlen ((wordnum w : ℕ) : V)) _ _ c = _
  rw [(isWord_cast w).2, key w.length le_rfl, List.take_length]

/-! ### Term states at a nonstandard counter -/

/-- The state `Machine.N tc td fs` with components in `V`: no error, outside a variable field,
`tc` pending terms at binder depth `td`, and the formula stack coded by `fs`. -/
noncomputable def NM (tc td fs : V) : V :=
  ⟪0, ⟪tc, ⟪td, ⟪fs, ⟪0, ⟪0, ⟪0, ⟪0, 0⟫⟫⟫⟫⟫⟫⟫⟫

instance NM_definable : 𝚺ᴬ₁-Function₃ (NM : V → V → V → V) := by
  unfold NM; definability

private theorem pair_cast (a b : ℕ) : ((pair a b : ℕ) : V) = ⟪(a : V), (b : V)⟫ := by
  have h := eval_cast₂ (V := V) (Fn.pr (.var 0) (.var 1)) a b
  simpa using h

theorem encS_N_cast (tc td : ℕ) (fs : List ℕ) :
    ((encS (Machine.N tc td fs) : ℕ) : V) = NM (tc : V) (td : V) ((encL fs : ℕ) : V) := by
  simp only [encS, b2n_false, pair_cast, Nat.cast_zero, NM]

/-- The components of a term state. -/
theorem NM_comps (tc td fs b : V) :
    eS.eval ![NM tc td fs, b] = 0 ∧ tcS.eval ![NM tc td fs, b] = tc ∧
      tdS.eval ![NM tc td fs, b] = td ∧ fsS.eval ![NM tc td fs, b] = fs ∧
      ivS.eval ![NM tc td fs, b] = 0 ∧ vaS.eval ![NM tc td fs, b] = 0 ∧
      vlS.eval ![NM tc td fs, b] = 0 ∧ vfS.eval ![NM tc td fs, b] = 0 ∧
      bS.eval ![NM tc td fs, b] = b := by
  simp [eS, tcS, tdS, fsS, ivS, vaS, vlS, vfS, bS, proj, NM]

/-- `tArityP` at a standard byte. -/
private theorem eval_tArityP_cast {k : ℕ} (f : Fn k) (v : Fin k → V) {n : ℕ}
    (hf : f.eval v = (n : V)) :
    (tArityP f).eval v = (Machine.tArity n : V) := by
  have e : (tArityP f).eval v = (tArityP (.var 0) : Fn 1).eval ![f.eval v] := by
    simp only [tArityP, eval_ifEq, Fn.eval_var, Matrix.cons_val_zero, Fn.eval_zero, Fn.eval_one,
      Fn.eval_num]
  rw [e, hf, ← eval_cast₁, eval_tArityP_nat]
  simp only [Fn.eval_var, Matrix.cons_val_zero]

theorem mstep_NM_tc (t td fs : V) (n : ℕ) (h48 : n ≠ 48) (h5 : Machine.tArity n < 5) :
    mstep (NM (t + 1) td fs) (n : V) = NM (t + (Machine.tArity n : V)) td fs := by
  obtain ⟨h0, h1, h2, h3, h4, h5', h6, h7, h8⟩ := NM_comps (t + 1) td fs (n : V)
  have hta : (tArityP bS).eval ![NM (t + 1) td fs, (n : V)] = (Machine.tArity n : V) :=
    eval_tArityP_cast _ _ h8
  have hn : (n : V) ≠ ((48 : ℕ) : V) := fun h ↦ h48 (Nat.cast_injective h)
  have ha : ((Machine.tArity n : ℕ) : V) ≠ ((5 : ℕ) : V) :=
    fun h ↦ (ne_of_lt h5) (Nat.cast_injective h)
  have ht : t + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one t))
  simp only [mstep, stepP, tcStep, Fn.eval_ite, eval_ifEq, h0, h4, h1, h8, hta, ht, hn, ha,
    ↓reduceIte, mk, Fn.eval_pr, Fn.eval_add, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, h2, h3, h5',
    h6, h7, add_tsub_cancel_right]
  rfl

theorem pieceM_NM_tc (t td fs : V) (n : ℕ) (h48 : n ≠ 48) (h5 : Machine.tArity n < 5) (c : V) :
    pieceM (NM (t + 1) td fs) (n : V) c = 256 + (n : V) := by
  obtain ⟨h0, h1, -, -, h4, -, -, -, h8⟩ := NM_comps (t + 1) td fs (n : V)
  have hta : (tArityP bS).eval ![NM (t + 1) td fs, (n : V)] = (Machine.tArity n : V) :=
    eval_tArityP_cast _ _ h8
  have hn : (n : V) ≠ ((48 : ℕ) : V) := fun h ↦ h48 (Nat.cast_injective h)
  have ha : ((Machine.tArity n : ℕ) : V) ≠ ((5 : ℕ) : V) :=
    fun h ↦ (ne_of_lt h5) (Nat.cast_injective h)
  have ht : t + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one t))
  simp only [pieceM, pieceP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, litFlagP, litCodeP, eval_ifEq, h0, h4, h1, h8, hta, ht, hn, ha,
    ↓reduceIte, Fn.eval_one, _root_.one_ne_zero, byteC, Fn.eval_add, eval_c256]

/-- One step on a term byte other than a variable, at any counter. -/
theorem mstep_NM_term (t td fs : V) {b : UInt8}
    (hb : b.toNat = 49 ∨ b.toNat = 50 ∨ b.toNat = 51 ∨ b.toNat = 52) :
    mstep (NM (t + 1) td fs) (b.toNat : V) = NM (t + (Machine.tArity b.toNat : V)) td fs := by
  refine mstep_NM_tc t td fs b.toNat (by omega) ?_
  rcases hb with h | h | h | h <;> rw [h] <;> decide

/-- That step emits its byte. -/
theorem pieceM_NM_term (t td fs : V) {b : UInt8}
    (hb : b.toNat = 49 ∨ b.toNat = 50 ∨ b.toNat = 51 ∨ b.toNat = 52) (c : V) :
    pieceM (NM (t + 1) td fs) (b.toNat : V) c = ((wordnum [b] : ℕ) : V) := by
  have h5 : Machine.tArity b.toNat < 5 := by
    rcases hb with h | h | h | h <;> rw [h] <;> decide
  have hw : wordnum [b] = 256 + b.toNat := by simp [wordnum]
  rw [pieceM_NM_tc t td fs b.toNat (by omega) h5 c, hw]
  push_cast
  rfl

/-! ### The numeral block -/

theorem mstep_NM_49 (t td fs : V) :
    mstep (NM (t + 1) td fs) ((49 : UInt8).toNat : V) = NM t td fs := by
  have h : Machine.tArity (49 : UInt8).toNat = 0 := by decide
  rw [mstep_NM_term t td fs (b := 49) (by decide), h, Nat.cast_zero, add_zero]

theorem mstep_NM_50 (t td fs : V) :
    mstep (NM (t + 1) td fs) ((50 : UInt8).toNat : V) = NM (t + 1) td fs := by
  have h : Machine.tArity (50 : UInt8).toNat = 1 := by decide
  rw [mstep_NM_term t td fs (b := 50) (by decide), h, Nat.cast_one]

theorem mstep_NM_51 (t td fs : V) :
    mstep (NM (t + 1) td fs) ((51 : UInt8).toNat : V) = NM (t + 1 + 1) td fs := by
  have h : Machine.tArity (51 : UInt8).toNat = 2 := by decide
  rw [mstep_NM_term t td fs (b := 51) (by decide), h, Nat.cast_ofNat, add_assoc,
    one_add_one_eq_two]

theorem mstep_NM_52 (t td fs : V) :
    mstep (NM (t + 1) td fs) ((52 : UInt8).toNat : V) = NM (t + 1 + 1) td fs := by
  have h : Machine.tArity (52 : UInt8).toNat = 2 := by decide
  rw [mstep_NM_term t td fs (b := 52) (by decide), h, Nat.cast_ofNat, add_assoc,
    one_add_one_eq_two]

/-- The head `(SS0 ·` of a Horner step raises the counter by one. -/
theorem runA_horner_head (t td fs : V) :
    runA (NM (t + 1) td fs) ((wordnum [51, 52, 50, 50, 49] : ℕ) : V) = NM (t + 1 + 1) td fs := by
  rw [runA_cons, mstep_NM_51, runA_cons, mstep_NM_52, runA_cons, mstep_NM_50, runA_cons,
    mstep_NM_50, runA_cons, mstep_NM_49, wordnum_nil_cast, runA_one]

theorem outA_horner_head (t td fs : V) {c : V} (hc : IsWord c) :
    outA (NM (t + 1) td fs) ((wordnum [51, 52, 50, 50, 49] : ℕ) : V) c =
      ((wordnum [51, 52, 50, 50, 49] : ℕ) : V) := by
  rw [outA_cons _ _ _ hc, mstep_NM_51, pieceM_NM_term t td fs (b := 51) (by decide),
    outA_cons _ _ _ hc, mstep_NM_52, pieceM_NM_term (t + 1) td fs (b := 52) (by decide),
    outA_cons _ _ _ hc, mstep_NM_50, pieceM_NM_term (t + 1 + 1) td fs (b := 50) (by decide),
    outA_cons _ _ _ hc, mstep_NM_50, pieceM_NM_term (t + 1 + 1) td fs (b := 50) (by decide),
    outA_cons _ _ _ hc, mstep_NM_49, pieceM_NM_term (t + 1 + 1) td fs (b := 49) (by decide),
    wordnum_nil_cast, outA_one, wcat_one_right (isWord_cast _).1]
  simp only [wcat_cast_cons]

/-- The digit `0` is one term. -/
theorem digit49_block (td fs : V) {c : V} (hc : IsWord c) (t : V) :
    runA (NM (t + 1) td fs) ((wordnum [49] : ℕ) : V) = NM t td fs ∧
      outA (NM (t + 1) td fs) ((wordnum [49] : ℕ) : V) c = ((wordnum [49] : ℕ) : V) :=
  ⟨by rw [runA_byte, mstep_NM_49],
    by rw [outA_byte _ _ hc, pieceM_NM_term t td fs (b := 49) (by decide)]⟩

/-- The digit `S0` is one term. -/
theorem digit50_block (td fs : V) {c : V} (hc : IsWord c) (t : V) :
    runA (NM (t + 1) td fs) ((wordnum [50, 49] : ℕ) : V) = NM t td fs ∧
      outA (NM (t + 1) td fs) ((wordnum [50, 49] : ℕ) : V) c = ((wordnum [50, 49] : ℕ) : V) :=
  ⟨by rw [runA_cons, mstep_NM_50, runA_byte, mstep_NM_49],
    by rw [outA_cons _ _ _ hc, mstep_NM_50, pieceM_NM_term t td fs (b := 50) (by decide),
      outA_byte _ _ hc, pieceM_NM_term t td fs (b := 49) (by decide), wcat_cast_cons]⟩

/-- One Horner step `(SS0 · G) + D` is one term when `G` and `D` are. -/
theorem horner_block (td fs : V) {G D c : V} (hc : IsWord c) (hG : IsWord G) (hD : IsWord D)
    (hGb : ∀ t, runA (NM (t + 1) td fs) G = NM t td fs ∧ outA (NM (t + 1) td fs) G c = G)
    (hDb : ∀ t, runA (NM (t + 1) td fs) D = NM t td fs ∧ outA (NM (t + 1) td fs) D c = D)
    (t : V) :
    runA (NM (t + 1) td fs) (wcat (wcat ((wordnum [51, 52, 50, 50, 49] : ℕ) : V) G) D) =
        NM t td fs ∧
      outA (NM (t + 1) td fs) (wcat (wcat ((wordnum [51, 52, 50, 50, 49] : ℕ) : V) G) D) c =
        wcat (wcat ((wordnum [51, 52, 50, 50, 49] : ℕ) : V) G) D := by
  have hW := (isWord_cast (V := V) [51, 52, 50, 50, 49]).1
  have hWG := isWord_wcat hW hG
  have hrun : runA (NM (t + 1) td fs) (wcat ((wordnum [51, 52, 50, 50, 49] : ℕ) : V) G) =
      NM (t + 1) td fs := by
    rw [runA_wcat hW hG, runA_horner_head, (hGb (t + 1)).1]
  refine ⟨?_, ?_⟩
  · rw [runA_wcat hWG hD, hrun, (hDb t).1]
  · rw [outA_wcat hWG hD _ hc, hrun, (hDb t).2, outA_wcat hW hG _ hc, outA_horner_head t td fs hc,
      runA_horner_head, (hGb (t + 1)).2]

/-- Horner's rule on the top `s` bits gives one term, by `Π₁` induction on `s`. -/
theorem numGM_block (n td fs : V) {c : V} (hc : IsWord c) :
    ∀ s t, runA (NM (t + 1) td fs) (numGM s n) = NM t td fs ∧
      outA (NM (t + 1) td fs) (numGM s n) c = numGM s n := by
  intro s
  induction s using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    rw [numGM_zero]
    exact digit49_block td fs hc
  case succ s ih =>
    rw [numGM_succ]
    split_ifs
    · exact horner_block td fs hc (numGM_word n s).1 (isWord_cast _).1 ih (digit49_block td fs hc)
    · exact horner_block td fs hc (numGM_word n s).1 (isWord_cast _).1 ih (digit50_block td fs hc)

/-- **The numeral block**: from a state that expects a term, the code of any numeral is read as
one term. -/
theorem runA_numcodeM (n t td fs : V) : runA (NM (t + 1) td fs) (numcodeM n) = NM t td fs := by
  rw [numcodeM_eq]
  exact (numGM_block n td fs isWord_one ‖n‖ t).1

/-- **The numeral block** is copied to the output. -/
theorem outA_numcodeM (n t td fs : V) {c : V} (hc : IsWord c) :
    outA (NM (t + 1) td fs) (numcodeM n) c = numcodeM n := by
  rw [numcodeM_eq]
  exact (numGM_block n td fs hc ‖n‖ t).2

/-- A word that is read as one closed term at every term state, and copied to the output. -/
def IsBlock (c : V) : Prop :=
  IsWord c ∧ ∀ t td fs : V, runA (NM (t + 1) td fs) c = NM t td fs ∧
    ∀ c' : V, IsWord c' → outA (NM (t + 1) td fs) c c' = c

theorem isBlock_numcodeM (n : V) : IsBlock (numcodeM n) :=
  ⟨isWord_numcodeM n, fun t td fs => ⟨runA_numcodeM n t td fs,
    fun _ hc => outA_numcodeM n t td fs hc⟩⟩

end Model

end InstProg

end CDEBot.Arith
