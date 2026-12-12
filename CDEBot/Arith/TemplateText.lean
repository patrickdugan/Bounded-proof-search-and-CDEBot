import CDEBot.Arith.FiniteStack
import CDEBot.Arith.Template
import CDEBot.Arith.TextFold

/-!
# Lines and decimal fields in model words (M22a)
-/

namespace CDEBot.Arith.TextModel

open CDEBot.Bytes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC TextProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Lift a byte property from a literal byte list to its code in the model. -/
theorem byte_property_cast (w : Bytes) {P : V → Prop} (h : ∀ b ∈ w, P (b.toNat : V)) :
    ∀ i < wlen (wordnum w : V), P (byteM (wordnum w : V) i) := by
  intro i hi
  rw [(isWord_cast w).2] at hi
  obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < w.length := by exact_mod_cast hi
  rw [byteM_cast w hj]
  exact h w[j] (List.getElem_mem hj)

/-- A property of the bytes of both parts holds throughout their concatenation. -/
theorem byte_property_wcat {a b : V} (ha : IsWord a) (hb : IsWord b) {P : V → Prop}
    (h₁ : ∀ i < wlen a, P (byteM a i)) (h₂ : ∀ i < wlen b, P (byteM b i)) :
    ∀ i < wlen (wcat a b), P (byteM (wcat a b) i) := by
  intro i hi
  by_cases h : i < wlen a
  · rw [byteM_wcat_left ha hb h]
    exact h₁ i h
  · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp (le_of_not_gt h)
    rw [wlen_wcat ha hb] at hi
    have hj := lt_of_add_lt_add_left hi
    rw [byteM_wcat_right ha hb hj]
    exact h₂ j hj

private noncomputable def utf8ScanM (j w z : V) : V :=
  (foldWordLG utf8Step).eval ![j, w, z]

private instance utf8ScanM_definable : 𝚺ᴬ₁-Function₃ (utf8ScanM : V → V → V → V) :=
  (Fn.defined₃ (foldWordLG utf8Step) (fun _ _ _ => rfl)).to_definable

private theorem utf8ScanM_ascii (w : V) (h : ∀ i < wlen w, 0 < byteM w i ∧ byteM w i < 128) :
    ∀ j ≤ wlen w, utf8ScanM j w (pair 0 (pair 128 191) + 1) = pair 0 (pair 128 191) + 1 := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp [utf8ScanM, foldWordLG]
  case succ j ih =>
    intro hj
    have hj' := succ_le_iff_lt.mp hj
    have hs : utf8ScanM (j + 1) w (pair 0 (pair 128 191) + 1) =
        utf8Step.eval ![utf8ScanM j w (pair 0 (pair 128 191) + 1), byteM w j] := by
      simp [utf8ScanM, foldWordLG, WireProg.byteAt, byteM]
    rw [hs, ih hj'.le]
    have hb := h j hj'
    simp [utf8Step, utf8Init, utf8State, ne_of_gt hb.1, hb.2]

/-- The UTF-8 validator accepts a word containing only nonzero ASCII bytes. -/
theorem validtextP_ascii (w : V) (h : ∀ i < wlen w, 0 < byteM w i ∧ byteM w i < 128) :
    validtextP.eval ![w] = 1 := by
  have hh : (foldWordLP utf8Step).eval ![w, pair 0 (pair 128 191) + 1] =
      pair 0 (pair 128 191) + 1 := utf8ScanM_ascii w h _ le_rfl
  simp [validtextP, utf8Init, utf8State, hh]

private noncomputable def suffixWord (w j : V) : V := pow256 j + w % pow256 j

private instance suffixWord_definable : 𝚺ᴬ₁-Function₂ (suffixWord : V → V → V) := by
  unfold suffixWord
  definability

private theorem suffixWord_spec (w j : V) :
    IsWord (suffixWord w j) ∧ wlen (suffixWord w j) = j :=
  isWord_iff_split rfl (mod_lt _ (pow256_pos _))

private theorem suffixWord_full {w : V} (hw : IsWord w) :
    suffixWord w (wlen w) = w := by
  unfold suffixWord
  have e := div_add_mod w (pow256 (wlen w))
  rwa [div_pow256_wlen hw, mul_one] at e

private theorem byteM_reverse {w j : V} (hj : j < wlen w) :
    byteM w (wlen w - 1 - j) = rdig w j := by
  obtain ⟨i, hi, hsub⟩ := sub_one_sub_of_lt hj
  have h' : wlen w - 1 - i = j := by
    rw [hi, show j + 1 + i = j + i + 1 by ring, add_tsub_cancel_right, add_tsub_cancel_right]
  rw [hsub, byteM_eq, h', rdig]

private theorem mod_pow256_succ (w j : V) :
    w % pow256 (j + 1) = (w / pow256 j) % 256 * pow256 j + w % pow256 j := by
  let p := pow256 j
  have hp := pow256_pos j
  have hb : (0 : V) < 256 := by norm_num
  let d := w / p
  let r := d % 256 * p + w % p
  have hr : r < 256 * p := by
    calc r < d % 256 * p + p := add_lt_add_right (mod_lt _ hp) _
    _ = (d % 256 + 1) * p := by ring
    _ ≤ 256 * p := mul_le_mul_of_nonneg_right (succ_le_iff_lt.mpr (mod_lt _ hb)) zero_le
  have hw : w = (d / 256) * (256 * p) + r := by
    have e := div_add_mod w p
    have h := div_add_mod d 256
    calc w = p * d + w % p := e.symm
      _ = p * (256 * (d / 256) + d % 256) + w % p := by rw [h]
      _ = (d / 256) * (256 * p) + r := by dsimp only [r]; ring
  rw [pow256_succ]
  change w % (256 * p) = r
  conv_lhs => rw [hw]
  exact mod_mul_add_of_lt _ _ hr

private theorem suffixWord_succ {w j : V} (hj : j < wlen w) :
    suffixWord w (j + 1) = wcat (256 + byteM w (wlen w - 1 - j)) (suffixWord w j) := by
  let b := byteM w (wlen w - 1 - j)
  have hb := byteM_lt w (wlen w - 1 - j)
  have hByte := byte_word hb
  have hs := suffixWord_spec w j
  rw [wcat_eq hByte.1 hs.1, hs.2]
  have h : b = (w / pow256 j) % 256 := byteM_reverse hj
  unfold suffixWord
  rw [mod_pow256_succ, pow256_succ, ← h]
  calc _ = (256 + b) * pow256 j + w % pow256 j := by ring
    _ = (256 + b - 1 + 1) * pow256 j + w % pow256 j := by
      rw [tsub_add_cancel_of_le (one_le_of_isWord hByte.1)]
    _ = _ := by ring

private theorem foldSuffixM_line (w tail rest : V) (ht : IsWord tail)
    (h : ∀ i < wlen w, byteM w i ≠ (newline.toNat : V)) :
    ∀ j ≤ wlen w,
      foldSuffixM lineStep j w (pair tail rest + 1) =
        pair (wcat (suffixWord w j) tail) rest + 1 := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    simp [suffixWord, wcat_one_left ht]
  case succ j ih =>
    intro hj
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨i, hi, hsub⟩ := sub_one_sub_of_lt hj'
    have hil : i < wlen w := by rw [hi]; exact lt_add_of_pos_left _ (by simp)
    have hn : byteM w (wlen w - 1 - j) ≠ (newline.toNat : V) := hsub.symm ▸ h i hil
    rw [foldSuffixM_succ, ih hj'.le, suffixWord_succ hj']
    simp only [lineStep, InstProg.eval_ifEq, Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      hn, ↓reduceIte, ReadProg.pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_cat, InstProg.eval_c256,
      Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, add_tsub_cancel_right, pi₁_pair, pi₂_pair]
    rw [wcat_assoc (byte_word (byteM_lt _ _)).1 (suffixWord_spec w j).1 ht]

/-- A word with no newline extends the top row of the line stack. -/
theorem foldLine_no_newline {w tail rest : V} (hw : IsWord w) (ht : IsWord tail)
    (h : ∀ i < wlen w, byteM w i ≠ (newline.toNat : V)) :
    (foldWordRP lineStep).eval ![w, pair tail rest + 1] = pair (wcat w tail) rest + 1 := by
  change foldSuffixM lineStep (wlen w) w (pair tail rest + 1) = _
  rw [foldSuffixM_line w tail rest ht h _ le_rfl, suffixWord_full hw]

private theorem foldLine_newline (z : V) :
    (foldWordRP lineStep).eval ![(wordnum [newline] : V), z] = pair 1 z + 1 := by
  have hw := (isWord_cast (V := V) [newline]).2
  have hb : byteM (wordnum [newline] : V) 0 = (newline.toNat : V) := by
    simpa using byteM_cast (V := V) [newline] (i := 0) (by decide)
  change foldSuffixM lineStep (wlen (wordnum [newline] : V)) (wordnum [newline] : V) z = _
  rw [hw, show (([newline] : List UInt8).length : V) = 0 + 1 by simp, foldSuffixM_succ]
  simp [lineStep, hw, hb, ReadProg.pushP]

/-- Join model lines and append a newline to each line. -/
noncomputable def printLinesM : List V → V
  | [] => 1
  | w :: ws => wcat w (wcat (wordnum [newline] : V) (printLinesM ws))

theorem printLinesM_word (ws : List V) (h : ∀ w ∈ ws, IsWord w) : IsWord (printLinesM ws) := by
  induction ws with
  | nil => exact isWord_one
  | cons w ws ih =>
    exact isWord_wcat (h w (by simp)) (isWord_wcat (isWord_cast [newline]).1
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu)))

/-- Line splitting recovers all the lines and the empty row after the final newline. -/
theorem linesP_printLinesM (ws : List V)
    (h : ∀ w ∈ ws, IsWord w ∧ ∀ i < wlen w, byteM w i ≠ (newline.toNat : V)) :
    linesP.eval ![printLinesM ws] = stackM (ws ++ [1]) := by
  change (foldWordRP lineStep).eval ![printLinesM ws, pair 1 0 + 1] = _
  induction ws with
  | nil => simp [printLinesM, foldWordRP, foldWordRG, wlen_one]
  | cons w ws ih =>
    have hw := h w (by simp)
    have hs (w : V) (hm : w ∈ ws) := h w (List.mem_cons_of_mem _ hm)
    have hx := printLinesM_word ws (fun u hu => (hs u hu).1)
    have hn := (isWord_cast (V := V) [newline]).1
    rw [printLinesM, foldWordRP_wcat _ hw.1 (isWord_wcat hn hx), foldWordRP_wcat _ hn hx,
      ih hs, foldLine_newline, foldLine_no_newline hw.1 isWord_one hw.2,
      wcat_one_right hw.1, List.cons_append, stackM_cons]

/-- A byte property shared by all lines and the newline holds throughout their printed text. -/
theorem byte_property_printLinesM {P : V → Prop} (ws : List V)
    (hw : ∀ w ∈ ws, IsWord w ∧ ∀ i < wlen w, P (byteM w i)) (hn : P (newline.toNat : V)) :
    ∀ i < wlen (printLinesM ws), P (byteM (printLinesM ws) i) := by
  induction ws with
  | nil => simp [printLinesM, wlen_one]
  | cons w ws ih =>
    have he := hw w (by simp)
    have hr (u : V) (hu : u ∈ ws) := hw u (List.mem_cons_of_mem _ hu)
    have hx := printLinesM_word ws (fun u hu => (hr u hu).1)
    have hnl := (isWord_cast (V := V) [newline]).1
    change ∀ i < wlen (wcat w (wcat (wordnum [newline] : V) (printLinesM ws))), _
    apply byte_property_wcat (P := P) he.1 (isWord_wcat hnl hx) he.2
    apply byte_property_wcat (P := P) hnl hx _ (ih hr)
    refine byte_property_cast [newline] (P := P) (fun b hb => ?_)
    rw [List.mem_singleton.mp hb]
    exact hn

/-- CRLF normalization preserves a word with no carriage returns. -/
theorem stripCRP_noCR {w : V} (hw : IsWord w) (h : ∀ i < wlen w, byteM w i ≠ 13) :
    LiteralProg.stripCRP.eval ![w] = w := by
  have he : ∀ j ≤ wlen w,
      π₂ (foldSuffixM LiteralProg.crStepP j w (pair 0 1)) = suffixWord w j := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => intro _; simp [foldSuffixM, foldWordRG, suffixWord]
    case succ j ih =>
      intro hj
      have hb := succ_le_iff_lt.mp hj
      obtain ⟨i, hi, hsub⟩ := sub_one_sub_of_lt hb
      have hil : i < wlen w := by rw [hi]; exact lt_add_of_pos_left _ (by simp)
      have hn : byteM w (wlen w - 1 - j) ≠ 13 := hsub.symm ▸ h i hil
      have hstep (s : V) : π₂ (LiteralProg.crStepP.eval ![s, byteM w (wlen w - 1 - j)]) =
          wcat (256 + byteM w (wlen w - 1 - j)) (π₂ s) := by
        simp [LiteralProg.crStepP, hn, InstProg.eval_c256]
      rw [foldSuffixM_succ, suffixWord_succ hb, hstep, ih hb.le]
  change π₂ (foldSuffixM LiteralProg.crStepP (wlen w) w (pair 0 1)) = w
  rw [he _ le_rfl, suffixWord_full hw]

end CDEBot.Arith.TextModel
