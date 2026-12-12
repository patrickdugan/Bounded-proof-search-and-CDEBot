import CDEBot.Arith.TextModel

/-!
# Folding text across a word boundary

The compiler's right fold processes the suffix of a concatenation first. Its result is the
initial accumulator for the prefix fold. Both parts may have nonstandard length.
-/

namespace CDEBot.Arith.TextModel

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open TextProg (foldWordRG foldWordRP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The right fold of the last `j` bytes, with initial accumulator `acc`. -/
noncomputable def foldSuffixM (step : Fn 2) (j w acc : V) : V :=
  (foldWordRG step).eval ![j, w, acc]

instance foldSuffixM_definable (step : Fn 2) :
    𝚺ᴬ₁-Function₃ (foldSuffixM step : V → V → V → V) :=
  (Fn.defined₃ (foldWordRG step) (fun _ _ _ => rfl)).to_definable

@[simp] theorem foldSuffixM_zero (step : Fn 2) (w acc : V) :
    foldSuffixM step 0 w acc = acc := by
  simp [foldSuffixM, foldWordRG]

theorem foldSuffixM_succ (step : Fn 2) (j w acc : V) :
    foldSuffixM step (j + 1) w acc =
      step.eval ![foldSuffixM step j w acc, byteM w (wlen w - 1 - j)] := by
  simp [foldSuffixM, foldWordRG, WireProg.byteAt, byteM]

private theorem foldSuffixM_wcat_right (step : Fn 2) {a b : V}
    (ha : IsWord a) (hb : IsWord b) (acc : V) :
    ∀ j ≤ wlen b, foldSuffixM step j (wcat a b) acc = foldSuffixM step j b acc := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp
  case succ j ih =>
    intro hj
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨i, hi, hsub⟩ := sub_one_sub_of_lt hj'
    have hil : i < wlen b := by rw [hi]; exact lt_add_of_pos_left _ (by simp)
    have hidx : wlen (wcat a b) - 1 - j = wlen a + i := by
      rw [wlen_wcat ha hb, hi, show wlen a + (j + 1 + i) = (wlen a + i) + j + 1 by ring,
        add_tsub_cancel_right, add_tsub_cancel_right]
    rw [foldSuffixM_succ, foldSuffixM_succ, ih (le_of_lt hj'), hidx, hsub,
      byteM_wcat_right ha hb hil]

private theorem foldSuffixM_wcat_left (step : Fn 2) {a b : V}
    (ha : IsWord a) (hb : IsWord b) (acc : V) :
    ∀ j ≤ wlen a, foldSuffixM step (wlen b + j) (wcat a b) acc =
      foldSuffixM step j a (foldSuffixM step (wlen b) b acc) := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simpa using foldSuffixM_wcat_right step ha hb acc (wlen b) le_rfl
  case succ j ih =>
    intro hj
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨i, hi, hsub⟩ := sub_one_sub_of_lt hj'
    have hil : i < wlen a := by rw [hi]; exact lt_add_of_pos_left _ (by simp)
    have hidx : wlen (wcat a b) - 1 - (wlen b + j) = i := by
      rw [wlen_wcat ha hb, hi, show j + 1 + i + wlen b = i + (wlen b + j) + 1 by ring,
        add_tsub_cancel_right, add_tsub_cancel_right]
    rw [← add_assoc, foldSuffixM_succ, foldSuffixM_succ, ih (le_of_lt hj'), hidx, hsub,
      byteM_wcat_left ha hb hil]

/-- Right folding a concatenation amounts to folding the suffix and then the prefix. -/
theorem foldWordRP_wcat (step : Fn 2) {a b : V}
    (ha : IsWord a) (hb : IsWord b) (acc : V) :
    (foldWordRP step).eval ![wcat a b, acc] =
      (foldWordRP step).eval ![a, (foldWordRP step).eval ![b, acc]] := by
  change foldSuffixM step (wlen (wcat a b)) (wcat a b) acc =
    foldSuffixM step (wlen a) a (foldSuffixM step (wlen b) b acc)
  rw [wlen_wcat ha hb, add_comm, foldSuffixM_wcat_left step ha hb acc (wlen a) le_rfl]

/-- Dropping the first part of a concatenation reads the second part. -/
theorem dropWordP_join {a b : V} (ha : IsWord a) (hb : IsWord b) :
    (TextProg.dropWordP (.var 0) (.var 1) : Fn 2).eval ![wcat a b, wlen a] = b := by
  change WireProg.sliceM (wcat a b) (wlen a) (wlen (wcat a b)) = b
  rw [wlen_wcat ha hb]
  exact WireProg.sliceM_hasAt hb (hasAt_wcat_right ha hb)

/-- A full suffix of passing bytes adds its length to the scan accumulator. -/
private theorem foldSuffixM_scan (cls : Fn 1) (w acc : V)
    (h : ∀ i < wlen w, cls.eval ![byteM w i] ≠ 0) :
    ∀ j ≤ wlen w, foldSuffixM (TextProg.scanStep cls) j w acc = acc + j := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp
  case succ j ih =>
    intro hj
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨i, hi, hsub⟩ := sub_one_sub_of_lt hj'
    have hil : i < wlen w := by rw [hi]; exact lt_add_of_pos_left _ (by simp)
    rw [foldSuffixM_succ, hsub, ih (le_of_lt hj')]
    simp [TextProg.scanStep, h i hil, add_assoc]

private theorem foldSuffixM_scan_stop (cls : Fn 1) (b : V)
    (hb : 0 < wlen b) (hstop : cls.eval ![byteM b 0] = 0) :
    foldSuffixM (TextProg.scanStep cls) (wlen b) b 0 = 0 := by
  obtain ⟨j, hj⟩ := exists_add_of_le (pos_iff_one_le.mp hb)
  rw [show wlen b = j + 1 by rw [hj, add_comm], foldSuffixM_succ]
  simp [TextProg.scanStep, hstop, show wlen b = j + 1 by rw [hj, add_comm]]

/-- A scan of a word made of a prefix, a passing run and a failing byte stops at the run's end. -/
theorem scanP_run (cls : Fn 1) {pre run post : V}
    (hp : IsWord pre) (hr : IsWord run) (hs : IsWord post) (hne : 0 < wlen post)
    (hgood : ∀ i < wlen run, cls.eval ![byteM run i] ≠ 0)
    (hstop : cls.eval ![byteM post 0] = 0) :
    (TextProg.scanP cls).eval ![wcat pre (wcat run post), wlen pre] =
      wlen pre + wlen run := by
  have hlen : wlen pre < wlen (wcat pre (wcat run post)) := by
    rw [wlen_wcat hp (isWord_wcat hr hs), wlen_wcat hr hs]
    exact lt_add_of_pos_right _ (lt_of_lt_of_le hne le_add_self)
  have he := dropWordP_join hp (isWord_wcat hr hs)
  have hfold : (foldWordRP (TextProg.scanStep cls)).eval ![wcat run post, (0 : V)] = wlen run := by
    rw [foldWordRP_wcat _ hr hs]
    change foldSuffixM (TextProg.scanStep cls) (wlen run) run
      (foldSuffixM (TextProg.scanStep cls) (wlen post) post 0) = wlen run
    rw [foldSuffixM_scan_stop cls post hne hstop,
      foldSuffixM_scan cls run 0 hgood _ le_rfl, zero_add]
  simp only [TextProg.scanP, Fn.eval_ite, InstProg.eval_ltP, Fn.eval_var, Matrix.cons_val_one,
    Matrix.cons_val_zero, Fn.eval_len, hlen, ↓reduceIte, Arithmetic.one_ne_zero, Fn.eval_add,
    Fn.eval_call₂, Fn.eval_zero, he, hfold]

/-- When every byte passes, a scan from zero reads the entire word. -/
theorem scanP_all (cls : Fn 1) {w : V} (hw : IsWord w)
    (h : ∀ i < wlen w, cls.eval ![byteM w i] ≠ 0) :
    (TextProg.scanP cls).eval ![w, 0] = wlen w := by
  by_cases hlen : 0 < wlen w
  · have hd : (TextProg.dropWordP (.var 0) (.var 1) : Fn 2).eval ![w, (0 : V)] = w := by
      change WireProg.sliceM w 0 (wlen w) = w
      simpa using WireProg.sliceM_hasAt hw (hasAt_self w)
    have hf : (foldWordRP (TextProg.scanStep cls)).eval ![w, (0 : V)] = wlen w := by
      change foldSuffixM (TextProg.scanStep cls) (wlen w) w 0 = wlen w
      rw [foldSuffixM_scan _ _ _ h _ le_rfl, zero_add]
    simp only [TextProg.scanP, Fn.eval_ite, InstProg.eval_ltP, Fn.eval_var, Fn.eval_len,
      Matrix.cons_val_one, Matrix.cons_val_zero, hlen, ↓reduceIte, Arithmetic.one_ne_zero,
      Fn.eval_add, Fn.eval_call₂, Fn.eval_zero, hd, hf, zero_add]
  · simp [TextProg.scanP, hlen]

/-- A prefix occurrence recognized by the word-slice test. -/
theorem atP_hasAt {w u p : V} (hu : IsWord u) (h : HasAt w u p) :
    TextProg.atP.eval ![w, p, u] = 1 := by
  have hs : WireProg.sliceP.eval ![w, p, p + wlen u] = u := WireProg.sliceM_hasAt hu h
  simp [TextProg.atP, hs]

/-- Stripping a known prefix leaves the remaining word, with the option tag. -/
theorem stripPrefixP_join {a b : V} (ha : IsWord a) (hb : IsWord b) :
    TextProg.stripPrefixP.eval ![a, wcat a b] = b + 1 := by
  have ht := atP_hasAt ha (hasAt_wcat_left ha hb)
  have hd := dropWordP_join ha hb
  simp only [TextProg.stripPrefixP, Fn.eval_ite, Fn.eval_call₃, Fn.eval_var, Fn.eval_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, ht, Arithmetic.one_ne_zero, ↓reduceIte,
    Fn.eval_add, Fn.eval_one, TextProg.dropWordP, Fn.eval_call₃, Fn.eval_len] at ⊢ hd
  rw [hd]

end CDEBot.Arith.TextModel
