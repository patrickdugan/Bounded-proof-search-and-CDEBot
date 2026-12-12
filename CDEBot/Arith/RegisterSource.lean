import CDEBot.Arith.RegisterRun
import CDEBot.Arith.TemplateText
import CDEBot.Arith.TextPrefixModel

/-! The model-valued register source is recognized by the ordinary interpreter's entry step. -/

namespace CDEBot.Arith.RegisterBenchmark

open CDEBot.Bytes CDEBot.Guest CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC (IsWord byteM wcat wlen isWord_cast isWord_wcat isWord_one)
open TextProg (atP linesP stripPrefixP foldWordRP lineStep)
open TextModel (foldSuffixM foldSuffixM_succ)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem sourceM_word (program : List RMInstr) (k : M) : IsWord (sourceM program k) :=
  isWord_wcat (isWord_cast b!"RM:").1 (decimal_word (programNumberM program k)).1

theorem sourceM_cast (program : List RMInstr) (k : ℕ) :
    sourceM program (k : M) = (wordnum (Guest.RegisterBenchmark.source program k) : M) := by
  rw [sourceM, programNumberM_cast, ← DecProg.decP_eval, ← InstProg.eval_cast₁,
    DecProg.decP_nat, TrialC.wcat_cast]
  rfl

private theorem source_bytes (program : List RMInstr) (k : M) :
    ∀ i < wlen (sourceM program k), 48 ≤ byteM (sourceM program k) i ∧ byteM (sourceM program k) i ≤ 90 := by
  unfold sourceM
  apply TextModel.byte_property_wcat (P := fun c : M => 48 ≤ c ∧ c ≤ 90)
    (isWord_cast b!"RM:").1 (decimal_word _).1
  · apply TextModel.byte_property_cast (P := fun c : M => 48 ≤ c ∧ c ≤ 90)
    intro a ha
    have h : 48 ≤ a.toNat ∧ a.toNat ≤ 90 := by
      change a ∈ ([82, 77, 58] : Bytes) at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    exact_mod_cast h
  · intro i hi
    obtain ⟨h₁, h₂⟩ := decimal_byte _ hi
    exact ⟨h₁, h₂.trans (by norm_num)⟩

private theorem source_first (program : List RMInstr) (k : M) :
    byteM (sourceM program k) 0 = 82 := by
  have hp := isWord_cast (V := M) b!"RM:"
  have h : 0 < wlen (wordnum b!"RM:" : M) := by rw [hp.2]; norm_num
  rw [sourceM, TrialC.byteM_wcat_left hp.1 (decimal_word _).1 h]
  simpa using TrialC.byteM_cast (V := M) b!"RM:" (i := 0) (by decide)

private theorem lines_single {w : M} (hw : IsWord w)
    (h : ∀ i < wlen w, byteM w i ≠ (newline.toNat : M)) : linesP.eval ![w] = stackM [w] := by
  change (foldWordRP lineStep).eval ![w, pair 1 0 + 1] = _
  rw [TextModel.foldLine_no_newline hw isWord_one h, TrialC.wcat_one_right hw]
  rfl

private theorem stripCR_of_no_controls {w : M} (hw : IsWord w)
    (h : ∀ i < wlen w, 48 ≤ byteM w i) : LiteralProg.stripCRP.eval ![w] = w := by
  let readHead (p : M) := π₁ (p - 1)
  let cr := LiteralProg.crStepP
  have hHead : 𝚺ᴬ₁-Function₁ readHead := by unfold readHead; definability
  have hFold (n : M) (hn : n ≤ wlen w) :
      π₂ (foldSuffixM cr n w (pair 0 1)) = readHead (foldSuffixM lineStep n w (pair 1 0 + 1)) := by
    induction n using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp [readHead]
    case succ n ih =>
      have hn' := succ_le_iff_lt.mp hn
      obtain ⟨i, hi, hsub⟩ := TrialC.sub_one_sub_of_lt hn'
      have hil : i < wlen w := by rw [hi]; exact lt_add_of_pos_left _ (by simp)
      have h13 : byteM w i ≠ ((13 : ℕ) : M) := ne_of_gt (lt_of_lt_of_le (by norm_num) (h i hil))
      have h10 : byteM w i ≠ (newline.toNat : M) :=
        ne_of_gt (lt_of_lt_of_le (by norm_num [newline]) (h i hil))
      rw [foldSuffixM_succ, foldSuffixM_succ, hsub]
      simp only [cr, LiteralProg.crStepP, lineStep, InstProg.eval_ifEq, Fn.eval_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, h13, h10, ↓reduceIte, ReadProg.pushP,
        Fn.eval_add, Fn.eval_pr, Fn.eval_cat, InstProg.eval_c256, Fn.eval_fst, Fn.eval_snd,
        Fn.eval_sub, Fn.eval_one, pi₂_pair, readHead, add_tsub_cancel_right, pi₁_pair]
      exact congrArg (wcat (256 + byteM w i)) (ih hn'.le)
  change π₂ (foldSuffixM cr (wlen w) w (pair 0 1)) = _
  rw [hFold _ le_rfl]
  have hLine : foldSuffixM lineStep (wlen w) w (pair 1 0 + 1) = stackM [w] :=
    lines_single hw (fun i hi => ne_of_gt (lt_of_lt_of_le (by norm_num [newline]) (h i hi)))
  simp [hLine, readHead]

private theorem at_source_zero (program : List RMInstr) (k : M) {p : Bytes}
    (hPos : 0 < p.length) (hHead : ∀ j : p.length > 0, (p[0]'j).toNat ≠ 82) :
    atP.eval ![sourceM program k, 0, (wordnum p : M)] = 0 := by
  have hp := isWord_cast (V := M) p
  have hlen : 0 < wlen (wordnum p : M) := by rw [hp.2]; exact Nat.cast_pos.mpr hPos
  apply TextModel.atP_first_byte (sourceM_word program k) hp.1 hlen
  have hb := TrialC.byteM_cast (V := M) p (i := 0) hPos
  rw [Nat.cast_zero] at hb
  rw [source_first, hb]
  exact fun he => hHead hPos (Nat.cast_inj.mp (show ((p[0]'hPos).toNat : M) = (82 : ℕ) from he.symm))

private theorem source_lines (program : List RMInstr) (k : M) :
    linesP.eval ![sourceM program k] = stackM [sourceM program k] :=
  lines_single (sourceM_word program k) fun i hi =>
    ne_of_gt (lt_of_lt_of_le (by norm_num [newline]) (source_bytes program k i hi).1)

private theorem source_line_length (program : List RMInstr) (k : M) :
    TextProg.lenLP.eval ![linesP.eval ![sourceM program k]] = 1 := by
  rw [source_lines, lenLP_stackM]
  simp

private theorem canonical_parse_zero (program : List RMInstr) (k m : M) :
    ParseProg.parseTextP.eval ![m, sourceM program k] = 0 := by
  simp only [ParseProg.parseTextP, Fn.eval_ite, Fn.eval_mul, InstProg.eval_ltP, Fn.eval_num,
    Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, source_line_length,
    show ¬ (((2 : ℕ) : M) < 1) by norm_num, ite_false, mul_zero, ite_true, Fn.eval_zero]

private theorem raw_parse_zero (program : List RMInstr) (k m : M) :
    LiteralProg.parseRawP.eval ![m, sourceM program k] = 0 := by
  let w := sourceM program k
  have hw := sourceM_word program k
  have hLength : 0 < wlen w := by
    rw [show w = wcat (wordnum b!"RM:" : M) (TrialC.dec (programNumberM program k)) from rfl,
      TrialC.wlen_wcat (isWord_cast b!"RM:").1 (decimal_word _).1, (isWord_cast b!"RM:").2]
    exact lt_of_lt_of_le (by norm_num) le_self_add
  have hStripCR : LiteralProg.stripCRP.eval ![w] = w :=
    stripCR_of_no_controls hw fun i hi => (source_bytes program k i hi).1
  have hBlank : (TextProg.scanP TextProg.blankC).eval ![w, 0] = 0 := by
    have h := TextModel.scanP_run TextProg.blankC (pre := (1 : M)) (run := (1 : M))
      isWord_one isWord_one hw hLength
      (fun i hi => False.elim (by simpa only [TrialC.wlen_one, not_lt_zero] using hi))
      (by rw [show byteM w 0 = 82 from source_first program k]; simp [TextProg.blankC, InstProg.eval_ifEq])
    simpa only [TrialC.wlen_one, zero_add, TrialC.wcat_one_left hw] using h
  have hSlice : WireProg.sliceP.eval ![w, 0, wlen w] = w := by
    change WireProg.sliceM w 0 (wlen w) = w
    simpa using WireProg.sliceM_hasAt hw (TrialC.hasAt_self w)
  have hComment : LiteralProg.isRestP.eval ![w] = 0 := by
    simp only [LiteralProg.isRestP, Fn.eval_ite, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero,
      hLength.ne', ite_false, Fn.eval_call₃, Fn.eval_zero, InstProg.eval_wordC]
    exact at_source_zero program k (p := b!"#") (by decide) (by decide)
  have hHeader : LiteralProg.rawHeaderP.eval ![m, w] = 0 := by
    have ha := at_source_zero program k (p := b!"def") (by decide) (by decide)
    have hStrip : stripPrefixP.eval ![(wordnum b!"def" : M), w] = 0 := by
      simp [stripPrefixP, show atP.eval ![w, 0, (wordnum b!"def" : M)] = 0 from ha]
    simp only [LiteralProg.rawHeaderP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Fn.eval_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, InstProg.eval_wordC, hStrip, ite_true]
  let initial : M := pair 0 (pair (pair 0 0 + 1) 0) + 1
  have hNormLine : LiteralProg.normLineP.eval ![m, initial, w] = 0 := by
    have hPos : initial ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
    simp only [LiteralProg.normLineP, TextProg.dropWordP, Fn.eval_ite, Fn.eval_call₃,
      Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_zero, Fn.eval_one, Fn.eval_sub,
      Fn.eval_fst, Fn.eval_snd, Fn.eval_len, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hPos, ite_false,
      show initial - 1 = pair 0 (pair (pair 0 0 + 1) 0) by simp [initial], pi₁_pair]
    have hB : LiteralProg.blankEndP.eval ![w] = 0 := hBlank
    simp only [hB, hSlice, hComment, hHeader, ite_true]
  have hStep : LiteralProg.rowsStepP.eval ![pair m (pair (stackM [w]) initial)] = pair m (pair 0 0) := by
    have hn : pair w 0 + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
    simp [LiteralProg.rowsStepP, hn, hNormLine]
  have hRows : LiteralProg.normrowsRawP.eval ![m, w] = 0 := by
    have hLines : linesP.eval ![w] = stackM [w] := source_lines program k
    have hLen : TextProg.lenLP.eval ![stackM [w]] = 1 := by rw [lenLP_stackM]; simp
    have hIter : (LadderProg.iterateP LiteralProg.rowsStepP).eval
        ![(1 : M), pair m (pair (stackM [w]) initial)] = pair m (pair 0 0) := by
      change LadderProg.iterateM LiteralProg.rowsStepP 1 (pair m (pair (stackM [w]) initial)) = _
      rw [← show (0 : M) + 1 = 1 by simp, LadderProg.iterateM_succ, LadderProg.iterateM_zero]
      exact hStep
    simp only [LiteralProg.normrowsRawP, LiteralProg.rowStatePackP, ReadProg.pushP,
      Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_zero, Fn.eval_one, Fn.eval_pr,
      Fn.eval_add, Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, hStripCR, hLines, hLen]
    change (if TextProg.validtextP.eval ![w] = 0 then (0 : M) else
      LiteralProg.rowsFinishP.eval ![(LadderProg.iterateP LiteralProg.rowsStepP).eval
        ![1, pair m (pair (stackM [w]) initial)]]) = 0
    rw [hIter]
    simp [LiteralProg.rowsFinishP]
  simp only [LiteralProg.parseRawP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Fn.eval_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← show w = sourceM program k from rfl, hRows, ite_true]

private theorem ladder_parse_zero (program : List RMInstr) (k : M) :
    LadderProg.ladreadP.eval ![sourceM program k] = 0 := by
  simp only [LadderProg.ladreadP, InstProg.eval_ifEq, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero,
    source_line_length, show (1 : M) ≠ (9 : ℕ) by norm_num, ite_false, Fn.eval_zero]

/-- The initial interpreter transition enters the register machine with the two input codes. -/
theorem register_init (vf r : Formula) (gs : List Formula) (m : List Bytes)
    (program : List RMInstr) (k other : M) :
    let s := sourceM program k
    let ctx := returnDataM vf gs m (wordnum r.encode : M) s other
    RunProg.stepM .closed ctx (pair 0 0) = pair 4 (pair 0 (stackM [s, other])) := by
  let s := sourceM program k
  have hLadder : LadderProg.ladreadP.eval ![s] = 0 := ladder_parse_zero program k
  have hp : programNumberM program k + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hTree : LiteralProg.treeviewP.eval ![(MenuProg.wordsCode m : M), s] = 0 := by
    simp only [LiteralProg.treeviewP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, show s = sourceM program k from rfl, canonical_parse_zero,
      ite_true, raw_parse_zero]
  simp only [RunProg.stepM, returnDataM, StepProg.stepP, StepProg.initP, StepProg.initTreeP,
    InstProg.eval_ifEq, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_fst,
    Fn.eval_snd, Matrix.cons_val_zero, Matrix.cons_val_one, pi₁_pair, pi₂_pair, Nat.cast_zero,
    ite_true, hLadder, ← show s = sourceM program k from rfl, hTree,
    show RegisterProg.rmProgramP.eval ![s] = programNumberM program k + 1 from rmProgramP_sourceM program k,
    hp, ite_false, StepProg.rmC, ReadProg.pushP, Fn.eval_pr, Fn.eval_add, Fn.eval_one, Fn.eval_zero,
    Fn.eval_num, Nat.cast_ofNat, stackM_cons, stackM_nil]

end CDEBot.Arith.RegisterBenchmark
