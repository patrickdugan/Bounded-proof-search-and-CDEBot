import CDEBot.Arith.CanonicalModel
import CDEBot.Arith.LadderProg
import CDEBot.Arith.ParseModel
import Mathlib.Tactic.FinCases

/-!
# Parsing fixed opponent templates in a model (M22a)
-/

namespace CDEBot.Arith

open CDEBot.Abstract (lineBlock opponentBlocks)
open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC TextModel
open ParseProg (opCodeM optOpM)
open CanonProg (guardLineM guardBodyM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def modelLine (p : Bytes) (k : V) (o : Op Bytes Bytes) : V :=
  match o with
  | .guard j _ b => guardLineM p b j k
  | o => (wordnum (render p o) : V)

private theorem modelLine_word (p : Bytes) (k : V) (o : Op Bytes Bytes) :
    IsWord (modelLine p k o) := by
  cases o with
  | guard j _ b => exact isWord_wcat (isWord_cast (indent j)).1 (CanonProg.guardBodyM_word p b k)
  | leaf => exact (isWord_cast _).1
  | els => exact (isWord_cast _).1

private theorem modelLines_print (p : Bytes) (k : V) (os : List (Op Bytes Bytes)) :
    (templatePrintP (os.map (lineBlock p))).eval ![k] = printLinesM (os.map (modelLine p k)) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    let r := printLinesM (os.map (modelLine p k))
    have hr : IsWord r := printLinesM_word _ (by simp [modelLine_word])
    have hn := (isWord_cast (V := V) [newline]).1
    cases o with
    | leaf j a =>
      simp only [List.map_cons, lineBlock, templatePrintP, Fn.eval_cat, InstProg.eval_wordC,
        ih, printLinesM, modelLine]
      rw [← wcat_cast, wcat_assoc (isWord_cast _).1 hn hr]
    | els j =>
      simp only [List.map_cons, lineBlock, templatePrintP, Fn.eval_cat, InstProg.eval_wordC,
        ih, printLinesM, modelLine]
      rw [← wcat_cast, wcat_assoc (isWord_cast _).1 hn hr]
    | guard j d b =>
      let s := askMid p ++ (b ++ askSuffix)
      have hi := (isWord_cast (V := V) (indent j)).1
      have hp := (isWord_cast (V := V) askPrefix).1
      have hd := (decimal_word k).1
      have hs := (isWord_cast (V := V) s).1
      have hTail := isWord_wcat hn hr
      simp only [List.map_cons, lineBlock, templatePrintP, Fn.eval_cat, InstProg.eval_wordC,
        Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero, DecProg.decP_eval, ih,
        printLinesM, modelLine, guardLineM, guardBodyM]
      change wcat (wordnum (indent j ++ askPrefix) : V)
        (wcat (dec k) (wcat (wordnum (s ++ [newline]) : V) r)) = _
      rw [← wcat_cast (indent j) askPrefix, ← wcat_cast s [newline],
        wcat_assoc hs hn hr, wcat_assoc hi hp (isWord_wcat hd (isWord_wcat hs hTail)),
        wcat_assoc hi (isWord_wcat hp (isWord_wcat hd hs)) hTail,
        wcat_assoc hp (isWord_wcat hd hs) hTail, wcat_assoc hd hs hTail]

private theorem printable_byte (w : Bytes) (hw : Printable w) :
    ∀ i < wlen (wordnum w : V),
      32 ≤ byteM (wordnum w : V) i ∧ byteM (wordnum w : V) i ≤ 126 := by
  apply byte_property_cast (P := fun x : V => 32 ≤ x ∧ x ≤ 126)
  intro b hb
  exact_mod_cast hw b hb

private theorem modelLine_byte (p : Bytes) (k : V) (o : Op Bytes Bytes)
    (h : Printable (render p o)) :
    ∀ i < wlen (modelLine p k o),
      32 ≤ byteM (modelLine p k o) i ∧ byteM (modelLine p k o) i ≤ 126 := by
  cases o with
  | leaf => exact printable_byte _ h
  | els => exact printable_byte _ h
  | guard j d b =>
    let s := askMid p ++ (b ++ askSuffix)
    have hs : Printable s := by
      intro a ha
      simp only [s, List.mem_append] at ha
      exact h a (by simp only [render, renderBody, askBody, Op.level, List.mem_append]; tauto)
    change ∀ i < wlen (guardLineM p b j k), _
    unfold guardLineM guardBodyM
    apply byte_property_wcat (P := fun x : V => 32 ≤ x ∧ x ≤ 126)
      (isWord_cast _).1 (CanonProg.guardBodyM_word p b k)
      (printable_byte _ (printable_indent j))
    apply byte_property_wcat (P := fun x : V => 32 ≤ x ∧ x ≤ 126)
      (isWord_cast _).1 (isWord_wcat (decimal_word k).1 (isWord_cast _).1)
      (printable_byte _ (by decide : Printable askPrefix))
    apply byte_property_wcat (P := fun x : V => 32 ≤ x ∧ x ≤ 126)
      (decimal_word k).1 (isWord_cast _).1
    · intro i hi
      obtain ⟨hl, hu⟩ := decimal_byte k hi
      exact ⟨(by norm_num : (32 : V) ≤ 48).trans hl, hu.trans (by norm_num)⟩
    · exact printable_byte s hs

private theorem printLinesM_ascii (rows : List V)
    (hword : ∀ w ∈ rows, IsWord w)
    (hbyte : ∀ w ∈ rows, ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126) :
    ∀ i < wlen (printLinesM rows),
      0 < byteM (printLinesM rows) i ∧ byteM (printLinesM rows) i < 128 := by
  induction rows with
  | nil => simp [printLinesM, wlen_one]
  | cons w rows ih =>
    have hu := hword w (by simp)
    have hr (z : V) (hz : z ∈ rows) := hword z (List.mem_cons_of_mem _ hz)
    have hx := printLinesM_word rows hr
    have hn := (isWord_cast (V := V) [newline]).1
    change ∀ i < wlen (wcat w (wcat (wordnum [newline] : V) (printLinesM rows))), _
    apply byte_property_wcat (P := fun x : V => 0 < x ∧ x < 128) hu (isWord_wcat hn hx)
    · intro i hi
      obtain ⟨hlo, hhi⟩ := hbyte w (by simp) i hi
      exact ⟨lt_of_lt_of_le (by norm_num) hlo, lt_of_le_of_lt hhi (by norm_num)⟩
    · apply byte_property_wcat (P := fun x : V => 0 < x ∧ x < 128) hn hx
      · apply byte_property_cast (P := fun x : V => 0 < x ∧ x < 128) [newline]
        intro a ha
        have e : a = newline := List.mem_singleton.mp ha
        subst a
        norm_num [newline]
      · exact ih hr (fun z hz => hbyte z (List.mem_cons_of_mem _ hz))

private theorem classifyP_modelLine {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes}
    (h : LabelsIn m T) (k : V) {o : Op Bytes Bytes} (ho : o ∈ ops 1 T) :
    CanonProg.classifyP.eval ![(wordnum p : V), (MenuProg.wordsCode m : V), modelLine p k o] =
      optOpM (fun _ => k) (some o) := by
  have hc := classify_ops (p := p) h o ho
  have hn (w : Bytes) : CanonProg.classifyP.eval
      ![(wordnum p : V), (MenuProg.wordsCode m : V), (wordnum w : V)] =
        (CanonProg.optOp (classify p m w) : V) := by
    have e := InstProg.eval_cast (V := V) CanonProg.classifyP
      ![wordnum p, MenuProg.wordsCode m, wordnum w]
    have he : (fun i => ((![wordnum p, MenuProg.wordsCode m, wordnum w] i : ℕ) : V)) =
        ![(wordnum p : V), (MenuProg.wordsCode m : V), (wordnum w : V)] := by
      funext i
      fin_cases i <;> rfl
    rw [he, CanonProg.classifyP_nat] at e
    exact e.symm
  cases o with
  | leaf j a =>
    change CanonProg.classifyP.eval ![_, _, (wordnum (render p (.leaf j a)) : V)] = _
    rw [hn, hc]
    simp [CanonProg.optOp, CanonProg.opCode, optOpM, opCodeM, pair_model_cast]
  | els j =>
    change CanonProg.classifyP.eval ![_, _, (wordnum (render p (.els j)) : V)] = _
    rw [hn, hc]
    simp [CanonProg.optOp, CanonProg.opCode, optOpM, opCodeM, pair_model_cast]
  | guard j d b =>
    obtain ⟨-, hg⟩ := mem_ops ho
    have hb := h.2 b (hg j d b rfl)
    exact CanonProg.classifyP_guard p b m hb.2 hb.1 j k

private theorem opponent_lines {p a : Bytes} {m : List Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 a (.leaf a) T)) (k : V) :
    let os := ops 1 (Guest.Tree.node 0 a (.leaf a) T)
    let whole := (wordnum (header p) : V) :: os.map (modelLine p k)
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    TextProg.validtextP.eval ![t] = 1 ∧ TextProg.linesP.eval ![t] = stackM (whole ++ [1]) := by
  let root := Guest.Tree.node 0 a (.leaf a) T
  let os := ops 1 root
  let rows := os.map (modelLine p k)
  let whole := (wordnum (header p) : V) :: rows
  have he : (templatePrintP (opponentBlocks p a T)).eval ![k] = printLinesM whole := by
    simp only [opponentBlocks, templatePrintP, Fn.eval_cat, InstProg.eval_wordC, modelLines_print]
    change wcat (wordnum (header p ++ [newline]) : V) (printLinesM rows) =
      wcat (wordnum (header p) : V) (wcat (wordnum [newline] : V) (printLinesM rows))
    rw [← wcat_cast, wcat_assoc (isWord_cast _).1 (isWord_cast _).1
      (printLinesM_word rows (by simp [rows, modelLine_word]))]
  have hword : ∀ w ∈ whole, IsWord w := by
    intro w hw
    simp only [whole, rows, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | ⟨o, ho, rfl⟩
    · exact (isWord_cast _).1
    · exact modelLine_word p k o
  have hbyte : ∀ w ∈ whole, ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126 := by
    intro w hw
    simp only [whole, rows, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | ⟨o, ho, rfl⟩
    · exact printable_byte _ (printable_header h.ident)
    · exact modelLine_byte p k o (h.printable_lines _
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨o, ho, rfl⟩)))
  have hn : ∀ w ∈ whole, IsWord w ∧ ∀ i < wlen w, byteM w i ≠ (newline.toNat : V) := by
    intro w hw
    refine ⟨hword w hw, fun i hi e => ?_⟩
    have hlo := (hbyte w hw i hi).1
    rw [e] at hlo
    norm_num [newline] at hlo
  dsimp only
  rw [he]
  exact ⟨validtextP_ascii _ (printLinesM_ascii whole hword hbyte), linesP_printLinesM whole hn⟩

/-- The canonical parser recovers the root and fallback rows of a fixed opponent at every budget. -/
theorem parseTextP_opponent {p a : Bytes} {m : List Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 a (.leaf a) T)) (k : V) :
    let root := Guest.Tree.node 0 a (.leaf a) T
    ParseProg.parseTextP.eval ![(MenuProg.wordsCode m : V),
      (templatePrintP (opponentBlocks p a T)).eval ![k]] =
        pair (wordnum p : V) (stackM ((ops 1 root).map (opCodeM (fun _ => k)))) + 1 := by
  let root := Guest.Tree.node 0 a (.leaf a) T
  let os := ops 1 root
  let rows := os.map (modelLine p k)
  have hc : ParseProg.classRowsP.eval
      ![(wordnum p : V), (MenuProg.wordsCode m : V), stackM rows] =
        stackM (os.map fun o => optOpM (fun _ => k) (some o)) := by
    rw [ParseProg.classRowsP_stackM]
    change stackM ((os.map (modelLine p k)).map _) = _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro o ho
    exact classifyP_modelLine h.labels k ho
  obtain ⟨hv, hl⟩ := opponent_lines h k
  exact ParseProg.parseTextP_lines h k (by simp) hv hl hc

private theorem rowMenuP_guard (p a : Bytes) (k : V) :
    LadderProg.rowMenuP.eval ![guardLineM p a 1 k] = 0 := by
  let menu := b!"    menu = ("
  let before := indent 1 ++ askPrefix
  let lead := before.take menu.length
  let rest := before.drop menu.length
  let after := wcat (dec k) (wordnum (askMid p ++ (a ++ askSuffix)) : V)
  let line := guardLineM p a 1 k
  have hafter : IsWord after := isWord_wcat (decimal_word k).1 (isWord_cast _).1
  have hline : line = wcat (wordnum lead : V) (wcat (wordnum rest : V) after) := by
    change wcat (wordnum (indent 1) : V) (wcat (wordnum askPrefix : V) after) = _
    rw [← wcat_assoc (isWord_cast _).1 (isWord_cast _).1 hafter, wcat_cast]
    change wcat (wordnum before : V) after = _
    rw [← List.take_append_drop menu.length before, ← wcat_cast,
      wcat_assoc (isWord_cast _).1 (isWord_cast _).1 hafter]
  have hlen : wlen (wordnum menu : V) = wlen (wordnum lead : V) := by
    rw [(isWord_cast menu).2, (isWord_cast lead).2]
    exact_mod_cast (show menu.length = lead.length by decide)
  have hne : (wordnum menu : V) ≠ (wordnum lead : V) := by
    exact_mod_cast (show wordnum menu ≠ wordnum lead by decide)
  have hslice : WireProg.sliceM line 0 (wlen (wordnum menu : V)) = (wordnum lead : V) := by
    rw [hlen, hline]
    simpa only [zero_add] using WireProg.sliceM_hasAt (isWord_cast lead).1
      (hasAt_wcat_left (isWord_cast lead).1 (isWord_wcat (isWord_cast rest).1 hafter))
  have hat : TextProg.atP.eval ![line, (0 : V), (wordnum menu : V)] = 0 := by
    simp only [TextProg.atP, InstProg.eval_ifEq₂, Fn.eval_call₃, Fn.eval_add, Fn.eval_var,
      Fn.eval_len, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, zero_add]
    change (if WireProg.sliceM line 0 (wlen (wordnum menu : V)) = (wordnum menu : V)
      then 1 else 0) = 0
    rw [hslice, ite_eq_right hne.symm]
  have hp : TextProg.stripPrefixP.eval ![(wordnum menu : V), line] = 0 := by
    simp [TextProg.stripPrefixP, hat]
  have hzero : TextProg.stripPrefixP.eval ![(wordnum b!"    menu = (" : V), line] = 0 := hp
  simp [LadderProg.rowMenuP, InstProg.eval_wordC, hzero, ← show line = guardLineM p a 1 k by rfl]

/-- A fixed canonical opponent begins with a guard, which the ladder reader rejects as its
tuple row. -/
theorem ladreadP_opponent {p a : Bytes} {m : List Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 a (.leaf a) T)) (k : V) :
    LadderProg.ladreadP.eval ![(templatePrintP (opponentBlocks p a T)).eval ![k]] = 0 := by
  obtain ⟨-, hl⟩ := opponent_lines h k
  let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
  have hpush (x y tail : V) : SubstProg.nthM 1 (pair x (pair y tail + 1) + 1) = y := by
    simpa only [zero_add, SubstProg.nthM_push_zero] using
      SubstProg.nthM_push_succ x (pair y tail + 1) (0 : V)
  have hrow : SubstProg.nthP.eval ![(1 : V), TextProg.linesP.eval ![t]] = guardLineM p a 1 k := by
    change SubstProg.nthM 1 (TextProg.linesP.eval ![t]) = _
    rw [hl]
    simp only [ops, List.cons_append, List.map_cons, List.map_append, stackM_cons, modelLine, hpush]
  change LadderProg.ladreadP.eval ![t] = 0
  simp [LadderProg.ladreadP, LadderProg.ladRowsP, hrow, rowMenuP_guard]

end CDEBot.Arith
