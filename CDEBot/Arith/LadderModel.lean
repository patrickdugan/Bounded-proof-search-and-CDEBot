import CDEBot.Abstract.Parse
import CDEBot.Arith.TemplateText

/-!
# Reading the installed ladder in a model (M22b)

The number of lines and the menu row are fixed. The decimal search bound can have model length.
The reader recovers it from the comma that follows the digits and reprints the original word.
-/

namespace CDEBot.Arith.LadderProg

open CDEBot.Abstract (ladderBlocks)
open CDEBot.Bytes CDEBot.Guest
open CDEBot.Guest.Canonical (Printable)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC TextModel
open TextProg (linesP lenLP)
open InstProg (eval_cast₁ eval_wordC)
open MenuProg (wordsCode)
open SubstProg (nthM nthP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem eval_cast₃ (f : Fn 3) (a b c : ℕ) :
    f.eval ![(a : V), (b : V), (c : V)] = (f.eval ![a, b, c] : ℕ) := by
  have e := InstProg.eval_cast (V := V) f ![a, b, c]
  have h : (fun i => ((![a, b, c] i : ℕ) : V)) = ![(a : V), (b : V), (c : V)] := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => l.elim0) k) j) i
  rw [h] at e
  exact e.symm

private def ladderBefore (m : List Bytes) : List Bytes :=
  [b!"def L_k(opp_source):", menuRow m, b!"    possible = ret(opp_source, menu)",
    b!"    for a in menu[:-1]:", b!"        if a in possible:"]

private def ladderAfter : List Bytes := [b!"                return a", b!"    return menu[-1]"]

private def searchPrefix : Bytes := b!"            if search("

private def searchSuffix : Bytes := b!", opp_source, joint('L_k', a)):"

/-- The ladder search line with the decimal budget instantiated in the model. -/
noncomputable def searchLineM (k : V) : V :=
  wcat (wordnum searchPrefix : V) (wcat (dec k) (wordnum searchSuffix : V))

theorem searchLineM_word (k : V) : IsWord (searchLineM k) :=
  isWord_wcat (isWord_cast _).1 (isWord_wcat (decimal_word k).1 (isWord_cast _).1)

/-- The eight printed lines in order, before the final newline. -/
noncomputable def ladderLinesM (k : V) (m : List Bytes) : List V :=
  (ladderBefore m).map (fun w => (wordnum w : V)) ++
    searchLineM k :: ladderAfter.map (fun w => (wordnum w : V))

private theorem printLinesM_literal (ws : List Bytes) :
    printLinesM (ws.map (fun w => (wordnum w : V))) = (wordnum (unlines ws) : V) := by
  induction ws with
  | nil => simp [printLinesM, wordnum, unlines]
  | cons w ws ih => simp [printLinesM, ih, wcat_cast, unlines]

private theorem printLinesM_literal_append (ws : List Bytes) (vs : List V)
    (hv : IsWord (printLinesM vs)) :
    printLinesM (ws.map (fun w => (wordnum w : V)) ++ vs) =
      wcat (wordnum (unlines ws) : V) (printLinesM vs) := by
  induction ws with
  | nil => simp [unlines, wordnum, wcat_one_left hv]
  | cons w ws ih =>
    let tail := (wordnum (unlines ws) : V)
    have ht : IsWord tail := (isWord_cast _).1
    have hn := (isWord_cast (V := V) [newline]).1
    have hw := (isWord_cast (V := V) w).1
    simp only [List.map_cons, List.cons_append, printLinesM, ih]
    rw [← wcat_assoc hn ht hv, ← wcat_assoc hw (isWord_wcat hn ht) hv, wcat_cast, wcat_cast]
    simp [unlines, List.append_assoc]

/-- Assembling the model lines is the existing ladder printer. -/
theorem ladderP_printLinesM (k : V) (m : List Bytes) :
    ladderP.eval ![k, (wordsCode m : V)] = printLinesM (ladderLinesM k m) := by
  have hu := (isWord_cast (V := V) (unlines (ladderBefore m))).1
  have hp := (isWord_cast (V := V) searchPrefix).1
  have hs := (isWord_cast (V := V) searchSuffix).1
  have ht := (isWord_cast (V := V) (newline :: unlines ladderAfter)).1
  have hk := (decimal_word k).1
  have hrows : IsWord (printLinesM (searchLineM k ::
      ladderAfter.map (fun w => (wordnum w : V)))) := by
    apply printLinesM_word
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact searchLineM_word k
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hw
      exact (isWord_cast a).1
  rw [ladderP_template, ladderLinesM, printLinesM_literal_append _ _ hrows]
  simp only [printLinesM, printLinesM_literal, wcat_cast, List.singleton_append, searchLineM]
  simp only [ladderBlocks, templatePrintP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_var,
    Matrix.cons_val_zero, Fn.eval_one, eval_wordC, DecProg.decP_eval]
  change wcat (wordnum (unlines (ladderBefore m) ++ searchPrefix) : V)
    (wcat (dec k) (wcat (wordnum (searchSuffix ++ newline :: unlines ladderAfter) : V) 1)) = _
  rw [wcat_one_right (isWord_cast _).1, ← wcat_cast searchSuffix,
    ← wcat_cast (unlines (ladderBefore m)), wcat_assoc hu hp (isWord_wcat hk (isWord_wcat hs ht)),
    wcat_assoc hp (isWord_wcat hk hs) ht, wcat_assoc hk hs ht]

private theorem searchLineM_byte (k : V) {i : V} (hi : i < wlen (searchLineM k)) :
    32 ≤ byteM (searchLineM k) i ∧ byteM (searchLineM k) i ≤ 126 := by
  revert i
  unfold searchLineM
  apply byte_property_wcat (P := fun b : V => 32 ≤ b ∧ b ≤ 126)
    (isWord_cast _).1 (isWord_wcat (decimal_word k).1 (isWord_cast _).1)
  · apply byte_property_cast (P := fun b : V => 32 ≤ b ∧ b ≤ 126) searchPrefix
    have h : Printable searchPrefix := by decide
    intro b hb
    exact_mod_cast h b hb
  · apply byte_property_wcat (P := fun b : V => 32 ≤ b ∧ b ≤ 126)
      (decimal_word k).1 (isWord_cast _).1
    · intro i hi
      obtain ⟨hl, hu⟩ := decimal_byte k hi
      exact ⟨(by norm_num : (32 : V) ≤ 48).trans hl, hu.trans (by norm_num)⟩
    · apply byte_property_cast (P := fun b : V => 32 ≤ b ∧ b ≤ 126) searchSuffix
      have h : Printable searchSuffix := by decide
      intro b hb
      exact_mod_cast h b hb

theorem ladderLinesM_printable {m : List Bytes} (hm : Installed.menugood m = true) (k : V) :
    ∀ w ∈ ladderLinesM k m, IsWord w ∧
      ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126 := by
  have hid := fun a ha => Installed.ident_of_menugood hm (a := a) ha
  have hlit (w : Bytes) (hw : w ∈ ladderBefore m ∨ w ∈ ladderAfter) :
      IsWord (wordnum w : V) ∧ ∀ i < wlen (wordnum w : V),
        32 ≤ byteM (wordnum w : V) i ∧ byteM (wordnum w : V) i ≤ 126 := by
    have hl : w ∈ ladderLines 0 m := by
      simp only [ladderBefore, ladderAfter, ladderLines, List.mem_cons, List.not_mem_nil,
        or_false] at hw ⊢
      tauto
    refine ⟨(isWord_cast _).1,
      byte_property_cast w (P := fun b : V => 32 ≤ b ∧ b ≤ 126) ?_⟩
    intro b hb
    exact_mod_cast CDEBot.Abstract.printable_ladderLines hid 0 w hl b hb
  intro w hw
  simp only [ladderLinesM, List.mem_append, List.mem_cons, List.mem_map] at hw
  rcases hw with ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
  · exact hlit a (Or.inl ha)
  · exact ⟨searchLineM_word k, fun _ hi => searchLineM_byte k hi⟩
  · exact hlit a (Or.inr ha)

theorem linesP_ladder {m : List Bytes} (hm : Installed.menugood m = true) (k : V) :
    linesP.eval ![ladderP.eval ![k, (wordsCode m : V)]] = stackM (ladderLinesM k m ++ [1]) := by
  rw [ladderP_printLinesM]
  apply linesP_printLinesM
  intro w hw
  obtain ⟨hword, hbyte⟩ := ladderLinesM_printable hm k w hw
  refine ⟨hword, fun i hi e => ?_⟩
  have h := (hbyte i hi).1
  rw [e] at h
  norm_num [newline] at h

theorem ladderP_noCR {m : List Bytes} (hm : Installed.menugood m = true) (k : V) :
    ∀ i < wlen (ladderP.eval ![k, (wordsCode m : V)]),
      byteM (ladderP.eval ![k, (wordsCode m : V)]) i ≠ 13 := by
  rw [ladderP_printLinesM]
  apply byte_property_printLinesM (P := fun b : V => b ≠ 13)
  · intro w hw
    obtain ⟨hword, hbyte⟩ := ladderLinesM_printable hm k w hw
    refine ⟨hword, fun i hi e => ?_⟩
    have h := (hbyte i hi).1
    rw [e] at h
    norm_num at h
  · norm_num [newline]

private theorem rowBudgetP_search (k : V) : rowBudgetP.eval ![searchLineM k] = k + 1 := by
  let t := wcat (dec k) (wordnum searchSuffix : V)
  have hd := (decimal_word k).1
  have hs := (isWord_cast (V := V) searchSuffix).1
  have ht := isWord_wcat hd hs
  have hp : 0 < wlen (wordnum searchSuffix : V) := by
    rw [(isWord_cast _).2]
    norm_num [searchSuffix]
  have hb : byteM t (wlen (dec k)) = 44 := by
    rw [show wlen (dec k) = wlen (dec k) + 0 from (add_zero _).symm]
    rw [show t = wcat (dec k) (wordnum searchSuffix : V) from rfl,
      byteM_wcat_right hd hs hp]
    simpa [searchSuffix] using byteM_cast (V := V) searchSuffix (i := 0) (by decide)
  have hsep : WireProg.sepP.eval ![t, (0 : V), 44] = wlen (dec k) := by
    apply WireProg.sepM_eq zero_le
    · rw [show t = wcat (dec k) (wordnum searchSuffix : V) from rfl, wlen_wcat hd hs]
      exact lt_add_of_pos_right _ hp
    · exact hb
    · intro i _ hi e
      change byteM (wcat (dec k) (wordnum searchSuffix : V)) i = 44 at e
      rw [byteM_wcat_left hd hs hi] at e
      have h := (decimal_byte k hi).1
      rw [e] at h
      norm_num at h
  have hslice : WireProg.sliceP.eval ![t, (0 : V), wlen (dec k)] = dec k := by
    change WireProg.sliceM t 0 (wlen (dec k)) = dec k
    simpa using WireProg.sliceM_hasAt hd (hasAt_wcat_left hd hs)
  have hstrip : TextProg.stripPrefixP.eval
      ![(wordnum searchPrefix : V), searchLineM k] = t + 1 :=
    stripPrefixP_join (isWord_cast _).1 ht
  have he : t + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  change TextProg.stripPrefixP.eval
    ![(wordnum b!"            if search(" : V), searchLineM k] = _ at hstrip
  simp only [rowBudgetP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃,
    Fn.eval_sub,
    Fn.eval_zero, Fn.eval_one, Fn.eval_var, Fn.eval_num, Matrix.cons_val_zero, Nat.cast_ofNat,
    eval_wordC]
  simp only [hstrip, he, ↓reduceIte, add_tsub_cancel_right, hsep, hslice, DecProg.rdecP_eval,
    rdec_dec]

/-- The installed ladder reader returns the same budget and menu at every model value. -/
theorem ladreadP_ladder {m : List Bytes} (hm : Installed.menugood m = true) (k : V) :
    ladreadP.eval ![ladderP.eval ![k, (wordsCode m : V)]] = pair k (wordsCode m : V) + 1 := by
  let s := ladderP.eval ![k, (wordsCode m : V)]
  let ls := ladderLinesM k m ++ [1]
  have hlen : lenLP.eval ![stackM ls] = (9 : V) := by
    rw [lenLP_stackM]
    rfl
  have hmRow : nthP.eval ![(1 : V), stackM ls] = (wordnum (menuRow m) : V) := by
    change nthM 1 (stackM ls) = _
    rw [← Nat.cast_one, nthM_stackM]
    rfl
  have hsRow : nthP.eval ![(5 : V), stackM ls] = searchLineM k := by
    change nthM 5 (stackM ls) = _
    rw [← Nat.cast_ofNat, nthM_stackM]
    rfl
  have hmenu : rowMenuP.eval ![(wordnum (menuRow m) : V)] = (wordsCode m : V) + 1 := by
    rw [← eval_cast₁, rowMenuP_menuRow hm, Nat.cast_add, Nat.cast_one]
  have hgood : MenuProg.menugoodP.eval ![(wordsCode m : V)] = 1 := by
    rw [← eval_cast₁, MenuProg.menugoodP_nat, hm]
    simp
  change ladreadP.eval ![s] = _
  have hlines : linesP.eval ![s] = stackM ls := linesP_ladder hm k
  simp [ladreadP, hlines, hlen, hmRow, hsRow, ladRowsP, hmenu, hgood,
    rowBudgetP_search, s]

end CDEBot.Arith.LadderProg
