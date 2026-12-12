import CDEBot.Arith.TemplateText

/-!
# The canonical guard fields in a model (M22a)

The byte position of a delimiter may be nonstandard. The decimal contains no comma, and the
fixed pieces preserve the identifier, action, and indentation.
-/

namespace CDEBot.Arith.CanonProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC
open TextModel
open TextProg (atP blankC dropWordP identP scanP stripPrefixP stripSuffixP)
open InstProg (eval_cast₁ eval_cast₂ eval_wordC)
open MenuProg (wordsCode)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem successor_ne_zero (x : V) : x + 1 ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le one_pos le_add_self)

/-- A guard body with the decimal budget instantiated in the model. -/
noncomputable def guardBodyM (p a : Bytes) (k : V) : V :=
  wcat (wordnum askPrefix : V) (wcat (dec k) (wordnum (askMid p ++ (a ++ askSuffix)) : V))

/-- A canonical guard line with the budget instantiated in the model. -/
noncomputable def guardLineM (p a : Bytes) (j : ℕ) (k : V) : V :=
  wcat (wordnum (indent j) : V) (guardBodyM p a k)

theorem guardBodyM_word (p a : Bytes) (k : V) : IsWord (guardBodyM p a k) :=
  isWord_wcat (isWord_cast _).1 (isWord_wcat (decimal_word k).1 (isWord_cast _).1)

private theorem askLabelP_model (a : Bytes) (ha : ident a = true) (k : V) :
    askLabelP.eval ![(wordnum (a ++ askSuffix) : V), k] = pair k (wordnum a : V) + 1 := by
  have hs : stripSuffixP.eval ![(wordnum askSuffix : V), (wordnum (a ++ askSuffix) : V)] =
      (wordnum a : V) + 1 := by
    rw [← eval_cast₂, TextProg.stripSuffixP_nat, stripSuffix_append]
    simp [WireProg.optB]
  have hi : identP.eval ![(wordnum a : V)] = 1 := by
    rw [← eval_cast₁, TextProg.identP_nat, ha]
    simp
  simp [askLabelP, eval_wordC, hs, hi]

private theorem askRestP_decimal (p a : Bytes) (ha : ident a = true) (k : V) :
    askRestP.eval ![wcat (dec k) (wordnum (askMid p ++ (a ++ askSuffix)) : V), (wordnum p : V)] =
      pair k (wordnum a : V) + 1 := by
  let d := dec k
  let tail := askMid p ++ (a ++ askSuffix)
  let r := wcat d (wordnum tail : V)
  have hd := (decimal_word k).1
  have ht : IsWord (wordnum tail : V) := (isWord_cast _).1
  have hpos : (0 : ℕ) < tail.length := by simp [tail, askMid]
  have hp : (0 : V) < wlen (wordnum tail : V) := by
    rw [(isWord_cast _).2]
    exact_mod_cast hpos
  have hb : byteM r (wlen d) = 44 := by
    rw [show wlen d = wlen d + 0 from (add_zero _).symm, byteM_wcat_right hd ht hp]
    simpa [tail, askMid] using byteM_cast (V := V) tail hpos
  have hsep : WireProg.sepP.eval ![r, (0 : V), 44] = wlen d := by
    apply WireProg.sepM_eq zero_le
    · rw [wlen_wcat hd ht]
      exact lt_add_of_pos_right _ hp
    · exact hb
    · intro i _ hi e
      rw [byteM_wcat_left hd ht hi] at e
      have hb := (decimal_byte k hi).1
      rw [e] at hb
      norm_num at hb
  have hs : WireProg.sliceP.eval ![r, (0 : V), wlen d] = d := by
    change WireProg.sliceM r 0 (wlen d) = d
    simpa using WireProg.sliceM_hasAt hd (hasAt_wcat_left hd ht)
  have hdrop : WireProg.sliceP.eval ![r, wlen d, wlen r] = (wordnum tail : V) :=
    dropWordP_join hd ht
  have hm : askMidP.eval ![(wordnum p : V)] = (wordnum (askMid p) : V) := by
    rw [← eval_cast₁, askMidP_nat]
  have hstrip : stripPrefixP.eval ![(wordnum (askMid p) : V), (wordnum tail : V)] =
      (wordnum (a ++ askSuffix) : V) + 1 := by
    rw [← eval_cast₂, TextProg.stripPrefixP_nat]
    simp [tail, WireProg.optB]
  have hdec : DecProg.canonP.eval ![d] = k + 1 := canonP_decimal k
  change askRestP.eval ![r, (wordnum p : V)] = _
  simp only [askRestP, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_ite, Fn.eval_var,
    Fn.eval_zero, Fn.eval_one, Fn.eval_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fn.eval_num, Nat.cast_ofNat, hsep, hs, hdec, hm, dropWordP, Fn.eval_len, hdrop,
    hstrip, successor_ne_zero, ↓reduceIte, add_tsub_cancel_right, askLabelP_model a ha]

/-- The canonical guard reader recovers the budget and label of the model guard. -/
theorem canonaskP_guard (p a : Bytes) (ha : ident a = true) (k : V) :
    canonaskP.eval ![guardBodyM p a k, (wordnum p : V)] = pair k (wordnum a : V) + 1 := by
  have hs := stripPrefixP_join (isWord_cast (V := V) askPrefix).1
    (isWord_wcat (decimal_word k).1 (isWord_cast (askMid p ++ (a ++ askSuffix))).1)
  simp only [canonaskP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Fn.eval_sub, Fn.eval_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_wordC, guardBodyM, hs,
    successor_ne_zero, ↓reduceIte, add_tsub_cancel_right, askRestP_decimal p a ha]

private theorem guardBodyM_head (p a : Bytes) (k : V) :
    0 < wlen (guardBodyM p a k) ∧ byteM (guardBodyM p a k) 0 = 105 := by
  have hp : (0 : V) < wlen (wordnum askPrefix : V) := by
    rw [(isWord_cast _).2]
    norm_num [askPrefix]
  have ht : IsWord (wcat (dec k) (wordnum (askMid p ++ (a ++ askSuffix)) : V)) :=
    isWord_wcat (decimal_word k).1 (isWord_cast _).1
  unfold guardBodyM
  refine ⟨?_, ?_⟩
  · rw [wlen_wcat (isWord_cast _).1 ht]
    exact lt_of_lt_of_le hp le_self_add
  · rw [byteM_wcat_left (isWord_cast _).1 ht hp]
    simpa [askPrefix] using byteM_cast (V := V) askPrefix (i := 0) (by decide)

private theorem classifyBodyP_guard (p a : Bytes) (m : List Bytes) (ha : ident a = true)
    (ham : a ∈ m) (j : ℕ) (k : V) :
    classifyBodyP.eval ![(wordnum p : V), (wordsCode m : V), pair (j : V) (guardBodyM p a k)] =
      pair 1 (pair (j : V) (pair k (wordnum a : V))) + 1 := by
  let t := wcat (dec k) (wordnum (askMid p ++ (a ++ askSuffix)) : V)
  have ht : IsWord t := isWord_wcat (decimal_word k).1 (isWord_cast _).1
  have he : guardBodyM p a k =
      wcat (wordnum b!"if proo" : V) (wcat (wordnum b!"f_search(" : V) t) := by
    unfold guardBodyM
    rw [← wcat_assoc (isWord_cast _).1 (isWord_cast _).1 ht, wcat_cast]
    rfl
  have htake : WireProg.sliceP.eval ![guardBodyM p a k, (0 : V), (7 : V)] =
      (wordnum b!"if proo" : V) := by
    rw [he]
    change WireProg.sliceM _ _ _ = _
    have hp := (isWord_cast (V := V) b!"if proo").1
    have hs := isWord_wcat (isWord_cast (V := V) b!"f_search(").1 ht
    have h := WireProg.sliceM_hasAt hp (hasAt_wcat_left hp hs)
    simpa [(isWord_cast (V := V) b!"if proo").2] using h
  have hret : atP.eval ![guardBodyM p a k, (0 : V), (wordnum b!"return " : V)] = 0 := by
    have hn : (wordnum b!"if proo" : V) ≠ (wordnum b!"return " : V) := by
      exact_mod_cast (show wordnum b!"if proo" ≠ wordnum b!"return " by decide)
    simp [TextProg.atP, (isWord_cast (V := V) b!"return ").2, htake, hn]
  have hne : guardBodyM p a k ≠ (wordnum b!"else:" : V) := by
    intro h
    have e := (guardBodyM_head p a k).2
    have hb : byteM (wordnum b!"else:" : V) 0 = 101 := by
      simpa using byteM_cast (V := V) b!"else:" (i := 0) (by decide)
    rw [h, hb] at e
    norm_num at e
  have hmem : MenuProg.memP.eval ![(wordnum a : V), (wordsCode m : V)] = 1 := by
    rw [← eval_cast₂, MenuProg.memP_words]
    simp [ham]
  simp [classifyBodyP, eval_wordC, hret, hne, canonaskP_guard p a ha, hmem]

/-- Classification preserves the indentation and recovers the budget of a printed guard line. -/
theorem classifyP_guard (p a : Bytes) (m : List Bytes) (ha : ident a = true)
    (ham : a ∈ m) (j : ℕ) (k : V) :
    classifyP.eval ![(wordnum p : V), (wordsCode m : V), guardLineM p a j k] =
      pair 1 (pair (j : V) (pair k (wordnum a : V))) + 1 := by
  let u := (wordnum (indent j) : V)
  let b := guardBodyM p a k
  have hu : IsWord u := (isWord_cast _).1
  have hb := guardBodyM_word p a k
  have hlen : wlen u = ((4 * j : ℕ) : V) := by rw [(isWord_cast (indent j)).2, length_indent]
  have hs : ∀ i < wlen u, blankC.eval ![byteM u i] ≠ 0 := by
    apply byte_property_cast (P := fun x : V => blankC.eval ![x] ≠ 0) (indent j)
    intro c hc
    have h : c = 32 := List.eq_of_mem_replicate hc
    subst h
    simp [blankC]
  have hn : blankC.eval ![byteM b 0] = 0 := by
    rw [(guardBodyM_head p a k).2]
    simp [blankC]
  have hscan : (scanP blankC).eval ![wcat u b, (0 : V)] = wlen u := by
    have e := scanP_run blankC (isWord_one (V := V)) hu hb (guardBodyM_head p a k).1 hs hn
    rwa [wcat_one_left (isWord_wcat hu hb), wlen_one, zero_add] at e
  have hdiv : wlen u / 4 = (j : V) := by
    rw [hlen]
    simp
  have hind : indentP.eval ![(j : V)] = u := by rw [← eval_cast₁, indentP_nat]
  have hslice : WireProg.sliceP.eval ![wcat u b, (0 : V), wlen u] = u := by
    change WireProg.sliceM (wcat u b) 0 (wlen u) = u
    simpa using WireProg.sliceM_hasAt hu (hasAt_wcat_left hu hb)
  have hdrop : WireProg.sliceP.eval ![wcat u b, wlen u, wlen (wcat u b)] = b :=
    dropWordP_join hu hb
  change classifyP.eval ![(wordnum p : V), (wordsCode m : V), wcat u b] = _
  simp only [classifyP, InstProg.eval_ifEq₂, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁,
    Fn.eval_zero, Fn.eval_var, Fn.eval_num, Nat.cast_ofNat, Fn.eval_div, Fn.eval_pr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hscan, hdiv, hind, hslice, ↓reduceIte, dropWordP, Fn.eval_len, hdrop]
  exact classifyBodyP_guard p a m ha ham j k

end CDEBot.Arith.CanonProg
