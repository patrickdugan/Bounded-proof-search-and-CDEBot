import CDEBot.Arith.LadderOpaque
import CDEBot.Arith.TextPrefixModel

/-!
# A successful canonical tree parse excludes the ladder reader (M22b)

The ladder reader requires a tuple assignment as its first body line. Even with model-length
text following the assignment prefix, the canonical tree classifier rejects that row.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC TextModel
open MenuProg (wordsCode)
open TextProg (atP blankC scanP stripPrefixP linesP lenLP)
open SubstProg (nthM nthP)
open CanonProg (classifyP classifyBodyP canonaskP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem classifyP_menu_prefix (p m tail : V) (ht : IsWord tail) :
    classifyP.eval ![p, m, wcat (wordnum b!"    menu = (" : V) tail] = 0 := by
  let s := (wordnum (indent 1) : V)
  let pref := b!"menu = ("
  let c := wcat (wordnum pref : V) tail
  have hs := (isWord_cast (V := V) (indent 1)).1
  have hp := (isWord_cast (V := V) pref).1
  have hc := isWord_wcat hp ht
  have hpos : (0 : V) < wlen (wordnum pref : V) := by
    rw [(isWord_cast pref).2]
    norm_num [pref]
  have hc₀ : (0 : V) < wlen c := by rw [wlen_wcat hp ht]; exact hpos.trans_le le_self_add
  have hbyte : byteM c 0 = 109 := by
    rw [byteM_wcat_left hp ht hpos]
    exact byteM_cast (V := V) pref (i := 0) (by decide)
  have hret : atP.eval ![c, (0 : V), (wordnum b!"return " : V)] = 0 := by
    apply atP_first_byte hc (isWord_cast _).1
    · rw [(isWord_cast b!"return ").2]; norm_num
    · have he : byteM (wordnum b!"return " : V) 0 = 114 :=
        byteM_cast (V := V) b!"return " (i := 0) (by decide)
      rw [hbyte, he]
      norm_num
  have hnoAsk : atP.eval ![c, (0 : V), (wordnum askPrefix : V)] = 0 := by
    apply atP_first_byte hc (isWord_cast _).1
    · rw [(isWord_cast askPrefix).2]; norm_num [askPrefix]
    · have he : byteM (wordnum askPrefix : V) 0 = 105 :=
        byteM_cast (V := V) askPrefix (i := 0) (by decide)
      rw [hbyte, he]
      norm_num [askPrefix]
  have hAsk : canonaskP.eval ![c, p] = 0 := by
    simp [canonaskP, stripPrefixP, hnoAsk, InstProg.eval_wordC]
  have hne : c ≠ (wordnum b!"else:" : V) := by
    intro h
    have he : byteM (wordnum b!"else:" : V) 0 = 101 :=
      byteM_cast (V := V) b!"else:" (i := 0) (by decide)
    rw [h, he] at hbyte
    norm_num at hbyte
  have hcls : classifyBodyP.eval ![p, m, pair (1 : V) c] = 0 := by
    simp [classifyBodyP, hret, hne, hAsk, InstProg.eval_wordC]
  have hsLen : wlen s = 4 := by rw [(isWord_cast (indent 1)).2, length_indent]; norm_num
  have hblanks : ∀ i < wlen s, blankC.eval ![byteM s i] ≠ 0 := by
    apply byte_property_cast (P := fun b : V => blankC.eval ![b] ≠ 0) (indent 1)
    intro b hb
    obtain rfl : b = 32 := List.eq_of_mem_replicate hb
    simp [blankC]
  have hnonblank : blankC.eval ![byteM c 0] = 0 := by simp [hbyte, blankC]
  have hscan : (scanP blankC).eval ![wcat s c, (0 : V)] = wlen s := by
    have e := scanP_run blankC (isWord_one (V := V)) hs hc hc₀ hblanks hnonblank
    simpa only [wcat_one_left (isWord_wcat hs hc), wlen_one, zero_add] using e
  have hslice : WireProg.sliceP.eval ![wcat s c, (0 : V), wlen s] = s := by
    change WireProg.sliceM (wcat s c) 0 (wlen s) = s
    simpa only [zero_add] using WireProg.sliceM_hasAt hs (hasAt_wcat_left hs hc)
  have hdrop : WireProg.sliceP.eval ![wcat s c, wlen s, wlen (wcat s c)] = c :=
    dropWordP_join hs hc
  have hind : CanonProg.indentP.eval ![(1 : V)] = s := by
    have he : CanonProg.indentP.eval ![((1 : ℕ) : V)] = s := by
      rw [← InstProg.eval_cast₁, CanonProg.indentP_nat]
    simpa only [Nat.cast_one] using he
  have hdiv : wlen s / 4 = 1 := by rw [hsLen]; simp
  have he : wcat (wordnum b!"    menu = (" : V) tail = wcat s c := by
    rw [← wcat_assoc hs hp ht, wcat_cast]
    rfl
  rw [he]
  simp only [classifyP, InstProg.eval_ifEq₂, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁,
    Fn.eval_zero, Fn.eval_var, Fn.eval_num, Nat.cast_ofNat, Fn.eval_div, Fn.eval_pr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hscan, hdiv, hind, hslice, ↓reduceIte, TextProg.dropWordP, Fn.eval_len,
    hdrop, hcls]

private theorem parseRowsP_failed_first (m head first : V) (rest : List V) (last : V)
    (hfirst : ∀ p : V, classifyP.eval ![p, m, first] = 0) :
    ParseProg.parseRowsP.eval ![m, stackM ((head :: first :: rest) ++ [last])] = 0 := by
  have hdrop := ParseProg.dropLastP_append (head :: first :: rest) last
  have hbody : SubstProg.dropP.eval ![(1 : V), stackM (head :: first :: rest)] =
      stackM (first :: rest) := by
    change SubstProg.dropM 1 (stackM (head :: first :: rest)) = _
    simp
  have hfin (p : V) :
      ParseProg.finishParseP.eval ![p, ParseProg.classRowsP.eval ![p, m, stackM (first :: rest)]] =
        0 := by
    apply finishParseP_first_none
    let get : Fn 2 := .call₃ classifyP (.fst (.var 1)) (.fst (.snd (.var 1)))
      (.call₂ nthP (.var 0) (.snd (.snd (.var 1))))
    let ls := stackM (first :: rest)
    have he : ParseProg.classRowsP.eval ![p, m, ls] =
        (MenuProg.tabulateP get).eval ![lenLP.eval ![ls], pair p (pair m ls)] := by
      simp [ParseProg.classRowsP, get]
    have hlen : (0 : V) < lenLP.eval ![ls] := by
      simp only [ls, lenLP_stackM, List.length_cons, Nat.cast_succ]
      exact lt_of_lt_of_le one_pos le_add_self
    rw [he, nthM_tabulateP _ hlen]
    simpa [get, ls, nthP_eval_eq_nthM] using hfirst p
  have hz : stackM (head :: first :: rest) ≠ 0 := by simp
  simp only [ParseProg.parseRowsP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃,
    Fn.eval_var, Fn.eval_sub, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    hdrop, hz, ↓reduceIte, hbody, hfin, ite_self]

/-- When the ladder reader accepts a word, its required tuple row excludes a canonical parse. -/
theorem parseTextP_of_ladreadP {m t : V} (hL : LadderProg.ladreadP.eval ![t] ≠ 0) :
    ParseProg.parseTextP.eval ![m, t] = 0 := by
  let ls := linesP.eval ![t]
  have hlen : lenLP.eval ![ls] = 9 := by
    by_contra hn
    apply hL
    simp [LadderProg.ladreadP, ← show ls = linesP.eval ![t] by rfl, hn]
  have hread : LadderProg.rowMenuP.eval ![nthM 1 ls] ≠ 0 := by
    intro he
    apply hL
    have e : nthP.eval ![(1 : V), ls] = nthM 1 ls := rfl
    simp [LadderProg.ladreadP, LadderProg.ladRowsP, ← show ls = linesP.eval ![t] by rfl, e, he]
  have hw : IsWord (nthM 1 ls) := nthM_linesP_word t (by
    change (1 : V) < lenLP.eval ![ls]
    rw [hlen]
    norm_num)
  have hstrip : stripPrefixP.eval ![(wordnum b!"    menu = (" : V), nthM 1 ls] ≠ 0 := by
    intro he
    exact hread (by simp [LadderProg.rowMenuP, InstProg.eval_wordC, he])
  obtain ⟨tail, ht, hp⟩ := stripPrefixP_prefix hw hstrip
  have hbad (p : V) : classifyP.eval ![p, m, nthM 1 ls] = 0 := by
    rw [hp]
    exact classifyP_menu_prefix p m tail ht
  obtain ⟨l, hcount, hls⟩ := exists_stackM_of_len 9 ls (by simpa using hlen)
  rcases l with _ | ⟨head, _ | ⟨first, _ | ⟨next, rest⟩⟩⟩
  all_goals try (simp at hcount; done)
  have hfirst : nthM 1 ls = first := by
    rw [hls, stackM_cons, stackM_cons]
    simpa only [zero_add, SubstProg.nthM_push_zero] using
      SubstProg.nthM_push_succ head (pair first (stackM (next :: rest)) + 1) (0 : V)
  let older := (next :: rest).dropLast
  let last := (next :: rest).getLast (by simp)
  have htail : next :: rest = older ++ [last] := (List.dropLast_append_getLast _).symm
  rw [htail, ← List.cons_append, ← List.cons_append] at hls
  rw [hfirst] at hbad
  have hr : ParseProg.parseRowsP.eval ![m, ls] = 0 := by
    rw [hls]
    exact parseRowsP_failed_first m head first older last hbad
  simp [ParseProg.parseTextP, ← show ls = linesP.eval ![t] by rfl, hr]

end CDEBot.Arith
