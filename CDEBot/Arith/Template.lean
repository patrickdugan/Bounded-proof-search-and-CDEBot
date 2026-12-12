import CDEBot.Arith.TemplateStatement

/-!
# Values of templates at a free budget (M22a)

Text blocks are interpreted by concatenation and decimal printing. Evaluation of the name
context through the concrete registry gives the same operations.
-/

namespace CDEBot.Arith

open CDEBot.Abstract (Block nameFrom tmpl ladderBlocks)
open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC
open InstProg (wordC eval_wordC eval_cast₁ eval_cast₂)

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A decimal print in a model is a nonempty word. -/
theorem decimal_word (k : V) : IsWord (dec k) ∧ 0 < wlen (dec k) := by
  have h := decPre_bounds k (ndig k)
  refine ⟨isWord_of h.1 h.2, ?_⟩
  rw [show wlen (dec k) = ndig k from wlen_of h.1 h.2]
  exact (ndig_spec k).1

/-- All bytes of a decimal print are ASCII digits, even at nonstandard positions. -/
theorem decimal_byte (k : V) {i : V} (hi : i < wlen (dec k)) :
    48 ≤ byteM (dec k) i ∧ byteM (dec k) i ≤ 57 := by
  obtain ⟨j, hj, hsub⟩ := sub_one_sub_of_lt hi
  have h := decPre_bounds k (ndig k)
  have hlen : wlen (dec k) = ndig k := wlen_of h.1 h.2
  have hlt : j < ndig k := by rw [← hlen, hj]; exact lt_add_of_pos_left _ (by simp)
  have e : byteM (dec k) i = rdig (dec k) j := by rw [byteM_eq, hsub]; rfl
  rw [e, dec, rdig_decPre k (ndig k) j hlt]
  exact ⟨le_self_add, calc
    48 + (k / pow10 j) % 10 ≤ 48 + 9 := by gcongr; exact mod_ten_le_nine _
    _ = 57 := by norm_num⟩

/-- The canonical-decimal reader recognizes the printed budget. -/
theorem canonP_decimal (k : V) : DecProg.canonP.eval ![dec k] = k + 1 := by
  simp [DecProg.canonP_eval, rdec_dec]

/-- The fixed template printer always yields a source word. -/
theorem templatePrintP_word (k : V) (bs : List Block) :
    IsWord ((templatePrintP bs).eval ![k]) := by
  induction bs with
  | nil => simpa [templatePrintP] using (isWord_one : IsWord (1 : V))
  | cons b rest ih =>
    cases b with
    | «lit» w =>
      simpa [templatePrintP, eval_wordC] using isWord_wcat (isWord_cast (V := V) w).1 ih
    | hole u v =>
      simpa [templatePrintP, eval_wordC, DecProg.decP_eval] using
        isWord_wcat (isWord_cast (V := V) u).1
          (isWord_wcat (decimal_word k).1 (isWord_wcat (isWord_cast v).1 ih))

/-- The model printer specializes in `ℕ` to the existing byte-level block printer. -/
theorem templatePrintP_nat (k : ℕ) (bs : List Block) :
    (templatePrintP bs).eval ![k] = wordnum (bs.flatMap (Block.inst k)) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [templatePrintP, Block.inst, ih, InstProg.eval_wordC_nat, DecProg.decP_nat,
      wcat_nat, InstProg.catCode_wordnum, List.append_assoc]

private theorem foldr_wordnum_wcat (ws : List Bytes) {z : V} (hz : IsWord z) :
    ws.foldr (fun w u => wcat (wordnum w : V) u) z = wcat (wordnum ws.flatten : V) z := by
  induction ws with
  | nil => simpa [wordnum] using (wcat_one_left hz).symm
  | cons w rest ih =>
    rw [List.foldr_cons, ih, ← wcat_assoc (isWord_cast w).1 (isWord_cast rest.flatten).1 hz,
      wcat_cast, List.flatten_cons]

/-- At any budget the existing ladder program fills its one decimal hole. -/
theorem ladderP_template (k : V) (m : List Bytes) :
    LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : V)] =
      (templatePrintP (ladderBlocks m)).eval ![k] := by
  let comma := if m.length = 1 then b!"," else []
  let pre := [unlines [b!"def L_k(opp_source):"], b!"    menu = (", quotedItems m, comma,
    unlines [b!")", b!"    possible = ret(opp_source, menu)", b!"    for a in menu[:-1]:",
      b!"        if a in possible:"], b!"            if search("]
  let post := unlines [b!", opp_source, joint('L_k', a)):", b!"                return a",
    b!"    return menu[-1]"]
  have hlen : TextProg.lenLP.eval ![(MenuProg.wordsCode m : V)] = (m.length : V) := by
    rw [← eval_cast₁]
    simp [MenuProg.wordsCode, TextProg.lenLP_nat]
  have hquote : LadderProg.quoteP.eval ![(MenuProg.wordsCode m : V)] =
      (wordnum (quotedItems m) : V) :=
    (eval_cast₁ _ _).symm.trans (congrArg (fun n : ℕ => (n : V)) (LadderProg.quoteP_nat m))
  have hcomma : (if (m.length : V) = 1 then (wordnum b!"," : V) else 1) =
      (wordnum comma : V) := by
    by_cases h : m.length = 1
    · simp [comma, h]
    · have h' : (m.length : V) ≠ 1 := by exact_mod_cast h
      simp [comma, h, h', wordnum]
  have he : LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : V)] =
      pre.foldr (fun w u => wcat (wordnum w : V) u) (wcat (dec k) (wordnum post : V)) := by
    simp only [LadderProg.ladderP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, eval_wordC, InstProg.eval_ifEq, hlen, hquote, Fn.eval_one,
      DecProg.decP_eval, Nat.cast_one, hcomma, pre, post, List.foldr_cons, List.foldr_nil]
  rw [he, foldr_wordnum_wcat pre (isWord_wcat (decimal_word k).1 (isWord_cast post).1)]
  have hcat : pre.flatten =
      unlines [b!"def L_k(opp_source):", menuRow m, b!"    possible = ret(opp_source, menu)",
        b!"    for a in menu[:-1]:", b!"        if a in possible:"] ++
          b!"            if search(" := by
    simp [pre, comma, menuRow, unlines, List.append_assoc]
  simp only [ladderBlocks, templatePrintP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_var,
    Matrix.cons_val_zero, Fn.eval_one, eval_wordC, DecProg.decP_eval, hcat]
  rw [wcat_one_right (isWord_cast _).1]
  rfl

end Model

section PA

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem tval_chunk (ρ : ℕ → V) (c : Bytes) :
    tval (provOps V gsC) ρ (chunk c) = (wordnum c : V) := by
  unfold chunk
  split
  · rename_i n hn
    simp only [tval, tval_num, provOps_gsC_dec]
    have e := (eval_cast₁ (V := V) DecProg.decP n).symm
    rw [DecProg.decP_eval, DecProg.decP_nat, decimal_of_readCanonical hn] at e
    exact e
  · exact tval_num _ _ _

private theorem tval_nameFrom (ρ : ℕ → V) (cs : List Bytes) (t : Term)
    (ht : IsWord (tval (provOps V gsC) ρ t)) :
    tval (provOps V gsC) ρ (nameFrom t cs) =
      wcat (tval (provOps V gsC) ρ t) (wordnum cs.flatten : V) := by
  induction cs generalizing t with
  | nil => simpa [nameFrom, wordnum] using (wcat_one_right ht).symm
  | cons c cs ih =>
    have e : tval (provOps V gsC) ρ (.cat t (chunk c)) =
        wcat (tval (provOps V gsC) ρ t) (wordnum c : V) := by
      simp only [tval, provOps_gsC_cat, tval_chunk]
    have hw : IsWord (tval (provOps V gsC) ρ (.cat t (chunk c))) := by
      rw [e]; exact isWord_wcat ht (isWord_cast c).1
    change tval (provOps V gsC) ρ (nameFrom (.cat t (chunk c)) cs) = _
    rw [ih _ hw, e, List.flatten_cons, ← wcat_cast,
      wcat_assoc ht (isWord_cast c).1 (isWord_cast _).1]

private theorem tval_tmpl (ρ : ℕ → V) (bs : List Block) (t : Term) (pend : Bytes)
    (ht : IsWord (tval (provOps V gsC) ρ (t.plug [.inl (.var 0)]))) :
    tval (provOps V gsC) ρ ((tmpl t pend bs).plug [.inl (.var 0)]) =
      wcat (tval (provOps V gsC) ρ (t.plug [.inl (.var 0)]))
        (wcat (wordnum pend : V) ((templatePrintP bs).eval ![ρ 0])) := by
  let o := provOps V gsC
  induction bs generalizing t pend with
  | nil =>
    rw [tmpl, Abstract.plug_nameFrom, tval_nameFrom ρ _ _ ht, flatten_runs]
    simp [templatePrintP, wcat_one_right (isWord_cast (V := V) pend).1]
  | cons b rest ih =>
    have hp := (isWord_cast (V := V) pend).1
    have hr := templatePrintP_word (ρ 0) rest
    cases b with
    | «lit» w =>
      rw [tmpl, ih _ _ ht]
      simp only [templatePrintP, Fn.eval_cat, eval_wordC, ← wcat_cast]
      rw [wcat_assoc hp (isWord_cast w).1 hr]
    | hole u v =>
      let t' := Term.cat (nameFrom t (runs (pend ++ u))) (.dec (.param 0))
      have he : tval o ρ (t'.plug [.inl (.var 0)]) =
          wcat (wcat (tval o ρ (t.plug [.inl (.var 0)])) (wordnum (pend ++ u) : V))
            (dec (ρ 0)) := by
        have hp : (Term.dec (.param 0)).plug [.inl (.var 0)] = .dec (.var 0) := rfl
        change tval o ρ (.cat ((nameFrom t (runs (pend ++ u))).plug [.inl (.var 0)])
          ((Term.dec (.param 0)).plug [.inl (.var 0)])) = _
        rw [hp, Abstract.plug_nameFrom]
        simp only [tval, o, provOps_gsC_cat, provOps_gsC_dec, tval_nameFrom ρ _ _ ht, flatten_runs]
      have hu := (isWord_cast (V := V) u).1
      have hv := (isWord_cast (V := V) v).1
      have hd := (decimal_word (ρ 0)).1
      have ht' : IsWord (tval o ρ (t'.plug [.inl (.var 0)])) := by
        rw [he]; exact isWord_wcat (isWord_wcat ht (isWord_cast _).1) hd
      change tval o ρ ((tmpl t' v rest).plug [.inl (.var 0)]) = _
      rw [ih _ _ ht', he]
      simp only [templatePrintP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero,
        DecProg.decP_eval, eval_wordC, ← wcat_cast]
      have hp' := isWord_wcat hp hu
      have hv' := isWord_wcat hv hr
      rw [wcat_assoc (isWord_wcat ht hp') hd hv',
        wcat_assoc ht hp' (isWord_wcat hd hv'), wcat_assoc hp hu (isWord_wcat hd hv')]

/-- The name of any fixed block template evaluates to its printed word. -/
theorem templateName_print (bs : List Block) (ρ : ℕ → V) :
    tval (provOps V gsC) ρ ((tmpl (Term.num 1) [] bs).plug [.inl (.var 0)]) =
      (templatePrintP bs).eval ![ρ 0] := by
  have he : tval (provOps V gsC) ρ ((Term.num 1).plug [.inl (.var 0)]) = 1 := by
    rw [Abstract.plug_num, tval_num, Nat.cast_one]
  have h := tval_tmpl ρ bs (Term.num 1) [] (by rw [he]; exact isWord_one)
  have hw := templatePrintP_word (ρ 0) bs
  simpa [he, wordnum, wcat_one_left hw] using h

/-- The ladder name reads its printed word when evaluated through the registry. -/
theorem ladderName_print (m : List Bytes) (ρ : ℕ → V) :
    tval (provOps V gsC) ρ (ladderName m) =
      (templatePrintP (ladderBlocks m)).eval ![ρ 0] :=
  templateName_print (ladderBlocks m) ρ

end PA

end CDEBot.Arith
