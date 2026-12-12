import CDEBot.Arith.TemplatePA
import CDEBot.Arith.TemplateText
import Mathlib.Data.List.TakeWhile

/-!
# Naming across a run boundary (M22a)

The naming step reads a model-length decimal run as one chunk. Fixed neighboring runs use the
same boundary calculation.
-/

namespace CDEBot.Arith.NameProg

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open TextModel
open TextProg (digitC scanP dropWordP)
open InstProg (numcodeM wordC eval_wordC eval_cast₁)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem scanP_boundary (cls : Fn 1) {a b : V} (ha : IsWord a) (hb : IsWord b)
    (h : ∀ i < wlen a, cls.eval ![byteM a i] ≠ 0)
    (hstop : 0 < wlen b → cls.eval ![byteM b 0] = 0) :
    (scanP cls).eval ![wcat a b, 0] = wlen a := by
  by_cases hl : 0 < wlen b
  · have e := scanP_run cls (isWord_one (V := V)) ha hb hl h (hstop hl)
    rwa [wcat_one_left (isWord_wcat ha hb), wlen_one, zero_add] at e
  · have he := word_eq_one_of_wlen_zero hb (le_antisymm (le_of_not_gt hl) _root_.zero_le)
    rw [he, wcat_one_right ha]
    exact scanP_all cls ha h

/-- A full passing run updates the syntax, leaving the suffix after its first class change. -/
theorem nameStepP_boundary (d : Bool) {a b t : V} (ha : IsWord a) (hb : IsWord b)
    (hne : 0 < wlen a)
    (h : ∀ i < wlen a, digitC.eval ![byteM a i] = if d then 1 else 0)
    (hstop : 0 < wlen b → digitC.eval ![byteM b 0] = if d then 0 else 1) :
    nameStepP.eval ![pair (wcat a b) t] =
      pair b (wcat (wordnum [53] : V) (wcat t (nameChunkP.eval ![a]))) := by
  have hf : digitC.eval ![byteM (wcat a b) 0] = if d then 1 else 0 := by
    rw [byteM_wcat_left ha hb hne]
    exact h 0 hne
  let body := wcat a b
  have hs : (scanP (if d then digitC else nondigitC)).eval ![body, (0 : V)] = wlen a := by
    apply scanP_boundary _ ha hb
    · intro i hi
      cases d <;> simp [nondigitC, h i hi]
    · intro hlen
      cases d <;> simp [nondigitC, hstop hlen]
  have hp : WireProg.sliceP.eval ![body, (0 : V), wlen a] = a := by
    change WireProg.sliceM body 0 (wlen a) = a
    simpa using WireProg.sliceM_hasAt ha (hasAt_wcat_left ha hb)
  have hd : WireProg.sliceP.eval ![body, wlen a, wlen body] = b := dropWordP_join ha hb
  have hlead : leadRunP.eval ![body] = pair a b := by
    have e : digitC.eval ![InstProg.byteP.eval ![body, 0]] = if d then 1 else 0 := hf
    cases d <;> simp at hs e <;> simp [leadRunP, WireProg.byteAt, dropWordP, e, hs, hp, hd]
  have hlen : wlen body ≠ 0 := by
    rw [show body = wcat a b from rfl, wlen_wcat ha hb]
    exact ne_of_gt (lt_of_lt_of_le hne le_self_add)
  change nameStepP.eval ![pair body t] = _
  simp [nameStepP, eval_wordC, hlen, hlead]

/-- The naming chunk of a model decimal is the decimal constructor applied to its numeral. -/
theorem nameChunkP_decimal (k : V) :
    nameChunkP.eval ![dec k] = wcat (wordnum [54] : V) (numcodeM k) := by
  have hn : k + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [nameChunkP, eval_wordC, canonP_decimal, hn, numcodeM]

/-- With a free budget, all bytes in the decimal field pass the digit test. -/
theorem digitC_decimal (k : V) {i : V} (hi : i < wlen (dec k)) :
    digitC.eval ![byteM (dec k) i] = 1 := by
  obtain ⟨hl, hu⟩ := decimal_byte k hi
  simp [digitC, TextProg.rangeP, lt_succ_iff_le, hl, hu]

private theorem digitC_cast (b : UInt8) :
    digitC.eval ![(b.toNat : V)] = if isDigit b then 1 else 0 := by
  rw [← eval_cast₁, TextProg.digitC_nat]
  cases isDigit b <;> simp [InstProg.b2n]

private noncomputable def appendChunks (t : V) (cs : List Bytes) : V :=
  cs.foldl (fun u c => wcat (wordnum [53] : V) (wcat u (wordnum (chunk c).encode : V))) t

private theorem appendChunks_eval (k : V) (f : Fn 1) (cs : List Bytes) :
    (cs.foldl (fun f c => Fn.cat (wordC [53]) (.cat f (wordC (chunk c).encode))) f).eval ![k] =
      appendChunks (f.eval ![k]) cs := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    simp [appendChunks, eval_wordC]

private noncomputable def nameStep (x : V) : V := nameStepP.eval ![x]

private theorem iterate_nameStep (n : ℕ) (x : V) :
    (LadderProg.iterateP nameStepP).eval ![(n : V), x] = (nameStep^[n]) x := by
  induction n with
  | zero => simp [LadderProg.iterateP]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.cast_succ]
    simp [LadderProg.iterateP, nameStep]

private def HasBoundary (w : Bytes) (z : V) : Prop :=
  ∀ b, w.getLast? = some b → 0 < wlen z →
    digitC.eval ![byteM z 0] = if isDigit b then 0 else 1

private theorem first_byte_append (b : UInt8) (bs : Bytes) {z : V} (hz : IsWord z) :
    byteM (wcat (wordnum (b :: bs) : V) z) 0 = (b.toNat : V) := by
  have h := (isWord_cast (V := V) (b :: bs)).2
  have hp : 0 < wlen (wordnum (b :: bs) : V) := by simp [h]
  rw [byteM_wcat_left (isWord_cast _).1 hz hp]
  have e := byteM_cast (V := V) (b :: bs) (i := 0) (by simp)
  change byteM (wordnum (b :: bs) : V) ((0 : ℕ) : V) = (b.toNat : V) at e
  simpa only [Nat.cast_zero] using e

private theorem nameStep_literal (w : Bytes) (z t : V) (hz : IsWord z)
    (hb : HasBoundary w z) :
    (nameStep^[(runs w).length]) (pair (wcat (wordnum w : V) z) t) =
      pair z (appendChunks t (runs w)) := by
  match w with
  | [] => simp [Abstract.runs_nil, appendChunks, wordnum, wcat_one_left hz]
  | c :: cs =>
    let test : UInt8 → Bool := fun b => isDigit b == isDigit c
    let a := (c :: cs).takeWhile test
    let b := (c :: cs).drop a.length
    let tail := wcat (wordnum b : V) z
    have ha : a ≠ [] := by simp [a, test]
    have ha' : 0 < wlen (wordnum a : V) := by
      rw [(isWord_cast _).2]
      exact_mod_cast (List.length_pos_iff.mpr ha)
    have hsplit : a ++ b = c :: cs := by
      simpa only [a, b, take_length_takeWhile] using List.take_append_drop a.length (c :: cs)
    have hdrop : b = (c :: cs).dropWhile test := by
      calc b = (c :: cs).drop a.length := rfl
        _ = (a ++ (c :: cs).dropWhile test).drop a.length :=
          congrArg (List.drop a.length) (List.takeWhile_append_dropWhile (p := test)).symm
        _ = _ := List.drop_left
    have hc : ∀ x ∈ a, isDigit x = isDigit c := by
      intro x hx
      simpa [test] using Abstract.pred_of_mem_takeWhile hx
    have ht : IsWord tail := isWord_wcat (isWord_cast _).1 hz
    have hg : ∀ i < wlen (wordnum a : V), digitC.eval ![byteM (wordnum a : V) i] =
        if isDigit c then 1 else 0 := by
      apply byte_property_cast (P := fun x : V =>
        digitC.eval ![x] = if isDigit c then 1 else 0) a
      intro x hx
      rw [digitC_cast, hc x hx]
    have hs : 0 < wlen tail → digitC.eval ![byteM tail 0] = if isDigit c then 0 else 1 := by
      cases hb' : b with
      | nil =>
        let x := a.getLast ha
        have hlast : (c :: cs).getLast? = some x := by
          rw [← hsplit, hb', List.append_nil, List.getLast?_eq_some_getLast]
        have htail : tail = z := by simp [tail, hb', wordnum, wcat_one_left hz]
        rw [htail, ← hc x (List.getLast_mem ha)]
        exact hb x hlast
      | cons x xs =>
        have hn : ¬ test x := by
          have e := List.dropWhile_get_zero_not test (c :: cs) (by rw [← hdrop, hb']; simp)
          simpa only [← hdrop, hb', List.get_eq_getElem, List.getElem_cons_zero] using e
        have hneq : isDigit x ≠ isDigit c := by simpa [test] using hn
        have ht' : byteM tail 0 = (x.toNat : V) := by
          change byteM (wcat (wordnum b : V) z) 0 = _
          rw [hb', first_byte_append x xs hz]
        intro _
        rw [ht', digitC_cast]
        cases hx : isDigit x <;> cases hc' : isDigit c <;> simp_all
    have hbnd : HasBoundary b z := by
      intro x hx hl
      apply hb x _ hl
      rw [← hsplit, List.getLast?_append, hx]
      rfl
    have he : wcat (wordnum (c :: cs) : V) z = wcat (wordnum a : V) tail := by
      rw [← hsplit, ← wcat_cast, wcat_assoc (isWord_cast _).1 (isWord_cast _).1 hz]
    have hstep := nameStepP_boundary (isDigit c) (isWord_cast (V := V) a).1 ht ha' hg hs (t := t)
    rw [Abstract.runs_eq (s := c :: cs) (e := c) rfl]
    change (nameStep^[(a :: runs b).length]) (pair (wcat (wordnum (c :: cs) : V) z) t) = _
    rw [List.length_cons, Function.iterate_succ_apply, he, nameStep, hstep]
    have hchunk : nameChunkP.eval ![(wordnum a : V)] = (wordnum (chunk a).encode : V) := by
      rw [← eval_cast₁, nameChunkP_nat]
    rw [hchunk]
    exact nameStep_literal b z _ hz hbnd
termination_by w.length
decreasing_by
  simp_wf

open CDEBot.Abstract (Block)

private theorem nameStep_template (k : V) (bs : List Block) (pend : Bytes) (f : Fn 1)
    (hbs : ∀ b ∈ bs, b.Ok) :
    ∃ n : ℕ,
      (nameStep^[n]) (pair (wcat (wordnum pend : V) ((templatePrintP bs).eval ![k]))
        (f.eval ![k])) =
        pair 1 ((templateInstanceFromP f pend bs).eval ![k]) := by
  induction bs generalizing pend f with
  | nil =>
    refine ⟨(runs pend).length, ?_⟩
    have he := nameStep_literal pend (1 : V) (f.eval ![k]) isWord_one
      (by intro _ _ h; simp [wlen_one] at h)
    simpa only [templatePrintP, Fn.eval_one, templateInstanceFromP, appendChunks_eval] using he
  | cons b bs ih =>
    have hRest (x : Block) (hx : x ∈ bs) := hbs x (List.mem_cons_of_mem _ hx)
    have hWord := templatePrintP_word k bs
    have hPend := (isWord_cast (V := V) pend).1
    cases b with
    | «lit» w =>
      obtain ⟨n, hn⟩ := ih (pend ++ w) f hRest
      refine ⟨n, ?_⟩
      simpa only [templatePrintP, Fn.eval_cat, eval_wordC, templateInstanceFromP, ← wcat_cast,
        wcat_assoc hPend (isWord_cast w).1 hWord] using hn
    | hole u v =>
      obtain ⟨⟨u', c, hu, hc⟩, ⟨d, v', hv, hd⟩⟩ :=
        hbs (.hole u v) (by simp)
      let rest := wcat (wordnum v : V) ((templatePrintP bs).eval ![k])
      let decimalRest := wcat (dec k) rest
      have hRestWord : IsWord rest := isWord_wcat (isWord_cast _).1 hWord
      have hDec := decimal_word k
      have hDecRest : IsWord decimalRest := isWord_wcat hDec.1 hRestWord
      have hBoundary : HasBoundary (pend ++ u) decimalRest := by
        intro x hx _
        have hc' : (pend ++ u).getLast? = some c := by
          simp [hu]
        have e : x = c := Option.some.inj (hx.symm.trans hc')
        subst x
        rw [show decimalRest = wcat (dec k) rest from rfl,
          byteM_wcat_left hDec.1 hRestWord hDec.2, digitC_decimal k hDec.2, hc]
        rfl
      have hPrefix := nameStep_literal (pend ++ u) decimalRest (f.eval ![k]) hDecRest hBoundary
      have hStop : 0 < wlen rest → digitC.eval ![byteM rest 0] = if true then 0 else 1 := by
        intro _
        rw [show rest = wcat (wordnum v : V) ((templatePrintP bs).eval ![k]) from rfl, hv,
          first_byte_append d v' hWord, digitC_cast, hd]
        rfl
      have hStep := nameStepP_boundary true hDec.1 hRestWord hDec.2
        (fun i hi => digitC_decimal k hi) hStop (t := appendChunks (f.eval ![k]) (runs (pend ++ u)))
      let g := (runs (pend ++ u)).foldl (fun f c =>
        Fn.cat (wordC [53]) (.cat f (wordC (chunk c).encode))) f
      let f' := Fn.cat (wordC [53]) (.cat g (.cat (wordC [54]) (.call₁ InstProg.numcodeP (.var 0))))
      have hf : f'.eval ![k] = wcat (wordnum [53] : V)
          (wcat (appendChunks (f.eval ![k]) (runs (pend ++ u))) (nameChunkP.eval ![dec k])) := by
        simp [f', g, nameChunkP_decimal, appendChunks_eval, eval_wordC, numcodeM]
      obtain ⟨n, hn⟩ := ih v f' hRest
      refine ⟨n + 1 + (runs (pend ++ u)).length, ?_⟩
      have hs : wcat (wordnum pend : V) ((templatePrintP (.hole u v :: bs)).eval ![k]) =
          wcat (wordnum (pend ++ u) : V) decimalRest := by
        simp only [templatePrintP, Fn.eval_cat, eval_wordC, Fn.eval_call₁, Fn.eval_var,
          Matrix.cons_val_zero, DecProg.decP_eval, ← wcat_cast]
        exact (wcat_assoc hPend (isWord_cast u).1 hDecRest).symm
      rw [hs, Function.iterate_add_apply, hPrefix, Function.iterate_add_apply]
      have hStep' : nameStep (pair decimalRest (appendChunks (f.eval ![k]) (runs (pend ++ u)))) =
          pair rest (f'.eval ![k]) := by
        rw [nameStep, hStep, hf]
      rw [Function.iterate_one, hStep']
      exact hn

/-- The existing naming program reads the printed template at an arbitrary budget. -/
theorem nameM_template (k : V) (bs : List Block) (h : ∀ b ∈ bs, b.Ok) :
    nameM ((templatePrintP bs).eval ![k]) = (templateInstanceP bs).eval ![k] := by
  have hw := templatePrintP_word k bs
  obtain ⟨n, hn⟩ := nameStep_template k bs [] (wordC (Term.num 1).encode) h
  have he : (wordnum ([] : Bytes) : V) = 1 := by simp [wordnum]
  simp only [eval_wordC, he, wcat_one_left hw] at hn
  apply nameM_of_iterate hw (j := (n : V))
  rw [iterate_nameStep]
  exact hn

end CDEBot.Arith.NameProg

namespace CDEBot.Arith

open CDEBot.Abstract (ladderBlocks ladderBlocks_ok)
open CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

private theorem paThm_unary_graph_eq (p q : Fn 1)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : M),
      p.eval ![k] = q.eval ![k]) :
    paThm (.all (.all (.imp ((graphOf p.graph).many [.var 0, .var 1])
      ((graphOf q.graph).many [.var 0, .var 1])))) := by
  have ht (t : Term) (ht : t ∈ [Term.var 0, Term.var 1]) :
      t.ordinary = true ∧ t.scope ≤ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact ⟨rfl, by decide⟩
  have hOrd (e : Fn 1) : ((graphOf e.graph).many [.var 0, .var 1]).ordTerms = true :=
    Formula.ordTerms_many (graphOf_props e.graph).1 fun t ht' => (ht t ht').1
  have hScope (e : Fn 1) : ((graphOf e.graph).many [.var 0, .var 1]).scope ≤ 2 :=
    Formula.scope_many_le (graphOf_props e.graph).2.2 fun t ht' => (ht t ht').2
  refine paThm_of_sat (by simp only [Formula.ordTerms, hOrd, Bool.and_self])
    (by simp only [Formula.scope, Nat.sub_sub, Nat.sub_eq_zero_iff_le, max_le_iff, hScope,
      and_self]) fun M _ _ => ?_
  intro v k
  let ρ : ℕ → M := cons k (cons v (fun _ => 0))
  let g (e : Fn 1) := (graphOf e.graph).many (List.ofFn ![Term.var 0] ++ [Term.var 1])
  change sat (Ops.zero M) ρ (g p) → sat (Ops.zero M) ρ (g q)
  have hv : (fun i : Fin 1 => tval (Ops.zero M) ρ (![Term.var 0] i)) = ![k] := by
    funext i
    rw [Fin.fin_one_eq_zero i]; rfl
  simp only [g, sat_programGraph, hv, h M k]
  exact fun e => e

/-- PA proves that the printed ladder's name is its fixed context filled with the budget numeral. -/
@[headline] theorem ladderName_pa (m : List Bytes) : paThm (ladderNameFormula m) := by
  have h (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : M) :
      NameProg.nameM (LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : M)]) =
        (templateInstanceP (ladderBlocks m)).eval ![k] := by
    rw [ladderP_template]
    exact NameProg.nameM_template k _ (ladderBlocks_ok m)
  unfold ladderNameFormula
  apply paThm_unary_graph_eq
  intro M _ _ k
  simpa only [Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero, Fn.eval_num,
    NameProg.nameM] using h M k

end CDEBot.Arith
