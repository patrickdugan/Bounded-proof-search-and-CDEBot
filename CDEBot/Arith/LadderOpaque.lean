import CDEBot.Arith.IterationModel
import CDEBot.Arith.LadderModel
import CDEBot.Arith.LadderPairStatement
import CDEBot.Arith.ParseModel
import CDEBot.Arith.TemplatePA

/-!
# Both installed parsers reject a ladder (M22d)

The ladder's first body line is the fixed menu tuple assignment. Its classification fails,
independently of the length of the budget in the later search line.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical
open CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open MenuProg (wordsCode)
open SubstProg (dropM nthM dropP nthP)
open ParseProg (parseTextP parseRowsP finishParseP parseAtP classRowsP firstLevelP checkedP rowP)
open LadderProg (ladderP ladderLinesM linesP_ladder eval_cast₃)
open LiteralProg (normLineP normLineP_ladder_prefix_nat rowsStepP rowsFinishP)
open TrialC (IsWord)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The canonical row parser fails if the first row does not classify. -/
theorem finishParseP_first_none (p cs : V) (h : nthM 0 cs = 0) :
    finishParseP.eval ![p, cs] = 0 := by
  have hrow : rowP.eval ![cs, (0 : V)] = 0 := h
  have hlevel : firstLevelP.eval ![(0 : V)] = 0 := by
    simp [firstLevelP, SubstProg.pi₁_zero_model, SubstProg.pi₂_zero_model]
  have hparse : parseAtP.eval ![cs, pair 0 1] = 0 := by
    simp [parseAtP, checkedP, hrow, hlevel]
  have hne (a : V) : 0 ≠ a + 1 := (ne_of_gt (lt_of_lt_of_le one_pos le_add_self)).symm
  simp [finishParseP, hparse, hne]

private theorem parseRowsP_menuRow (m order : List Bytes) (rest : List V) :
    parseRowsP.eval ![(wordsCode m : V), stackM ((wordnum b!"def L_k(opp_source):" : V) ::
      (wordnum (menuRow order) : V) :: rest ++ [1])] = 0 := by
  let headRow := (wordnum b!"def L_k(opp_source):" : V)
  let first := (wordnum (menuRow order) : V)
  let body := first :: rest
  have hdrop : MenuProg.dropLastP.eval ![stackM ((headRow :: body) ++ [1])] =
      stackM (headRow :: body) := ParseProg.dropLastP_append _ _
  have hheader : CanonProg.headnameP.eval ![headRow] = (wordnum b!"L_k" : V) + 1 := by
    change CanonProg.headnameP.eval ![(wordnum b!"def L_k(opp_source):" : V)] = _
    rw [← InstProg.eval_cast₁, CanonProg.headnameP_nat]
    simp [show headname b!"def L_k(opp_source):" = some b!"L_k" by decide, WireProg.optB]
  have hclass : CanonProg.classifyP.eval
      ![(wordnum b!"L_k" : V), (wordsCode m : V), first] = 0 := by
    have e := InstProg.eval_cast (V := V) CanonProg.classifyP
      ![wordnum b!"L_k", wordsCode m, wordnum (menuRow order)]
    have hv : (fun i => ((![wordnum b!"L_k", wordsCode m, wordnum (menuRow order)] i : ℕ) : V)) =
        ![(wordnum b!"L_k" : V), (wordsCode m : V), first] := by
      funext i
      refine Fin.cases rfl (fun j =>
        Fin.cases rfl (fun k => Fin.cases rfl (fun l => l.elim0) k) j) i
    rw [hv, CanonProg.classifyP_nat, Abstract.classify_menuRow] at e
    exact e.symm
  have hfinish : finishParseP.eval ![(wordnum b!"L_k" : V),
      classRowsP.eval ![(wordnum b!"L_k" : V), (wordsCode m : V), stackM body]] = 0 := by
    apply finishParseP_first_none
    rw [ParseProg.classRowsP_stackM]
    change nthM 0 (stackM (_ :: _)) = _
    rw [stackM_cons, SubstProg.nthM_push_zero]
    exact hclass
  have hne (a : V) : a + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hnonempty : stackM (headRow :: body) ≠ 0 := hne _
  have hs : nthP.eval ![(0 : V), stackM (headRow :: body)] = headRow := by
    change nthM 0 (stackM (headRow :: body)) = _
    simp
  have hd : dropP.eval ![(1 : V), stackM (headRow :: body)] = stackM body := by
    change dropM 1 (stackM (headRow :: body)) = _
    simp
  change parseRowsP.eval ![(wordsCode m : V), stackM ((headRow :: body) ++ [1])] = 0
  simp only [parseRowsP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    hdrop, hnonempty, ↓reduceIte, hs, hheader, hne, add_tsub_cancel_right, hd, hfinish, ite_self]

/-- The ladder's first body line prevents the canonical parser from reading it as a tree. -/
theorem parseTextP_ladder (m : List Bytes) {order : List Bytes}
    (hm : Installed.menugood order = true) (k : V) :
    parseTextP.eval ![(wordsCode m : V), ladderP.eval ![k, (wordsCode order : V)]] = 0 := by
  have hrows : parseRowsP.eval ![(wordsCode m : V), stackM (ladderLinesM k order ++ [1])] = 0 :=
    parseRowsP_menuRow m order _
  simp [parseTextP, linesP_ladder hm k, hrows]

private theorem normLineP_ladder_prefix (m order : List Bytes) :
    normLineP.eval ![(wordsCode m : V),
      normLineP.eval ![(wordsCode m : V), pair 0 (pair (pair 0 0 + 1) 0) + 1,
        (wordnum b!"def L_k(opp_source):" : V)], (wordnum (menuRow order) : V)] = 0 := by
  have he : (↑(pair 0 (pair (pair 0 0 + 1) 0) + 1 : ℕ) : V) =
      pair 0 (pair (pair 0 0 + 1) 0) + 1 := by
    simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, pair_model_cast]
  rw [← he, eval_cast₃, eval_cast₃, normLineP_ladder_prefix_nat, Nat.cast_zero]

private theorem rawRows_failed (m : List Bytes) (ws : List V) :
    rowsFinishP.eval ![LadderProg.iterateM rowsStepP (ws.length : V)
      (pair (wordsCode m : V) (pair (stackM ws) 0))] = 0 := by
  induction ws with
  | nil => simp [rowsFinishP]
  | cons w ws ih =>
    have e : rowsStepP.eval ![pair (wordsCode m : V) (pair (stackM (w :: ws)) 0)] =
        pair (wordsCode m : V) (pair (stackM ws) 0) := by simp [rowsStepP, normLineP]
    rw [List.length_cons, Nat.cast_succ, LadderProg.iterateM_head, e, ih]

private theorem rawRows_ladder (m order : List Bytes) (ws : List V) :
    let ls := (wordnum b!"def L_k(opp_source):" : V) :: (wordnum (menuRow order) : V) :: ws
    rowsFinishP.eval ![LadderProg.iterateM rowsStepP (ls.length : V)
      (pair (wordsCode m : V) (pair (stackM ls) (pair 0 (pair (pair 0 0 + 1) 0) + 1)))] = 0 := by
  let row := (wordnum (menuRow order) : V)
  let header := (wordnum b!"def L_k(opp_source):" : V)
  let start : V := pair 0 (pair (pair 0 0 + 1) 0) + 1
  let next := normLineP.eval ![(wordsCode m : V), start, header]
  have hl : ((header :: row :: ws).length : V) = ((ws.length : V) + 1) + 1 := by simp
  have hhead : rowsStepP.eval ![pair (wordsCode m : V)
      (pair (stackM (header :: row :: ws)) start)] =
      pair (wordsCode m : V) (pair (stackM (row :: ws)) next) := by simp [rowsStepP, next]
  have hrow : rowsStepP.eval ![pair (wordsCode m : V) (pair (stackM (row :: ws)) next)] =
      pair (wordsCode m : V) (pair (stackM ws) 0) := by
    have h := normLineP_ladder_prefix (V := V) m order
    change normLineP.eval ![(wordsCode m : V), next, row] = 0 at h
    simp [rowsStepP, h]
  change rowsFinishP.eval ![LadderProg.iterateM rowsStepP ((header :: row :: ws).length : V)
    (pair (wordsCode m : V) (pair (stackM (header :: row :: ws)) start))] = 0
  rw [hl, LadderProg.iterateM_head, hhead, LadderProg.iterateM_head, hrow, rawRows_failed]

/-- The literal row parser rejects the tuple assignment after the header of the ladder. -/
theorem parseRawP_ladder (m : List Bytes) {order : List Bytes}
    (hm : Installed.menugood order = true) (k : V) :
    LiteralProg.parseRawP.eval ![(wordsCode m : V), ladderP.eval ![k, (wordsCode order : V)]] =
      0 := by
  let s := ladderP.eval ![k, (wordsCode order : V)]
  let ls := ladderLinesM k order ++ [1]
  have hs : IsWord s := by
    change IsWord (ladderP.eval ![k, (wordsCode order : V)])
    rw [ladderP_template]
    exact templatePrintP_word _ _
  have hCR : LiteralProg.stripCRP.eval ![s] = s :=
    TextModel.stripCRP_noCR hs (LadderProg.ladderP_noCR hm k)
  have hls : TextProg.linesP.eval ![s] = stackM ls := linesP_ladder hm k
  have he : rowsFinishP.eval ![LadderProg.iterateM rowsStepP (ls.length : V)
      (pair (wordsCode m : V) (pair (stackM ls) (pair 0 (pair (pair 0 0 + 1) 0) + 1)))] = 0 :=
    rawRows_ladder m order _
  have hn : LiteralProg.normrowsRawP.eval ![(wordsCode m : V), s] = 0 := by
    simp only [LiteralProg.normrowsRawP, LiteralProg.rowStatePackP, ReadProg.pushP,
      Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_add, Fn.eval_pr, Fn.eval_var,
      Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, hCR, hls, lenLP_stackM]
    change (if _ then 0 else
      rowsFinishP.eval ![LadderProg.iterateM rowsStepP (ls.length : V)
        (pair (wordsCode m : V) (pair (stackM ls) (pair 0 (pair (pair 0 0 + 1) 0) + 1)))]) = 0
    rw [he]
    split <;> rfl
  change LiteralProg.parseRawP.eval ![(wordsCode m : V), s] = _
  simp [LiteralProg.parseRawP, hn]

/-- A ladder is opaque to the combined installed tree view. -/
theorem ladderViewP_model (m : List Bytes) {order : List Bytes}
    (hm : Installed.menugood order = true) (k : V) : (ladderViewP m order).eval ![k] = 0 := by
  simp [ladderViewP, LiteralProg.treeviewP, parseTextP_ladder _ hm k, parseRawP_ladder _ hm k]

/-- The installed return range treats a ladder as the whole menu. -/
theorem ladderRangeP_model (m : List Bytes) {order : List Bytes}
    (hm : Installed.menugood order = true) (k : V) :
    (ladderRangeP m order).eval ![k] = (wordsCode m : V) := by
  have h := ladderViewP_model m hm k
  simp only [ladderViewP, Fn.eval_call₂, Fn.eval_var, Fn.eval_num, Matrix.cons_val_zero] at h
  simp [ladderRangeP, LiteralProg.retP, h]

private theorem paThm_ladder_program (prog : Fn 1) (out : ℕ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ k : M, prog.eval ![k] = (out : M)) :
    paThm (.all ((graphOf prog.graph).many [.var 0, Term.num out])) := by
  let args : List Term := [.var 0, Term.num out]
  have hh (t : Term) (ht : t ∈ args) : t.ordinary = true ∧ t.scope ≤ 1 := by
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨Term.ordinary_num _, (Term.scope_num _).le.trans (by decide)⟩
  have hg := graphOf_props prog.graph
  refine paThm_of_sat (Formula.ordTerms_many hg.1 fun t ht => (hh t ht).1)
    (Nat.sub_eq_zero_of_le (Formula.scope_many_le hg.2.2 fun t ht => (hh t ht).2))
    fun M _ _ => ?_
  intro k
  let ρ : ℕ → M := cons k (fun _ => 0)
  change sat (Ops.zero M) ρ ((graphOf prog.graph).many
    (List.ofFn ![Term.var 0] ++ [Term.num out]))
  apply (sat_programGraph _ _ _ _ _).2
  have he : (fun i : Fin 1 => tval (Ops.zero M) ρ (![Term.var 0] i)) = ![k] := by
    funext i
    rw [Fin.fin_one_eq_zero i]; rfl
  rw [he, tval_num]
  exact (h M k).symm

/-- PA proves that a printed ladder is opaque at every budget. -/
@[headline] theorem ladderOpaque_pa (m : List Bytes) {order : List Bytes}
    (hm : Installed.menugood order = true) : paThm (ladderOpaqueFormula m order) :=
  paThm_ladder_program _ _ fun _ _ _ k => ladderViewP_model m hm k

/-- PA proves that the return-range calculation admits every action against a ladder. -/
@[headline] theorem ladderRange_pa (m : List Bytes) {order : List Bytes}
    (hm : Installed.menugood order = true) : paThm (ladderRangeFormula m order) :=
  paThm_ladder_program _ _ fun _ _ _ k => ladderRangeP_model m hm k

end CDEBot.Arith
