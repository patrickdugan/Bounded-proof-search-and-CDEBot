import CDEBot.Arith.TemplatePA
import CDEBot.Arith.TemplateParse

/-!
# The range of a fixed opponent template in PA (M22a)
-/

namespace CDEBot.Arith

open CDEBot.Abstract (opponentBlocks)
open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Guest.Canonical
open CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open LiteralProg (guardQueryP guardQuery queryRowsP treeviewP avoidsLeafP avoidsLeaf
  hasLeafP retFilterG retP)
open ParseProg (opCodeM)
open MenuProg (wordsCode)
open SubstProg (nthM)
open TextProg (lenLP)
open InstProg (eval_cast₁ eval_cast₂ eval_ifEq eval_wordC b2n)

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem guardQueryP_model (p : Bytes) (budget : ℕ → V) (o : Op Bytes Bytes) :
    guardQueryP.eval ![(wordnum p : V), opCodeM budget o] = opCodeM budget (guardQuery p o) := by
  cases o with
  | guard j d a =>
    have hq : LiteralProg.oppQueryP.eval ![(wordnum p : V), (wordnum a : V)] =
        (wordnum (oppQuery p a) : V) := by
      rw [← eval_cast₂, LiteralProg.oppQueryP_nat]
    simp [guardQueryP, opCodeM, guardQuery, hq]
  | leaf => simp [guardQueryP, opCodeM, guardQuery]
  | els => simp [guardQueryP, opCodeM, guardQuery]

private theorem queryRowsP_model (p : Bytes) (budget : ℕ → V) (ls : List (Op Bytes Bytes)) :
    queryRowsP.eval ![(wordnum p : V), stackM (ls.map (opCodeM budget))] =
      stackM ((ls.map (guardQuery p)).map (opCodeM budget)) := by
  simp only [queryRowsP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_pr, Fn.eval_fst,
    Fn.eval_snd, Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_stackM, List.length_map,
    tabulateP_cast, pi₁_pair, pi₂_pair]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hlt : i < ls.length := by simpa using hj
    have hn : SubstProg.nthP.eval ![(i : V), stackM (ls.map (opCodeM budget))] =
        opCodeM budget ls[i] := by
      change nthM _ _ = _
      rw [nthM_stackM]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [List.getElem_map, List.getElem_range, hn, guardQueryP_model]

/-- The installed view recovers the identifier and query-labelled rows of a fixed template. -/
theorem treeviewP_opponent {m : List Bytes} {p a : Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 a (.leaf a) T)) (k : V) :
    let root := (Guest.Tree.node 0 a (.leaf a) T).mapGuards (oppQuery p)
    treeviewP.eval ![(wordsCode m : V), (templatePrintP (opponentBlocks p a T)).eval ![k]] =
      pair (wordnum p : V) (stackM ((ops 1 root).map (opCodeM (fun _ => k)))) + 1 := by
  have hNZ (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [treeviewP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Fn.eval_sub, Fn.eval_one,
    Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Matrix.cons_val_zero, Matrix.cons_val_one,
    parseTextP_opponent h, hNZ, ↓reduceIte, add_tsub_cancel_right,
    pi₁_pair, pi₂_pair, queryRowsP_model, LiteralProg.ops_mapGuards]

private theorem avoidsLeafP_model (a : Bytes) (budget : ℕ → V) (o : Op Bytes Bytes) (ls : V) :
    avoidsLeafP.eval ![opCodeM budget o, ls, (wordnum a : V)] = (b2n (avoidsLeaf a o) : V) := by
  cases o <;> simp [avoidsLeafP, opCodeM, avoidsLeaf, b2n, wordnum_injective.eq_iff]

private theorem hasLeafP_model (a : Bytes) (budget : ℕ → V) (T : Tree Bytes Bytes) :
    hasLeafP.eval ![(wordnum a : V), stackM ((ops 1 T).map (opCodeM budget))] =
      (b2n (decide (a ∈ T.leaves)) : V) := by
  have he := allTailP_stackM (opCodeM budget) avoidsLeafP (fun o _ => avoidsLeaf a o)
    (wordnum a : V) (fun o l => avoidsLeafP_model a budget o (stackM (l.map (opCodeM budget))))
    (ops 1 T)
  rw [MenuProg.allTail_ignore] at he
  have h : (ops 1 T).all (avoidsLeaf a) = decide (a ∉ T.leaves) :=
    Bool.eq_iff_iff.2 (by simpa using LiteralProg.avoidsLeaf_ops a T 1)
  simp only [hasLeafP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Fn.eval_zero, Fn.eval_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, he, h]
  by_cases ha : a ∈ T.leaves <;> simp [ha]

/-- The range filter traverses a standard menu using the model leaf test for each label. -/
theorem retFilterG_model (m : List Bytes) (rows : V) (f : Bytes → Bool)
    (htest : ∀ a ∈ m, hasLeafP.eval ![(wordnum a : V), rows] = 0 ↔ f a = false) :
    ∀ j : ℕ, j ≤ m.length →
      retFilterG.eval ![(j : V), (wordsCode m : V), rows] =
        (wordsCode ((m.drop (m.length - j)).filter f) : V) := by
  have hlen : lenLP.eval ![(wordsCode m : V)] = (m.length : V) := by
    rw [← eval_cast₁]; simp [wordsCode, TextProg.lenLP_nat]
  intro j
  induction j with
  | zero => simp [retFilterG, wordsCode, InstProg.encL]
  | succ j ih =>
    intro hj
    let i := m.length - 1 - j
    have hi : i < m.length := by dsimp [i]; omega
    have hidx : (m.length : V) - 1 - (j : V) = (i : V) := by
      have e : (m.length : V) = (i : V) + (j : V) + 1 := by
        exact_mod_cast (show m.length = i + j + 1 by dsimp [i]; omega)
      rw [e, add_tsub_cancel_right, add_tsub_cancel_right]
    have hn : SubstProg.nthP.eval ![(i : V), (wordsCode m : V)] = (wordnum m[i] : V) := by
      rw [← eval_cast₂]
      simp [wordsCode, TableProg.nthP_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [Nat.cast_succ, retFilterG, Fn.eval_prec_succ, Fn.eval_ite, Fn.eval_call₂,
      Fn.eval_call₁, Fn.eval_add, Fn.eval_pr, Fn.eval_sub, Fn.eval_var, Fn.eval_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, ReadProg.pushP, hlen, hidx, hn]
    let prev := retFilterG.eval ![(j : V), (wordsCode m : V), rows]
    change (if hasLeafP.eval ![(wordnum m[i] : V), rows] = 0 then prev
      else pair (wordnum m[i] : V) prev + 1) = _
    dsimp only [prev]
    rw [ih (by omega), show m.length - (j + 1) = i by dsimp [i]; omega,
      List.drop_eq_getElem_cons hi,
      show m.length - j = i + 1 by dsimp [i]; omega]
    have ht := htest _ (List.getElem_mem hi)
    cases h : f m[i]
    · have hneg : ¬ f m[i] = true := by simp [h]
      rw [List.filter_cons_of_neg hneg]
      simp only [ht.mpr h, ↓reduceIte]
    · have hn : hasLeafP.eval ![(wordnum m[i] : V), rows] ≠ 0 := fun hz => by
        have e := h.symm.trans (ht.mp hz)
        cases e
      rw [List.filter_cons_of_pos h]
      simp [hn, wordsCode, InstProg.encL, pair_model_cast]

/-- Once the tree view succeeds, the range program applies its leaf filter to the whole menu. -/
theorem retP_of_treeview {m : List Bytes} {t p rows : V} (f : Bytes → Bool)
    (h : treeviewP.eval ![(wordsCode m : V), t] = pair p rows + 1)
    (htest : ∀ a ∈ m, hasLeafP.eval ![(wordnum a : V), rows] = 0 ↔ f a = false) :
    retP.eval ![(wordsCode m : V), t] = (wordsCode (m.filter f) : V) := by
  have hlen : lenLP.eval ![(wordsCode m : V)] = (m.length : V) := by
    rw [← eval_cast₁]; simp [wordsCode, TextProg.lenLP_nat]
  have hn : pair p rows + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [retP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_call₁, Fn.eval_snd,
    Fn.eval_sub, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    h, hn, ↓reduceIte, add_tsub_cancel_right, pi₂_pair, hlen]
  simpa only [Nat.sub_self, List.drop_zero] using retFilterG_model m rows f htest m.length le_rfl

/-- The installed return-range program preserves the printed template's fixed leaf labels. -/
theorem opponentRangeP_model {m : List Bytes} {p a : Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 a (.leaf a) T)) (k : V) :
    (opponentRangeP m p a T).eval ![k] = (wordsCode (opponentRange m a T) : V) := by
  let root := (Guest.Tree.node 0 a (.leaf a) T).mapGuards (oppQuery p)
  have he := retP_of_treeview (fun b => decide (b ∈ root.leaves)) (treeviewP_opponent h k)
    (fun b _ => by
      rw [hasLeafP_model b (fun _ => k) root]
      by_cases hb : b ∈ root.leaves <;> simp [hb])
  simpa [opponentRangeP, root, leaves_mapGuards, Guest.Tree.leaves, opponentRange] using he

end Model

/-- Earlier actions belong neither to the selected position nor to the strict menu suffix. -/
theorem earlier_action {m : List Bytes} (hm : Installed.menugood m = true) {i : ℕ}
    (hi : 1 ≤ i) (hil : i < m.length) {a : Bytes} (ha : a ∈ m.take (i - 1)) :
    a ≠ act m i ∧ a ∉ m.drop i := by
  have hn := Installed.nodup_of_menugood hm
  have hdis : ∀ b ∈ m.drop (i - 1), a ≠ b := by
    intro b hb e
    subst b
    exact List.disjoint_take_drop hn le_rfl ha hb
  refine ⟨hdis _ ?_, fun hb => hdis a ?_ rfl⟩
  · rw [CDEBot.Abstract.act_eq hi hil.le, List.mem_iff_getElem]
    exact ⟨0, by simp; omega, by simp⟩
  · rw [show i = i - 1 + 1 by omega, ← List.drop_drop] at hb
    exact List.mem_of_mem_drop hb

/-- PA proves equation (4) for the printed opponent with the budget free. -/
@[headline] theorem opponentRange_pa {m : List Bytes} {p a : Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m (.node 0 a (.leaf a) T)) : paThm (opponentRangeFormula m p a T) := by
  let prog := opponentRangeP m p a T
  let args : List Term := [.var 0, Term.num (wordsCode (opponentRange m a T))]
  have hG := graphOf_props prog.graph
  have ht (t : Term) (ht : t ∈ args) : t.ordinary = true ∧ t.scope ≤ 1 := by
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨Term.ordinary_num _, (Term.scope_num _).le.trans (by decide)⟩
  refine paThm_of_sat
    (Formula.ordTerms_many hG.1 fun t h => (ht t h).1)
    (Nat.sub_eq_zero_of_le (Formula.scope_many_le hG.2.2 fun t h => (ht t h).2))
    fun M _ _ => ?_
  intro k
  let ρ : ℕ → M := cons k (fun _ => 0)
  change sat (Ops.zero M) ρ ((graphOf prog.graph).many
    (List.ofFn ![Term.var 0] ++ [Term.num (wordsCode (opponentRange m a T))]))
  apply (sat_programGraph _ _ _ _ _).2
  have he : (fun i : Fin 1 => tval (Ops.zero M) ρ (![Term.var 0] i)) = ![k] := by
    funext i
    rw [Fin.fin_one_eq_zero i]; rfl
  rw [he, tval_num]
  exact (opponentRangeP_model h k).symm

end CDEBot.Arith
