import CDEBot.Arith.Template
import CDEBot.Arith.PrintModel

/-!
# Free-budget evaluation of the ladder name in PA
-/

namespace CDEBot.Arith

open CDEBot.Abstract (Block ladderBlocks nameFrom tmpl)
open CDEBot.Bytes CDEBot.Surface CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

/-- The graph applied to input terms and an output term, interpreted in a model. -/
theorem sat_programGraph {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (o : Ops M) (ρ : ℕ → M) {k : ℕ} (p : Fn k) (args : Fin k → Term) (out : Term) :
    sat o ρ ((graphOf p.graph).many (List.ofFn args ++ [out])) ↔
      tval o ρ out = p.eval (fun i => tval o ρ (args i)) := by
  have hs : (graphOf p.graph).scope ≤ (List.ofFn args ++ [out]).length := by
    simpa using (graphOf_props p.graph).2.2
  rw [sat_many_env _ _ _ _ hs, List.map_append, List.map_ofFn, List.map_singleton,
    sat_graphOf_env _ _ _ (by simp), Fn.graph_iff]
  have he : (fun i : Fin k => (List.ofFn (tval o ρ ∘ args)).getD i 0) =
      (fun i => tval o ρ (args i)) := by
    funext i
    simp [List.getD_eq_getElem?_getD]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, he]

private theorem numeral_noParam (n : ℕ) : (Term.num n).noParam = true :=
  Term.noParam_of_ordinary (Term.ordinary_num n)

private theorem chunk_shape (c : Bytes) :
    (chunk c).noParam = true ∧ (chunk c).scope = 0 := by
  unfold chunk
  split <;> simp [Term.noParam, Term.scope]

private theorem nameFrom_shape (cs : List Bytes) {t : Term}
    (ht : t.noParam = true ∧ t.scope ≤ 1) :
    (nameFrom t cs).noParam = true ∧ (nameFrom t cs).scope ≤ 1 := by
  induction cs generalizing t with
  | nil => exact ht
  | cons c rest ih =>
    change (nameFrom (.cat t (chunk c)) rest).noParam = true ∧
      (nameFrom (.cat t (chunk c)) rest).scope ≤ 1
    exact ih ⟨by simp [Term.noParam, ht.1, (chunk_shape c).1],
      by simpa [Term.scope, (chunk_shape c).2] using ht.2⟩

private theorem tmpl_shape (bs : List Block) {t : Term} (pend : Bytes)
    (ht : (t.plug [.inl (.var 0)]).noParam = true ∧ (t.plug [.inl (.var 0)]).scope ≤ 1) :
    ((tmpl t pend bs).plug [.inl (.var 0)]).noParam = true ∧
      ((tmpl t pend bs).plug [.inl (.var 0)]).scope ≤ 1 := by
  induction bs generalizing t pend with
  | nil =>
    rw [tmpl, Abstract.plug_nameFrom]
    exact nameFrom_shape _ ht
  | cons b rest ih =>
    cases b with
    | «lit» w => exact ih _ ht
    | hole u v =>
      apply ih
      have e : (Term.cat (nameFrom t (runs (pend ++ u))) (.dec (.param 0))).plug
          [.inl (.var 0)] = .cat (nameFrom (t.plug [.inl (.var 0)]) (runs (pend ++ u)))
            (.dec (.var 0)) := by
        change Term.cat ((nameFrom t (runs (pend ++ u))).plug [.inl (.var 0)]) (.dec (.var 0)) = _
        rw [Abstract.plug_nameFrom]
      rw [e]
      have h := nameFrom_shape (runs (pend ++ u)) ht
      exact ⟨by simp [Term.noParam, h.1], by simpa [Term.scope] using h.2⟩

/-- A template name has only the budget slot free. -/
theorem templateName_shape (bs : List Block) :
    ((tmpl (Term.num 1) [] bs).plug [.inl (.var 0)]).noParam = true ∧
      ((tmpl (Term.num 1) [] bs).plug [.inl (.var 0)]).scope ≤ 1 := by
  apply tmpl_shape
  rw [Abstract.plug_num, numeral_noParam, Term.scope_num]
  exact ⟨rfl, Nat.zero_le _⟩

theorem ladderName_shape (m : List Bytes) :
    (ladderName m).noParam = true ∧ (ladderName m).scope ≤ 1 :=
  templateName_shape (ladderBlocks m)

section InstanceCode

open InstProg (numcodeM tPrintM)

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem tPrintM_closed (x : M) {t : Term} (h : t.scope = 0) :
    tPrintM [some x] 0 t = (wordnum t.encode : M) := by
  have e := InstProg.tPrintM_append ([] : List (Option M)) [some x] (n := 0) (t := t)
    (by simp [h])
  simpa only [List.nil_append, InstProg.tPrintM_nil] using e

private theorem foldNameCode (k : M) (cs : List Bytes) (f : Fn 1) (t : Term)
    (hf : f.eval ![k] = tPrintM [some (numcodeM k)] 0 t) :
    (cs.foldl (fun f c => Fn.cat (InstProg.wordC [53]) (.cat f (InstProg.wordC (chunk c).encode)))
      f).eval ![k] = tPrintM [some (numcodeM k)] 0 (nameFrom t cs) := by
  induction cs generalizing f t with
  | nil => exact hf
  | cons c cs ih =>
    change (cs.foldl (fun f c =>
      Fn.cat (InstProg.wordC [53]) (.cat f (InstProg.wordC (chunk c).encode)))
      (.cat (InstProg.wordC [53]) (.cat f (InstProg.wordC (chunk c).encode)))).eval ![k] =
        tPrintM [some (numcodeM k)] 0 (nameFrom (.cat t (chunk c)) cs)
    apply ih
    simp only [Fn.eval_cat, hf, InstProg.eval_wordC, InstProg.tPrintM,
      tPrintM_closed (numcodeM k) (chunk_shape c).2]

private theorem templateInstanceFrom_print (k : M) (bs : List Block) (f : Fn 1) (t : Term)
    (pend : Bytes)
    (hf : f.eval ![k] = tPrintM [some (numcodeM k)] 0 (t.plug [.inl (.var 0)])) :
    (templateInstanceFromP f pend bs).eval ![k] =
      tPrintM [some (numcodeM k)] 0 ((tmpl t pend bs).plug [.inl (.var 0)]) := by
  induction bs generalizing f t pend with
  | nil =>
    rw [templateInstanceFromP, tmpl, Abstract.plug_nameFrom]
    exact foldNameCode _ _ _ _ hf
  | cons b bs ih =>
    cases b with
    | «lit» w => exact ih _ _ _ hf
    | hole u v =>
      rw [templateInstanceFromP, tmpl]
      apply ih
      change _ = tPrintM [some (numcodeM k)] 0
        (.cat ((nameFrom t (runs (pend ++ u))).plug [.inl (.var 0)]) (.dec (.var 0)))
      rw [Abstract.plug_nameFrom]
      have hv : InstProg.varM [some (numcodeM k)] 0 0 = InstProg.numcodeP.eval ![k] :=
        InstProg.varM_some (by decide) rfl
      simp only [Fn.eval_cat, InstProg.eval_wordC, foldNameCode _ _ _ _ hf, InstProg.tPrintM,
        Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero, hv]

/-- The instance program prints the template term with the model numeral in its free slot. -/
theorem templateInstance_print (k : M) (bs : List Block) :
    (templateInstanceP bs).eval ![k] =
      tPrintM [some (numcodeM k)] 0 ((tmpl (Term.num 1) [] bs).plug [.inl (.var 0)]) := by
  apply templateInstanceFrom_print
  rw [Abstract.plug_num, tPrintM_closed (numcodeM k) (Term.scope_num 1), InstProg.eval_wordC]

end InstanceCode

/-- The model prints the ladder at the value of the budget slot in its name context. -/
@[headline] theorem ladderName_value {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (m : List Bytes) (ρ : ℕ → M) :
    tval (provOps M gsC) ρ (ladderName m) =
      LadderProg.ladderP.eval ![ρ 0, (MenuProg.wordsCode m : M)] := by
  rw [ladderName_print, ladderP_template]

/-- PA proves the value equation for the ladder name with the budget free. -/
@[headline] theorem ladderValue_pa (m : List Bytes) : paThm (tr gsC (ladderValueFormula m)) := by
  have hs := ladderName_shape m
  have hG := graphOf_props LadderProg.ladderP.graph
  have ht (t : Term) (ht : t ∈ [Term.var 0, Term.num (MenuProg.wordsCode m), ladderName m]) :
      t.noParam = true ∧ t.scope ≤ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨numeral_noParam _, (Term.scope_num _).le.trans (by decide)⟩
    · exact hs
  refine paThm_tr_of_sat graphProvider_gsC
    (Formula.noParam_many hG.2.1 fun t h => (ht t h).1)
    (Nat.sub_eq_zero_of_le (Formula.scope_many_le hG.2.2 fun t h => (ht t h).2))
    fun M _ _ => ?_
  intro k
  let ρ : ℕ → M := cons k (fun _ => 0)
  let args : Fin 2 → Term := ![.var 0, Term.num (MenuProg.wordsCode m)]
  change sat (provOps M gsC) ρ
    ((graphOf LadderProg.ladderP.graph).many (List.ofFn args ++ [ladderName m]))
  apply (sat_programGraph _ _ _ _ _).2
  have he : (fun i => tval (provOps M gsC) ρ (args i)) = ![ρ 0, (MenuProg.wordsCode m : M)] := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) i
    · rfl
    · exact tval_num _ _ _
  rw [he]
  exact ladderName_value m ρ

end CDEBot.Arith
