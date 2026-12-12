import CDEBot.Arith.FiniteStack
import CDEBot.Arith.ParseProg

/-!
# Positional parsing with model budgets (M22a)

The table reads tags and indentation levels. Guard budgets are carried in the classified rows
and are available in the parse output.
-/

namespace CDEBot.Arith.ParseProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open CanonProg (opCode optOp)
open SubstProg (nthM)
open InstProg (eval_ifEq eval_ifEq₂ encL)
open TextProg (lenLP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A classified row, with each guard budget replaced by its value in the model. -/
noncomputable def opCodeM (budget : ℕ → V) : Op Bytes Bytes → V
  | .leaf j a => pair 0 (pair (j : V) (wordnum a : V))
  | .guard j d b => pair 1 (pair (j : V) (pair (budget d) (wordnum b : V)))
  | .els j => pair 2 (j : V)

/-- The model code for a row that can fail classification. -/
noncomputable def optOpM (budget : ℕ → V) : Option (Op Bytes Bytes) → V
  | none => 0
  | some o => opCodeM budget o + 1

private theorem code_succ_ne_zero (x : V) : x + 1 ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le one_pos le_add_self)

private theorem rowP_model (budget : ℕ → V) (cs : List (Option (Op Bytes Bytes))) (p : ℕ) :
    rowP.eval ![stackM (cs.map (optOpM budget)), (p : V)] = optOpM budget (rowAt cs p) := by
  change nthM (p : V) (stackM (cs.map (optOpM budget))) = _
  rw [nthM_stackM]
  simp only [rowAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[p]? <;> rfl

private theorem firstLevelP_model (budget : ℕ → V) (o : Option (Op Bytes Bytes)) :
    firstLevelP.eval ![optOpM budget o] = (firstLevel o : V) := by
  rcases o with _ | o
  · simp [firstLevelP, optOpM, firstLevel, SubstProg.pi₁_zero_model, SubstProg.pi₂_zero_model]
  cases o <;> simp [firstLevelP, optOpM, opCodeM, firstLevel, Op.level]

private theorem optOpM_eq_else (budget : ℕ → V) (o : Option (Op Bytes Bytes)) (j : ℕ) :
    optOpM budget o = pair 2 (j : V) + 1 ↔ o = some (.els j) := by
  rcases o with _ | o
  · simp [optOpM]
  cases o <;> simp [optOpM, opCodeM, pair_ext_iff]

private theorem checkedP_model (budget : ℕ → V) (cs : List (Option (Op Bytes Bytes))) (f : ℕ)
    (tbl : V) (h : ∀ p : ℕ, nthM (p : V) tbl = (parseEnd cs f p (firstLevel (rowAt cs p)) : V))
    (p j : ℕ) :
    checkedP.eval ![tbl, stackM (cs.map (optOpM budget)), pair (p : V) (j : V)] =
      (parseEnd cs f p j : V) := by
  simp only [checkedP, eval_ifEq₂, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_zero,
    Fn.eval_fst, Fn.eval_snd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, rowP_model, firstLevelP_model]
  change (if (firstLevel (rowAt cs p) : V) = (j : V) then nthM (p : V) tbl else 0) = _
  rw [h, parseEnd_level cs f p j]
  by_cases he : firstLevel (rowAt cs p) = j <;> simp [he]

private theorem cast_sub (a b : ℕ) : ((a - b : ℕ) : V) = (a : V) - (b : V) := by
  simp

private theorem parseStepP_model (budget : ℕ → V) (cs : List (Option (Op Bytes Bytes))) (f : ℕ)
    (tbl : V) (h : ∀ p : ℕ, nthM (p : V) tbl = (parseEnd cs f p (firstLevel (rowAt cs p)) : V))
    (p : ℕ) :
    parseStepP.eval ![(p : V), tbl, stackM (cs.map (optOpM budget))] =
      (parseEnd cs (f + 1) p (firstLevel (rowAt cs p)) : V) := by
  simp only [parseStepP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var, Fn.eval_one,
    Fn.eval_zero, Fn.eval_sub, Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fn.eval_num, eval_ifEq, eval_ifEq₂, rowP_model, parseEnd]
  rcases hr : rowAt cs p with _ | o
  · simp [optOpM]
  cases o with
  | leaf j a => simp [firstLevel, Op.level, optOpM, opCodeM]
  | els j => simp [optOpM, opCodeM]
  | guard j d b =>
    simp only [firstLevel, Op.level, Option.map_some, Option.getD_some, optOpM, opCodeM,
      code_succ_ne_zero, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    let q := parseEnd cs f (p + 1) (j + 1)
    have hq : checkedP.eval ![tbl, stackM (cs.map (optOpM budget)),
        pair ((p : V) + 1) ((j : V) + 1)] = (q : V) := by
      simpa only [q, Nat.cast_add, Nat.cast_one] using
        checkedP_model budget cs f tbl h (p + 1) (j + 1)
    have hEnd : checkedP.eval ![tbl, stackM (cs.map (optOpM budget)),
        pair (q : V) ((j : V) + 1)] = (parseEnd cs f q (j + 1) : V) := by
      simpa only [Nat.cast_add, Nat.cast_one] using checkedP_model budget cs f tbl h q (j + 1)
    have hs : (q : V) - 1 = ((q - 1 : ℕ) : V) := by
      simpa only [Nat.cast_one] using (cast_sub (V := V) q 1).symm
    simp only [hq, hs, rowP_model, optOpM_eq_else, hEnd]
    by_cases hq₀ : q = 0 <;> by_cases he : rowAt cs (q - 1) = some (.els j) <;>
      simp [q, hq₀, he]

private theorem parseTable_model (budget : ℕ → V) (cs : List (Option (Op Bytes Bytes))) (f p : ℕ) :
    nthM (p : V) (TableProg.tableM parseStepP lenLP (f : V) (stackM (cs.map (optOpM budget)))) =
      (parseEnd cs f p (firstLevel (rowAt cs p)) : V) := by
  have hlen : TableProg.sizeM lenLP (stackM (cs.map (optOpM budget))) = (cs.length : V) := by
    rw [TableProg.sizeM, lenLP_stackM, List.length_map]
  induction f generalizing p with
  | zero => simp [parseEnd]
  | succ f ih =>
    by_cases hp : p < cs.length
    · have hp' : (p : V) < TableProg.sizeM lenLP (stackM (cs.map (optOpM budget))) := by
        rw [hlen]; exact_mod_cast hp
      rw [Nat.cast_succ, TableProg.nthM_tableM_succ parseStepP lenLP hp', TableProg.stepM]
      exact parseStepP_model budget cs f _ ih p
    · have hp' : TableProg.sizeM lenLP (stackM (cs.map (optOpM budget))) ≤ (p : V) := by
        rw [hlen]; exact_mod_cast (le_of_not_gt hp)
      have hr : rowAt cs p = none := List.getD_eq_default _ _ (le_of_not_gt hp)
      rw [TableProg.nthM_tableM_ge parseStepP lenLP hp']
      simp [parseEnd, hr]

private theorem parseAtP_end_model (budget : ℕ → V) (cs : List (Option (Op Bytes Bytes)))
    (p j : ℕ) :
    parseAtP.eval ![stackM (cs.map (optOpM budget)), pair (p : V) (j : V)] =
      (parseEnd cs cs.length p j : V) := by
  simp only [parseAtP, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_stackM, List.length_map]
  exact checkedP_model budget cs cs.length _ (parseTable_model budget cs cs.length) p j

private theorem optOpM_nat (o : Option (Op Bytes Bytes)) : optOpM id o = optOp o := by
  rcases o with _ | o
  · rfl
  cases o <;> simp [optOpM, opCodeM, optOp, opCode]

private theorem stackM_nat (xs : List ℕ) : stackM xs = encL xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encL, ih]

/-- The positional parser's answer is unchanged by replacing the guard budgets. -/
theorem parseAtP_model (budget : ℕ → V) (cs : List (Option (Op Bytes Bytes))) (p j : ℕ) :
    parseAtP.eval ![stackM (cs.map (optOpM budget)), pair (p : V) (j : V)] =
      ((parseAtP.eval ![encL (cs.map optOp), pair p j] : ℕ) : V) := by
  have hCode : optOpM id = optOp := funext optOpM_nat
  have h : (parseAtP.eval ![encL (cs.map optOp), pair p j] : ℕ) = parseEnd cs cs.length p j := by
    simpa only [hCode, stackM_nat, TrialC.fcast_nat] using parseAtP_end_model (V := ℕ) id cs p j
  exact (parseAtP_end_model budget cs p j).trans (congrArg (fun n : ℕ => (n : V)) h.symm)

private theorem stripOpTags_model (budget : ℕ → V) (ls : List (Op Bytes Bytes)) :
    (MenuProg.tabulateP (.sub (.call₂ SubstProg.nthP (.var 0) (.var 1)) .one)).eval
      ![(ls.length : V), stackM (ls.map fun o => optOpM budget (some o))] =
      stackM (ls.map (opCodeM budget)) := by
  rw [tabulateP_cast]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hlt : i < ls.length := by simpa using hj
    have hn : nthM (i : V) (stackM (ls.map fun o => optOpM budget (some o))) =
        optOpM budget (some ls[i]) := by
      rw [nthM_stackM]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [List.getElem_map, List.getElem_range, Fn.eval_sub, Fn.eval_call₂, Fn.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fn.eval_one]
    change nthM _ _ - 1 = _
    rw [hn, optOpM, add_tsub_cancel_right]

/-- Parsing the classified lines of a tree retains every guard budget in those lines. -/
theorem finishParseP_ops (p : Bytes) (budget : ℕ → V) (T : Tree Bytes Bytes) :
    finishParseP.eval ![(wordnum p : V), stackM ((ops 1 T).map fun o => optOpM budget (some o))] =
      pair (wordnum p : V) (stackM ((ops 1 T).map (opCodeM budget))) + 1 := by
  let ls := ops 1 T
  have hparse : parse id 1 (ls.map some) = some (T, []) := by
    unfold parse
    simpa [ls] using parseWith_ops (cls := id) (render := some) T 1 [] ls.length
      (fun _ _ => rfl) (by simp [ls])
  have hp : parseAtP.eval ![stackM (ls.map fun o => optOpM budget (some o)),
      pair 0 (1 : V)] = (ls.length : V) + 1 := by
    have e := parseAtP_model budget (ls.map some) 0 1
    rw [parseAtP_nat, List.drop_zero, hparse] at e
    simp only [List.map_map, Function.comp_def, Nat.cast_zero, Nat.cast_one, List.length_nil,
      Nat.sub_zero, Nat.cast_add, List.length_map] at e
    exact e
  change finishParseP.eval ![(wordnum p : V), stackM (ls.map fun o => optOpM budget (some o))] = _
  simp only [finishParseP, eval_ifEq₂, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_pr, Fn.eval_add,
    Fn.eval_var, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_stackM,
    List.length_map, hp, ↓reduceIte, stripOpTags_model, ls]

/-- Read the final entry of a finite model stack. -/
theorem lastP_append (xs : List V) (x : V) :
    MenuProg.lastP.eval ![stackM (xs ++ [x])] = x := by
  simp only [MenuProg.lastP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_sub, Fn.eval_var,
    Fn.eval_one, Matrix.cons_val_zero, lenLP_stackM, List.length_append, List.length_singleton,
    Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
  change nthM (xs.length : V) (stackM (xs ++ [x])) = x
  rw [nthM_stackM, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

/-- Remove the last entry of a finite model stack. -/
theorem dropLastP_append (xs : List V) (x : V) :
    MenuProg.dropLastP.eval ![stackM (xs ++ [x])] = stackM xs := by
  simp only [MenuProg.dropLastP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_sub, Fn.eval_var,
    Fn.eval_one, Matrix.cons_val_zero, lenLP_stackM, List.length_append, List.length_singleton,
    Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, takeLP_stackM, List.take_left]

theorem classRowsP_stackM (p : Bytes) (m : List Bytes) (rows : List V) :
    classRowsP.eval ![(wordnum p : V), (MenuProg.wordsCode m : V), stackM rows] =
      stackM (rows.map fun x =>
        CanonProg.classifyP.eval ![(wordnum p : V), (MenuProg.wordsCode m : V), x]) := by
  simp only [classRowsP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_pr, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, lenLP_stackM, tabulateP_cast,
    Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd, pi₁_pair, pi₂_pair]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < rows.length := by simpa using hj
    have e : SubstProg.nthP.eval ![(i : V), stackM rows] = rows[i] := by
      change nthM (i : V) (stackM rows) = rows[i]
      rw [nthM_stackM]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp only [List.getElem_map, List.getElem_range, e]

/-- The canonical parser accepts the given header and body once each line is classified. -/
theorem parseTextP_lines {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes}
    (hP : Printed p m T) (k : V) {w : V} {rows : List V}
    (hrows : rows.length = (ops 1 T).length)
    (hvalid : TextProg.validtextP.eval ![w] = 1)
    (hline : TextProg.linesP.eval ![w] = stackM (((wordnum (header p) : V) :: rows) ++ [1]))
    (hcls : classRowsP.eval ![(wordnum p : V), (MenuProg.wordsCode m : V), stackM rows] =
      stackM ((ops 1 T).map fun o => optOpM (fun _ => k) (some o))) :
    parseTextP.eval ![(MenuProg.wordsCode m : V), w] =
      pair (wordnum p : V) (stackM ((ops 1 T).map (opCodeM (fun _ => k)))) + 1 := by
  let pre := (wordnum (header p) : V) :: rows
  change TextProg.linesP.eval ![w] = stackM (pre ++ [1]) at hline
  have hlen : (2 : V) < ((pre ++ [(1 : V)]).length : V) := by
    have hn : 0 < rows.length := by rw [hrows]; exact List.length_pos_iff.mpr (ops_ne_nil 1 T)
    exact_mod_cast (show 2 < (pre ++ [(1 : V)]).length from
      by simpa [pre] using (show 2 < rows.length + 1 + 1 by omega))
  have hn : stackM pre ≠ 0 := by simp [pre]
  have hhead : CanonProg.headnameP.eval ![(wordnum (header p) : V)] = (wordnum p : V) + 1 := by
    rw [← InstProg.eval_cast₁, CanonProg.headnameP_nat, headname_header hP.ident]
    simp [WireProg.optB]
  have hid : MenuProg.valididP.eval ![(wordnum p : V), (MenuProg.wordsCode m : V)] = 1 := by
    rw [← InstProg.eval_cast₂, MenuProg.valididP_nat, hP.validid]
    simp
  have hr : parseRowsP.eval ![(MenuProg.wordsCode m : V), stackM (pre ++ [1])] =
      pair (wordnum p : V) (stackM ((ops 1 T).map (opCodeM (fun _ => k)))) + 1 := by
    have ht : SubstProg.nthP.eval ![(0 : V), stackM pre] = (wordnum (header p) : V) :=
      SubstProg.nthM_push_zero _ _
    have hd : SubstProg.dropP.eval ![(1 : V), stackM pre] = stackM rows :=
      SubstProg.dropM_push _ _
    simp only [parseRowsP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var,
      Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      dropLastP_append, hn, ↓reduceIte, ht, hhead, code_succ_ne_zero, add_tsub_cancel_right,
      hid, Arithmetic.one_ne_zero, hd, hcls, finishParseP_ops]
  simp only [parseTextP, eval_ifEq, InstProg.eval_ltP, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₁,
    Fn.eval_call₂, Fn.eval_var, Fn.eval_num, Matrix.cons_val_zero,
    Matrix.cons_val_one, hvalid, hline, lenLP_stackM, Nat.cast_ofNat, hlen, ↓reduceIte, mul_one,
    Arithmetic.one_ne_zero,
    lastP_append, Nat.cast_one, hr]

end CDEBot.Arith.ParseProg
