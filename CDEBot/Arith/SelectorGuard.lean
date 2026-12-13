import CDEBot.Arith.ValueProg
import CDEBot.Arith.Registry
import CDEBot.Arith.WireExact
import CDEBot.Lob.Selector

/-!
# Bottom-up evaluation of rule guards

Each position has a term entry and a formula entry. A successful entry is the pair of the
end position and the value, plus one. The term grammar and guard grammar are checked during
evaluation, with the only free slots occupied by `v`, `u` and the budget.
-/

namespace CDEBot.Arith.SelectorGuard

open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP)
open SubstProg (nthP)
open WireProg (byteAt numFieldP)

private def entry {n : ℕ} (endPos value : Fn n) : Fn n :=
  .add (.pr endPos value) .one

private def endOf {n : ℕ} (e : Fn n) : Fn n := (e.sub .one).fst

private def valueOf {n : ℕ} (e : Fn n) : Fn n := (e.sub .one).snd

private def variableP (word env start : Fn 3) : Fn 3 :=
  let e := Fn.call₂ numFieldP word start
  let i := valueOf e
  let value := ifEq i 0 env.fst (ifEq i 1 env.snd.fst env.snd.snd)
  .ite e (.ite (ltP i (.num 3)) (entry (endOf e) value) .zero) .zero

private def termAt (table pos : Fn 3) : Fn 3 := (.call₂ nthP pos table : Fn 3).fst

private def guardAt (table pos : Fn 3) : Fn 3 := (.call₂ nthP pos table : Fn 3).snd

private def unary (op : Fn 1) (a : Fn 3) : Fn 3 :=
  .ite a (entry (endOf a) (.call₁ op (valueOf a))) .zero

private def binary (op : Fn 2) (a b : Fn 3) : Fn 3 :=
  .ite a (.ite b (entry (endOf b) (.call₂ op (valueOf a) (valueOf b))) .zero) .zero

/-- Evaluate one table entry. The third input is `⟪word,⟪v,⟪u,k⟫⟫⟫`. -/
private def stepP : Fn 3 :=
  let p : Fn 3 := .var 0
  let table : Fn 3 := .var 1
  let data : Fn 3 := .var 2
  let word := data.fst
  let tag := byteAt word p
  let start := p.add .one
  let a := termAt table start
  let b := termAt table (endOf a)
  let g := guardAt table start
  let h := guardAt table (endOf g)
  let term := ifEq tag 48 (variableP word data.snd start)
    (ifEq tag 49 (entry start .zero)
      (ifEq tag 50 (unary (.add (.var 0) .one) a)
        (ifEq tag 51 (binary (.add (.var 0) (.var 1)) a b)
          (ifEq tag 52 (binary (.mul (.var 0) (.var 1)) a b)
            (ifEq tag 53 (binary (.cat (.var 0) (.var 1)) a b)
              (ifEq tag 54 (unary DecProg.decP a)
                (ifEq tag 55 (unary (.len (.var 0)) a)
                  (ifEq tag 56 (binary (.div (.var 0) (.var 1)) a b)
                    (ifEq tag 57 (unary InstProg.dP a)
                      (ifEq tag 97 (binary InstProg.instP a b) .zero))))))))))
  let guard := ifEq tag 48 (binary (ifEq₂ (.var 0) (.var 1) .one .zero) a b)
    (ifEq tag 49 (binary (ltP (.var 0) (.var 1)) a b)
      (ifEq tag 52 (binary (.mul (.var 0) (.var 1)) g h) .zero))
  .pr term guard

private def sizeP : Fn 1 := .len (Fn.var 0).fst

/-- Accept exactly when the guard consumes its entire word and evaluates to true.
The inputs are its word code and the assignment `⟪v,⟪u,k⟫⟫`. -/
def testP : Fn 2 :=
  let word : Fn 2 := .var 0
  let table := Fn.call₂ (TableProg.tableP stepP sizeP) (word.len.add .one) (.pr word (.var 1))
  let g := (.call₂ nthP .zero table : Fn 2).snd
  .ite g (ifEq₂ (endOf g) word.len (valueOf g) .zero) .zero

section Model

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest.Selector
open CDEBot.Surface.Wire (hexDigit)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open SubstProg (nthM)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def pack (q x : M) : M := pair q x + 1

private noncomputable def finish (e : M) : M := π₁ (e - 1)

private noncomputable def value (e : M) : M := π₂ (e - 1)

private noncomputable def mapEntry (op : M → M) (a : M) : M :=
  if a = 0 then 0 else pack (finish a) (op (value a))

private noncomputable def mergeEntry (op : M → M → M) (a b : M) : M :=
  if a = 0 then 0 else if b = 0 then 0 else pack (finish b) (op (value a) (value b))

@[simp] private theorem pack_ne_zero (q x : M) : pack q x ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le one_pos le_add_self)

@[simp] private theorem finish_pack (q x : M) : finish (pack q x) = q := by
  simp [finish, pack]

@[simp] private theorem value_pack (q x : M) : value (pack q x) = x := by
  simp [value, pack]

private noncomputable def eqValue (a b : M) : M := if a = b then 1 else 0

private noncomputable def ltValue (a b : M) : M := if a < b then 1 else 0

private noncomputable def instValue (a b : M) : M := InstProg.instP.eval ![a, b]

private noncomputable def diagValue (a : M) : M := InstProg.dP.eval ![a]

private noncomputable def variableEntry (f k u v : M) : M :=
  if f = 0 then 0 else if value f < 3 then
    pack (finish f) (if value f = 0 then v else if value f = 1 then u else k)
  else 0

private theorem byte_eval (w : Bytes) {p : ℕ} (h : p < w.length) :
    InstProg.byteP.eval ![(wordnum w : M), (p : M)] = (w[p].toNat : M) := by
  rw [← InstProg.eval_cast₂, InstProg.byteP_nat w h]

private theorem stepP_eval (p T w k u v : M) (tag : ℕ)
    (hTag : InstProg.byteP.eval ![w, p] = (tag : M)) :
    let a := π₁ (nthM (p + 1) T)
    let b := π₁ (nthM (finish a) T)
    let g := π₂ (nthM (p + 1) T)
    let h := π₂ (nthM (finish g) T)
    stepP.eval ![p, T, pair w (pair v (pair u k))] = pair
      (if tag = 48 then variableEntry (numFieldP.eval ![w, p + 1]) k u v
      else if tag = 49 then pack (p + 1) 0
      else if tag = 50 then mapEntry (· + 1) a
      else if tag = 51 then mergeEntry (· + ·) a b
      else if tag = 52 then mergeEntry (· * ·) a b
      else if tag = 53 then mergeEntry TrialC.wcat a b
      else if tag = 54 then mapEntry TrialC.dec a
      else if tag = 55 then mapEntry TrialC.wlen a
      else if tag = 56 then mergeEntry (· / ·) a b
      else if tag = 57 then mapEntry diagValue a
      else if tag = 97 then mergeEntry instValue a b else 0)
      (if tag = 48 then mergeEntry eqValue a b
      else if tag = 49 then mergeEntry ltValue a b
      else if tag = 52 then mergeEntry (· * ·) g h else 0) := by
  have test (a b : M) : (if a < b then (1 : M) else 0) = 0 ↔ ¬ a < b := by
    by_cases h : a < b <;> simp [h]
  simp only [stepP, entry, endOf, valueOf, variableP, termAt, guardAt, unary, binary,
    WireProg.byteAt, Fn.eval_ite, Fn.eval_var, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_pr,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_one, Fn.eval_zero, Fn.eval_num, Fn.eval_add,
    Fn.eval_sub, Fn.eval_mul, Fn.eval_div, Fn.eval_len, Fn.eval_cat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    InstProg.eval_ifEq, InstProg.eval_ifEq₂, InstProg.eval_ltP, DecProg.decP_eval,
    pi₁_pair, pi₂_pair, hTag, Nat.cast_inj, Nat.cast_one, Nat.cast_zero,
    pack, finish, value, nthM, mapEntry, mergeEntry, variableEntry, eqValue, ltValue,
    instValue, diagValue, test, ite_not]
  rfl

private def assignment (k u v : M) : ℕ → M := cons v (cons u (cons k (fun _ => 0)))

private noncomputable def truthValue (P : Prop) : M :=
  @ite M P (Classical.propDecidable P) 1 0

private noncomputable def readEntry {α : Type} (valid : α → Bool) (eval : α → M) :
    Option (ℕ × α) → M
  | some (q, t) => if valid t then pack (q : M) (eval t) else 0
  | none => 0

private noncomputable def termEntry (ρ : ℕ → M) := readEntry guardTerm (tval (provOps M gsC) ρ)

private noncomputable def formulaEntry (ρ : ℕ → M) :=
  readEntry guardShape (fun g => truthValue (sat (provOps M gsC) ρ g) : Formula → M)

private theorem map_read {α : Type} (valid : α → Bool) (eval : α → M) (op : M → M) (mk : α → α)
    (hValid : ∀ t, valid (mk t) = valid t) (hEval : ∀ t, eval (mk t) = op (eval t))
    (a : Option (ℕ × α)) :
    mapEntry op (readEntry valid eval a) =
      readEntry valid eval (a.map fun (q, t) => (q, mk t)) := by
  rcases a with _ | ⟨q, t⟩
  · simp [readEntry, mapEntry]
  · by_cases h : valid t = true <;> simp [readEntry, mapEntry, hValid, hEval, h]

private theorem merge_read {α β : Type} (valid : α → Bool) (outValid : β → Bool)
    (eval : α → M) (outEval : β → M) (op : M → M → M) (mk : α → α → β)
    (hValid : ∀ t s, outValid (mk t s) = (valid t && valid s))
    (hEval : ∀ t s, outEval (mk t s) = op (eval t) (eval s))
    (a : Option (ℕ × α)) (b : ℕ → Option (ℕ × α)) (fetch : M → M)
    (hFetch : ∀ p : ℕ, fetch (p : M) = readEntry valid eval (b p)) :
    let r := readEntry valid eval a
    mergeEntry op r (fetch (finish r)) =
      readEntry outValid outEval (a.bind fun (q, t) => (b q).map fun (r, s) => (r, mk t s)) := by
  rcases a with _ | ⟨q, t⟩
  · simp [readEntry, mergeEntry]
  rcases hb : b q with _ | ⟨r, s⟩
  · by_cases h : valid t = true <;> simp [readEntry, mergeEntry, hb, h, hFetch]
  · by_cases ht : valid t = true <;> by_cases hs : valid s = true <;>
      simp [readEntry, mergeEntry, hb, hValid, hEval, ht, hs, hFetch]

private theorem variable_read (k u v : M) (w : Bytes) (p : ℕ) :
    variableEntry (numFieldP.eval ![(wordnum w : M), (p : M)]) k u v =
      termEntry (assignment k u v) ((Wire.numField w p).map fun (q, i) => (q, .var i)) := by
  rw [← InstProg.eval_cast₂, WireProg.numFieldP_nat]
  rcases h : Wire.numField w p with _ | ⟨q, i⟩
  · simp [WireProg.optNN, variableEntry, termEntry, readEntry]
  · have hCast : ((WireProg.optNN (some (q, i)) : ℕ) : M) = pack (q : M) (i : M) := by
      simp [WireProg.optNN, pack, nat_cast_pair]
    rw [hCast]
    have hLt : (i : M) < 3 ↔ i < 3 := by exact Nat.cast_lt
    by_cases h : i < 3
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;>
        simp [variableEntry, hLt, termEntry, readEntry, guardTerm, tval, assignment] <;> norm_num
    · simp [variableEntry, termEntry, readEntry, guardTerm, hLt, h]

private theorem term_head {c : UInt8} {t : Term} (ht : guardTerm t = true)
    (hc : t.encode.head? = some c) : c.toNat ∈ [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97] := by
  cases t <;>
    simp_all [guardTerm, Term.encode, List.mem_cons]
  all_goals subst c; decide

private theorem formula_head {c : UInt8} {g : Formula} (hg : guardShape g = true)
    (hc : g.encode.head? = some c) : c.toNat ∈ [48, 49, 52] := by
  cases g <;>
    simp_all [guardShape, Formula.encode, List.mem_cons]
  all_goals subst c; decide

private theorem truthValue_and (P Q : Prop) :
    (truthValue (P ∧ Q) : M) = truthValue P * truthValue Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [truthValue, hP, hQ]

private theorem byte_of_value (c : UInt8) (n : ℕ) (h : c.toNat = n) : c = UInt8.ofNat n := by
  rw [← h, UInt8.ofNat_toNat]

private theorem step_matches_reading (k u v : M) (w : Bytes) (T : M) (f p : ℕ)
    (hp : p < w.length)
    (hTerm : ∀ j : ℕ, π₁ (nthM (j : M) T) = termEntry (assignment k u v)
      (Reader.readTerm w [] [] f j 0))
    (hFormula : ∀ j : ℕ, π₂ (nthM (j : M) T) = formulaEntry (assignment k u v)
      (Reader.readFormula w [] [] f j 0)) :
    stepP.eval ![(p : M), T, pair (wordnum w : M) (pair v (pair u k))] = pair
      (termEntry (assignment k u v) (Reader.readTerm w [] [] (f + 1) p 0))
      (formulaEntry (assignment k u v) (Reader.readFormula w [] [] (f + 1) p 0)) := by
  let ρ := assignment k u v
  let t (j : ℕ) := Reader.readTerm w [] [] f j 0
  let g (j : ℕ) := Reader.readFormula w [] [] f j 0
  let t0 := π₁ (nthM ((p : M) + 1) T)
  let g0 := π₂ (nthM ((p : M) + 1) T)
  have ht0 : t0 = termEntry ρ (t (p + 1)) := by
    simpa only [t0, Nat.cast_add, Nat.cast_one] using hTerm (p + 1)
  have hg0 : g0 = formulaEntry ρ (g (p + 1)) := by
    simpa only [g0, Nat.cast_add, Nat.cast_one] using hFormula (p + 1)
  have hVar := variable_read k u v w (p + 1)
  rw [Nat.cast_add, Nat.cast_one] at hVar
  have mapT (mk : Term → Term) (op : M → M)
      (hv : ∀ a, guardTerm (mk a) = guardTerm a)
      (he : ∀ a, tval (provOps M gsC) ρ (mk a) = op (tval (provOps M gsC) ρ a)) :
      mapEntry op t0 = termEntry ρ ((t (p + 1)).map fun (q, a) => (q, mk a)) := by
    rw [ht0]
    exact map_read guardTerm _ op mk hv he _
  have mergeT (mk : Term → Term → Term) (op : M → M → M)
      (hv : ∀ a b, guardTerm (mk a b) = (guardTerm a && guardTerm b))
      (he : ∀ a b, tval (provOps M gsC) ρ (mk a b) =
        op (tval (provOps M gsC) ρ a) (tval (provOps M gsC) ρ b)) :
      mergeEntry op t0 (π₁ (nthM (finish t0) T)) =
        termEntry ρ ((t (p + 1)).bind fun (q, a) => (t q).map fun (r, b) => (r, mk a b)) := by
    rw [ht0]
    exact merge_read guardTerm guardTerm _ _ op mk hv he _ t (fun j => π₁ (nthM j T)) hTerm
  have mergeF (mk : Term → Term → Formula) (op : M → M → M)
      (hv : ∀ a b, guardShape (mk a b) = (guardTerm a && guardTerm b))
      (he : ∀ a b, truthValue (sat (provOps M gsC) ρ (mk a b)) =
        op (tval (provOps M gsC) ρ a) (tval (provOps M gsC) ρ b)) :
      mergeEntry op t0 (π₁ (nthM (finish t0) T)) =
        formulaEntry ρ ((t (p + 1)).bind fun (q, a) => (t q).map fun (r, b) => (r, mk a b)) := by
    rw [ht0]
    exact merge_read guardTerm guardShape _ _ op mk hv he _ t (fun j => π₁ (nthM j T)) hTerm
  have hAnd : mergeEntry (· * ·) g0 (π₂ (nthM (finish g0) T)) =
      formulaEntry ρ ((g (p + 1)).bind fun (q, a) => (g q).map fun (r, b) => (r, .and a b)) := by
    rw [hg0]
    exact merge_read guardShape guardShape _ _ (· * ·) Formula.and (fun _ _ => rfl)
      (fun a b => truthValue_and (sat (provOps M gsC) ρ a) (sat (provOps M gsC) ρ b)) _ g
      (fun j => π₂ (nthM j T)) hFormula
  have hAdd := mergeT Term.add (· + ·) (fun _ _ => rfl) (fun _ _ => rfl)
  have hMul := mergeT Term.mul (· * ·) (fun _ _ => rfl) (fun _ _ => rfl)
  have hCat := mergeT Term.cat TrialC.wcat (fun _ _ => rfl)
    (fun _ _ => provOps_gsC_cat _ _)
  have hQuot := mergeT Term.quot (· / ·) (fun _ _ => rfl)
    (fun _ _ => Verifier.provOps_quot graphProvider_gsC concreteOps_gsC _ _)
  have hInst := mergeT Term.inst instValue (fun _ _ => rfl)
    (fun _ _ => Verifier.provOps_inst graphProvider_gsC concreteOps_gsC _ _)
  have hSucc := mapT Term.succ (· + 1) (fun _ => rfl) (fun _ => rfl)
  have hDec := mapT Term.dec TrialC.dec (fun _ => rfl) (fun _ => provOps_gsC_dec _)
  have hLen := mapT Term.len TrialC.wlen (fun _ => rfl)
    (fun _ => Verifier.provOps_len graphProvider_gsC concreteOps_gsC _)
  have hDiag := mapT Term.d diagValue (fun _ => rfl) (fun _ => provOps_gsC_d _)
  have hEq := mergeF Formula.eq eqValue (fun _ _ => rfl) (by
    intro a b
    by_cases h : tval (provOps M gsC) ρ a = tval (provOps M gsC) ρ b <;>
      simp [truthValue, eqValue, sat, h])
  have hLt := mergeF Formula.lt ltValue (fun _ _ => rfl) (by
    intro a b
    by_cases h : tval (provOps M gsC) ρ a < tval (provOps M gsC) ρ b <;>
      simp [truthValue, ltValue, sat, h])
  let c := w[p]
  have hc : w[p]? = some c := List.getElem?_eq_getElem hp
  have hHead : (w.drop p).head? = some c := by rwa [List.head?_drop]
  have badTerm (h : c.toNat ∉ [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97]) :
      termEntry ρ (Reader.readTerm w [] [] (f + 1) p 0) = 0 := by
    rcases hd : Reader.readTerm w [] [] (f + 1) p 0 with _ | ⟨q, a⟩
    · rfl
    by_cases ha : guardTerm a = true
    · have he := readTerm_exact w _ _ _ _ _ hd
      have hTag : a.encode.head? = some c := by
        have hn : a.encode ≠ [] := by cases a <;> simp [Term.encode]
        cases hh : a.encode.head? with
        | none => exact (hn (List.head?_eq_none_iff.mp hh)).elim
        | some b => simpa [he, hh] using hHead
      exact (h (term_head ha hTag)).elim
    · simp [termEntry, readEntry, ha]
  have badFormula (h : c.toNat ∉ [48, 49, 52]) :
      formulaEntry ρ (Reader.readFormula w [] [] (f + 1) p 0) = 0 := by
    rcases hd : Reader.readFormula w [] [] (f + 1) p 0 with _ | ⟨q, a⟩
    · rfl
    by_cases ha : guardShape a = true
    · have he := readFormula_exact w _ _ _ _ _ hd
      have hTag : a.encode.head? = some c := by
        have hn : a.encode ≠ [] := by cases a <;> simp [Formula.encode]
        cases hh : a.encode.head? with
        | none => exact (hn (List.head?_eq_none_iff.mp hh)).elim
        | some b => simpa [he, hh] using hHead
      exact (h (formula_head ha hTag)).elim
    · simp [formulaEntry, readEntry, ha]
  rw [stepP_eval _ _ _ _ _ _ c.toNat (byte_eval w hp)]
  rw [← show t0 = π₁ (nthM ((p : M) + 1) T) from rfl,
    ← show g0 = π₂ (nthM ((p : M) + 1) T) from rfl]
  apply congrArg₂ pair
  · by_cases h : c.toNat ∈ [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h <;>
        have hc' := byte_of_value c _ h <;>
        rw [hc'] at hc ⊢ <;>
        simp only [UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ↓reduceIte,
          hVar, hSucc, hAdd, hMul, hCat, hDec, hLen, hQuot, hDiag, hInst,
          Reader.readTerm, hc, hexDigit, Option.pure_def, Option.bind_eq_bind, Option.map_eq_bind,
          Function.comp_def, t, ρ] <;> try rfl
      all_goals norm_num [hexDigit, UInt8.le_iff_toNat_le, hVar, hSucc, hAdd, hMul, hCat, hDec,
        hLen, hQuot, hDiag, hInst, t, ρ, termEntry, readEntry, guardTerm, tval]
    · rw [badTerm h]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h97⟩ := h
      simp [h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h97]
  · by_cases h : c.toNat ∈ [48, 49, 52]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;>
        have hc' := byte_of_value c _ h <;>
        rw [hc'] at hc ⊢ <;>
        simp only [UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ↓reduceIte,
          hEq, hLt, hAnd, Reader.readFormula, hc, Option.pure_def, Option.bind_eq_bind,
          Option.map_eq_bind, Function.comp_def, t, g, ρ] <;> try rfl
      all_goals norm_num [hexDigit, UInt8.le_iff_toNat_le, hEq, hLt, hAnd, t, g, ρ]
    · rw [badFormula h]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨h48, h49, h52⟩ := h
      simp [h48, h49, h52]

private theorem sizeP_eval (w : Bytes) (env : M) :
    TableProg.sizeM sizeP (pair (wordnum w : M) env) = (w.length : M) := by
  simpa only [TableProg.sizeM, sizeP, Fn.eval_len, Fn.eval_fst, Fn.eval_var,
    Matrix.cons_val_zero, pi₁_pair] using (TrialC.isWord_cast (V := M) w).2

private theorem table_matches_reading (k u v : M) (w : Bytes) (f : ℕ) :
    let data := pair (wordnum w : M) (pair v (pair u k))
    let T := TableProg.tableM stepP sizeP (f : M) data
    ∀ p : ℕ, (π₁ (nthM (p : M) T) = termEntry (assignment k u v) (Reader.readTerm w [] [] f p 0)) ∧
      (π₂ (nthM (p : M) T) = formulaEntry (assignment k u v) (Reader.readFormula w [] [] f p 0)) := by
  let data := pair (wordnum w : M) (pair v (pair u k))
  have hSize : TableProg.sizeM sizeP data = (w.length : M) := sizeP_eval _ _
  dsimp only
  induction f with
  | zero =>
    intro p
    simp only [Nat.cast_zero, TableProg.nthM_tableM_zero, SubstProg.pi₁_zero_model,
      SubstProg.pi₂_zero_model, Reader.readTerm, Reader.readFormula, termEntry, formulaEntry,
      readEntry, and_self]
  | succ f ih =>
    intro p
    by_cases hp : p < w.length
    · have hp' : (p : M) < TableProg.sizeM sizeP data := by rw [hSize]; exact Nat.cast_lt.mpr hp
      rw [Nat.cast_succ, TableProg.nthM_tableM_succ stepP sizeP hp']
      rw [TableProg.stepM, step_matches_reading k u v w _ f p hp
        (fun j => (ih j).1) (fun j => (ih j).2)]
      simp only [pi₁_pair, pi₂_pair, and_self]
    · have hp' : TableProg.sizeM sizeP data ≤ (p : M) := by
        rw [hSize]; exact Nat.cast_le.mpr (Nat.le_of_not_gt hp)
      have hNone : w[p]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hp)
      rw [TableProg.nthM_tableM_ge stepP sizeP hp']
      simp only [SubstProg.pi₁_zero_model, SubstProg.pi₂_zero_model, Reader.readTerm,
        Reader.readFormula, hNone, termEntry, formulaEntry, readEntry, and_self]

/-- The guard evaluator agrees with the surface guard grammar and its interpretation in every
PA model, with the installed arithmetic operations. A malformed or false guard returns zero. -/
theorem testP_iff (k u v : M) (w : Bytes) :
    testP.eval ![(wordnum w : M), pair v (pair u k)] ≠ 0 ↔
      ∃ g, readFormulaAll w = some g ∧ guardShape g = true ∧
        sat (provOps M gsC) (cons v (cons u (cons k (fun _ => 0)))) g := by
  let ρ := assignment k u v
  let data := pair (wordnum w : M) (pair v (pair u k))
  let f := w.length + 1
  let g := π₂ (nthM 0 (TableProg.tableM stepP sizeP (f : M) data))
  have hLen := (TrialC.isWord_cast (V := M) w).2
  have hEntry : g = formulaEntry ρ (Reader.readFormula w [] [] f 0 0) := by
    simpa only [Nat.cast_zero] using (table_matches_reading k u v w f 0).2
  have hEval : testP.eval ![(wordnum w : M), pair v (pair u k)] =
      if g = 0 then 0 else if finish g = (w.length : M) then value g else 0 := by
    simp only [testP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_pr, Fn.eval_var, Fn.eval_len,
      Fn.eval_add, Fn.eval_one, Fn.eval_zero, Fn.eval_snd, Fn.eval_fst, Fn.eval_sub,
      Matrix.cons_val_zero, Matrix.cons_val_one, InstProg.eval_ifEq₂, hLen, g, f, data,
      finish, value, TableProg.tableM, nthM, endOf, valueOf, Nat.cast_add, Nat.cast_one]
  rw [hEval, hEntry]
  unfold readFormulaAll
  rcases hRead : Reader.readFormula w [] [] f 0 0 with _ | ⟨q, guard⟩
  · simp [f, hRead, formulaEntry, readEntry]
  by_cases hEnd : q = w.length <;> by_cases hShape : guardShape guard = true <;>
    by_cases hTruth : sat (provOps M gsC) (cons v (cons u (cons k (fun _ => 0)))) guard <;>
    simp [hRead, formulaEntry, readEntry, hEnd, hShape, truthValue, hTruth, ρ, assignment]

/-- The arithmetic test reads exactly a well-formed, true guard encoded by its surface syntax. -/
@[headline] theorem testP_iff_encoded (k u v : M) (w : Bytes) :
    testP.eval ![(wordnum w : M), pair v (pair u k)] ≠ 0 ↔
      ∃ g, guardShape g = true ∧ g.encode = w ∧
        sat (provOps M gsC) (cons v (cons u (cons k (fun _ => 0)))) g := by
  rw [testP_iff]
  constructor
  · rintro ⟨g, hd, hShape, hTruth⟩
    exact ⟨g, hShape, (readFormulaAll_eq_some_iff.mp hd).1.symm, hTruth⟩
  · rintro ⟨g, hShape, rfl, hTruth⟩
    exact ⟨g, Abstract.readFormulaAll_encode ((Lob.Formula.noParam_iff _).mp
      (guardShape_noParam hShape)), hShape, hTruth⟩

end Model

end CDEBot.Arith.SelectorGuard
