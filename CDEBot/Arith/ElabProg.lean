import CDEBot.Arith.GoalProg
import CDEBot.Arith.GoalModel
import CDEBot.Arith.ContextualWordModel
import CDEBot.Arith.ReadEntryModel
import CDEBot.Arith.ValueProg
import CDEBot.Arith.Verifier

/-!
# The contextual decoder as a program (M21c)

The suffix after the first `@` uses the closed decoder. The prefix acts from right to left
on its end. Instantiation uses the M18 machine and ground comparisons use `tevalP`.
-/

namespace CDEBot.Arith.ElabProg

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open CDEBot.Lob
open InstProg (ifEq ifEq₂ ltP eval_ifEq_nat eval_ifEq₂_nat eval_ltP_nat wordC numcodeP
  eval_num_nat eval_wordC_nat)
open ReadProg (optW)
open WireProg (sliceP sliceP_nat sepP sepP_nat)
open TextProg (dropWordP dropWordP_nat sliceP_end_nat foldWordRP foldWordRP_nat)
open TrialC (fsub_nat wlen_wordnum)

/-- A subexpression table lookup (inputs word and byte position). -/
private def subExprP (sort : ℕ) : Fn 2 :=
  let w : Fn 2 := .var 0
  let n := w.len.add .one
  let t := Fn.call₂ (TableProg.tableP ReadProg.stepP ReadProg.sizeP) n
    (.pr w (.pr .zero (wordC [])))
  .call₂ SubstProg.nthP ((.num 2 : Fn 2).mul ((.var 1 : Fn 2).mul n) |>.add (.num sort)) t

private theorem subExprP_nat (w : Bytes) (p sort : ℕ) (hs : sort < 2) :
    (subExprP sort).eval ![wordnum w, p] =
      ReadProg.entry w [] [] (w.length + 1) p 0 sort := by
  simpa [subExprP, ReadProg.xIn, ReadProg.dsCode, InstProg.encL, wlen_wordnum, eval_wordC_nat] using
    ReadProg.table_nat w [] [] (w.length + 1) p 0 sort hs (by omega)

/-- A term beginning at the end of `pre`, followed by any suffix. -/
private theorem termAt_nat (pre suf : Bytes) (t : Term) (ht : t.noParam = true) :
    (subExprP 0).eval ![wordnum (pre ++ t.encode ++ suf), pre.length] =
      pair (pre.length + t.encode.length) (wordnum t.encode) + 1 := by
  rw [subExprP_nat _ _ _ (by decide)]
  have h := Abstract.readTerm_encode (pre ++ t.encode ++ suf) t ((Term.noParam_iff _).mp ht)
    ((pre ++ t.encode ++ suf).length + 1) pre.length 0 suf
    (by simp [List.append_assoc]) (by simp only [List.length_append]; omega)
  simp only [ReadProg.entry, h, ReadProg.optT, ↓reduceIte]

private theorem formulaAt_nat (pre suf : Bytes) (f : Formula) (hf : f.noParam = true) :
    (subExprP 1).eval ![wordnum (pre ++ f.encode ++ suf), pre.length] =
      pair (pre.length + f.encode.length) (wordnum f.encode) + 1 := by
  rw [subExprP_nat _ _ _ (by decide)]
  have h := Abstract.readFormula_encode (pre ++ f.encode ++ suf) f (InstProg.fNoParam_of_noParam hf)
    ((pre ++ f.encode ++ suf).length + 1) pre.length 0 suf
    (by simp [List.append_assoc]) (by simp only [List.length_append]; omega)
  simp only [ReadProg.entry, h, ReadProg.optF, ↓reduceIte, Nat.one_ne_zero]

private def dropFn {k : ℕ} (w : Fn k) (p : ℕ) : Fn k :=
  dropWordP w (.num p)

private theorem dropFn_nat {k : ℕ} (w : Fn k) (p : ℕ) (v : Fin k → ℕ) (s : Bytes)
    (hw : w.eval v = wordnum s) : (dropFn w p).eval v = wordnum (s.drop p) := by
  rw [dropFn, dropWordP_nat _ _ _ _ hw, eval_num_nat]

private def tagP (i : ℕ) : Fn 1 := .call₂ InstProg.byteP (.var 0) (.num i)

private theorem tagP_zero (b : UInt8) (w : Bytes) :
    (tagP 0).eval ![wordnum (b :: w)] = b.toNat := by
  exact InstProg.byteP_nat (b :: w) (p := 0) (by simp)

private theorem tagP_one (a b : UInt8) (w : Bytes) :
    (tagP 1).eval ![wordnum (a :: b :: w)] = b.toNat := by
  exact InstProg.byteP_nat (a :: b :: w) (p := 1) (by simp)

private def instantiateEndP : Fn 2 :=
  let f : Fn 2 := .var 0
  ifEq (.call₁ (tagP 0) f) 54 (.add (.call₂ GoalProg.instTP (dropFn f 1) (.var 1)) .one) .zero

private def instantiateEnd (t : Term) : Formula → Option Formula
  | .all b => some (b.instantiate t)
  | _ => none

private theorem instantiateEndP_nat (f : Formula) (hf : f.noParam = true) (t : Term)
    (ht : t.scope = 0) :
    instantiateEndP.eval ![wordnum f.encode, wordnum t.encode] =
      optW Formula.encode (instantiateEnd t f) := by
  cases f <;> try (solve | simp [instantiateEndP, instantiateEnd, Formula.encode,
    tagP_zero, optW])
  case all b =>
    have h : (dropFn (.var 0) 1 : Fn 2).eval ![wordnum (54 :: b.encode), wordnum t.encode] =
        wordnum b.encode := by
      rw [dropFn_nat _ _ _ (54 :: b.encode) rfl]
      rfl
    simp [instantiateEndP, instantiateEnd, Formula.encode, tagP_zero, optW, h,
      GoalProg.instTP_nat b hf t ht]


private def comparisonEndP : Fn 1 :=
  let w : Fn 1 := .var 0
  let a := (Fn.call₂ (subExprP 0) w (.num 2)).sub .one
  let b := (Fn.call₂ (subExprP 0) w a.fst).sub .one
  let x := Fn.call₁ ValueProg.tevalP a.snd
  let y := Fn.call₁ ValueProg.tevalP b.snd
  let r := (dropWordP w b.fst).add .one
  let tag := Fn.call₁ (tagP 1) w
  ifEq tag 48 (ifEq₂ x y r .zero) (ifEq tag 49 (.ite (ltP x y) r .zero) .zero)

private theorem comparisonEnd_pair (j : UInt8) (a b : Term) (r : Formula)
    (ha : a.noParam = true) (hb : b.noParam = true) :
    comparisonEndP.eval ![wordnum ([51, j] ++ a.encode ++ b.encode ++ r.encode)] =
      if j = 48 then (if teval a = teval b then wordnum r.encode + 1 else 0)
      else if j = 49 then (if teval a < teval b then wordnum r.encode + 1 else 0) else 0 := by
  let w : Bytes := [51, j] ++ a.encode ++ b.encode ++ r.encode
  change comparisonEndP.eval ![wordnum w] = _
  have h₁ : (subExprP 0).eval ![wordnum w, 2] =
      pair (2 + a.encode.length) (wordnum a.encode) + 1 := by
    simpa only [w, List.append_assoc, List.length_cons, List.length_nil] using
      termAt_nat [51, j] (b.encode ++ r.encode) a ha
  have h₂ : (subExprP 0).eval ![wordnum w, 2 + a.encode.length] =
      pair (2 + a.encode.length + b.encode.length) (wordnum b.encode) + 1 := by
    simpa only [w, List.length_append, List.length_cons, List.length_nil] using
      termAt_nat ([51, j] ++ a.encode) r.encode b hb
  have hd : w.drop (2 + a.encode.length + b.encode.length) = r.encode := by
    rw [show 2 + a.encode.length + b.encode.length = ([51, j] ++ a.encode ++ b.encode).length
      by simp only [List.length_append, List.length_cons, List.length_nil]]
    simp [w]
  have htag : (tagP 1).eval ![wordnum w] = j.toNat := by
    exact tagP_one 51 j (a.encode ++ b.encode ++ r.encode)
  have h48 : j.toNat = 48 ↔ j = 48 := by
    change j.toNat = (48 : UInt8).toNat ↔ _
    exact UInt8.toNat_inj
  have h49 : j.toNat = 49 ↔ j = 49 := by
    change j.toNat = (49 : UInt8).toNat ↔ _
    exact UInt8.toNat_inj
  let next := (Fn.call₂ (subExprP 0) (.var 0)
    ((Fn.call₂ (subExprP 0) (.var 0) (.num 2) : Fn 1).sub .one).fst).sub .one
  have hp : next.fst.eval ![wordnum w] = 2 + a.encode.length + b.encode.length := by
    simp [next, h₁, h₂]
  have hr : (dropWordP (.var 0) next.fst).eval ![wordnum w] = wordnum r.encode := by
    rw [dropWordP_nat _ _ _ w rfl, hp, hd]
  dsimp only [next] at hr
  simp only [comparisonEndP, eval_ifEq_nat, eval_ifEq₂_nat, eval_ltP_nat, Fn.eval_ite,
    Fn.eval_call₂, Fn.eval_call₁, Fn.eval_add, Fn.eval_sub, Fn.eval_one, Fn.eval_zero,
    Fn.eval_var, Fn.eval_fst, Fn.eval_snd, Matrix.cons_val_zero, eval_num_nat, htag, h48, h49,
    h₁, h₂, fsub_nat, Nat.add_sub_cancel, pi₁_pair, pi₂_pair, ValueProg.tevalP_nat, hr]
  by_cases h : teval a < teval b <;> simp [h]


private def dischargeP : Fn 1 :=
  ifEq (.call₁ (tagP 0) (.var 0)) 51 comparisonEndP .zero

private def dischargeEnd : Formula → Option Formula
  | .imp (.eq a b) r => if teval a = teval b then some r else none
  | .imp (.lt a b) r => if teval a < teval b then some r else none
  | _ => none

private theorem dischargeP_nat (f : Formula) (hf : f.noParam = true) :
    dischargeP.eval ![wordnum f.encode] = optW Formula.encode (dischargeEnd f) := by
  cases f <;> try (solve | simp [dischargeP, dischargeEnd, Formula.encode,
    tagP_zero, optW])
  case imp ante r =>
    suffices comparisonEndP.eval ![wordnum (51 :: (ante.encode ++ r.encode))] =
        optW Formula.encode (dischargeEnd (.imp ante r)) by
      simpa [dischargeP, eval_ifEq_nat, Formula.encode, tagP_zero]
    cases ante <;> simp only [dischargeEnd, Formula.encode, optW.eq_1]
    case eq a b =>
      simp only [Formula.noParam, Bool.and_eq_true] at hf
      split_ifs <;> simpa [List.append_assoc, *, optW] using
        comparisonEnd_pair 48 a b r hf.1.1 hf.1.2
    case lt a b =>
      simp only [Formula.noParam, Bool.and_eq_true] at hf
      split_ifs <;> simpa [List.append_assoc, *, optW] using
        comparisonEnd_pair 49 a b r hf.1.1 hf.1.2
    all_goals simp [comparisonEndP, tagP_one]


private def projectEndP : Fn 1 :=
  let w : Fn 1 := .var 0
  ifEq (.call₁ (tagP 0) w) 52 (.add (.snd (.sub (.call₂ (subExprP 1) w .one) .one)) .one) .zero

private theorem projectEndP_nat (f : Formula) (hf : f.noParam = true) :
    projectEndP.eval ![wordnum f.encode] =
      optW Formula.encode (match f with | .and l _ => some l | _ => none) := by
  cases f <;> try (solve | simp [projectEndP, Formula.encode, tagP_zero, optW])
  case and l r =>
    simp only [Formula.noParam, Bool.and_eq_true] at hf
    have h : (subExprP 1).eval ![wordnum (52 :: (l.encode ++ r.encode)), 1] =
        pair (1 + l.encode.length) (wordnum l.encode) + 1 :=
      formulaAt_nat [52] r.encode l hf.1
    simp [projectEndP, Formula.encode, tagP_zero, optW, h]

/-- One contextual instruction (inputs frame, instruction byte, end code). -/
def elabStepP : Fn 3 :=
  let x : Fn 3 := .var 0
  let i : Fn 3 := .var 1
  let f : Fn 3 := .var 2
  ifEq i 115 (.call₂ instantiateEndP f (.call₁ NameProg.nameP x.fst))
    (ifEq i 97 (.call₂ instantiateEndP f (.call₁ NameProg.nameP x.snd))
      (ifEq i 98 (.call₂ instantiateEndP f (.call₁ numcodeP (.call₁ BetaProg.betaP x.fst)))
        (ifEq i 100 (.call₁ dischargeP f) (ifEq i 112 (.call₁ projectEndP f) .zero))))

theorem elabStepP_nat (x : Frame) (i : UInt8) (f : Formula) (hf : f.noParam = true) :
    elabStepP.eval ![pair (wordnum x.1) (wordnum x.2), i.toNat, wordnum f.encode] =
      optW Formula.encode (elabStep x.1 x.2 i f) := by
  have he (n : UInt8) : i.toNat = n.toNat ↔ i = n := UInt8.toNat_inj
  simp only [elabStepP, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, eval_ifEq_nat, NameProg.nameP_nat,
    InstProg.numcodeP_nat,
    BetaProg.betaP_nat, instantiateEndP_nat _ hf _ (Term.scope_name x.1),
    instantiateEndP_nat _ hf _ (Term.scope_name x.2),
    instantiateEndP_nat _ hf _ (Term.scope_num _), dischargeP_nat _ hf, projectEndP_nat _ hf]
  by_cases h₁ : i = 115
  · subst i; cases f <;> simp [elabStep, instantiateEnd]
  by_cases h₂ : i = 97
  · subst i; cases f <;> simp [elabStep, instantiateEnd]
  by_cases h₃ : i = 98
  · subst i; cases f <;> simp [elabStep, instantiateEnd]
  by_cases h₄ : i = 100
  · subst i; cases f <;> rfl
  by_cases h₅ : i = 112
  · subst i; cases f <;> rfl
  have e₁ : i.toNat ≠ 115 := fun h => h₁ ((he 115).1 h)
  have e₂ : i.toNat ≠ 97 := fun h => h₂ ((he 97).1 h)
  have e₃ : i.toNat ≠ 98 := fun h => h₃ ((he 98).1 h)
  have e₄ : i.toNat ≠ 100 := fun h => h₄ ((he 100).1 h)
  have e₅ : i.toNat ≠ 112 := fun h => h₅ ((he 112).1 h)
  simp [elabStep, h₁, h₂, h₃, h₄, h₅, e₁, e₂, e₃, e₄, e₅, optW]

private theorem elabStep_noParam (s t : Bytes) (i : UInt8) (f g : Formula)
    (hf : f.noParam = true) (he : elabStep s t i f = some g) : g.noParam = true := by
  unfold elabStep at he
  split at he
  · cases f <;> simp only [Option.some.injEq, reduceCtorEq] at he
    subst g
    apply Formula.noParam_instantiate (by simpa only [Formula.noParam] using hf)
    split_ifs <;> simp [Term.noParam_num]
  · split at he
    · cases f <;> try simp at he
      rename_i p r
      cases p <;> simp at he
      all_goals simp_all [Formula.noParam]
    · split at he
      · cases f <;> simp_all [Formula.noParam]
      · contradiction

private noncomputable def elabState (x : Frame) (f : Option Formula) : ℕ :=
  pair (pair (wordnum x.1) (wordnum x.2)) (optW Formula.encode f)

private def elabFoldStepP : Fn 2 :=
  let s : Fn 2 := .var 0
  let f := s.snd
  .ite f (.pr s.fst (.call₃ elabStepP s.fst (.var 1) (.sub f .one))) s

private theorem elabFold_nat (x : Frame) (u : Bytes) (f : Option Formula)
    (h : ∀ g ∈ f, g.noParam = true) :
    u.foldr (fun b a => elabFoldStepP.eval ![a, b.toNat]) (elabState x f) =
      elabState x (u.foldr (fun b a => a.bind (elabStep x.1 x.2 b)) f) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.foldr_cons, ih, List.foldr_cons]
    have hn : ∀ g ∈ u.foldr (fun b a => a.bind (elabStep x.1 x.2 b)) f, g.noParam = true := by
      clear ih
      induction u with
      | nil => exact h
      | cons i u ihu =>
        intro g hg
        simp only [List.foldr_cons, Option.mem_def, Option.bind_eq_some_iff] at hg
        obtain ⟨p, hp, hg⟩ := hg
        exact elabStep_noParam _ _ _ _ _ (ihu p hp) hg
    cases he : u.foldr (fun b a => a.bind (elabStep x.1 x.2 b)) f with
    | none => simp [elabFoldStepP, elabState, optW]
    | some g =>
      have hg := elabStepP_nat x b g (hn g he)
      simp only [elabFoldStepP, elabState, optW.eq_2, Fn.eval_ite, Fn.eval_pr, Fn.eval_call₃,
        Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, TrialC.fsub_nat, Nat.add_sub_cancel, pi₁_pair, pi₂_pair,
        Nat.add_one_ne_zero, ↓reduceIte, hg, Option.bind_some]

/-- The data common to the closed and contextual decoder (verifier code and registry code). -/
noncomputable def checkData (vf : Formula) (gs : List Formula) : ℕ :=
  pair (wordnum vf.encode) (TrProg.gsCode gs)

/-- The code of a frame. -/
noncomputable def frameCode (x : Frame) : ℕ := pair (wordnum x.1) (wordnum x.2)

/-- Closed decoding with the verifier and registry codes in one argument. -/
noncomputable def closedP (pad : Bool) : Fn 2 :=
  .call₁ (CertProg.decodeCP pad) (.pr (.var 0) (.var 1))

theorem closedP_nat (pad : Bool) (w : Bytes) (vf : Formula) (gs : List Formula) :
    (closedP pad).eval ![wordnum w, checkData vf gs] =
      optW Formula.encode (decode w vf gs pad) := by
  exact CertProg.decodeCP_nat pad w vf gs

/-- Contextual decoding (inputs certificate code, checker data, frame code). -/
noncomputable def elaborateP : Fn 3 :=
  let w : Fn 3 := .var 0
  let n := Fn.call₃ sepP w .zero (.num 64)
  let u := Fn.call₃ sliceP w .zero n
  let raw := dropWordP w (.add n .one)
  let r := Fn.call₂ (closedP false) raw (.var 1)
  ifEq₂ n w.len .zero (.snd (.call₂ (foldWordRP elabFoldStepP) u (.pr (.var 2) r)))

theorem elaborateP_nat (w : Bytes) (x : Frame) (vf : Formula) (gs : List Formula) :
    elaborateP.eval ![wordnum w, checkData vf gs, frameCode x] =
      optW Formula.encode (elaborate w x.1 x.2 vf gs) := by
  let n := sep w 0 64
  have hn : sepP.eval ![wordnum w, 0, 64] = n := sepP_nat w 0 64
  have hd : ∀ g ∈ decode (w.drop (n + 1)) vf gs false, g.noParam = true := by
    intro g hg
    exact Verifier.noParam_of_fNoParam (Verifier.cert_end (Abstract.cert_of_decode hg)).1
  have hd' : (dropWordP (.var 0)
      (.add (.call₃ sepP (.var 0) .zero (.num 64)) .one) : Fn 3).eval
      ![wordnum w, checkData vf gs, frameCode x] = wordnum (w.drop (n + 1)) := by
    rw [dropWordP_nat _ _ _ w (by simp)]
    simp [hn]
  have hu : (Fn.call₃ sliceP (.var 0) .zero
      (.call₃ sepP (.var 0) .zero (.num 64)) : Fn 3).eval
      ![wordnum w, checkData vf gs, frameCode x] = wordnum (w.take n) := by
    simp only [Fn.eval_call₃, Fn.eval_var, Fn.eval_zero, Matrix.cons_val_zero, eval_num_nat, hn,
      sliceP_nat, List.drop_zero, Nat.sub_zero]
  by_cases h : n = w.length
  · simp [elaborateP, wlen_wordnum, hn, elaborate, ← show n = sep w 0 64 from rfl,
      h, optW]
  simp only [elaborateP, eval_ifEq₂_nat, Fn.eval_len, wlen_wordnum, hu, Fn.eval_call₃,
    Fn.eval_var, Fn.eval_zero, Matrix.cons_val_zero, eval_num_nat, hn, h, ↓reduceIte,
    Fn.eval_snd, Fn.eval_call₂, Fn.eval_pr, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, closedP_nat, hd', foldWordRP_nat]
  change π₂ ((w.take n).foldr (fun b a => elabFoldStepP.eval ![a, b.toNat])
    (elabState x (decode (w.drop (n + 1)) vf gs false))) = _
  rw [elabFold_nat _ _ _ hd]
  simp [elabState, elaborate, ← show n = sep w 0 64 from rfl, h]

section Model

open TrialC (IsWord byteM isWord_cast isWord_wcat wcat wlen)
open InstProg (fPrintM numcodeM WordSlots BlockSlots isWord_fPrintM isBlock_numcodeM
  fPrintM_succ eval_ifEq eval_ifEq₂)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open TrialC (HasAt HasAt.of_wcat_left HasAt.of_wcat_right hasAt_wcat_left hasAt_wcat_right
  hasAt_self wlen_wcat wcat_assoc byteM_cast byteM_wcat_left)
open ReadProg (ReadBlock readEntryM readEntryM_depth_zero)

private theorem subExprP_readBlock (s : ℕ) {w p B : V}
    (hB : ReadBlock (s : V) B) (hAt : HasAt w B p) :
    (subExprP s).eval ![w, p] = pair (p + wlen B) B + 1 := by
  have hlen : wlen B ≤ wlen w + 1 := (le_add_self.trans hAt.1).trans (by
    rw [add_comm]; exact le_add_self)
  have he := hB.2.2 w p 0 (wlen w + 1) hAt hlen (by rw [zero_add])
  rw [readEntryM_depth_zero] at he
  simpa [subExprP, TableProg.tableM, InstProg.eval_wordC, wordnum, nthP_eval_eq_nthM] using he

/-- The contextual discharge instruction recognizes a true equality of two readable terms. -/
theorem elabStepP_discharge_eq (frame : V) {A B R : V}
    (hA : ReadBlock 0 A) (hB : ReadBlock 0 B) (hR : IsWord R)
    (hval : ValueProg.tevalM A = ValueProg.tevalM B) :
    elabStepP.eval ![frame, 100, wcat (wordnum [51, 48] : V) (wcat A (wcat B R))] =
      R + 1 := by
  let tag := (wordnum [51, 48] : V)
  let w := wcat tag (wcat A (wcat B R))
  have hTag := (isWord_cast (V := V) [51, 48]).1
  have hTagLen : wlen tag = 2 := by simpa [tag] using (isWord_cast (V := V) [51, 48]).2
  have hBR := isWord_wcat hB.1 hR
  have hABR := isWord_wcat hA.1 hBR
  have hAt : HasAt w (wcat A (wcat B R)) 2 := by
    rw [← hTagLen]
    exact hasAt_wcat_right hTag hABR
  have hReadA : (subExprP 0).eval ![w, 2] = pair (2 + wlen A) A + 1 :=
    subExprP_readBlock 0 (by simpa only [Nat.cast_zero] using hA)
      (hAt.of_wcat_left hA.1 hBR)
  have hReadB : (subExprP 0).eval ![w, 2 + wlen A] = pair (2 + wlen A + wlen B) B + 1 :=
    subExprP_readBlock 0 (by simpa only [Nat.cast_zero] using hB)
      ((hAt.of_wcat_right hA.1 hBR).of_wcat_left hB.1 hR)
  have hReadR := (hAt.of_wcat_right hA.1 hBR).of_wcat_right hB.1 hR
  have hlen : wlen w = 2 + wlen A + wlen B + wlen R := by
    rw [show w = wcat tag (wcat A (wcat B R)) from rfl, wlen_wcat hTag hABR,
      wlen_wcat hA.1 hBR, wlen_wcat hB.1 hR, hTagLen]
    ring
  have hdrop : sliceP.eval ![w, 2 + wlen A + wlen B, wlen w] = R := by
    rw [hlen]
    exact WireProg.sliceM_hasAt hR hReadR
  have hb0 : (tagP 0).eval ![w] = 51 := by
    change byteM w (↑(0 : ℕ) : V) = _
    rw [Nat.cast_zero, byteM_wcat_left hTag hABR (by rw [hTagLen]; norm_num)]
    exact byteM_cast (V := V) [51, 48] (i := 0) (by decide)
  have hb1 : (tagP 1).eval ![w] = 48 := by
    change byteM w (↑(1 : ℕ) : V) = _
    rw [byteM_wcat_left hTag hABR (by rw [hTagLen]; norm_num),
      byteM_cast (V := V) [51, 48] (i := 1) (by decide)]
    rfl
  have hval' : ValueProg.tevalP.eval ![A] = ValueProg.tevalP.eval ![B] := hval
  have hc : comparisonEndP.eval ![w] = R + 1 := by
    simp only [comparisonEndP, eval_ifEq, eval_ifEq₂, Fn.eval_call₂, Fn.eval_call₁,
      Fn.eval_var, Fn.eval_add, Fn.eval_sub, Fn.eval_one, Fn.eval_num, Nat.cast_ofNat,
      Fn.eval_fst, Fn.eval_snd, Matrix.cons_val_zero, hReadA, hReadB, hb1, add_tsub_cancel_right,
      pi₁_pair, pi₂_pair, hval', dropWordP, Fn.eval_call₃, Fn.eval_len, hdrop, ↓reduceIte]
  have hd : dischargeP.eval ![w] = R + 1 := by
    simp [dischargeP, hb0, hc]
  change elabStepP.eval ![frame, 100, w] = _
  norm_num [elabStepP, hd]

/-- Projection on readable formula blocks chooses the first conjunct. -/
theorem elabStepP_project (frame : V) {L R : V} (hL : ReadBlock 1 L) (hR : IsWord R) :
    elabStepP.eval ![frame, 112, wcat (wordnum [52] : V) (wcat L R)] = L + 1 := by
  let tag := (wordnum [52] : V)
  let w := wcat tag (wcat L R)
  have hTag := (isWord_cast (V := V) [52]).1
  have hTagLen : wlen tag = 1 := by simpa [tag] using (isWord_cast (V := V) [52]).2
  have hLR := isWord_wcat hL.1 hR
  have hAt : HasAt w (wcat L R) 1 := by
    rw [← hTagLen]
    exact hasAt_wcat_right hTag hLR
  have hRead : (subExprP 1).eval ![w, 1] = pair (1 + wlen L) L + 1 :=
    subExprP_readBlock 1 (by simpa only [Nat.cast_one] using hL)
      (hAt.of_wcat_left hL.1 hR)
  have hb : (tagP 0).eval ![w] = 52 := by
    change byteM w (↑(0 : ℕ) : V) = _
    rw [Nat.cast_zero, byteM_wcat_left hTag hLR (by rw [hTagLen]; exact one_pos)]
    exact byteM_cast (V := V) [52] (i := 0) (by decide)
  have hp : projectEndP.eval ![w] = L + 1 := by
    simp [projectEndP, hb, hRead]
  change elabStepP.eval ![frame, 112, w] = _
  norm_num [elabStepP, hp]


/-- The contextual elaborator runs the fixed instruction prefix over the model-valued end
of the original closed word. -/
theorem elaborateP_contextualWord (ops : Bytes) (hp : (64 : UInt8) ∉ ops) {w : V}
    (hw : IsWord w) (check frame : V) :
    elaborateP.eval ![contextualWord ops w, check, frame] =
      π₂ (ops.foldr (fun b acc => elabFoldStepP.eval ![acc, (b.toNat : V)])
        (pair frame ((closedP false).eval ![w, check]))) := by
  let u := contextualWord ops w
  let n := (ops.length : V)
  have ⟨hs, hu, hr, hn⟩ := contextualWord_split ops hp hw
  change WireProg.sepP.eval ![u, (0 : V), 64] = n at hs
  change sliceP.eval ![u, (0 : V), n] = (wordnum ops : V) at hu
  change sliceP.eval ![u, n + 1, wlen u] = w at hr
  have hn' : n ≠ wlen u := ne_of_lt hn
  change elaborateP.eval ![u, check, frame] = _
  simp only [elaborateP, eval_ifEq₂, Fn.eval_len, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_add,
    Fn.eval_pr, Fn.eval_snd, Fn.eval_var, Fn.eval_num, Nat.cast_ofNat, Fn.eval_zero, Fn.eval_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hs, hn', ↓reduceIte, dropWordP, hu, hr, foldWordRP_instructions]

/-- A specialization instruction substitutes the model name through the source binder. -/
theorem instantiateEndP_model (H : Formula) (hH : Abstract.fNoParam H) (k : V)
    {c : V} (hc : IsWord c) : instantiateEndP.eval ![CertProg.atM (.all H) k, c] =
      fPrintM [some c, some (numcodeM k)] 0 H + 1 := by
  let L := [some (numcodeM k)]
  let body := fPrintM L 1 H
  let all := (wordnum [54] : V)
  have hL : WordSlots L :=
    (InstProg.blockSlots_fillFirst InstProg.blockSlots_nil (isBlock_numcodeM k)).wordSlots
  have hB : IsWord body := isWord_fPrintM hL 1 H
  have hA := (isWord_cast (V := V) [54]).1
  have hlen : wlen all = 1 := by simpa using (isWord_cast (V := V) [54]).2
  have htag : (tagP 0).eval ![wcat all body] = (54 : V) := by
    change byteM (wcat all body) (↑(0 : ℕ) : V) = _
    rw [Nat.cast_zero, TrialC.byteM_wcat_left hA hB (by rw [hlen]; exact one_pos)]
    exact TrialC.byteM_cast (V := V) [54] (i := 0) (by decide)
  have hs : (dropFn (.var 0) 1 : Fn 2).eval ![wcat all body, c] = body := by
    simp only [dropFn, dropWordP, Fn.eval_call₃, Fn.eval_var, Fn.eval_num, Nat.cast_one,
      Fn.eval_len, Matrix.cons_val_zero]
    rw [← hlen]
    exact TextModel.dropWordP_join hA hB
  have hB' : BlockSlots [none, some (numcodeM k)] := by
    intro j v h
    rcases j with _ | _ | j
    · simp at h
    · have e : numcodeM k = v := by simpa using h
      exact e ▸ isBlock_numcodeM k
    · simp at h
  have hInst : GoalProg.instTP.eval ![body, c] = fPrintM [some c, some (numcodeM k)] 0 H := by
    change GoalProg.instTP.eval ![fPrintM [some (numcodeM k)] 1 H, c] = _
    rw [fPrintM_succ]
    exact GoalProg.instTP_fPrintM hB' hH hc
  change instantiateEndP.eval ![wcat all body, c] = _
  simp [instantiateEndP, htag, hs, hInst]

/-- A positive end passes to the next contextual instruction with the frame intact. -/
theorem elabFoldStepP_enabled (frame f i : V) :
    elabFoldStepP.eval ![pair frame (f + 1), i] = pair frame (elabStepP.eval ![frame, i, f]) := by
  have hn : f + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [elabFoldStepP, hn]

/-- The two source specialization instructions use the appropriate model word of the frame. -/
theorem elabStepP_specialize_names (H : Formula) (hH : Abstract.fNoParam H) (k s t : V) :
    let f := CertProg.atM (.all H) k
    elabStepP.eval ![pair s t, 97, f] =
      fPrintM [some (NameProg.nameM t), some (numcodeM k)] 0 H + 1 ∧
    elabStepP.eval ![pair s t, 115, f] =
      fPrintM [some (NameProg.nameM s), some (numcodeM k)] 0 H + 1 := by
  have ht := instantiateEndP_model H hH k (InstProg.nameM_block t).1
  have hs := instantiateEndP_model H hH k (InstProg.nameM_block s).1
  simpa [elabStepP, NameProg.nameM] using And.intro ht hs

/-! ### Every standard instruction on an arbitrary end (M24)

The lemmas above follow an accepted instruction. Appendix C needs the converse reading: a
standard instruction on any end returns `0` or the code of the new end, and the tests it makes
are the ones stated here. -/

private theorem tagP_zero_model (f : V) : (tagP 0).eval ![f] = byteM f 0 := by
  change byteM f (↑(0 : ℕ) : V) = _
  rw [Nat.cast_zero]

private theorem tagP_one_model (f : V) : (tagP 1).eval ![f] = byteM f 1 := by
  change byteM f (↑(1 : ℕ) : V) = _
  rw [Nat.cast_one]

private theorem instantiateEndP_all {body : V} (hB : IsWord body) (c : V) :
    instantiateEndP.eval ![wcat (wordnum [54] : V) body, c] =
      GoalProg.instTP.eval ![body, c] + 1 := by
  let all := (wordnum [54] : V)
  have hA := (isWord_cast (V := V) [54]).1
  have hlen : wlen all = 1 := by simpa using (isWord_cast (V := V) [54]).2
  have htag : (tagP 0).eval ![wcat all body] = (54 : V) := by
    change byteM (wcat all body) (↑(0 : ℕ) : V) = _
    rw [Nat.cast_zero, TrialC.byteM_wcat_left hA hB (by rw [hlen]; exact one_pos)]
    exact TrialC.byteM_cast (V := V) [54] (i := 0) (by decide)
  have hs : (dropFn (.var 0) 1 : Fn 2).eval ![wcat all body, c] = body := by
    simp only [dropFn, dropWordP, Fn.eval_call₃, Fn.eval_var, Fn.eval_num, Nat.cast_one,
      Fn.eval_len, Matrix.cons_val_zero]
    rw [← hlen]
    exact TextModel.dropWordP_join hA hB
  change instantiateEndP.eval ![wcat all body, c] = _
  simp [instantiateEndP, htag, hs]

private theorem instantiateEndP_other {f : V} (h : byteM f 0 ≠ 54) (c : V) :
    instantiateEndP.eval ![f, c] = 0 := by
  have ht : (tagP 0).eval ![f] ≠ (54 : V) := by rw [tagP_zero_model]; exact h
  simp [instantiateEndP, ht]

/-- The three specialization instructions on a universal end instantiate its body: with the name
of the source, with the name of the partner, and with the numeral of the source's budget. -/
theorem elabStepP_specialize_all (s t : V) {body : V} (hB : IsWord body) :
    elabStepP.eval ![pair s t, 115, wcat (wordnum [54] : V) body] =
        GoalProg.instTP.eval ![body, NameProg.nameM s] + 1 ∧
      elabStepP.eval ![pair s t, 97, wcat (wordnum [54] : V) body] =
        GoalProg.instTP.eval ![body, NameProg.nameM t] + 1 ∧
      elabStepP.eval ![pair s t, 98, wcat (wordnum [54] : V) body] =
        GoalProg.instTP.eval ![body, numcodeM (BetaProg.betaP.eval ![s])] + 1 := by
  have h1 := instantiateEndP_all hB (NameProg.nameM s)
  have h2 := instantiateEndP_all hB (NameProg.nameM t)
  have h3 := instantiateEndP_all hB (numcodeM (BetaProg.betaP.eval ![s]))
  refine ⟨?_, ?_, ?_⟩
  · simpa [elabStepP, NameProg.nameM] using h1
  · simpa [elabStepP, NameProg.nameM] using h2
  · simpa [elabStepP, numcodeM] using h3

/-- A specialization instruction fails on an end that is not universal. -/
theorem elabStepP_specialize_other (frame : V) {f : V} (h : byteM f 0 ≠ 54) :
    elabStepP.eval ![frame, 115, f] = 0 ∧ elabStepP.eval ![frame, 97, f] = 0 ∧
      elabStepP.eval ![frame, 98, f] = 0 := by
  have h0 (c : V) : instantiateEndP.eval ![f, c] = 0 := instantiateEndP_other h c
  refine ⟨?_, ?_, ?_⟩ <;> simp [elabStepP, h0]

private theorem comparison_facts (j : UInt8) {A B R : V}
    (hA : ReadBlock 0 A) (hB : ReadBlock 0 B) (hR : IsWord R) :
    (subExprP 0).eval ![wcat (wordnum [51, j] : V) (wcat A (wcat B R)), 2] =
        pair (2 + wlen A) A + 1 ∧
      (subExprP 0).eval ![wcat (wordnum [51, j] : V) (wcat A (wcat B R)), 2 + wlen A] =
        pair (2 + wlen A + wlen B) B + 1 ∧
      sliceP.eval ![wcat (wordnum [51, j] : V) (wcat A (wcat B R)), 2 + wlen A + wlen B,
        wlen (wcat (wordnum [51, j] : V) (wcat A (wcat B R)))] = R ∧
      (tagP 0).eval ![wcat (wordnum [51, j] : V) (wcat A (wcat B R))] = 51 ∧
      (tagP 1).eval ![wcat (wordnum [51, j] : V) (wcat A (wcat B R))] = (j.toNat : V) := by
  let tag := (wordnum [51, j] : V)
  let w := wcat tag (wcat A (wcat B R))
  have hTag := (isWord_cast (V := V) [51, j]).1
  have hTagLen : wlen tag = 2 := by simpa [tag] using (isWord_cast (V := V) [51, j]).2
  have hBR := isWord_wcat hB.1 hR
  have hABR := isWord_wcat hA.1 hBR
  have hAt : HasAt w (wcat A (wcat B R)) 2 := by
    rw [← hTagLen]
    exact hasAt_wcat_right hTag hABR
  have hReadA : (subExprP 0).eval ![w, 2] = pair (2 + wlen A) A + 1 :=
    subExprP_readBlock 0 (by simpa only [Nat.cast_zero] using hA)
      (hAt.of_wcat_left hA.1 hBR)
  have hReadB : (subExprP 0).eval ![w, 2 + wlen A] = pair (2 + wlen A + wlen B) B + 1 :=
    subExprP_readBlock 0 (by simpa only [Nat.cast_zero] using hB)
      ((hAt.of_wcat_right hA.1 hBR).of_wcat_left hB.1 hR)
  have hReadR := (hAt.of_wcat_right hA.1 hBR).of_wcat_right hB.1 hR
  have hlen : wlen w = 2 + wlen A + wlen B + wlen R := by
    rw [show w = wcat tag (wcat A (wcat B R)) from rfl, wlen_wcat hTag hABR,
      wlen_wcat hA.1 hBR, wlen_wcat hB.1 hR, hTagLen]
    ring
  have hdrop : sliceP.eval ![w, 2 + wlen A + wlen B, wlen w] = R := by
    rw [hlen]
    exact WireProg.sliceM_hasAt hR hReadR
  have hb0 : (tagP 0).eval ![w] = 51 := by
    change byteM w (↑(0 : ℕ) : V) = _
    rw [Nat.cast_zero, byteM_wcat_left hTag hABR (by rw [hTagLen]; norm_num)]
    exact byteM_cast (V := V) [51, j] (i := 0) (by simp)
  have hb1 : (tagP 1).eval ![w] = (j.toNat : V) := by
    change byteM w (↑(1 : ℕ) : V) = _
    rw [byteM_wcat_left hTag hABR (by rw [hTagLen]; norm_num),
      byteM_cast (V := V) [51, j] (i := 1) (by simp)]
    rfl
  exact ⟨hReadA, hReadB, hdrop, hb0, hb1⟩

private theorem comparisonEndP_model (j : UInt8) {A B R : V}
    (hA : ReadBlock 0 A) (hB : ReadBlock 0 B) (hR : IsWord R) :
    comparisonEndP.eval ![wcat (wordnum [51, j] : V) (wcat A (wcat B R))] =
      if (j.toNat : V) = 48 then
        (if ValueProg.tevalM A = ValueProg.tevalM B then R + 1 else 0)
      else if (j.toNat : V) = 49 then
        (if ValueProg.tevalM A < ValueProg.tevalM B then R + 1 else 0)
      else 0 := by
  obtain ⟨hReadA, hReadB, hdrop, -, hb1⟩ := comparison_facts j hA hB hR
  have hx : ValueProg.tevalP.eval ![A] = ValueProg.tevalM A := rfl
  have hy : ValueProg.tevalP.eval ![B] = ValueProg.tevalM B := rfl
  simp only [comparisonEndP, eval_ifEq, eval_ifEq₂, InstProg.eval_ltP, Fn.eval_ite,
    Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var, Fn.eval_add, Fn.eval_sub, Fn.eval_one,
    Fn.eval_zero, Fn.eval_num, Nat.cast_ofNat, Fn.eval_fst, Fn.eval_snd, Matrix.cons_val_zero,
    hReadA, hReadB, hb1, add_tsub_cancel_right, pi₁_pair, pi₂_pair, hx, hy, dropWordP,
    Fn.eval_call₃, Fn.eval_len, hdrop]
  by_cases h : ValueProg.tevalM A < ValueProg.tevalM B <;> simp [h]

private theorem elabStepP_discharge_eval (frame f : V) :
    elabStepP.eval ![frame, 100, f] = dischargeP.eval ![f] := by
  norm_num [elabStepP]

private theorem elabStepP_project_eval (frame f : V) :
    elabStepP.eval ![frame, 112, f] = projectEndP.eval ![f] := by
  norm_num [elabStepP]

/-- **The discharge instruction** on an implication whose antecedent is an atom of two readable
terms (tag `j`: `48` equality, `49` order): the consequent is returned when the ground
evaluator finds the atom true, and the instruction fails otherwise. -/
theorem elabStepP_discharge (frame : V) (j : UInt8) {A B R : V}
    (hA : ReadBlock 0 A) (hB : ReadBlock 0 B) (hR : IsWord R) :
    elabStepP.eval ![frame, 100, wcat (wordnum [51, j] : V) (wcat A (wcat B R))] =
      if (j.toNat : V) = 48 then
        (if ValueProg.tevalM A = ValueProg.tevalM B then R + 1 else 0)
      else if (j.toNat : V) = 49 then
        (if ValueProg.tevalM A < ValueProg.tevalM B then R + 1 else 0)
      else 0 := by
  obtain ⟨-, -, -, hb0, -⟩ := comparison_facts j hA hB hR
  have hd : dischargeP.eval ![wcat (wordnum [51, j] : V) (wcat A (wcat B R))] =
      comparisonEndP.eval ![wcat (wordnum [51, j] : V) (wcat A (wcat B R))] := by
    simp [dischargeP, hb0]
  rw [elabStepP_discharge_eval, hd]
  exact comparisonEndP_model j hA hB hR

/-- The discharge instruction fails on an end that is not an implication, and on an implication
whose antecedent is not an atom. -/
theorem elabStepP_discharge_other (frame : V) {f : V}
    (h : byteM f 0 ≠ 51 ∨ (byteM f 1 ≠ 48 ∧ byteM f 1 ≠ 49)) :
    elabStepP.eval ![frame, 100, f] = 0 := by
  rw [elabStepP_discharge_eval]
  by_cases h0 : (tagP 0).eval ![f] = (51 : V)
  · rcases h with h | ⟨h1, h2⟩
    · rw [tagP_zero_model] at h0
      exact absurd h0 h
    · have h1' : (tagP 1).eval ![f] ≠ (48 : V) := by rw [tagP_one_model]; exact h1
      have h2' : (tagP 1).eval ![f] ≠ (49 : V) := by rw [tagP_one_model]; exact h2
      simp only [dischargeP, comparisonEndP, eval_ifEq, Fn.eval_call₁, Fn.eval_var,
        Matrix.cons_val_zero, Nat.cast_ofNat, h0, h1', h2', ↓reduceIte, Fn.eval_zero]
  · simp [dischargeP, h0]

/-- The projection instruction fails on an end that is not a conjunction. -/
theorem elabStepP_project_other (frame : V) {f : V} (h : byteM f 0 ≠ 52) :
    elabStepP.eval ![frame, 112, f] = 0 := by
  have ht : (tagP 0).eval ![f] ≠ (52 : V) := by rw [tagP_zero_model]; exact h
  rw [elabStepP_project_eval]
  simp [projectEndP, ht]

/-- A byte that is not one of the five instructions fails. -/
theorem elabStepP_no_instruction (frame f : V) {i : ℕ} (h1 : i ≠ 115) (h2 : i ≠ 97)
    (h3 : i ≠ 98) (h4 : i ≠ 100) (h5 : i ≠ 112) : elabStepP.eval ![frame, (i : V), f] = 0 := by
  have e1 : (i : V) ≠ 115 := by exact_mod_cast h1
  have e2 : (i : V) ≠ 97 := by exact_mod_cast h2
  have e3 : (i : V) ≠ 98 := by exact_mod_cast h3
  have e4 : (i : V) ≠ 100 := by exact_mod_cast h4
  have e5 : (i : V) ≠ 112 := by exact_mod_cast h5
  simp [elabStepP, e1, e2, e3, e4, e5]

/-- A failed end stays failed. -/
private theorem elabFoldStepP_zero (frame i : V) :
    elabFoldStepP.eval ![pair frame 0, i] = pair frame 0 := by
  simp [elabFoldStepP]

/-- A standard word without the delimiter has no contextual end. -/
theorem elaborateP_no_delimiter (w : Bytes) (hw : (64 : UInt8) ∉ w) (check frame : V) :
    elaborateP.eval ![(wordnum w : V), check, frame] = 0 := by
  have hsep : sep w 0 64 = w.length := by
    have ht : ∀ l : Bytes, (64 : UInt8) ∉ l → l.takeWhile (· != (64 : UInt8)) = l := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons a l ih =>
        intro h
        have ha : a ≠ 64 := fun e => h (by simp [e])
        have hl : (64 : UInt8) ∉ l := fun e => h (List.mem_cons_of_mem _ e)
        simp [ha, ih hl]
    unfold sep
    rw [List.drop_zero, ht w hw]
    split_ifs <;> omega
  have hs : sepP.eval ![(wordnum w : V), (0 : V), 64] = (w.length : V) := by
    have h := InstProg.eval_cast (V := V) sepP ![wordnum w, 0, 64]
    have hv : (fun i => ((![wordnum w, 0, 64] i : ℕ) : V)) =
        ![(wordnum w : V), ((0 : ℕ) : V), ((64 : ℕ) : V)] := by
      funext i
      refine Fin.cases rfl
        (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => l.elim0) k) j) i
    have h2 : sepP.eval ![wordnum w, 0, 64] = sep w 0 64 := sepP_nat w 0 64
    rw [hv, h2, hsep] at h
    simpa using h.symm
  have hl : wlen (wordnum w : V) = (w.length : V) := (isWord_cast w).2
  simp [elaborateP, hs, hl]

/-- **Invariants of the contextual decoder on standard words.** A property of decoder results
(`0`, or an end code plus one) that holds of `0` and of every closed result, and that every
standard instruction preserves, holds of the contextual result of every standard word. The
frame and the checker data are arbitrary elements of the model. -/
theorem elaborateP_standard_induction (P : V → Prop) (check frame : V) (h0 : P 0)
    (hclosed : ∀ rest : Bytes, P ((closedP false).eval ![(wordnum rest : V), check]))
    (hstep : ∀ (i : UInt8) (f : V), P (f + 1) →
      P (elabStepP.eval ![frame, (i.toNat : V), f])) (w : Bytes) :
    P (elaborateP.eval ![(wordnum w : V), check, frame]) := by
  by_cases hw : (64 : UInt8) ∈ w
  · obtain ⟨ops, rest, rfl, hp⟩ := List.eq_append_cons_of_mem hw
    have he : (wordnum (ops ++ 64 :: rest) : V) = contextualWord ops (wordnum rest : V) := by
      rw [contextualWord, TrialC.wcat_cast]
      simp
    rw [he, elaborateP_contextualWord ops hp (isWord_cast rest).1 check frame]
    have hfold : ∀ u : Bytes, ∃ st : V,
        u.foldr (fun b acc => elabFoldStepP.eval ![acc, (b.toNat : V)])
          (pair frame ((closedP false).eval ![(wordnum rest : V), check])) = pair frame st ∧
          P st := by
      intro u
      induction u with
      | nil => exact ⟨_, rfl, hclosed rest⟩
      | cons b u ih =>
        obtain ⟨st, hst, hP⟩ := ih
        rw [List.foldr_cons, hst]
        by_cases hz : st = 0
        · exact ⟨0, by rw [hz, elabFoldStepP_zero], h0⟩
        · have hst' : st = (st - 1) + 1 :=
            (tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hz))).symm
          refine ⟨elabStepP.eval ![frame, (b.toNat : V), st - 1], ?_, hstep b (st - 1) ?_⟩
          · conv_lhs => rw [hst']
            exact elabFoldStepP_enabled frame (st - 1) (b.toNat : V)
          · rw [← hst']
            exact hP
    obtain ⟨st, hst, hP⟩ := hfold ops
    rw [hst, pi₂_pair]
    exact hP
  · rw [elaborateP_no_delimiter w hw]
    exact h0

end Model

end CDEBot.Arith.ElabProg
