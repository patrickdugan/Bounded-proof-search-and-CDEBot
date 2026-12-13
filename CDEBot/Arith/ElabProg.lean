import CDEBot.Arith.GoalProg
import CDEBot.Arith.GoalModel
import CDEBot.Arith.TemplateText
import CDEBot.Arith.CertWordModel
import CDEBot.Arith.LengthModel
import CDEBot.Arith.ReadEntryModel
import CDEBot.Arith.ValueProg
import CDEBot.Arith.Verifier

/-!
# The contextual decoder as a program

The suffix after the first `@` uses the closed decoder. The prefix acts from right to left
on its end. Instantiation uses the instantiation machine and ground comparisons use `tevalP`.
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

end CDEBot.Arith.ElabProg
