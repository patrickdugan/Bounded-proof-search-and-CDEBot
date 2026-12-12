import CDEBot.Abstract.Ladder
import CDEBot.Arith.CertProg
import CDEBot.Arith.FiniteStack
import CDEBot.Arith.IterationModel
import CDEBot.Arith.NameProg
import CDEBot.Lob.Literal

/-!
# Codes of instances and interpreter goals

The instance machine takes a closed term as filler. The query scan selects the first menu
action and one of the three orientations before constructing the goal.
-/

namespace CDEBot.Arith.GoalProg

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open CDEBot.Guest CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ eval_ifEq_nat eval_ifEq₂_nat wordC eval_wordC_nat
  wordTestP lenP acceptAtP outP numcodeP)
open ReadProg (optW)
open MenuProg (wordsCode aidP aidP_nat)
open LadderProg (iterateP iterateP_zero iterateP_head)
open TrialC (fcast_nat)
open CDEBot.Lob

/-- Instantiate formula code `a` at a closed term code `c` using the instantiation machine. -/
def instTP : Fn 2 :=
  .ite (.call₁ wordTestP (.var 0))
    (.ite (.call₁ acceptAtP (.var 0))
      (.call₃ outP (.call₁ lenP (.var 0)) (.var 0) (.var 1)) .zero) .zero

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The output pieces of an ordinary formula are concatenated with the supplied term code. -/
theorem instTP_model (f : Formula) (hf : f.noParam = true) (c : V) :
    instTP.eval ![(wordnum f.encode : V), c] =
      InstProg.joinM c (Machine.runP Machine.init f.encode) := by
  have hw : wordTestP.eval ![wordnum f.encode] ≠ 0 := by
    rw [Ne, InstProg.wordTestP_nat]
    simp
  have hw' : ((wordTestP.eval ![wordnum f.encode] : ℕ) : V) ≠ 0 := by exact_mod_cast hw
  have ha : acceptAtP.eval ![wordnum f.encode] = 1 := by
    rw [InstProg.acceptAtP_nat]
    simp [(CertProg.accepts_encode f).2 hf]
  simp only [instTP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← InstProg.eval_cast₁ wordTestP, ← InstProg.eval_cast₁ acceptAtP,
    ← InstProg.eval_cast₁ lenP, hw', ha, ↓reduceIte, Nat.cast_one, Arithmetic.one_ne_zero,
    InstProg.lenP_nat, InstProg.outP_eq f.encode c _ le_rfl, List.take_length]

end Model

theorem instTP_nat (f : Formula) (hf : f.noParam = true) (t : Term) (ht : t.scope = 0) :
    instTP.eval ![wordnum f.encode, wordnum t.encode] = wordnum (f.instantiate t).encode := by
  have hr := Abstract.readFormulaAll_encode (InstProg.fNoParam_of_noParam hf)
  simpa only [fcast_nat, InstProg.joinM_nat, Machine.render_of_read hr,
    Machine.instantiate_encode ht] using instTP_model (V := ℕ) f hf (wordnum t.encode)

private theorem instantiate_many (f : Formula) (t : Term) (ht : t.scope = 0) (ts : List Term) :
    (f.instantiate t).many ts = f.many (t :: ts) := by
  unfold Formula.instantiate Formula.subst Formula.many
  rw [Formula.bind_bind]
  refine Formula.bind_congr f 0 (fun d i _ _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Nat.add_zero, Nat.sub_zero]
  rcases lt_trichotomy i d with h | rfl | h
  · simp [Formula.substVar, Formula.manyVar, h, Term.bind]
  · simp [Formula.substVar, Formula.manyVar, Term.bind_closed ht, Term.shift_closed ht]
  · have hlt : ¬ i < d := by omega
    have hne : i ≠ d := by omega
    have hle : ¬ i - 1 < d := by omega
    have hpos : i - d = (i - 1 - d) + 1 := by omega
    have hi : Formula.substVar 0 t 1 d i = .var (i - 1) := by
      simp [Formula.substVar, hlt, hne, h]
    simp only [hi, Term.bind, Formula.manyVar, hlt, hle, ↓reduceIte, hpos,
      List.getElem?_cons_succ, List.length_cons]
    split <;> first | rfl | (congr 1; omega)

private theorem query_instances (R : Formula) (x : Frame) (a : ℕ) :
    ((R.instantiate (name x.1)).instantiate (name x.2)).instantiate (Term.num a) =
      queryX R x a := by
  unfold queryX
  rw [show (((R.instantiate (name x.1)).instantiate (name x.2)).instantiate (Term.num a)) =
      ((R.instantiate (name x.1)).instantiate (name x.2)).many [Term.num a] from
        Formula.instantiate_eq_many _ _,
    instantiate_many _ _ (Term.scope_name _) [Term.num a],
    instantiate_many _ _ (Term.scope_name _) [name x.2, Term.num a]]

/-- The code of `X_a(s,t)` (inputs return formula, pair of source codes, action identifier). -/
def queryXP : Fn 3 :=
  let x : Fn 3 := .var 1
  let raw : Fn 3 := .call₂ instTP (.var 0) (.call₁ NameProg.nameP (.fst x))
  .call₂ instTP (.call₂ instTP raw (.call₁ NameProg.nameP (.snd x)))
    (.call₁ numcodeP (.var 2))

theorem queryXP_nat (R : Formula) (hR : R.noParam = true) (x : Frame) (a : ℕ) :
    queryXP.eval ![wordnum R.encode, pair (wordnum x.1) (wordnum x.2), a] =
      wordnum (queryX R x a).encode := by
  have h1 := Formula.noParam_instantiate hR (Term.noParam_name x.1)
  have h2 := Formula.noParam_instantiate h1 (Term.noParam_name x.2)
  simp only [queryXP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair, NameProg.nameP_nat, InstProg.numcodeP_nat,
    instTP_nat R hR _ (Term.scope_name x.1),
    instTP_nat _ h1 _ (Term.scope_name x.2), instTP_nat _ h2 _ (Term.scope_num a),
    query_instances]

/-- The code of the joint goal (same inputs as `queryXP`). -/
def queryJP : Fn 3 :=
  let x : Fn 3 := .var 1
  let xy : Fn 3 := .call₃ queryXP (.var 0) x (.var 2)
  let yx : Fn 3 := .call₃ queryXP (.var 0) (.pr (.snd x) (.fst x)) (.var 2)
  .cat (wordC [52]) (.cat xy yx)

theorem queryJP_nat (R : Formula) (hR : R.noParam = true) (x : Frame) (a : ℕ) :
    queryJP.eval ![wordnum R.encode, pair (wordnum x.1) (wordnum x.2), a] =
      wordnum (queryJ R x a).encode := by
  simp only [queryJP, Fn.eval_cat, Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
    Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair, eval_wordC_nat]
  have hy := queryXP_nat R hR x.swap a
  simp only [Frame.swap] at hy
  rw [queryXP_nat R hR x a, hy]
  simp [queryJ, queryY, Frame.swap, Formula.encode, wcat_nat, InstProg.catCode_wordnum]

/-- A query's orientation, in the order used by `eventgoal`. -/
private inductive Orientation where
  | own
  | other
  | joint

private def Orientation.code : Orientation → ℕ
  | .own => 0
  | .other => 1
  | .joint => 2

private def Orientation.form (R : Formula) (x : Frame) (a : ℕ) : Orientation → Formula
  | .own => queryX R x a
  | .other => queryY R x a
  | .joint => queryJ R x a

private def recognize (q who a : Bytes) : Option Orientation :=
  if q = ownQuery who a then some .own
  else if q = otherQuery who a then some .other
  else if q = jointQuery who a then some .joint
  else none

private def selectQuery (q who : Bytes) : List Bytes → Option (Orientation × ℕ)
  | [] => none
  | a :: m =>
    match recognize q who a with
    | some o => some (o, Installed.aid a)
    | none => selectQuery q who m

private theorem selectQuery_form (R : Formula) (x : Frame) (q who : Bytes) (m : List Bytes) :
    (selectQuery q who m).map (fun (o, a) => o.form R x a) = eventgoal R x q who m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [selectQuery, recognize, eventgoal]
    split_ifs <;> first | rfl | exact ih

private noncomputable def pickCode : Option (Orientation × ℕ) → ℕ
  | none => 0
  | some (o, a) => pair o.code a + 1

/-- Print the caller's side of a joint query. -/
def ownP {k : ℕ} (p a : Fn k) : Fn k :=
  .cat p (.cat (wordC b!"(opp.source) == ") a)

/-- Print the opponent's side of a joint query. -/
def otherP {k : ℕ} (p a : Fn k) : Fn k :=
  .cat (wordC b!"opp(") (.cat p (.cat (wordC b!".source) == ") a))

/-- Build the joint query string. -/
def jointQueryP {k : ℕ} (p a : Fn k) : Fn k :=
  .cat (wordC b!"(") (.cat (ownP p a) (.cat (wordC b!") and (")
    (.cat (otherP p a) (wordC b!")"))))

theorem jointQueryP_nat {k : ℕ} (p a : Fn k) (v : Fin k → ℕ) (who b : Bytes)
    (hp : p.eval v = wordnum who) (ha : a.eval v = wordnum b) :
    (jointQueryP p a).eval v = wordnum (jointQuery who b) := by
  simp only [jointQueryP, jointQuery, ownP, otherP, ownQuery, otherQuery, Canonical.oppQuery,
    Fn.eval_cat, eval_wordC_nat, hp, ha, wcat_nat, InstProg.catCode_wordnum]

private def recognizeP : Fn 3 :=
  let q : Fn 3 := .var 0
  let p : Fn 3 := .var 1
  let a : Fn 3 := .var 2
  let id : Fn 3 := .call₁ aidP a
  ifEq₂ q (ownP p a) (.add (.pr .zero id) .one)
    (ifEq₂ q (otherP p a) (.add (.pr .one id) .one)
      (ifEq₂ q (jointQueryP p a) (.add (.pr (.num 2) id) .one) .zero))

private theorem recognizeP_nat (q who a : Bytes) :
    recognizeP.eval ![wordnum q, wordnum who, wordnum a] =
      pickCode ((recognize q who a).map fun o => (o, Installed.aid a)) := by
  have hp : (ownP (.var 1) (.var 2) : Fn 3).eval ![wordnum q, wordnum who, wordnum a] =
      wordnum (ownQuery who a) := by
    simp [ownP, ownQuery, wcat_nat, eval_wordC_nat, InstProg.catCode_wordnum]
  have ho : (otherP (.var 1) (.var 2) : Fn 3).eval ![wordnum q, wordnum who, wordnum a] =
      wordnum (otherQuery who a) := by
    simp [otherP, otherQuery, Canonical.oppQuery, wcat_nat, eval_wordC_nat,
      InstProg.catCode_wordnum]
  have hj := jointQueryP_nat (.var 1) (.var 2) ![wordnum q, wordnum who, wordnum a] who a rfl rfl
  simp only [recognizeP, eval_ifEq₂_nat, hp, ho, hj, Fn.eval_var, Fn.eval_call₁, Fn.eval_add,
    Fn.eval_pr, Fn.eval_zero, Fn.eval_one, InstProg.eval_num_nat, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, aidP_nat,
    wordnum_injective.eq_iff, recognize]
  split_ifs <;> rfl

private noncomputable def selectState (q who : Bytes) (m : List Bytes) (c : ℕ) : ℕ :=
  pair (pair (wordnum q) (wordnum who)) (pair (wordsCode m) c)

private def selectStepP : Fn 1 :=
  let s : Fn 1 := .var 0
  let args := s.fst
  let rem := s.snd.fst
  let c := s.snd.snd
  let b := rem.sub .one
  .ite c s (.ite rem
    (.pr args (.pr b.snd (.call₃ recognizeP args.fst args.snd b.fst))) s)

private theorem selectStepP_nat (q who a : Bytes) (m : List Bytes) :
    selectStepP.eval ![selectState q who (a :: m) 0] =
      selectState q who m (pickCode ((recognize q who a).map fun o => (o, Installed.aid a))) := by
  simp [selectStepP, selectState, wordsCode, InstProg.encL, recognizeP_nat]

private theorem selectStepP_fixed (q who : Bytes) (m : List Bytes) (c : ℕ) (hc : c ≠ 0) :
    selectStepP.eval ![selectState q who m c] = selectState q who m c := by
  simp [selectStepP, selectState, hc]

private theorem selectIter_fixed (q who : Bytes) (m : List Bytes) {c : ℕ} (hc : c ≠ 0)
    (n : ℕ) :
    (iterateP selectStepP).eval ![n, selectState q who m c] = selectState q who m c := by
  induction n with
  | zero => exact iterateP_zero _ _
  | succ n ih => rw [iterateP_head, selectStepP_fixed _ _ _ _ hc, ih]

private theorem selectIter_nat (q who : Bytes) (m : List Bytes) :
    π₂ (π₂ ((iterateP selectStepP).eval ![m.length, selectState q who m 0])) =
      pickCode (selectQuery q who m) := by
  induction m with
  | nil => simp [selectQuery, pickCode, selectState, iterateP_zero]
  | cons a m ih =>
    rw [List.length_cons, iterateP_head, selectStepP_nat, selectQuery]
    cases recognize q who a with
    | none => exact ih
    | some o =>
      simp only [Option.map_some, pickCode]
      rw [selectIter_fixed q who m (Nat.add_one_ne_zero _) m.length]
      simp [selectState]

/-- Read the orientation and label selected by the query syntax test. -/
def selectedP : Fn 2 :=
  .snd (.snd (.call₂ (iterateP selectStepP) (.call₁ TextProg.lenLP (.var 0))
    (.pr (.var 1) (.pr (.var 0) .zero))))

private theorem selectedP_nat (m : List Bytes) (q who : Bytes) :
    selectedP.eval ![wordsCode m, pair (wordnum q) (wordnum who)] =
      pickCode (selectQuery q who m) := by
  simpa [selectedP, selectState, wordsCode, TextProg.lenLP_nat] using selectIter_nat q who m

private theorem selectQuery_joint_ladder {a : Bytes} : ∀ {m : List Bytes}, a ∈ m →
    selectQuery (jointQuery b!"L_k" a) b!"L_k" m = some (.joint, Installed.aid a)
  | [], h => absurd h List.not_mem_nil
  | b :: m, h => by
    have h₁ : jointQuery b!"L_k" a ≠ ownQuery b!"L_k" b := by simp [jointQuery, ownQuery]
    have h₂ : jointQuery b!"L_k" a ≠ otherQuery b!"L_k" b := by
      simp [jointQuery, otherQuery, Canonical.oppQuery]
    simp only [selectQuery, recognize, h₁, h₂, ↓reduceIte]
    by_cases hb : jointQuery b!"L_k" a = jointQuery b!"L_k" b
    · simp [Abstract.jointQuery_inj hb]
    · simp only [hb, ↓reduceIte]
      exact selectQuery_joint_ladder ((List.mem_cons.1 h).resolve_left
        (fun e => hb (e ▸ rfl)))

/-- The joint query of a ladder selects the indicated menu action. -/
theorem selectedP_joint_ladder {m : List Bytes} {a : Bytes} (ha : a ∈ m) :
    selectedP.eval ![wordsCode m, pair (wordnum (jointQuery b!"L_k" a)) (wordnum b!"L_k")] =
      pair 2 (Installed.aid a) + 1 := by
  rw [selectedP_nat, selectQuery_joint_ladder ha]
  rfl

private theorem selectQuery_opponent {p a : Bytes} (hp : ident p = true) (hpo : p ≠ b!"opp") :
    ∀ {m : List Bytes}, a ∈ m →
      selectQuery (Canonical.oppQuery p a) p m = some (.other, Installed.aid a)
  | [], h => absurd h List.not_mem_nil
  | b :: m, h => by
    have h₁ : Canonical.oppQuery p a ≠ ownQuery p b := by
      intro e
      have he := congrArg identPrefix e
      rw [Abstract.identPrefix_oppQuery, Abstract.identPrefix_ownQuery hp] at he
      exact hpo he.symm
    simp only [selectQuery, recognize, h₁, ↓reduceIte, otherQuery]
    by_cases hb : Canonical.oppQuery p a = Canonical.oppQuery p b
    · simp [Abstract.oppQuery_inj hb]
    · simp only [hb, ↓reduceIte]
      exact selectQuery_opponent hp hpo ((List.mem_cons.1 h).resolve_left
        (fun e => hb (e ▸ rfl)))

/-- A canonical opponent query selects the other source and the indicated action. -/
theorem selectedP_opponent {m : List Bytes} {a p : Bytes} (hp : ident p = true)
    (hpo : p ≠ b!"opp") (ha : a ∈ m) :
    selectedP.eval ![wordsCode m, pair (wordnum (Canonical.oppQuery p a)) (wordnum p)] =
      pair 1 (Installed.aid a) + 1 := by
  rw [selectedP_nat, selectQuery_opponent hp hpo ha]
  rfl

/-- Optional event goal code (inputs `⟪R, ⟪s, t⟫⟫`, menu stack, `⟪query, who⟫`). -/
def eventgoalP : Fn 3 :=
  let r : Fn 3 := (Fn.var 0).fst
  let x : Fn 3 := (Fn.var 0).snd
  let u : Fn 3 := .call₂ selectedP (.var 1) (.var 2)
  let oa := u.sub .one
  let a := oa.snd
  .ite u (.add (ifEq oa.fst 0 (.call₃ queryXP r x a)
    (ifEq oa.fst 1 (.call₃ queryXP r (.pr x.snd x.fst) a) (.call₃ queryJP r x a))) .one) .zero

theorem eventgoalP_nat (R : Formula) (hR : R.noParam = true) (x : Frame) (m : List Bytes)
    (q who : Bytes) :
    eventgoalP.eval ![pair (wordnum R.encode) (pair (wordnum x.1) (wordnum x.2)),
      wordsCode m, pair (wordnum q) (wordnum who)] =
      optW Formula.encode (eventgoal R x q who m) := by
  rw [← selectQuery_form]
  simp only [eventgoalP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_add, Fn.eval_pr, Fn.eval_one, Fn.eval_zero, Fn.eval_sub, TrialC.fsub_nat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair, selectedP_nat, eval_ifEq_nat]
  rcases selectQuery q who m with _ | ⟨o, a⟩
  · rfl
  have hy := queryXP_nat R hR x.swap a
  simp only [Frame.swap] at hy
  cases o <;>
    simp [pickCode, Orientation.code, Orientation.form, optW, queryXP_nat R hR x a,
      hy, queryJP_nat R hR x a, queryY, Frame.swap]

section ModelSelection

open LadderProg (iterateM iterateM_zero iterateM_head)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def selectStateM (q who : V) (m : List Bytes) (c : V) : V :=
  pair (pair q who) (pair (wordsCode m : V) c)

private theorem selectStepP_model (q who : V) (a : Bytes) (m : List Bytes) :
    selectStepP.eval ![selectStateM q who (a :: m) 0] =
      selectStateM q who m (recognizeP.eval ![q, who, (wordnum a : V)]) := by
  have hn (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hw : (wordsCode (a :: m) : V) = pair (wordnum a : V) (wordsCode m : V) + 1 := by
    have h : wordsCode (a :: m) = pair (wordnum a) (wordsCode m) + 1 := rfl
    rw [h, Nat.cast_add, Nat.cast_one, pair_model_cast]
  simp [selectStepP, selectStateM, hw, hn]

private theorem selectIterM_fixed (q who c : V) (m : List Bytes) (hc : c ≠ 0) (n : ℕ) :
    iterateM selectStepP (n : V) (selectStateM q who m c) = selectStateM q who m c := by
  induction n with
  | zero => rw [Nat.cast_zero, iterateM_zero]
  | succ n ih =>
    rw [Nat.cast_succ, iterateM_head]
    simpa [selectStepP, selectStateM, hc] using ih

private theorem selectIterM_unique (q who c : V) (a : Bytes) (hc : c ≠ 0) :
    ∀ m : List Bytes, a ∈ m →
      (∀ b ∈ m, recognizeP.eval ![q, who, (wordnum b : V)] = if b = a then c else 0) →
      π₂ (π₂ (iterateM selectStepP (m.length : V) (selectStateM q who m 0))) = c := by
  intro m
  induction m with
  | nil => simp
  | cons b m ih =>
    intro ha hrec
    rw [List.length_cons, Nat.cast_succ, iterateM_head, selectStepP_model,
      hrec b List.mem_cons_self]
    split
    · rw [selectIterM_fixed _ _ _ _ hc]
      simp [selectStateM]
    · rename_i hb
      exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hb))
        (fun b hb => hrec b (List.mem_cons_of_mem _ hb))

/-- If the canonical guard only matches the other port and its own label, the installed scan
selects that port at any model identifier. -/
theorem selectedP_other_model {m : List Bytes} {a : Bytes} (ha : a ∈ m) (q who : V)
    (hown : ∀ b ∈ m, q ≠ (ownP (.var 0) (.var 1) : Fn 2).eval ![who, (wordnum b : V)])
    (hother : ∀ b ∈ m, q = (otherP (.var 0) (.var 1) : Fn 2).eval ![who, (wordnum b : V)] ↔ b = a)
    (hjoint : ∀ b ∈ m, q ≠ (jointQueryP (.var 0) (.var 1) : Fn 2).eval ![who, (wordnum b : V)]) :
    selectedP.eval ![(wordsCode m : V), pair q who] = pair 1 (Installed.aid a : V) + 1 := by
  let c := pair (1 : V) (Installed.aid a : V) + 1
  have hc : c ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  have hrec (b : Bytes) (hb : b ∈ m) :
      recognizeP.eval ![q, who, (wordnum b : V)] = if b = a then c else 0 := by
    have ownEq : (ownP (.var 1) (.var 2) : Fn 3).eval ![q, who, (wordnum b : V)] =
        (ownP (.var 0) (.var 1) : Fn 2).eval ![who, (wordnum b : V)] := by
      simp [ownP, InstProg.eval_wordC]
    have otherEq : (otherP (.var 1) (.var 2) : Fn 3).eval ![q, who, (wordnum b : V)] =
        (otherP (.var 0) (.var 1) : Fn 2).eval ![who, (wordnum b : V)] := by
      simp [otherP, InstProg.eval_wordC]
    have jointEq : (jointQueryP (.var 1) (.var 2) : Fn 3).eval ![q, who, (wordnum b : V)] =
        (jointQueryP (.var 0) (.var 1) : Fn 2).eval ![who, (wordnum b : V)] := by
      simp [jointQueryP, ownP, otherP, InstProg.eval_wordC]
    have hadi : aidP.eval ![(wordnum b : V)] = (Installed.aid b : V) := by
      rw [← InstProg.eval_cast₁, aidP_nat]
    simp only [recognizeP, InstProg.eval_ifEq₂, Fn.eval_var, Fn.eval_call₁, Fn.eval_pr,
      Fn.eval_add, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ownEq, otherEq, jointEq, hown b hb, hother b hb,
      hjoint b hb, hadi, ↓reduceIte]
    split
    · rename_i he
      subst b
      rfl
    · rfl
  have hlen : TextProg.lenLP.eval ![(wordsCode m : V)] = (m.length : V) := by
    rw [← InstProg.eval_cast₁]
    simp [TextProg.lenLP_nat, wordsCode]
  simpa [selectedP, iterateM, selectStateM, ← hlen, c] using
    selectIterM_unique q who c a hc m ha hrec

/-- The model other-port selection produces the return formula in swapped frame order. -/
theorem eventgoalP_other_of_selected {m : List Bytes} (r s t q who id : V)
    (h : selectedP.eval ![(wordsCode m : V), pair q who] = pair 1 id + 1) :
    eventgoalP.eval ![pair r (pair s t), (wordsCode m : V), pair q who] =
      queryXP.eval ![r, pair t s, id] + 1 := by
  simp [eventgoalP, h]

end ModelSelection

end CDEBot.Arith.GoalProg
