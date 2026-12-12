import CDEBot.Arith.Wire

/-!
# The reader with declarations and parameters as a program (M20a)

The readers `Reader.readTerm`, `Reader.readFormula` and `Reader.readArgs` recurse on fuel. Their
program is a table of all their values at one fuel, computed from the table at the fuel below
(`TableProg`): the entry at position `p`, depth `d` and sort `s` of the table at fuel `f` is the
code of the reader's result there. The table at fuel `|w| + 1` holds the result of
`readTermAll w ds params` and `readFormulaAll w ds params`.

The entry of a node reads its children in a loop over their sorts (`argsG`); a node is read as
the arguments of its tag (`readTerm_node`, `readFormula_node`), and a declaration use reads its
arguments by the same loop and plugs them into the shifted body (`tplugP`, `fplugP`).

## Main statements

* `TableProg.table_spec`: the entries of a table that a step program computes from the table
  below.
* `ReadProg.readTermAllP_nat`, `ReadProg.readFormulaAllP_nat`, `ReadProg.readSynAllP_nat`: the
  readers in ℕ.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL ifEq ifEq₂ ltP c256 wordC)
open SubstProg (nthP dropP)

/-! ## The readers on nodes -/

namespace ReadSyn

variable (w : Bytes) (ds : List Decl) (params : Bytes)

/-- The sort byte of a template argument. -/
def sortOf : Syn → UInt8
  | .inl _ => 84
  | .inr _ => 70

/-- The bytes of a template argument. -/
def synEnc : Syn → Bytes
  | .inl t => t.encode
  | .inr g => g.encode

/-- The term of a template argument (`0` for a formula). -/
def synT : Syn → Term
  | .inl t => t
  | .inr _ => .zero

/-- The argument sorts of a formula tag. -/
def fSig (c : ℕ) : Option Bytes :=
  if c = 48 ∨ c = 49 then some [84, 84]
  else if c = 50 then some []
  else if c = 51 ∨ c = 52 ∨ c = 53 then some [70, 70]
  else if c = 54 ∨ c = 55 then some [70]
  else none

/-- The binders a formula tag puts over its arguments. -/
def fDep (c : ℕ) : ℕ := if c = 54 ∨ c = 55 then 1 else 0

/-- The formula of a tag and its arguments. -/
def fOfTag : ℕ → List Syn → Formula
  | 48, [.inl a, .inl b] => .eq a b
  | 49, [.inl a, .inl b] => .lt a b
  | 51, [.inr a, .inr b] => .imp a b
  | 52, [.inr a, .inr b] => .and a b
  | 53, [.inr a, .inr b] => .or a b
  | 54, [.inr a] => .all a
  | 55, [.inr a] => .ex a
  | _, _ => .falsum

theorem readArgs_snoc (f d : ℕ) (s : UInt8) : ∀ (u : Bytes) (q : ℕ),
    Reader.readArgs w ds params f q d (u ++ [s]) =
      (Reader.readArgs w ds params f q d u).bind fun r =>
        if s = 84 then (Reader.readTerm w ds params f r.1 d).map fun x => (x.1, r.2 ++ [.inl x.2])
        else if s = 70 then
          (Reader.readFormula w ds params f r.1 d).map fun x => (x.1, r.2 ++ [.inr x.2])
        else none
  | [], q => by
    rw [List.nil_append, Reader.readArgs, Reader.readArgs]
    by_cases h84 : s = 84
    · simp only [h84, ↓reduceIte]
      rcases h1 : Reader.readTerm w ds params f q d with _ | ⟨q1, a⟩ <;> simp [h1, Reader.readArgs]
    · by_cases h70 : s = 70
      · simp only [h70, ↓reduceIte]
        rcases h2 : Reader.readFormula w ds params f q d with _ | ⟨q1, a⟩ <;>
          simp [h2, Reader.readArgs]
      · simp [h84, h70]
  | x :: u, q => by
    rw [List.cons_append, Reader.readArgs, Reader.readArgs]
    by_cases h84 : x = 84
    · simp only [h84, ↓reduceIte]
      rcases h3 : Reader.readTerm w ds params f q d with _ | ⟨q1, a⟩
      · simp
      · simp only [Option.bind_eq_bind, Option.bind_some, readArgs_snoc f d s u q1]
        rcases h4 : Reader.readArgs w ds params f q1 d u with _ | ⟨q2, rest⟩
        · simp
        · simp only [Option.bind_some]
          split_ifs
          · rcases h5 : Reader.readTerm w ds params f q2 d with _ | ⟨q3, b⟩ <;> simp [h5]
          · rcases h6 : Reader.readFormula w ds params f q2 d with _ | ⟨q3, b⟩ <;> simp [h6]
          · simp
    · by_cases h70 : x = 70
      · rw [WireProg.ite_false_of h84, WireProg.ite_false_of h84, WireProg.ite_true_of h70,
          WireProg.ite_true_of h70]
        rcases h7 : Reader.readFormula w ds params f q d with _ | ⟨q1, a⟩
        · simp
        · simp only [Option.bind_eq_bind, Option.bind_some, readArgs_snoc f d s u q1]
          rcases h8 : Reader.readArgs w ds params f q1 d u with _ | ⟨q2, rest⟩
          · simp
          · simp only [Option.bind_some]
            split_ifs
            · rcases h9 : Reader.readTerm w ds params f q2 d with _ | ⟨q3, b⟩ <;> simp [h9]
            · rcases h10 : Reader.readFormula w ds params f q2 d with _ | ⟨q3, b⟩ <;> simp [h10]
            · simp
      · simp [h84, h70]

theorem hexDigit_cases (c : UInt8) :
    (hexDigit c = c.toNat - 48 ∧ 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
      (hexDigit c = c.toNat - 87 ∧ 97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨
      (hexDigit c = 16 ∧ ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧ ¬ (97 ≤ c.toNat ∧ c.toNat ≤ 102)) := by
  unfold hexDigit
  simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat]
  split_ifs <;> simp_all

theorem readTerm_node (f p d : ℕ) {c : UInt8} (hc : w[p]? = some c) (h63 : c ≠ 63)
    (h126 : c ≠ 126) (h48 : c ≠ 48) :
    Reader.readTerm w ds params (f + 1) p d =
      if Machine.tArity c.toNat < 5 then
        (Reader.readArgs w ds params f (p + 1) d (List.replicate (Machine.tArity c.toNat) 84)).map
          fun r => (r.1, Machine.termOfTag c.toNat (r.2.map synT))
      else none := by
  rw [Reader.readTerm]
  simp only [hc, h63, h126, ↓reduceIte]
  have h48' : c.toNat ≠ 48 := fun e => h48 (UInt8.toNat_inj.mp (by simpa using e))
  have hcs := hexDigit_cases c
  generalize hexDigit c = k at hcs ⊢
  rcases hcs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have : c.toNat = 49 ∨ c.toNat = 50 ∨ c.toNat = 51 ∨ c.toNat = 52 ∨ c.toNat = 53 ∨
        c.toNat = 54 ∨ c.toNat = 55 ∨ c.toNat = 56 ∨ c.toNat = 57 := by omega
    rcases this with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      simp [Machine.tArity, Reader.readArgs, Machine.termOfTag, synT, Option.bind_assoc]
  · have : c.toNat = 97 ∨ c.toNat = 98 ∨ c.toNat = 99 ∨ c.toNat = 100 ∨ c.toNat = 101 ∨
        c.toNat = 102 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;>
      simp [Machine.tArity, Reader.readArgs, Machine.termOfTag, synT, Option.bind_assoc]
  · have : Machine.tArity c.toNat = 5 := by
      unfold Machine.tArity
      split_ifs <;> omega
    simp [this]


theorem readFormula_node (f p d : ℕ) {c : UInt8} (hc : w[p]? = some c) (h63 : c ≠ 63)
    (h126 : c ≠ 126) :
    Reader.readFormula w ds params (f + 1) p d =
      match fSig c.toNat with
      | none => none
      | some sig => (Reader.readArgs w ds params f (p + 1) (d + fDep c.toNat) sig).map
          fun r => (r.1, fOfTag c.toNat r.2) := by
  rw [Reader.readFormula]
  simp only [hc, h63, h126, ↓reduceIte]
  have hcs := hexDigit_cases c
  generalize hexDigit c = k at hcs ⊢
  rcases hcs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have : c.toNat = 48 ∨ c.toNat = 49 ∨ c.toNat = 50 ∨ c.toNat = 51 ∨ c.toNat = 52 ∨
        c.toNat = 53 ∨ c.toNat = 54 ∨ c.toNat = 55 ∨ c.toNat = 56 ∨ c.toNat = 57 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      simp [fSig, fDep, Reader.readArgs, fOfTag, Option.bind_assoc]
  · have : c.toNat = 97 ∨ c.toNat = 98 ∨ c.toNat = 99 ∨ c.toNat = 100 ∨ c.toNat = 101 ∨
        c.toNat = 102 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;> simp [fSig]
  · have : fSig c.toNat = none := by
      unfold fSig
      split_ifs <;> first | rfl | omega
    simp [this]

theorem readArgs_sorts (f d : ℕ) : ∀ (sig : Bytes) (q q' : ℕ) (args : List Syn),
    Reader.readArgs w ds params f q d sig = some (q', args) → args.map sortOf = sig
  | [], q, q', args, h => by
    simp only [Reader.readArgs, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | s :: sig, q, q', args, h => by
    rw [Reader.readArgs] at h
    split_ifs at h with h84 h70
    · rcases h1 : Reader.readTerm w ds params f q d with _ | ⟨q1, a⟩ <;>
        simp only [h1, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      rcases h2 : Reader.readArgs w ds params f q1 d sig with _ | ⟨q2, rest⟩ <;>
        simp only [h2, Option.bind_none, Option.bind_some, reduceCtorEq, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [sortOf, h84, readArgs_sorts f d sig q1 q2 rest h2]
    · rcases h1 : Reader.readFormula w ds params f q d with _ | ⟨q1, a⟩ <;>
        simp only [h1, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      rcases h2 : Reader.readArgs w ds params f q1 d sig with _ | ⟨q2, rest⟩ <;>
        simp only [h2, Option.bind_none, Option.bind_some, reduceCtorEq, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [sortOf, h70, readArgs_sorts f d sig q1 q2 rest h2]

theorem terms_of_sorts : ∀ (n : ℕ) (args : List Syn), args.map sortOf = List.replicate n 84 →
    ((args.map synT).map Term.encode).flatten = args.flatMap synEnc ∧ args.length = n
  | 0, [], _ => by simp
  | n + 1, .inl t :: args, h => by
    have := terms_of_sorts n args (by
      simp only [List.map_cons, List.replicate_succ, List.cons.injEq] at h
      exact h.2)
    refine ⟨?_, by simp [this.2]⟩
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, synT, synEnc, this.1]
  | n + 1, .inr g :: args, h => by simp [List.replicate_succ, sortOf] at h

theorem termOfTag_enc' {c : UInt8} (hx : Machine.tArity c.toNat < 5) {args : List Syn}
    (ha : args.map sortOf = List.replicate (Machine.tArity c.toNat) 84) :
    (Machine.termOfTag c.toNat (args.map synT)).encode = c :: args.flatMap synEnc := by
  have h := terms_of_sorts _ args ha
  rw [Scan.termOfTag_enc hx (by simp [h.2]), h.1, UInt8.ofNat_toNat]

theorem fOfTag_enc {c : UInt8} {sig : Bytes} (hs : fSig c.toNat = some sig) {args : List Syn}
    (ha : args.map sortOf = sig) : (fOfTag c.toNat args).encode = c :: args.flatMap synEnc := by
  have hc : ∀ n : ℕ, c.toNat = n → n < 256 → c = UInt8.ofNat n := fun n h _ => by
    rw [← h, UInt8.ofNat_toNat]
  unfold fSig at hs
  split_ifs at hs with h1 h2 h3 h4 <;> simp only [Option.some.injEq] at hs <;>
    subst hs
  · obtain ⟨x, y, rfl⟩ : ∃ x y, args = [x, y] := by
      rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, args⟩⟩⟩ <;> simp at ha
      exact ⟨x, y, rfl⟩
    rcases x with a | a <;> rcases y with b | b <;> simp [sortOf] at ha
    rcases h1 with h | h <;> rw [h, hc _ h (by norm_num)] <;>
      simp [fOfTag, Formula.encode, synEnc]
  · obtain rfl : args = [] := by simpa using ha
    rw [h2, hc _ h2 (by norm_num)]
    rfl
  · obtain ⟨x, y, rfl⟩ : ∃ x y, args = [x, y] := by
      rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, args⟩⟩⟩ <;> simp at ha
      exact ⟨x, y, rfl⟩
    rcases x with a | a <;> rcases y with b | b <;> simp [sortOf] at ha
    rcases h3 with h | h | h <;> rw [h, hc _ h (by norm_num)] <;>
      simp [fOfTag, Formula.encode, synEnc]
  · obtain ⟨x, rfl⟩ : ∃ x, args = [x] := by
      rcases args with _ | ⟨x, _ | ⟨y, args⟩⟩ <;> simp at ha
      exact ⟨x, rfl⟩
    rcases x with a | a <;> simp [sortOf] at ha
    rcases h4 with h | h <;> rw [h, hc _ h (by norm_num)] <;>
      simp [fOfTag, Formula.encode, synEnc]

end ReadSyn

/-! ## Tables computed round by round -/

namespace TableProg

/-- A row (inputs `j`, `T`, `x`): after `j` steps, the entries `Step(e, T, x)` for
`Size(x) - j ≤ e < Size(x)`, as a stack. -/
def rowG (Step : Fn 3) (Size : Fn 1) : Fn 3 :=
  .prec .zero
    (.add (.pr (.call₃ Step (.sub (.sub (.call₁ Size (.var 3)) .one) (.var 1)) (.var 2) (.var 3))
      (.var 0)) .one)

/-- **A row**: the entries `Step(e, T, x)` for `e < Size(x)` (inputs `T`, `x`). -/
def rowP (Step : Fn 3) (Size : Fn 1) : Fn 2 :=
  .call₃ (rowG Step Size) (.call₁ Size (.var 1)) (.var 0) (.var 1)

/-- **The table after `f` rounds** (inputs `f`, `x`): each round is the row of the table
before. -/
def tableP (Step : Fn 3) (Size : Fn 1) : Fn 2 :=
  .prec .zero (.call₂ (rowP Step Size) (.var 0) (.var 2))

section Nat

open TrialC InstProg

theorem pi₁_zero' : π₁ (0 : ℕ) = 0 := Nat.le_zero.mp ((fle_nat _ _).mp (pi₁_le_self 0))

theorem pi₂_zero' : π₂ (0 : ℕ) = 0 := Nat.le_zero.mp ((fle_nat _ _).mp (pi₂_le_self 0))

theorem dropP_all (l : List ℕ) : ∀ j, dropP.eval ![j, encL l] = encL (l.drop j)
  | 0 => by simp [dropP]
  | j + 1 => by
    have h1 : dropP.eval ![j + 1, encL l] = π₂ (dropP.eval ![j, encL l] - 1) := by
      simp [dropP]
    rw [h1, dropP_all l j, ← List.drop_drop]
    rcases l.drop j with _ | ⟨x, S⟩
    · simp [encL, pi₂_zero']
    · simp [encL]

/-- **Lookup in a stack**, `0` past its end. -/
theorem nthP_getD (l : List ℕ) (j : ℕ) : nthP.eval ![j, encL l] = l.getD j 0 := by
  have h1 : nthP.eval ![j, encL l] = π₁ (dropP.eval ![j, encL l] - 1) := by
    simp [nthP]
  rw [h1, dropP_all]
  rcases Nat.lt_or_ge j l.length with hj | hj
  · rw [List.drop_eq_getElem_cons hj]
    simp [encL, hj]
  · rw [List.drop_eq_nil_of_le hj]
    simp [encL, pi₁_zero', hj]

theorem rowG_nat (Step : Fn 3) (Size : Fn 1) (T x E : ℕ) (hE : Size.eval ![x] = E) :
    ∀ j ≤ E, (rowG Step Size).eval ![j, T, x] =
      encL (((List.range E).map fun e => Step.eval ![e, T, x]).drop (E - j))
  | 0, _ => by
    simp only [rowG, Fn.eval_prec_zero, Fn.eval_zero, Nat.sub_zero]
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl
  | j + 1, hj => by
    have h1 : (rowG Step Size).eval ![j + 1, T, x] =
        pair (Step.eval ![E - (j + 1), T, x]) ((rowG Step Size).eval ![j, T, x]) + 1 := by
      simp only [rowG, Fn.eval_prec_succ, Fn.eval_add, Fn.eval_pr, Fn.eval_call₃, Fn.eval_call₁,
        Fn.eval_sub, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hE,
        fsub_nat]
      rw [show E - 1 - j = E - (j + 1) by omega]
    rw [h1, rowG_nat Step Size T x E hE j (by omega),
      List.drop_eq_getElem_cons (i := E - (j + 1)) (by simp; omega),
      show E - (j + 1) + 1 = E - j by omega]
    simp [encL]

theorem rowP_nat (Step : Fn 3) (Size : Fn 1) (T x E : ℕ) (hE : Size.eval ![x] = E) :
    (rowP Step Size).eval ![T, x] = encL ((List.range E).map fun e => Step.eval ![e, T, x]) := by
  simp only [rowP, Fn.eval_call₃, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, hE]
  rw [rowG_nat Step Size T x E hE E le_rfl, Nat.sub_self, List.drop_zero]

/-- **The entries of a table.** If each entry at the next fuel is computed by `Step` from the
entries at the fuel below, the table after `f` rounds holds the entries at fuel `f`. The
entries are given as a relation `Good f e v` (entry `e` at fuel `f` is `v`). -/
theorem table_spec (Step : Fn 3) (Size : Fn 1) (x E : ℕ) (hE : Size.eval ![x] = E)
    (Good : ℕ → ℕ → ℕ → Prop) (h0 : ∀ e v, Good 0 e v → v = 0)
    (hbig : ∀ f e v, Good (f + 1) e v → E ≤ e → v = 0)
    (hstep : ∀ f T, (∀ e v, Good f e v → nthP.eval ![e, T] = v) →
      ∀ e v, Good (f + 1) e v → e < E → Step.eval ![e, T, x] = v) :
    ∀ f e v, Good f e v → nthP.eval ![e, (tableP Step Size).eval ![f, x]] = v := by
  intro f
  induction f with
  | zero =>
    intro e v h
    have := nthP_getD [] e
    simp only [encL, List.getD_nil] at this
    simp [tableP, this, h0 e v h]
  | succ f ih =>
    intro e v h
    have h1 : (tableP Step Size).eval ![f + 1, x] =
        (rowP Step Size).eval ![(tableP Step Size).eval ![f, x], x] := by
      simp [tableP]
    rw [h1, rowP_nat Step Size _ x E hE, nthP_getD]
    rcases Nat.lt_or_ge e E with he | he
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he,
        Option.map_some, Option.getD_some]
      exact hstep f _ ih e v h he
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      exact (hbig f e v h he).symm

end Nat

end TableProg

/-! ## The reader as a table -/

namespace ReadProg

open ReadSyn TableProg WireProg
open SubstProg (synCode synsCode paramCodeP tshiftP fshiftP tplugP fplugP)
open InstProg (varCodeP tArityP)

section Programs

variable {k : ℕ}

/-- Push `a` on the stack `S`. -/
def pushP (a S : Fn k) : Fn k := .add (.pr a S) .one

/-- The index of the entry at position `q`, depth `d` and sort `s`, for the depth bound `D`. -/
def idxP (D q d s : Fn k) : Fn k := .add (.mul (.num 2) (.add (.mul q D) d)) s

/-- Entry `i` of the table `T`. -/
def lookP (T i : Fn k) : Fn k := .call₂ nthP i T

/-- The argument loop (inputs `j`, `T`, `⟪D, ⟪sig, ⟪q, d⟫⟫⟫`): after `j` steps, the arguments of
sorts `sig[0..j)` read from `q` at depth `d` through the table `T`, as
`⟪end, ⟪count, ⟪reversed stack of codes, concatenated bytes⟫⟫⟫ + 1`, or `0`. -/
def argsG : Fn 3 :=
  let st : Fn 4 := .sub (.var 0) .one
  let q : Fn 4 := .fst st
  let n : Fn 4 := .fst (.snd st)
  let S : Fn 4 := .fst (.snd (.snd st))
  let C : Fn 4 := .snd (.snd (.snd st))
  let sb : Fn 4 := byteAt (.fst (.snd (.var 3))) (.var 1)
  let bit : Fn 4 := ifEq sb 84 .zero (ifEq sb 70 .one (.num 2))
  let ent : Fn 4 := lookP (.var 2) (idxP (.fst (.var 3)) q (.snd (.snd (.snd (.var 3)))) bit)
  let r : Fn 4 := .sub ent .one
  .prec (pushP (.fst (.snd (.snd (.var 1)))) (.pr .zero (.pr .zero (wordC []))))
    (.ite (.var 0)
      (.ite (ltP bit (.num 2))
        (.ite ent (pushP (.fst r) (.pr (.add n .one) (.pr (pushP (.pr bit (.snd r)) S)
          (.cat C (.snd r))))) .zero)
        .zero)
      .zero)

/-- **The argument loop** over all of `sig` (inputs `T`, `⟪D, ⟪sig, ⟪q, d⟫⟫⟫`). -/
def argsP : Fn 2 := .call₃ argsG (.len (.fst (.snd (.var 1)))) (.var 0) (.var 1)

/-- Move entries from one stack to another (inputs `j`, `⟪L, acc⟫`). -/
def revG : Fn 2 :=
  .prec (.var 0)
    (.pr (.snd (.sub (.fst (.var 0)) .one))
      (pushP (.fst (.sub (.fst (.var 0)) .one)) (.snd (.var 0))))

/-- **Reverse a stack of `n` entries** (inputs `n`, `L`). -/
def revP : Fn 2 := .snd (.call₂ revG (.var 0) (.pr (.var 1) .zero))

/-! ### The step -/

/-- The word code of the input. -/
def xA : Fn 3 := .fst (.var 2)
/-- The declarations. -/
def xDS : Fn 3 := .fst (.snd (.var 2))
/-- The parameter sorts. -/
def xPR : Fn 3 := .snd (.snd (.var 2))
/-- The depth bound `|w| + 1`. -/
def xD : Fn 3 := .add (.len xA) .one
/-- The sort of the entry. -/
def xS : Fn 3 := .mod (.var 0) (.num 2)
/-- The position of the entry. -/
def xP : Fn 3 := .div (.div (.var 0) (.num 2)) xD
/-- The depth of the entry. -/
def xDp : Fn 3 := .mod (.div (.var 0) (.num 2)) xD
/-- The byte at the position of the entry. -/
def xC : Fn 3 := byteAt xA xP
/-- The numeric field after the byte. -/
def nfP : Fn 3 := .call₂ numFieldP xA (.add xP .one)
/-- Its end. -/
def nfQ : Fn 3 := .fst (.sub nfP .one)
/-- Its value. -/
def nfJ : Fn 3 := .snd (.sub nfP .one)
/-- The sort byte of the entry. -/
def sortB : Fn 3 := .ite xS (.num 70) (.num 84)

/-- A template argument `?j.`. -/
def paramC : Fn 3 :=
  .ite nfP
    (.ite (.mul (ltP nfJ (.len xPR)) (ifEq₂ (byteAt xPR nfJ) sortB .one .zero))
      (pushP nfQ (.call₁ paramCodeP nfJ)) .zero)
    .zero

/-- A variable `0i.`. -/
def varC : Fn 3 := .ite nfP (pushP nfQ (.call₁ varCodeP nfJ)) .zero

/-- The declaration named by the field. -/
def decE : Fn 3 := lookP xDS nfJ
/-- The arguments of a declaration use. -/
def declLoop : Fn 3 := .call₂ argsP (.var 1) (.pr xD (.pr (.fst (.snd decE)) (.pr nfQ xDp)))
/-- The arguments of a declaration use, in order, with their count. -/
def declArgs : Fn 3 :=
  .pr (.fst (.snd (.sub declLoop .one)))
    (.call₂ revP (.fst (.snd (.sub declLoop .one))) (.fst (.snd (.snd (.sub declLoop .one)))))
/-- The body of the declaration. -/
def declBody : Fn 3 := .snd (.snd (.snd decE))
/-- The body, shifted past the binders of the use, with the arguments plugged in. -/
def plugC : Fn 3 :=
  .ite xS (.call₂ fplugP (.call₃ fshiftP declBody xDp .zero) declArgs)
    (.call₂ tplugP (.call₃ tshiftP declBody xDp .zero) declArgs)

/-- A declaration use `~i.` followed by its arguments. -/
def declC : Fn 3 :=
  .ite nfP
    (.ite (.mul (ifEq₂ (.fst decE) sortB .one .zero)
        (ifEq₂ (.fst (.snd (.snd decE))) xS .one .zero))
      (.ite declLoop (pushP (.fst (.sub declLoop .one)) plugC) .zero) .zero)
    .zero

/-- The argument sorts of a term tag, `0` for none. -/
def sigTP (c : Fn k) : Fn k :=
  .ite (ltP (tArityP c) (.num 5))
    (ifEq (tArityP c) 0 (wordC [])
      (ifEq (tArityP c) 1 (wordC [84])
        (ifEq (tArityP c) 2 (wordC [84, 84]) (wordC [84, 84, 84, 84]))))
    .zero

/-- The argument sorts of a formula tag, `0` for none. -/
def sigFP (c : Fn k) : Fn k :=
  ifEq c 48 (wordC [84, 84]) (ifEq c 49 (wordC [84, 84]) (ifEq c 50 (wordC [])
    (ifEq c 51 (wordC [70, 70]) (ifEq c 52 (wordC [70, 70]) (ifEq c 53 (wordC [70, 70])
      (ifEq c 54 (wordC [70]) (ifEq c 55 (wordC [70]) .zero)))))))

/-- The argument sorts of the node. -/
def nodeSig : Fn 3 := .ite xS (sigFP xC) (sigTP xC)
/-- The depth of the arguments of the node. -/
def nodeDep : Fn 3 := .add xDp (.ite xS (ifEq xC 54 .one (ifEq xC 55 .one .zero)) .zero)
/-- The arguments of the node. -/
def nodeLoop : Fn 3 := .call₂ argsP (.var 1) (.pr xD (.pr nodeSig (.pr (.add xP .one) nodeDep)))

/-- A node: its tag followed by its arguments. -/
def nodeC : Fn 3 :=
  .ite nodeSig
    (.ite nodeLoop
      (pushP (.fst (.sub nodeLoop .one))
        (.cat (.add c256 xC) (.snd (.snd (.snd (.sub nodeLoop .one))))))
      .zero)
    .zero

/-- **One entry of the next table** (inputs `e`, `T`, `⟪a, ⟪ds, params⟫⟫`). -/
def stepP : Fn 3 :=
  .ite (ltP xP (.len xA))
    (ifEq xC 63 paramC (ifEq xC 126 declC (.ite xS nodeC (ifEq xC 48 varC nodeC))))
    .zero

/-- The size of the table, `2 (|w| + 1)²`. -/
def sizeP : Fn 1 :=
  .mul (.num 2) (.mul (.add (.len (.fst (.var 0))) .one) (.add (.len (.fst (.var 0))) .one))

/-- A whole word at sort `s` (inputs `a`, `ds`, `params`). -/
def readAllP (s : ℕ) : Fn 3 :=
  let ent : Fn 3 := lookP (.call₂ (tableP stepP sizeP) (.add (.len (.var 0)) .one)
    (.pr (.var 0) (.pr (.var 1) (.var 2)))) (.num s)
  .ite ent (ifEq₂ (.fst (.sub ent .one)) (.len (.var 0)) (.add (.snd (.sub ent .one)) .one) .zero)
    .zero

/-- **`readTermAll`** (inputs `a`, `ds`, `params`). -/
def readTermAllP : Fn 3 := readAllP 0

/-- **`readFormulaAll`** (inputs `a`, `ds`, `params`). -/
def readFormulaAllP : Fn 3 := readAllP 1

/-- A reader result tagged with sort code `k`: `0 ↦ 0` and `c + 1 ↦ ⟪k, c⟫ + 1`. -/
def tagRes (k : ℕ) (r : Fn 4) : Fn 4 := .ite r (.add (.pr (.num k) (.sub r .one)) .one) .zero

/-- **`readSynAll`** (inputs `a`, `ds`, `params` and the sort byte `s`). -/
def readSynAllP : Fn 4 :=
  ifEq (.var 3) 84 (tagRes 0 (.call₃ readTermAllP (.var 0) (.var 1) (.var 2)))
    (ifEq (.var 3) 70 (tagRes 1 (.call₃ readFormulaAllP (.var 0) (.var 1) (.var 2))) .zero)

end Programs

section Nat

open TrialC InstProg

variable (w : Bytes) (ds : List Decl) (params : Bytes)

/-- The code of a term read. -/
noncomputable def optT : Option (ℕ × Term) → ℕ
  | none => 0
  | some (q, t) => pair q (wordnum t.encode) + 1

/-- The code of a formula read. -/
noncomputable def optF : Option (ℕ × Formula) → ℕ
  | none => 0
  | some (q, g) => pair q (wordnum g.encode) + 1

/-- The code of the arguments read. -/
noncomputable def loopCode : Option (ℕ × List Syn) → ℕ
  | none => 0
  | some (q, args) => pair q (pair args.length (pair (encL (args.reverse.map synCode))
      (wordnum (args.flatMap synEnc)))) + 1

/-- The lookups of the argument loop at depth `d`: the table holds the reads at fuel `f`. -/
def Looks (f D d T : ℕ) : Prop :=
  ∀ q, nthP.eval ![2 * (q * D + d), T] = optT (Reader.readTerm w ds params f q d) ∧
    nthP.eval ![2 * (q * D + d) + 1, T] = optF (Reader.readFormula w ds params f q d)

theorem argsG_nat (f D d T q₀ : ℕ) (sig : Bytes) (hT : Looks w ds params f D d T) :
    ∀ j ≤ sig.length, argsG.eval ![j, T, pair D (pair (wordnum sig) (pair q₀ d))] =
      loopCode (Reader.readArgs w ds params f q₀ d (sig.take j))
  | 0, _ => by
    simp [argsG, pushP, eval_wordC_nat, loopCode, Reader.readArgs, encL]
  | j + 1, hj => by
    have hb : (byteAt (.fst (.snd (.var 3))) (.var 1) : Fn 4).eval
        ![argsG.eval ![j, T, pair D (pair (wordnum sig) (pair q₀ d))], j, T,
          pair D (pair (wordnum sig) (pair q₀ d))] = (sig[j]'(by omega)).toNat :=
      byteAt_nat sig (by omega) _ _ _ (by simp) (by simp)
    rw [List.take_succ_eq_append_getElem (by omega), ReadSyn.readArgs_snoc]
    have ih := argsG_nat f D d T q₀ sig hT j (by omega)
    simp only [argsG, Fn.eval_prec_succ] at ih hb ⊢
    generalize (Fn.prec _ _ : Fn 3).eval ![j, T, pair D (pair (wordnum sig) (pair q₀ d))] = acc
      at ih hb ⊢
    subst ih
    simp only [Fn.eval_ite, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_fst,
      Fn.eval_snd, Fn.eval_add, Fn.eval_pr, Fn.eval_cat, eval_ltP_nat, eval_ifEq_nat, lookP,
      idxP, pushP, Fn.eval_call₂, Fn.eval_mul, eval_num_nat, hb, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, fsub_nat, pi₁_pair, pi₂_pair]
    rcases Reader.readArgs w ds params f q₀ d (sig.take j) with _ | ⟨q, args⟩
    · simp [loopCode]
    · simp only [loopCode, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pi₁_pair,
        pi₂_pair, Option.bind_some]
      by_cases h84 : sig[j] = 84
      · have hb84 : (sig[j]'(by omega)).toNat = 84 := by rw [h84]; rfl
        simp only [hb84, ↓reduceIte, Nat.add_zero, show (0 : ℕ) < 2 by norm_num]
        rw [ite_true_of h84, (hT q).1]
        rcases Reader.readTerm w ds params f q d with _ | ⟨q', t⟩
        · simp [optT]
        · simp [optT, encL, synCode, synEnc, wcat_nat, catCode_wordnum]
      · have hb84 : (sig[j]'(by omega)).toNat ≠ 84 := fun e => h84 (UInt8.toNat_inj.mp e)
        by_cases h70 : sig[j] = 70
        · have hb70 : (sig[j]'(by omega)).toNat = 70 := by rw [h70]; rfl
          simp only [hb70, show ¬ ((70 : ℕ) = 84) by norm_num, ↓reduceIte,
            show (1 : ℕ) < 2 by norm_num]
          rw [ite_false_of h84, ite_true_of h70, (hT q).2]
          rcases Reader.readFormula w ds params f q d with _ | ⟨q', g⟩
          · simp [optF]
          · simp [optF, encL, synCode, synEnc, wcat_nat, catCode_wordnum]
        · have hb70 : (sig[j]'(by omega)).toNat ≠ 70 := fun e => h70 (UInt8.toNat_inj.mp e)
          simp [hb84, hb70, h84, h70]


theorem argsP_nat (f D d T q₀ : ℕ) (sig : Bytes) (hT : Looks w ds params f D d T) :
    argsP.eval ![T, pair D (pair (wordnum sig) (pair q₀ d))] =
      loopCode (Reader.readArgs w ds params f q₀ d sig) := by
  simp only [argsP, Fn.eval_call₃, Fn.eval_len, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, pi₁_pair, pi₂_pair, wlen_wordnum]
  rw [argsG_nat w ds params f D d T q₀ sig hT _ le_rfl, List.take_length]

theorem revG_nat (l acc : List ℕ) : ∀ j ≤ l.length, revG.eval ![j, pair (encL l) (encL acc)] =
    pair (encL (l.drop j)) (encL ((l.take j).reverse ++ acc))
  | 0, _ => by simp [revG]
  | j + 1, hj => by
    have h1 : revG.eval ![j + 1, pair (encL l) (encL acc)] =
        pair (π₂ (π₁ (revG.eval ![j, pair (encL l) (encL acc)]) - 1))
          (pair (π₁ (π₁ (revG.eval ![j, pair (encL l) (encL acc)]) - 1))
            (π₂ (revG.eval ![j, pair (encL l) (encL acc)])) + 1) := by
      simp [revG, pushP]
    rw [h1, revG_nat l acc j (by omega), List.drop_eq_getElem_cons (by omega : j < l.length)]
    simp only [encL, pi₁_pair, pi₂_pair, Nat.add_sub_cancel]
    rw [List.take_succ_eq_append_getElem (by omega)]
    simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
      encL]

theorem revP_nat (l : List ℕ) : revP.eval ![l.length, encL l] = encL l.reverse := by
  have h := revG_nat l [] l.length le_rfl
  simp only [encL, List.take_length, List.append_nil] at h
  simp [revP, h]

/-- The code of a declaration: its sort, its argument sorts and its body. -/
noncomputable def declCode (dl : Decl) : ℕ :=
  pair dl.sort.toNat (pair (wordnum dl.sig) (synCode dl.body))

/-- The code of the declarations. -/
noncomputable def dsCode : ℕ := encL (ds.map declCode)

/-- The input of the table. -/
noncomputable def xIn : ℕ := pair (wordnum w) (pair (dsCode ds) (wordnum params))

theorem ctx_nat (p d s T : ℕ) (hd : d < w.length + 1) (hs : s < 2) :
    xA.eval ![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] = wordnum w ∧
    xDS.eval ![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] = dsCode ds ∧
    xPR.eval ![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] = wordnum params ∧
    xD.eval ![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] = w.length + 1 ∧
    xS.eval ![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] = s ∧
    xP.eval ![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] = p ∧
    xDp.eval ![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] = d := by
  have h2 : (2 * (p * (w.length + 1) + d) + s) / 2 = p * (w.length + 1) + d := by omega
  have hdiv : (p * (w.length + 1) + d) / (w.length + 1) = p := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, Nat.add_zero]
  have hmod : (p * (w.length + 1) + d) % (w.length + 1) = d := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  simp only [xA, xDS, xPR, xD, xS, xP, xDp, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_add,
    Fn.eval_len, Fn.eval_one, Fn.eval_mod, Fn.eval_div, eval_num_nat, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, xIn, pi₁_pair, pi₂_pair,
    wlen_wordnum, fmod_nat, fdiv_nat, h2]
  exact ⟨trivial, trivial, trivial, trivial, by omega, hdiv, hmod⟩


/-- The code of the entry at fuel `f`, position `p`, depth `d` and sort `s`. -/
noncomputable def entry (f p d s : ℕ) : ℕ :=
  if s = 0 then optT (Reader.readTerm w ds params f p d)
  else optF (Reader.readFormula w ds params f p d)

section Pieces

variable {w ds params} {v : Fin 3 → ℕ} {p d s : ℕ}
variable (hA : xA.eval v = wordnum w) (hDS : xDS.eval v = dsCode ds)
  (hPR : xPR.eval v = wordnum params) (hD : xD.eval v = w.length + 1) (hS : xS.eval v = s)
  (hP : xP.eval v = p) (hDp : xDp.eval v = d)
include hA hP

theorem nfP_nat : nfP.eval v = optNN (numField w (p + 1)) := by
  simp only [nfP, Fn.eval_call₂, Fn.eval_add, Fn.eval_one, hA, hP, numFieldP_nat]

omit hA hP in
include hS in
theorem sortB_nat : sortB.eval v = if s = 0 then 84 else 70 := by
  simp only [sortB, Fn.eval_ite, eval_num_nat, hS]

include hPR hS in
theorem paramC_nat (f : ℕ) (hs : s < 2) (hc : w[p]? = some 63) :
    paramC.eval v = entry w ds params (f + 1) p d s := by
  have hn := nfP_nat hA hP
  have hb := sortB_nat hS
  simp only [paramC, nfQ, nfJ, Fn.eval_ite, Fn.eval_mul, eval_ltP_nat, eval_ifEq₂_nat, pushP,
    Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_len, Fn.eval_one,
    Fn.eval_zero, Fn.eval_call₁, hn, hb, hPR, wlen_wordnum, fsub_nat]
  unfold entry
  rw [Reader.readTerm, Reader.readFormula]
  simp only [hc, ↓reduceIte, Option.bind_eq_bind]
  rcases hnf : numField w (p + 1) with _ | ⟨q, j⟩
  · simp only [optNN, ↓reduceIte, Option.bind_none]
    split_ifs <;> rfl
  · rw [hnf] at hn
    simp only [optNN, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pi₁_pair, pi₂_pair,
      Option.bind_some, SubstProg.paramCodeP_nat]
    by_cases hj : j < params.length
    · have hbj : (byteAt xPR (.snd (.sub nfP .one)) : Fn 3).eval v = (params[j]).toNat := by
        refine byteAt_nat params hj _ _ _ hPR ?_
        simp [hn, optNN]
      rw [hbj, List.getElem?_eq_getElem hj]
      rcases Nat.lt_or_ge s 1 with h0 | h1
      · obtain rfl : s = 0 := by omega
        by_cases h84 : params[j] = 84
        · simp [hj, h84, optT]
        · have : (params[j]).toNat ≠ 84 := fun e => h84 (UInt8.toNat_inj.mp e)
          simp [hj, h84, this, optT]
      · obtain rfl : s = 1 := by omega
        by_cases h70 : params[j] = 70
        · simp [hj, h70, optF, Syn.fparam_encode]
        · have : (params[j]).toNat ≠ 70 := fun e => h70 (UInt8.toNat_inj.mp e)
          simp [hj, h70, this, optF]
    · rw [List.getElem?_eq_none (by omega)]
      split_ifs <;> simp_all [optT, optF]

theorem varC_nat (f : ℕ) (hc : w[p]? = some 48) :
    varC.eval v = entry w ds params (f + 1) p d 0 := by
  have hn := nfP_nat hA hP
  simp only [varC, nfQ, nfJ, Fn.eval_ite, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_call₁, hn, fsub_nat]
  unfold entry
  rw [Reader.readTerm]
  simp only [hc, show (48 : UInt8) ≠ 63 by decide, show (48 : UInt8) ≠ 126 by decide,
    ↓reduceIte, show hexDigit 48 = 0 by decide]
  rcases numField w (p + 1) with _ | ⟨q, i⟩
  · rfl
  · simp [optNN, optT, varCodeP_nat]

end Pieces


theorem sigTP_nat {k : ℕ} (c : Fn k) (u : Fin k → ℕ) :
    (sigTP c).eval u = if Machine.tArity (c.eval u) < 5 then
      wordnum (List.replicate (Machine.tArity (c.eval u)) 84) else 0 := by
  have h := tArity_le (c.eval u)
  simp only [sigTP, Fn.eval_ite, eval_ltP_nat, eval_ifEq_nat, eval_tArityP_nat, eval_num_nat,
    Fn.eval_zero, eval_wordC_nat]
  have : Machine.tArity (c.eval u) = 0 ∨ Machine.tArity (c.eval u) = 1 ∨
      Machine.tArity (c.eval u) = 2 ∨ Machine.tArity (c.eval u) = 4 ∨
      Machine.tArity (c.eval u) = 5 := by
    unfold Machine.tArity; split_ifs <;> simp
  rcases this with h | h | h | h | h <;> simp [h]

theorem sigFP_nat {k : ℕ} (c : Fn k) (u : Fin k → ℕ) :
    (sigFP c).eval u = match fSig (c.eval u) with
      | none => 0
      | some sig => wordnum sig := by
  simp only [sigFP, eval_ifEq_nat, eval_wordC_nat, Fn.eval_zero, fSig]
  split_ifs <;> simp_all

section Pieces

variable {w ds params} {v : Fin 3 → ℕ} {p d s : ℕ}
variable (hA : xA.eval v = wordnum w) (hDS : xDS.eval v = dsCode ds)
  (hD : xD.eval v = w.length + 1) (hS : xS.eval v = s) (hP : xP.eval v = p) (hDp : xDp.eval v = d)
include hA hP hD hS hDp

theorem nodeC_nat (f T : ℕ) (hv1 : v 1 = T) (hs : s < 2) {c : UInt8} (hc : w[p]? = some c)
    (h63 : c ≠ 63) (h126 : c ≠ 126) (h48 : s = 1 ∨ c ≠ 48)
    (hT : Looks w ds params f (w.length + 1) (d + if s = 1 then fDep c.toNat else 0) T) :
    nodeC.eval v = entry w ds params (f + 1) p d s := by
  obtain ⟨hp, hwc⟩ := List.getElem?_eq_some_iff.mp hc
  have hC : xC.eval v = c.toNat := byteAt_nat w hp _ _ _ hA hP ▸ by rw [hwc]
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · have h48' : c ≠ 48 := by tauto
    unfold entry
    rw [ite_true_of rfl, readTerm_node w ds params f p d hc h63 h126 h48']
    simp only [show ¬ ((0 : ℕ) = 1) by norm_num, ↓reduceIte, Nat.add_zero] at hT
    have hsig : nodeSig.eval v = if Machine.tArity c.toNat < 5 then
        wordnum (List.replicate (Machine.tArity c.toNat) 84) else 0 := by
      simp only [nodeSig, Fn.eval_ite, hS, ↓reduceIte, sigTP_nat, hC]
    by_cases ha : Machine.tArity c.toNat < 5
    · rw [ite_true_of ha] at hsig
      have hdep : nodeDep.eval v = d := by
        simp only [nodeDep, Fn.eval_add, Fn.eval_ite, hS, hDp, ↓reduceIte, Fn.eval_zero,
          Nat.add_zero]
      have hloop : nodeLoop.eval v = loopCode (Reader.readArgs w ds params f (p + 1) d
          (List.replicate (Machine.tArity c.toNat) 84)) := by
        simp only [nodeLoop, Fn.eval_call₂, Fn.eval_pr, Fn.eval_add, Fn.eval_var, Fn.eval_one, hv1,
          hD, hsig, hP, hdep]
        exact argsP_nat w ds params f _ d T _ _ hT
      simp only [nodeC, Fn.eval_ite, hsig, hloop, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_fst,
        Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_cat, eval_c256_nat, hC,
        fsub_nat, ite_true_of ha]
      have hw0 : wordnum (List.replicate (Machine.tArity c.toNat) 84) ≠ 0 := by
        have := (wordnum_bounds (List.replicate (Machine.tArity c.toNat) (84 : UInt8))).1
        have : 0 < 256 ^ (List.replicate (Machine.tArity c.toNat) (84 : UInt8)).length := by
          positivity
        omega
      rw [ite_false_of hw0]
      rcases hr : Reader.readArgs w ds params f (p + 1) d
        (List.replicate (Machine.tArity c.toNat) 84) with _ | ⟨q, args⟩
      · simp [loopCode, optT]
      · have hsorts := readArgs_sorts w ds params f d _ _ _ _ hr
        simp only [loopCode, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pi₁_pair,
          pi₂_pair, Option.map_some, optT, termOfTag_enc' ha hsorts]
        rw [wcat_nat, show 256 + c.toNat = wordnum [c] by simp [wordnum], catCode_wordnum]
        rfl
    · rw [ite_false_of ha] at hsig ⊢
      simp only [nodeC, Fn.eval_ite, hsig, ↓reduceIte, optT, Fn.eval_zero]
  · unfold entry
    rw [ite_false_of (by norm_num), readFormula_node w ds params f p d hc h63 h126]
    simp only [↓reduceIte] at hT
    have hsig : nodeSig.eval v = match fSig c.toNat with
        | none => 0
        | some sig => wordnum sig := by
      simp only [nodeSig, Fn.eval_ite, hS, Nat.one_ne_zero, ↓reduceIte, sigFP_nat, hC]
    have hdep : nodeDep.eval v = d + fDep c.toNat := by
      simp only [nodeDep, Fn.eval_add, Fn.eval_ite, hS, hDp, Nat.one_ne_zero, ↓reduceIte,
        eval_ifEq_nat, hC, Fn.eval_one, Fn.eval_zero, fDep]
      split_ifs <;> simp_all
    rcases hf : fSig c.toNat with _ | sig
    · rw [hf] at hsig
      simp only [nodeC, Fn.eval_ite, hsig, ↓reduceIte, optF, Fn.eval_zero]
    · rw [hf] at hsig
      have hloop : nodeLoop.eval v = loopCode (Reader.readArgs w ds params f (p + 1)
          (d + fDep c.toNat) sig) := by
        simp only [nodeLoop, Fn.eval_call₂, Fn.eval_pr, Fn.eval_add, Fn.eval_var, Fn.eval_one, hv1,
          hD, hsig, hP, hdep]
        exact argsP_nat w ds params f _ _ T _ _ hT
      have hw0 : wordnum sig ≠ 0 := by
        have := (wordnum_bounds sig).1
        have : 0 < 256 ^ sig.length := by positivity
        omega
      simp only [nodeC, Fn.eval_ite, hsig, hloop, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_fst,
        Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_cat, eval_c256_nat, hC,
        fsub_nat, hw0, ↓reduceIte]
      rcases hr : Reader.readArgs w ds params f (p + 1) (d + fDep c.toNat) sig with _ | ⟨q, args⟩
      · simp [loopCode, optF]
      · have hsorts := readArgs_sorts w ds params f _ _ _ _ _ hr
        simp only [loopCode, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pi₁_pair,
          pi₂_pair, Option.map_some, optF, fOfTag_enc hf hsorts]
        rw [wcat_nat, show 256 + c.toNat = wordnum [c] by simp [wordnum], catCode_wordnum]
        rfl


include hDS in
theorem declC_nat (f T : ℕ) (hv1 : v 1 = T) (hs : s < 2) (hc : w[p]? = some 126)
    (hT : Looks w ds params f (w.length + 1) d T) :
    declC.eval v = entry w ds params (f + 1) p d s := by
  have hn := nfP_nat hA hP
  have hb := sortB_nat hS
  have hL := fun sig q => argsP_nat w ds params f (w.length + 1) d T q sig hT
  unfold entry
  rw [Reader.readTerm, Reader.readFormula]
  simp only [hc, show (126 : UInt8) ≠ 63 by decide, ↓reduceIte, Option.bind_eq_bind]
  rcases hnf : numField w (p + 1) with _ | ⟨q, j⟩
  · simp only [declC, Fn.eval_ite, hn, hnf, optNN, ↓reduceIte, Fn.eval_zero, Option.bind_none]
    split_ifs <;> rfl
  · rw [hnf] at hn
    have hdec : decE.eval v = (ds.map declCode).getD j 0 := by
      simp only [decE, lookP, Fn.eval_call₂, nfJ, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, hn, hDS,
        optNN, Nat.add_sub_cancel, pi₂_pair, fsub_nat, dsCode, nthP_getD]
    have ev : ∀ x : ℕ, decE.eval v = x → declC.eval v =
        if (if π₁ x = (if s = 0 then 84 else 70) then 1 else 0) *
            (if π₁ (π₂ (π₂ x)) = s then 1 else 0) = 0 then 0
        else if argsP.eval ![T, pair (w.length + 1) (pair (π₁ (π₂ x)) (pair q d))] = 0 then 0
        else pair (π₁ (argsP.eval ![T, pair (w.length + 1) (pair (π₁ (π₂ x)) (pair q d))] - 1))
          (plugC.eval v) + 1 := by
      intro x hx
      simp only [declC, declLoop, nfQ, Fn.eval_ite, Fn.eval_mul, eval_ifEq₂_nat, Fn.eval_fst,
        Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_call₂, Fn.eval_pr,
        Fn.eval_var, pushP, Fn.eval_add, hn, hb, hS, hx, hD, hDp, hv1, optNN, pi₁_pair,
        fsub_nat, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
    simp only [Option.bind_some]
    rcases hdj : ds[j]? with _ | ⟨sort, sig, body⟩
    · have h0 : (ds.map declCode).getD j 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hdj]
        rfl
      rw [ev 0 (hdec.trans h0)]
      simp only [pi₁_zero', pi₂_zero']
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [optT, optF]
    · have h1 : (ds.map declCode).getD j 0 = declCode ⟨sort, sig, body⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hdj]
        rfl
      have hx := hdec.trans h1
      rw [ev _ hx]
      have hdl : declLoop.eval v = loopCode (Reader.readArgs w ds params f q d sig) := by
        simp only [declLoop, nfQ, Fn.eval_call₂, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub,
          Fn.eval_one, Fn.eval_var, hv1, hD, hDp, hx, hn, optNN, declCode, pi₁_pair, pi₂_pair,
          fsub_nat, Nat.add_sub_cancel]
        exact hL sig q
      have hargs : ∀ q' args, Reader.readArgs w ds params f q d sig = some (q', args) →
          declArgs.eval v = pair args.length (synsCode args) := by
        intro q' args hr
        have hrev := revP_nat (args.reverse.map synCode)
        simp only [List.length_map, List.length_reverse, List.map_reverse,
          List.reverse_reverse] at hrev
        simp only [declArgs, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, Fn.eval_one,
          Fn.eval_call₂, hdl, hr, loopCode, pi₁_pair, pi₂_pair, fsub_nat, Nat.add_sub_cancel,
          List.map_reverse, hrev, synsCode]
      have hbody : declBody.eval v = π₂ (synCode body) := by
        simp only [declBody, Fn.eval_snd, hx, declCode, pi₂_pair]
      simp only [declCode, pi₁_pair, pi₂_pair]
      rw [hL sig q]
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · simp only [↓reduceIte]
        by_cases hsort : sort = 84
        · subst hsort
          rcases body with t | g
          · rcases hr : Reader.readArgs w ds params f q d sig with _ | ⟨q', args⟩
            · simp [loopCode, optT, hr]
            · have hpl : plugC.eval v = wordnum ((t.shift d 0).plug args).encode := by
                simp only [plugC, Fn.eval_ite, hS, ↓reduceIte, Fn.eval_call₂, Fn.eval_call₃,
                  Fn.eval_zero, hbody, hDp, hargs q' args hr, synCode, pi₂_pair,
                  SubstProg.tshiftP_nat, SubstProg.tplugP_nat]
              simp [loopCode, optT, hpl, synCode, hr]
          · simp [synCode, optT]
        · have h84 : sort.toNat ≠ 84 := fun e => hsort (UInt8.toNat_inj.mp e)
          simp only [h84, ↓reduceIte, zero_mul]
          split
          · rename_i heq
            simp only [Option.some.injEq, Decl.mk.injEq] at heq
            exact absurd heq.1 hsort
          · rfl
      · simp only [Nat.one_ne_zero, ↓reduceIte]
        by_cases hsort : sort = 70
        · subst hsort
          rcases body with t | g
          · simp [synCode, optF]
          · rcases hr : Reader.readArgs w ds params f q d sig with _ | ⟨q', args⟩
            · simp [loopCode, optF, hr]
            · have hpl : plugC.eval v = wordnum ((g.shift d 0).plug args).encode := by
                simp only [plugC, Fn.eval_ite, hS, Nat.one_ne_zero, ↓reduceIte, Fn.eval_call₂,
                  Fn.eval_call₃, Fn.eval_zero, hbody, hDp, hargs q' args hr, synCode, pi₂_pair,
                  SubstProg.fshiftP_nat, SubstProg.fplugP_nat]
              simp [loopCode, optF, hpl, synCode, hr]
        · have h70 : sort.toNat ≠ 70 := fun e => hsort (UInt8.toNat_inj.mp e)
          simp only [h70, ↓reduceIte, zero_mul]
          split
          · rename_i heq
            simp only [Option.some.injEq, Decl.mk.injEq] at heq
            exact absurd heq.1 hsort
          · rfl

end Pieces

theorem entry_none (f p d s : ℕ) (hp : w.length ≤ p) : entry w ds params (f + 1) p d s = 0 := by
  unfold entry
  rw [Reader.readTerm, Reader.readFormula]
  simp [List.getElem?_eq_none hp, optT, optF]

/-- **One entry of the next table.** -/
theorem stepP_nat (f T : ℕ)
    (hT : ∀ d', d' + f ≤ w.length + 1 → Looks w ds params f (w.length + 1) d' T)
    (p d s : ℕ) (hs : s < 2) (hd : d + (f + 1) ≤ w.length + 1) :
    stepP.eval ![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] =
      entry w ds params (f + 1) p d s := by
  obtain ⟨hA, hDS, hPR, hD, hS, hP, hDp⟩ := ctx_nat w ds params p d s T (by omega) hs
  have hv1 : (![2 * (p * (w.length + 1) + d) + s, T, xIn w ds params] : Fin 3 → ℕ) 1 = T := rfl
  simp only [stepP, Fn.eval_ite, eval_ltP_nat, eval_ifEq_nat, Fn.eval_len, hA, hP, hS,
    wlen_wordnum, Fn.eval_zero]
  by_cases hp : p < w.length
  · have hc : w[p]? = some w[p] := List.getElem?_eq_getElem hp
    have hC := byteAt_nat w hp xA xP _ hA hP
    rw [show (byteAt xA xP : Fn 3) = xC from rfl] at hC
    rw [hC]
    simp only [hp, ↓reduceIte]
    by_cases h63 : w[p] = 63
    · rw [h63] at hc
      simp only [h63, show (63 : UInt8).toNat = 63 from rfl, ↓reduceIte]
      exact paramC_nat hA hPR hS hP f hs hc
    · have h63' : (w[p]).toNat ≠ 63 := fun e => h63 (UInt8.toNat_inj.mp e)
      simp only [h63', ↓reduceIte]
      by_cases h126 : w[p] = 126
      · rw [h126] at hc
        simp only [h126, show (126 : UInt8).toNat = 126 from rfl, ↓reduceIte]
        exact declC_nat hA hDS hD hS hP hDp f T hv1 hs hc (hT d (by omega))
      · have h126' : (w[p]).toNat ≠ 126 := fun e => h126 (UInt8.toNat_inj.mp e)
        simp only [h126', ↓reduceIte]
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · simp only [↓reduceIte]
          by_cases h48 : w[p] = 48
          · rw [h48] at hc
            simp only [h48, show (48 : UInt8).toNat = 48 from rfl, ↓reduceIte]
            exact varC_nat hA hP f hc
          · have h48' : (w[p]).toNat ≠ 48 := fun e => h48 (UInt8.toNat_inj.mp e)
            simp only [h48', ↓reduceIte]
            exact nodeC_nat hA hD hS hP hDp f T hv1 hs hc h63 h126 (Or.inr h48)
              (by simpa using hT d (by omega))
        · simp only [Nat.one_ne_zero, ↓reduceIte]
          have hf : fDep (w[p]).toNat ≤ 1 := by unfold fDep; split_ifs <;> simp
          exact nodeC_nat hA hD hS hP hDp f T hv1 hs hc h63 h126 (Or.inl rfl)
            (by simpa using hT (d + fDep (w[p]).toNat) (by omega))
  · simp only [hp, ↓reduceIte]
    exact (entry_none w ds params f p d s (by omega)).symm

/-- The entries of the table. -/
def Good (f e v : ℕ) : Prop :=
  ∃ p d s, e = 2 * (p * (w.length + 1) + d) + s ∧ s < 2 ∧ d + f ≤ w.length + 1 ∧
    v = entry w ds params f p d s

theorem sizeP_nat : sizeP.eval ![xIn w ds params] = 2 * ((w.length + 1) * (w.length + 1)) := by
  simp [sizeP, xIn, wlen_wordnum]

/-- **The table at fuel `f` holds the reads at fuel `f`.** -/
theorem table_nat (f p d s : ℕ) (hs : s < 2) (hd : d + f ≤ w.length + 1) :
    nthP.eval ![2 * (p * (w.length + 1) + d) + s,
      (tableP stepP sizeP).eval ![f, xIn w ds params]] = entry w ds params f p d s := by
  refine table_spec stepP sizeP (xIn w ds params) _ (sizeP_nat w ds params) (Good w ds params)
    ?_ ?_ ?_ f _ _ ⟨p, d, s, rfl, hs, hd, rfl⟩
  · rintro e v ⟨p, d, s, -, -, -, rfl⟩
    unfold entry
    rw [Reader.readTerm, Reader.readFormula]
    split_ifs <;> rfl
  · rintro f e v ⟨p, d, s, rfl, hs, hd, rfl⟩ he
    apply entry_none
    by_contra hp
    have h1 : (p + 1) * (w.length + 1) ≤ w.length * (w.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (w.length + 1) * (w.length + 1) = w.length * (w.length + 1) + (w.length + 1) := by
      ring
    have h3 : (p + 1) * (w.length + 1) = p * (w.length + 1) + (w.length + 1) := by ring
    omega
  · rintro f T ih e v ⟨p, d, s, rfl, hs, hd, rfl⟩ -
    refine stepP_nat w ds params f T (fun d' hd' q => ⟨?_, ?_⟩) p d s hs hd
    · exact ih _ _ ⟨q, d', 0, by ring, by norm_num, hd', by simp [entry]⟩
    · exact ih _ _ ⟨q, d', 1, rfl, by norm_num, hd', by simp [entry]⟩

/-- The code of a whole word read as a term or a formula. -/
noncomputable def optW {α : Type} (enc : α → Bytes) : Option α → ℕ
  | none => 0
  | some x => wordnum (enc x) + 1

theorem readAllP_nat (s : ℕ) (hs : s < 2) :
    (readAllP s).eval ![wordnum w, dsCode ds, wordnum params] =
      match entry w ds params (w.length + 1) 0 0 s with
      | 0 => 0
      | e + 1 => if π₁ e = w.length then π₂ e + 1 else 0 := by
  have ht := table_nat w ds params (w.length + 1) 0 0 s hs (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at ht
  simp only [readAllP, lookP, Fn.eval_ite, eval_ifEq₂_nat, Fn.eval_call₂, Fn.eval_add,
    Fn.eval_len, Fn.eval_var, Fn.eval_one, Fn.eval_zero, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_sub, eval_num_nat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, wlen_wordnum, fsub_nat]
  rw [show pair (wordnum w) (pair (dsCode ds) (wordnum params)) = xIn w ds params from rfl, ht]
  rcases entry w ds params (w.length + 1) 0 0 s with _ | e
  · rfl
  · simp

/-- **`readTermAll` in ℕ.** -/
theorem readTermAllP_nat :
    readTermAllP.eval ![wordnum w, dsCode ds, wordnum params] =
      optW Term.encode (readTermAll w ds params) := by
  rw [readTermAllP, readAllP_nat w ds params 0 (by norm_num)]
  unfold entry readTermAll
  simp only [↓reduceIte]
  rcases Reader.readTerm w ds params (w.length + 1) 0 0 with _ | ⟨q, t⟩
  · rfl
  · simp only [optT, pi₁_pair, pi₂_pair]
    split_ifs <;> rfl

/-- **`readFormulaAll` in ℕ.** -/
theorem readFormulaAllP_nat :
    readFormulaAllP.eval ![wordnum w, dsCode ds, wordnum params] =
      optW Formula.encode (readFormulaAll w ds params) := by
  rw [readFormulaAllP, readAllP_nat w ds params 1 (by norm_num)]
  unfold entry readFormulaAll
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rcases Reader.readFormula w ds params (w.length + 1) 0 0 with _ | ⟨q, g⟩
  · rfl
  · simp only [optF, pi₁_pair, pi₂_pair]
    split_ifs <;> rfl

/-- The code of a whole word read at a sort. -/
noncomputable def optS : Option Syn → ℕ
  | none => 0
  | some x => SubstProg.synCode x + 1

/-- **`readSynAll` in ℕ.** -/
theorem readSynAllP_nat (s : UInt8) :
    readSynAllP.eval ![wordnum w, dsCode ds, wordnum params, s.toNat] =
      optS (readSynAll w s ds params) := by
  simp only [readSynAllP, eval_ifEq_nat, tagRes, Fn.eval_ite, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_add, Fn.eval_pr, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, eval_num_nat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, readTermAllP_nat, readFormulaAllP_nat, fsub_nat]
  unfold readSynAll
  by_cases h1 : s = 84
  · subst h1
    simp only [show (84 : UInt8).toNat = 84 from rfl, ↓reduceIte]
    rcases readTermAll w ds params with _ | t <;> simp [optW, optS, SubstProg.synCode]
  · have h1' : s.toNat ≠ 84 := fun h => h1 (UInt8.toNat_inj.mp (by rw [h]; rfl))
    by_cases h2 : s = 70
    · subst h2
      simp only [show (70 : UInt8).toNat = 70 from rfl, ↓reduceIte]
      rcases readFormulaAll w ds params with _ | g <;> simp [optW, optS, SubstProg.synCode]
    · have h2' : s.toNat ≠ 70 := fun h => h2 (UInt8.toNat_inj.mp (by rw [h]; rfl))
      simp [h1, h2, h1', h2', optS]

end Nat

end ReadProg

end CDEBot.Arith
