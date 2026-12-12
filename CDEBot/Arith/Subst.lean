import CDEBot.Arith.ScanProg

/-!
# The substitution family as programs (M20a)

Each operation of the substitution family of the checker is the scanner of `Arith/Scan.lean`
with a program rendering its holes (`Arith/ScanProg.lean`). On the code of a formula or term each
program computes the code of the result in ℕ:

* `fshiftP`, `tshiftP`: `Formula.shift`, `Term.shift`;
* `fsubstP`, `tsubstP`: `Formula.subst`, `Term.subst`, and so `finstP` (`instantiate`) and
  `generalP` (`general`);
* `fmanyP`: `Formula.many`;
* `fplugP`, `tplugP`: `Formula.plug`, `Term.plug`;
* `fscopeLeP`, `tscopeLeP`: the tests `scope ≤ s`, through `shift_eq_self_iff`: a formula is
  unchanged by a shift at `s` exactly when its scope is at most `s`;
* `ffreesP`: the test `frees`, through `subst_zero_eq_self_iff`;
* `fordP`, `tordP`, `fnpP`, `tnpP`: `ordinary` and `noParam`, from the flags of the scanner.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (b2n encL proj ifEq ifEq₂ ltP c256 wordC varCodeP binCodeP)
open ScanProg (encS mk outP scanP acceptP ordP npP consP)

/-! ## Syntax: shifts that change nothing, substitutions that change nothing -/

namespace Syn

theorem tshift_eq_self_iff (d : ℕ) : ∀ t : Term, t.shift 1 d = t ↔ t.scope ≤ d := by
  intro t
  induction t with
  | var i =>
    simp only [Term.shift, Term.bind, Term.scope]
    split_ifs with h <;> simp <;> omega
  | zero | param _ => simp [Term.shift, Term.bind, Term.scope]
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih =>
    simp only [Term.shift, Term.bind, Term.scope] at ih ⊢
    simpa using ih
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    simp only [Term.shift, Term.bind, Term.scope] at iha ihb ⊢
    simp only [Term.add.injEq, Term.mul.injEq, Term.cat.injEq, Term.quot.injEq, Term.inst.injEq,
      iha, ihb, max_le_iff]
  | good a b c e iha ihb ihc ihe =>
    simp only [Term.shift, Term.bind, Term.scope] at iha ihb ihc ihe ⊢
    simp only [Term.good.injEq, iha, ihb, ihc, ihe, max_le_iff, and_assoc]

/-- **A formula is unchanged by a shift at `d` exactly when its scope is at most `d`.** -/
theorem fshift_eq_self_iff : ∀ (f : Formula) (d : ℕ), f.shift 1 d = f ↔ f.scope ≤ d := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro d
    have ha := tshift_eq_self_iff d a
    have hb := tshift_eq_self_iff d b
    simp only [Term.shift] at ha hb
    simp only [Formula.shift, Formula.bind, Formula.scope, Formula.eq.injEq, Formula.lt.injEq,
      ha, hb, max_le_iff]
  | falsum | param _ => intro d; simp [Formula.shift, Formula.bind, Formula.scope]
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro d
    have hp := ihp d
    have hq := ihq d
    simp only [Formula.shift] at hp hq
    simp only [Formula.shift, Formula.bind, Formula.scope, Formula.imp.injEq, Formula.and.injEq,
      Formula.or.injEq, hp, hq, max_le_iff]
  | all p ih | ex p ih =>
    intro d
    have hp := ih (d + 1)
    simp only [Formula.shift] at hp
    simp only [Formula.shift, Formula.bind, Formula.scope, Formula.all.injEq, Formula.ex.injEq, hp]
    omega

theorem tsubst_zero_eq_self_iff (i n : ℕ) : ∀ t : Term,
    t.bind (Formula.substVar i .zero 0 n) .param = t ↔ t.anyVar (fun q => q == i + n) = false := by
  intro t
  induction t with
  | var q =>
    simp only [Term.bind, Formula.substVar, Term.anyVar]
    by_cases h1 : q < n
    · have : (q == i + n) = false := by simp; omega
      simp [h1, this]
    · by_cases h2 : q = n + i
      · subst h2
        simp [Term.shift, Term.bind, Nat.add_comm]
      · have : (q == i + n) = false := by simp; omega
        simp [h1, h2, this]
  | zero | param _ => simp [Term.bind, Term.anyVar]
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih =>
    simpa [Term.bind, Term.anyVar] using ih
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    simp [Term.bind, Term.anyVar, iha, ihb]
  | good a b c e iha ihb ihc ihe =>
    simp [Term.bind, Term.anyVar, iha, ihb, ihc, ihe, and_assoc]

/-- **A substitution of `0` for the variable `i` changes nothing exactly when `i` is not free.** -/
theorem fsubst_zero_eq_self_iff (i : ℕ) : ∀ (f : Formula) (n : ℕ),
    f.bind (Formula.substVar i .zero 0) (fun _ j => .param j) (fun _ j => .param j) n = f ↔
      f.anyVar (fun n q => q == i + n) n = false := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n
    simp [Formula.bind, Formula.anyVar, tsubst_zero_eq_self_iff i n]
  | falsum | param _ => intro n; simp [Formula.bind, Formula.anyVar]
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n
    simp [Formula.bind, Formula.anyVar, ihp n, ihq n]
  | all p ih | ex p ih =>
    intro n
    simp [Formula.bind, Formula.anyVar, ih (n + 1)]

theorem frees_iff (i : ℕ) (f : Formula) : f.subst i .zero 0 = f ↔ f.frees i = false :=
  fsubst_zero_eq_self_iff i f 0

theorem fparam_encode (j : ℕ) : (Formula.param j).encode = (Term.param j).encode := rfl

theorem sep_inj : ∀ {a b r r' : Bytes}, (46 : UInt8) ∉ a → (46 : UInt8) ∉ b →
    a ++ 46 :: r = b ++ 46 :: r' → a = b ∧ r = r'
  | [], [], r, r', _, _, h => by simpa using h
  | [], c :: b, r, r', _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hb
  | c :: a, [], r, r', ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1.symm ▸ List.mem_cons_self) ha
  | c :: a, d :: b, r, r', ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := sep_inj (fun m => ha (List.mem_cons_of_mem _ m))
      (fun m => hb (List.mem_cons_of_mem _ m)) h
    exact ⟨by rw [h1], h2⟩

theorem binary_inj {i j : ℕ} {r r' : Bytes}
    (h : Term.binary i ++ 46 :: r = Term.binary j ++ 46 :: r') :
    i = j ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_inj (Abstract.dot_not_mem_binary i) (Abstract.dot_not_mem_binary j) h
  refine ⟨?_, h2⟩
  rw [← Abstract.foldl_binary i, ← Abstract.foldl_binary j, h1]

-- One `simp` closes the mismatched constructors of each case and splits the matching one.
set_option linter.flexible false in
/-- **Encodings of terms form a prefix code.** -/
theorem tenc_inj : ∀ (t u : Term) (r r' : Bytes), t.encode ++ r = u.encode ++ r' →
    t = u ∧ r = r' := by
  intro t
  induction t with
  | var i =>
    intro u r r' h
    cases u <;> simp (config := { decide := true }) [Term.encode] at h
    obtain ⟨rfl, rfl⟩ := binary_inj (by simpa using h)
    exact ⟨rfl, rfl⟩
  | param i =>
    intro u r r' h
    cases u <;> simp (config := { decide := true }) [Term.encode] at h
    obtain ⟨rfl, rfl⟩ := binary_inj (by simpa using h)
    exact ⟨rfl, rfl⟩
  | zero =>
    intro u r r' h
    cases u <;> simp (config := { decide := true }) [Term.encode] at h ⊢
    exact h
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih =>
    intro u r r' h
    cases u <;> simp (config := { decide := true }) [Term.encode] at h ⊢
    exact ih _ _ _ h
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    intro u r r' h
    cases u <;> simp (config := { decide := true }) [Term.encode] at h ⊢
    obtain ⟨h1, h2⟩ := iha _ _ _ h
    obtain ⟨h3, h4⟩ := ihb _ _ _ h2
    exact ⟨⟨h1, h3⟩, h4⟩
  | good a b c e iha ihb ihc ihe =>
    intro u r r' h
    cases u <;> simp (config := { decide := true }) [Term.encode] at h ⊢
    obtain ⟨h1, h2⟩ := iha _ _ _ h
    obtain ⟨h3, h4⟩ := ihb _ _ _ h2
    obtain ⟨h5, h6⟩ := ihc _ _ _ h4
    obtain ⟨h7, h8⟩ := ihe _ _ _ h6
    exact ⟨⟨h1, h3, h5, h7⟩, h8⟩

-- One `simp` closes the mismatched constructors of each case and splits the matching one.
set_option linter.flexible false in
/-- **Encodings of formulas form a prefix code.** -/
theorem fenc_inj : ∀ (f g : Formula) (r r' : Bytes), f.encode ++ r = g.encode ++ r' →
    f = g ∧ r = r' := by
  intro f
  induction f with
  | param i =>
    intro g r r' h
    cases g <;> simp (config := { decide := true }) [Formula.encode] at h
    obtain ⟨rfl, rfl⟩ := binary_inj (by simpa using h)
    exact ⟨rfl, rfl⟩
  | eq a b | lt a b =>
    intro g r r' h
    cases g <;> simp (config := { decide := true }) [Formula.encode] at h ⊢
    obtain ⟨h1, h2⟩ := tenc_inj _ _ _ _ h
    obtain ⟨h3, h4⟩ := tenc_inj _ _ _ _ h2
    exact ⟨⟨h1, h3⟩, h4⟩
  | falsum =>
    intro g r r' h
    cases g <;> simp (config := { decide := true }) [Formula.encode] at h ⊢
    exact h
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro g r r' h
    cases g <;> simp (config := { decide := true }) [Formula.encode] at h ⊢
    obtain ⟨h1, h2⟩ := ihp _ _ _ h
    obtain ⟨h3, h4⟩ := ihq _ _ _ h2
    exact ⟨⟨h1, h3⟩, h4⟩
  | all p ih | ex p ih =>
    intro g r r' h
    cases g <;> simp (config := { decide := true }) [Formula.encode] at h ⊢
    exact ih _ _ _ h

theorem tencode_injective : Function.Injective Term.encode := fun t u h =>
  (tenc_inj t u [] [] (by simpa using h)).1

theorem fencode_injective : Function.Injective Formula.encode := fun f g h =>
  (fenc_inj f g [] [] (by simpa using h)).1

end Syn

namespace SubstProg

/-! ## Initial states and whole runs -/

section Programs

variable {k : ℕ}

/-- The initial state for a formula at depth `n`. -/
def initFP (n : Fn k) : Fn k :=
  mk .zero .zero .zero (consP n .zero) .zero .zero .zero .zero .zero .one .one

/-- The initial state for a term at depth `n`. -/
def initTP (n : Fn k) : Fn k :=
  mk .zero .one n .zero .zero .zero .zero .zero .zero .one .one

/-- **The output on the whole word** `a` from the state `s₀`, with holes rendered by `H` at `y`
(inputs `a`, `s₀`, `y`). -/
def runOutP (H : Fn 3) : Fn 3 := .call₃ (outP H) (.len (.var 0)) (.var 0) (.pr (.var 1) (.var 2))

/-- The state at the end of the word `a` from the state `s₀` (inputs `a`, `s₀`). -/
def endP : Fn 2 := .call₃ scanP (.len (.var 0)) (.var 0) (.var 1)

/-- The code of the template argument `?i.`. -/
def paramCodeP : Fn 1 := .cat (.cat (wordC [63]) (.call₁ binCodeP (.var 0))) (wordC [46])

/-- The depth of a hole, and the parameter of the caller. -/
def nH : Fn 3 := .fst (.var 2)
def yH : Fn 3 := .snd (.var 2)

/-! ### Shift -/

/-- The holes of a shift by `y`. -/
def shiftH : Fn 3 :=
  ifEq (.var 0) 0 (.call₁ varCodeP (.ite (ltP (.var 1) nH) (.var 1) (.add (.var 1) yH)))
    (.call₁ paramCodeP (.var 1))

/-- **`Formula.shift`** (inputs `a`, `by`, `depth`). -/
def fshiftP : Fn 3 := .call₃ (runOutP shiftH) (.var 0) (initFP (.var 2)) (.var 1)

/-- **`Term.shift`** (inputs `a`, `by`, `depth`). -/
def tshiftP : Fn 3 := .call₃ (runOutP shiftH) (.var 0) (initTP (.var 2)) (.var 1)

/-! ### Substitution -/

/-- The holes of `subst(index, term, mode)`, at `y = ⟪index, ⟪term, mode⟫⟫`. -/
def substH : Fn 3 :=
  let q : Fn 3 := .var 1
  let idx : Fn 3 := .fst yH
  let tm : Fn 3 := .fst (.snd yH)
  let mode : Fn 3 := .snd (.snd yH)
  ifEq (.var 0) 0
    (.ite (ltP q nH) (.call₁ varCodeP q)
      (ifEq₂ q (.add nH idx)
        (ifEq mode 2 (.call₁ varCodeP nH) (.call₃ tshiftP tm nH .zero))
        (ifEq mode 2 (.call₁ varCodeP (.add q .one))
          (ifEq mode 1
            (.ite (ltP (.add nH idx) q) (.call₁ varCodeP (.sub q .one)) (.call₁ varCodeP q))
            (.call₁ varCodeP q)))))
    (.call₁ paramCodeP q)

/-- **`Formula.subst`** (inputs `a`, `index`, `⟪term, mode⟫`). -/
def fsubstP : Fn 3 := .call₃ (runOutP substH) (.var 0) (initFP .zero) (.pr (.var 1) (.var 2))

/-- **`Term.subst`** (inputs `a`, `index`, `⟪term, mode⟫`). -/
def tsubstP : Fn 3 := .call₃ (runOutP substH) (.var 0) (initTP .zero) (.pr (.var 1) (.var 2))

/-- **`Formula.instantiate`** (inputs `a`, `term`). -/
def finstP : Fn 2 := .call₃ fsubstP (.var 0) .zero (.pr (.var 1) .one)

/-- **`Formula.general`** (inputs `a`, `i`). -/
def generalP : Fn 2 :=
  .cat (wordC [54]) (.call₃ fsubstP (.var 0) (.var 1) (.pr (wordC [49]) (.num 2)))

/-! ### Lists, `many` and `plug` -/

/-- Drop `j` entries of a stack (inputs `j`, `L`). -/
def dropP : Fn 2 := .prec (.var 0) (.snd (.sub (.var 0) .one))

/-- Entry `j` of a stack (inputs `j`, `L`). -/
def nthP : Fn 2 := .fst (.sub (.call₂ dropP (.var 0) (.var 1)) .one)

/-- The holes of `many(args)`, at `y = ⟪|args|, L⟫` for the stack `L` of the argument codes. -/
def manyH : Fn 3 :=
  let i : Fn 3 := .var 1
  let len : Fn 3 := .fst yH
  let L : Fn 3 := .snd yH
  ifEq (.var 0) 0
    (.ite (ltP i nH) (.call₁ varCodeP i)
      (.ite (ltP (.sub i nH) len)
        (.call₃ tshiftP (.call₂ nthP (.sub i nH) L) nH .zero)
        (.call₁ varCodeP (.sub i len))))
    (.call₁ paramCodeP i)

/-- **`Formula.many`** (inputs `a`, `⟪|args|, L⟫`). -/
def fmanyP : Fn 2 := .call₃ (runOutP manyH) (.var 0) (initFP .zero) (.var 1)

/-- The holes of `plug(args)`, at `y = ⟪|args|, L⟫` for the stack `L` of the sorted argument
codes `⟪0, term⟫` and `⟪1, formula⟫`. -/
def plugH : Fn 3 :=
  let i : Fn 3 := .var 1
  let len : Fn 3 := .fst yH
  let e : Fn 3 := .call₂ nthP i (.snd yH)
  ifEq (.var 0) 0 (.call₁ varCodeP i)
    (.ite (ltP i len)
      (ifEq (.var 0) 1
        (ifEq (.fst e) 0 (.call₃ tshiftP (.snd e) nH .zero) (.call₁ paramCodeP i))
        (ifEq (.fst e) 1 (.call₃ fshiftP (.snd e) nH .zero) (.call₁ paramCodeP i)))
      (.call₁ paramCodeP i))

/-- **`Formula.plug`** (inputs `a`, `⟪|args|, L⟫`). -/
def fplugP : Fn 2 := .call₃ (runOutP plugH) (.var 0) (initFP .zero) (.var 1)

/-- **`Term.plug`** (inputs `a`, `⟪|args|, L⟫`). -/
def tplugP : Fn 2 := .call₃ (runOutP plugH) (.var 0) (initTP .zero) (.var 1)

/-! ### Tests -/

/-- `1` if the formula coded by `a` has scope at most `s`, else `0` (inputs `a`, `s`). -/
def fscopeLeP : Fn 2 := ifEq₂ (.call₃ fshiftP (.var 0) .one (.var 1)) (.var 0) .one .zero

/-- `1` if the term coded by `a` has scope at most `s`, else `0` (inputs `a`, `s`). -/
def tscopeLeP : Fn 2 := ifEq₂ (.call₃ tshiftP (.var 0) .one (.var 1)) (.var 0) .one .zero

/-- `1` if the variable `i` is free in the formula coded by `a`, else `0` (inputs `a`, `i`). -/
def ffreesP : Fn 2 :=
  ifEq₂ (.call₃ fsubstP (.var 0) (.var 1) (.pr (wordC [49]) .zero)) (.var 0) .zero .one

/-- The flag `ordinary` of the formula coded by `a`. -/
def fordP : Fn 1 := .call₁ ordP (.call₂ endP (.var 0) (initFP .zero))

/-- The flag `ordinary` of the term coded by `a`. -/
def tordP : Fn 1 := .call₁ ordP (.call₂ endP (.var 0) (initTP .zero))

/-- The flag `noParam` of the formula coded by `a`. -/
def fnpP : Fn 1 := .call₁ npP (.call₂ endP (.var 0) (initFP .zero))

/-- The flag `noParam` of the term coded by `a`. -/
def tnpP : Fn 1 := .call₁ npP (.call₂ endP (.var 0) (initTP .zero))

end Programs

/-! ## Values in ℕ -/

section Nat

open TrialC InstProg ScanProg

variable {k : ℕ}

theorem initFP_nat (n : Fn k) (v : Fin k → ℕ) : (initFP n).eval v = encS (Scan.initF (n.eval v)) :=
  eval_mk _ _ rfl rfl rfl (by simp [ScanProg.consP, Scan.initF, InstProg.encL])
    rfl rfl rfl rfl rfl rfl rfl

theorem initTP_nat (n : Fn k) (v : Fin k → ℕ) : (initTP n).eval v = encS (Scan.initT (n.eval v)) :=
  eval_mk _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem runOutP_nat (H : Fn 3) (h : ℕ → ℕ → ℕ → Bytes) (y : ℕ)
    (hH : ∀ k i n, H.eval ![k, i, pair n y] = wordnum (h k i n)) (w : Bytes) (s₀ : Scan.St) :
    (runOutP H).eval ![wordnum w, encS s₀, y] = wordnum (Scan.render h (Scan.runP s₀ w)) := by
  have := outP_nat H h y hH w s₀ w.length le_rfl
  simp only [List.take_length] at this
  simpa [runOutP, wlen_wordnum] using this

theorem endP_nat (w : Bytes) (s₀ : Scan.St) :
    endP.eval ![wordnum w, encS s₀] = encS (Scan.runS s₀ w) := by
  have := scanP_nat w s₀ w.length le_rfl
  simp only [List.take_length] at this
  simpa [endP, wlen_wordnum] using this

/-- The output of a run on a formula. -/
theorem outF_nat (H : Fn 3) (h : ℕ → ℕ → ℕ → Bytes) (y : ℕ)
    (hH : ∀ k i n, H.eval ![k, i, pair n y] = wordnum (h k i n)) (f : Formula) (n : ℕ) :
    (runOutP H).eval ![wordnum f.encode, encS (Scan.initF n), y] = wordnum (Scan.fEnc h n f) := by
  rw [runOutP_nat H h y hH, (Scan.run_initF h f n).2.2.2]

/-- The output of a run on a term. -/
theorem outT_nat (H : Fn 3) (h : ℕ → ℕ → ℕ → Bytes) (y : ℕ)
    (hH : ∀ k i n, H.eval ![k, i, pair n y] = wordnum (h k i n)) (t : Term) (n : ℕ) :
    (runOutP H).eval ![wordnum t.encode, encS (Scan.initT n), y] = wordnum (Scan.tEnc h n t) := by
  rw [runOutP_nat H h y hH, (Scan.run_initT h t n).2.2.2]

theorem paramCodeP_nat (i : ℕ) : paramCodeP.eval ![i] = wordnum (Term.param i).encode := by
  simp only [paramCodeP, Fn.eval_cat, Fn.eval_call₁, eval_wordC_nat, Fn.eval_var,
    Matrix.cons_val_zero, binCodeP_nat, wcat_nat, catCode_wordnum, Term.encode]
  rfl

/-! ### Shift -/

/-- The holes of a shift by `b`. -/
def shiftHole (b : ℕ) (k i n : ℕ) : Bytes :=
  if k = 0 then (Term.var (if n ≤ i then i + b else i)).encode else (Term.param i).encode

theorem shiftH_nat (b k i n : ℕ) : shiftH.eval ![k, i, pair n b] = wordnum (shiftHole b k i n) := by
  simp only [shiftH, nH, yH, eval_ifEq_nat, Fn.eval_call₁, Fn.eval_ite, eval_ltP_nat, Fn.eval_var,
    Fn.eval_add, Fn.eval_fst, Fn.eval_snd, pi₁_pair, pi₂_pair, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, varCodeP_nat,
    paramCodeP_nat, shiftHole]
  by_cases hk : k = 0
  · by_cases hi : i < n
    · simp [hk, hi, show ¬ n ≤ i by omega]
    · simp [hk, hi, show n ≤ i by omega]
  · simp [hk]

/-- **`Formula.shift` in ℕ.** -/
theorem fshiftP_nat (f : Formula) (b d : ℕ) :
    fshiftP.eval ![wordnum f.encode, b, d] = wordnum (f.shift b d).encode := by
  have e : fshiftP.eval ![wordnum f.encode, b, d] =
      (runOutP shiftH).eval ![wordnum f.encode, encS (Scan.initF d), b] := by
    simp [fshiftP, initFP_nat]
  have hv : ∀ n i, shiftHole b 0 i n = (if n ≤ i then Term.var (i + b) else Term.var i).encode := by
    intro n i; simp only [shiftHole, ↓reduceIte]; split_ifs <;> rfl
  rw [e, outF_nat shiftH (shiftHole b) b (fun k i n => shiftH_nat b k i n),
    ← Scan.fEnc_bind hv (πt := fun _ j => .param j) (fun _ _ => rfl)
      (πf := fun _ j => .param j) (fun _ _ => rfl)]
  rfl

/-- **`Term.shift` in ℕ.** -/
theorem tshiftP_nat (t : Term) (b d : ℕ) :
    tshiftP.eval ![wordnum t.encode, b, d] = wordnum (t.shift b d).encode := by
  have e : tshiftP.eval ![wordnum t.encode, b, d] =
      (runOutP shiftH).eval ![wordnum t.encode, encS (Scan.initT d), b] := by
    simp [tshiftP, initTP_nat]
  have hv : ∀ i, shiftHole b 0 i d =
      ((fun n i => if n ≤ i then Term.var (i + b) else Term.var i) d i).encode := by
    intro i; simp only [shiftHole, ↓reduceIte]; split_ifs <;> rfl
  rw [e, outT_nat shiftH (shiftHole b) b (fun k i n => shiftH_nat b k i n),
    ← Scan.tEnc_bind (σ := fun n i => if n ≤ i then Term.var (i + b) else Term.var i) hv
      (πt := fun _ j => .param j) (fun _ => rfl)]
  rfl

/-! ### Substitution -/

/-- The holes of `subst(index, term, mode)`. -/
def substHole (idx : ℕ) (tm : Term) (mode : ℕ) (k q n : ℕ) : Bytes :=
  if k = 0 then (Formula.substVar idx tm mode n q).encode else (Term.param q).encode

theorem substH_nat (idx : ℕ) (tm : Term) (mode k q n : ℕ) :
    substH.eval ![k, q, pair n (pair idx (pair (wordnum tm.encode) mode))] =
      wordnum (substHole idx tm mode k q n) := by
  simp only [substH, nH, yH, eval_ifEq_nat, eval_ifEq₂_nat, Fn.eval_call₁, Fn.eval_call₃,
    Fn.eval_ite, eval_ltP_nat, Fn.eval_var, Fn.eval_add, Fn.eval_sub, Fn.eval_one, Fn.eval_zero,
    Fn.eval_fst, Fn.eval_snd, pi₁_pair, pi₂_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, varCodeP_nat, paramCodeP_nat,
    tshiftP_nat, fsub_nat, substHole, Formula.substVar]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    by_cases h1 : q < n
    · simp [h1]
    · by_cases h2 : q = n + idx
      · by_cases hm : mode = 2 <;> simp [h2, hm]
      · by_cases hm2 : mode = 2
        · simp [h1, h2, hm2]
        · by_cases hm1 : mode = 1
          · by_cases h3 : n + idx < q <;> simp [h1, h2, hm1, h3]
          · simp [h1, h2, hm1, hm2]
  · simp [hk]

/-- **`Formula.subst` in ℕ.** -/
theorem fsubstP_nat (f : Formula) (idx : ℕ) (tm : Term) (mode : ℕ) :
    fsubstP.eval ![wordnum f.encode, idx, pair (wordnum tm.encode) mode] =
      wordnum (f.subst idx tm mode).encode := by
  have e : fsubstP.eval ![wordnum f.encode, idx, pair (wordnum tm.encode) mode] =
      (runOutP substH).eval ![wordnum f.encode, encS (Scan.initF 0),
        pair idx (pair (wordnum tm.encode) mode)] := by
    simp [fsubstP, initFP_nat]
  have hv : ∀ n i, substHole idx tm mode 0 i n = (Formula.substVar idx tm mode n i).encode := by
    intro n i; simp [substHole]
  rw [e, outF_nat substH (substHole idx tm mode) _ (fun k i n => substH_nat idx tm mode k i n),
    ← Scan.fEnc_bind hv (πt := fun _ j => .param j) (fun _ _ => rfl)
      (πf := fun _ j => .param j) (fun _ _ => rfl)]
  rfl

/-- **`Term.subst` in ℕ.** -/
theorem tsubstP_nat (t : Term) (idx : ℕ) (tm : Term) (mode : ℕ) :
    tsubstP.eval ![wordnum t.encode, idx, pair (wordnum tm.encode) mode] =
      wordnum (Term.subst idx tm mode t).encode := by
  have e : tsubstP.eval ![wordnum t.encode, idx, pair (wordnum tm.encode) mode] =
      (runOutP substH).eval ![wordnum t.encode, encS (Scan.initT 0),
        pair idx (pair (wordnum tm.encode) mode)] := by
    simp [tsubstP, initTP_nat]
  have hv : ∀ i, substHole idx tm mode 0 i 0 = (Formula.substVar idx tm mode 0 i).encode := by
    intro i; simp [substHole]
  rw [e, outT_nat substH (substHole idx tm mode) _ (fun k i n => substH_nat idx tm mode k i n),
    ← Scan.tEnc_bind (σ := Formula.substVar idx tm mode) hv (πt := fun _ j => .param j)
      (fun _ => rfl)]
  rfl

/-- **`Formula.instantiate` in ℕ.** -/
theorem finstP_nat (f : Formula) (t : Term) :
    finstP.eval ![wordnum f.encode, wordnum t.encode] = wordnum (f.instantiate t).encode := by
  simpa [finstP, Formula.instantiate] using fsubstP_nat f 0 t 1

/-- **`Formula.general` in ℕ.** -/
theorem generalP_nat (f : Formula) (i : ℕ) :
    generalP.eval ![wordnum f.encode, i] = wordnum (f.general i).encode := by
  have h := fsubstP_nat f i .zero 2
  simp only [show wordnum (Term.zero.encode) = wordnum [49] from rfl] at h
  simp only [generalP, Fn.eval_cat, eval_wordC_nat, Fn.eval_call₃, Fn.eval_var, Fn.eval_pr,
    eval_num_nat, Matrix.cons_val_zero, Matrix.cons_val_one, h, wcat_nat,
    catCode_wordnum, Formula.general, Formula.encode]

/-! ### Lists, `many` and `plug` -/

theorem dropP_nat (l : List ℕ) : ∀ j ≤ l.length, dropP.eval ![j, encL l] = encL (l.drop j)
  | 0, _ => by simp [dropP]
  | j + 1, hj => by
    have h1 : dropP.eval ![j + 1, encL l] = π₂ (dropP.eval ![j, encL l] - 1) := by
      simp [dropP]
    rw [h1, dropP_nat l j (by omega)]
    obtain ⟨x, S, hxs⟩ : ∃ x S, l.drop j = x :: S := by
      rcases h : l.drop j with _ | ⟨x, S⟩
      · have := List.length_drop (l := l) (i := j); rw [h] at this; simp at this; omega
      · exact ⟨x, S, rfl⟩
    rw [hxs, ← List.drop_drop, hxs]
    simp [encL]

theorem nthP_nat (l : List ℕ) {j : ℕ} (hj : j < l.length) :
    nthP.eval ![j, encL l] = l[j] := by
  simp only [nthP, Fn.eval_fst, Fn.eval_sub, Fn.eval_call₂, Fn.eval_var, Fn.eval_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, fsub_nat,
    dropP_nat l j hj.le]
  rw [List.drop_eq_getElem_cons hj]
  simp [encL]

/-- The holes of `many(args)`. -/
def manyHole (args : List Term) (k i n : ℕ) : Bytes :=
  if k = 0 then (Formula.manyVar args n i).encode else (Term.param i).encode

/-- The stack of the codes of some terms. -/
noncomputable def termsCode (args : List Term) : ℕ := encL (args.map fun t => wordnum t.encode)

theorem manyH_nat (args : List Term) (k i n : ℕ) :
    manyH.eval ![k, i, pair n (pair args.length (termsCode args))] =
      wordnum (manyHole args k i n) := by
  simp only [manyH, nH, yH, eval_ifEq_nat, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃,
    Fn.eval_ite, eval_ltP_nat, Fn.eval_var, Fn.eval_sub, Fn.eval_zero, Fn.eval_fst, Fn.eval_snd,
    pi₁_pair, pi₂_pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, varCodeP_nat, paramCodeP_nat, fsub_nat, manyHole,
    Formula.manyVar]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    by_cases h1 : i < n
    · simp [h1]
    · by_cases h2 : i - n < args.length
      · have hl : i - n < (args.map fun t => wordnum t.encode).length := by simpa using h2
        simp only [h1, h2, ↓reduceIte, Nat.one_ne_zero, termsCode,
          nthP_nat _ hl, List.getElem_map, tshiftP_nat, List.getElem?_eq_getElem h2]
      · simp [h1, h2]
  · simp [hk]

/-- **`Formula.many` in ℕ.** -/
theorem fmanyP_nat (f : Formula) (args : List Term) :
    fmanyP.eval ![wordnum f.encode, pair args.length (termsCode args)] =
      wordnum (f.many args).encode := by
  have e : fmanyP.eval ![wordnum f.encode, pair args.length (termsCode args)] =
      (runOutP manyH).eval ![wordnum f.encode, encS (Scan.initF 0),
        pair args.length (termsCode args)] := by
    simp [fmanyP, initFP_nat]
  have hv : ∀ n i, manyHole args 0 i n = (Formula.manyVar args n i).encode := by
    intro n i; simp [manyHole]
  rw [e, outF_nat manyH (manyHole args) _ (fun k i n => manyH_nat args k i n),
    ← Scan.fEnc_bind hv (πt := fun _ j => .param j) (fun _ _ => rfl)
      (πf := fun _ j => .param j) (fun _ _ => rfl)]
  rfl

/-- The code of a sorted template argument. -/
noncomputable def synCode : Syn → ℕ
  | .inl t => pair 0 (wordnum t.encode)
  | .inr g => pair 1 (wordnum g.encode)

/-- The stack of the codes of some template arguments. -/
noncomputable def synsCode (args : List Syn) : ℕ := encL (args.map synCode)

/-- The holes of `plug(args)`. -/
def plugHole (args : List Syn) (k i n : ℕ) : Bytes :=
  if k = 0 then (Term.var i).encode
  else if k = 1 then
    (match args[i]? with
      | some (.inl t) => t.shift n 0
      | _ => .param i).encode
  else
    (match args[i]? with
      | some (.inr g) => g.shift n 0
      | _ => .param i).encode

theorem plugH_nat (args : List Syn) (k i n : ℕ) :
    plugH.eval ![k, i, pair n (pair args.length (synsCode args))] =
      wordnum (plugHole args k i n) := by
  simp only [plugH, nH, yH, eval_ifEq_nat, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃,
    Fn.eval_ite, eval_ltP_nat, Fn.eval_var, Fn.eval_zero, Fn.eval_fst, Fn.eval_snd,
    pi₁_pair, pi₂_pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, varCodeP_nat, paramCodeP_nat, plugHole]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    by_cases hi : i < args.length
    · have hl : i < (args.map synCode).length := by simpa using hi
      simp only [hi, ↓reduceIte, Nat.one_ne_zero, synsCode, nthP_nat _ hl, List.getElem_map,
        List.getElem?_eq_getElem hi]
      rcases args[i] with t | g
      · by_cases hk1 : k = 1
        · simp [hk1, synCode, tshiftP_nat]
        · simp [hk1, synCode, Syn.fparam_encode]
      · by_cases hk1 : k = 1
        · simp [hk1, synCode]
        · simp [hk1, synCode, fshiftP_nat]
    · by_cases hk1 : k = 1 <;> simp [hi, hk1, Syn.fparam_encode]

/-- **`Formula.plug` in ℕ.** -/
theorem fplugP_nat (f : Formula) (args : List Syn) :
    fplugP.eval ![wordnum f.encode, pair args.length (synsCode args)] =
      wordnum (f.plug args).encode := by
  have e : fplugP.eval ![wordnum f.encode, pair args.length (synsCode args)] =
      (runOutP plugH).eval ![wordnum f.encode, encS (Scan.initF 0),
        pair args.length (synsCode args)] := by
    simp [fplugP, initFP_nat]
  have ht : ∀ n j, plugHole args 1 j n = (match args[j]? with
      | some (.inl t) => t.shift n 0
      | _ => .param j : Term).encode := by
    intro n j; simp [plugHole]
  have hf : ∀ n j, plugHole args 2 j n = (match args[j]? with
      | some (.inr g) => g.shift n 0
      | _ => .param j : Formula).encode := by
    intro n j; simp [plugHole]
  rw [e, outF_nat plugH (plugHole args) _ (fun k i n => plugH_nat args k i n),
    ← Scan.fEnc_bind (σ := fun _ i => .var i) (fun _ _ => rfl) ht hf]
  rfl

/-- **`Term.plug` in ℕ.** -/
theorem tplugP_nat (t : Term) (args : List Syn) :
    tplugP.eval ![wordnum t.encode, pair args.length (synsCode args)] =
      wordnum (t.plug args).encode := by
  have e : tplugP.eval ![wordnum t.encode, pair args.length (synsCode args)] =
      (runOutP plugH).eval ![wordnum t.encode, encS (Scan.initT 0),
        pair args.length (synsCode args)] := by
    simp [tplugP, initTP_nat]
  have ht : ∀ j, plugHole args 1 j 0 = (match args[j]? with
      | some (.inl u) => u.shift 0 0
      | _ => .param j : Term).encode := by
    intro j; simp [plugHole]
  rw [e, outT_nat plugH (plugHole args) _ (fun k i n => plugH_nat args k i n),
    ← Scan.tEnc_bind (σ := fun _ i => .var i) (fun _ => rfl)
      (πt := fun _ j => match args[j]? with
        | some (.inl u) => u.shift 0 0
        | _ => .param j) ht]
  rfl

/-! ### Tests -/

/-- **The scope test in ℕ.** -/
theorem fscopeLeP_nat (f : Formula) (s : ℕ) :
    fscopeLeP.eval ![wordnum f.encode, s] = if f.scope ≤ s then 1 else 0 := by
  simp only [fscopeLeP, eval_ifEq₂_nat, Fn.eval_call₃, Fn.eval_var, Fn.eval_one, Fn.eval_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, fshiftP_nat]
  by_cases h : f.scope ≤ s
  · simp [h, (Syn.fshift_eq_self_iff f s).2 h]
  · have hne : wordnum (f.shift 1 s).encode ≠ wordnum f.encode := fun e =>
      h ((Syn.fshift_eq_self_iff f s).1 (Syn.fencode_injective (wordnum_injective e)))
    simp [h, hne]

/-- **The scope test on terms in ℕ.** -/
theorem tscopeLeP_nat (t : Term) (s : ℕ) :
    tscopeLeP.eval ![wordnum t.encode, s] = if t.scope ≤ s then 1 else 0 := by
  simp only [tscopeLeP, eval_ifEq₂_nat, Fn.eval_call₃, Fn.eval_var, Fn.eval_one, Fn.eval_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, tshiftP_nat]
  by_cases h : t.scope ≤ s
  · simp [h, (Syn.tshift_eq_self_iff s t).2 h]
  · have hne : wordnum (t.shift 1 s).encode ≠ wordnum t.encode := fun e =>
      h ((Syn.tshift_eq_self_iff s t).1 (Syn.tencode_injective (wordnum_injective e)))
    simp [h, hne]

/-- **The test `frees` in ℕ.** -/
theorem ffreesP_nat (f : Formula) (i : ℕ) :
    ffreesP.eval ![wordnum f.encode, i] = b2n (f.frees i) := by
  have h := fsubstP_nat f i .zero 0
  simp only [show wordnum (Term.zero.encode) = wordnum [49] from rfl] at h
  simp only [ffreesP, eval_ifEq₂_nat, Fn.eval_call₃, Fn.eval_var, Fn.eval_pr, eval_wordC_nat,
    Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, h]
  by_cases hf : f.frees i
  · have hne : wordnum (f.subst i .zero 0).encode ≠ wordnum f.encode := fun e => by
      have := (Syn.frees_iff i f).1 (Syn.fencode_injective (wordnum_injective e))
      simp [this] at hf
    simp [hf, hne]
  · simp only [Bool.not_eq_true] at hf
    simp [hf, (Syn.frees_iff i f).2 hf]

theorem fordP_nat (f : Formula) : fordP.eval ![wordnum f.encode] = b2n f.ordinary := by
  simp [fordP, initFP_nat, endP_nat, ordP_nat, (Scan.run_initF (fun _ _ _ => []) f 0).2.1]

theorem tordP_nat (t : Term) : tordP.eval ![wordnum t.encode] = b2n t.ordinary := by
  simp [tordP, initTP_nat, endP_nat, ordP_nat, (Scan.run_initT (fun _ _ _ => []) t 0).2.1]

theorem fnpP_nat (f : Formula) : fnpP.eval ![wordnum f.encode] = b2n f.noParam := by
  simp [fnpP, initFP_nat, endP_nat, npP_nat, (Scan.run_initF (fun _ _ _ => []) f 0).2.2.1]

theorem tnpP_nat (t : Term) : tnpP.eval ![wordnum t.encode] = b2n t.noParam := by
  simp [tnpP, initTP_nat, endP_nat, npP_nat, (Scan.run_initT (fun _ _ _ => []) t 0).2.2.1]

end Nat

end SubstProg

end CDEBot.Arith
