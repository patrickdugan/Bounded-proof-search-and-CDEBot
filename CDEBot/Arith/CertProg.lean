import CDEBot.Arith.PayloadProg
import CDEBot.Lob.Quotation

/-!
# The certificate checker as a program (M20c)

`cert w vf gs pad` checks the certificate node at a position, calling itself on the children,
which lie to the right. The program tabulates it: the entry at a position after `f` rounds is
the result at fuel `f`, computed from the table one round below. `decode` reads the entry at
`0` after `|w| + 1` rounds, and `checkC` decodes its three codes around it.

* `CertProg.padP`: the zero padding after a conjunction end;
* `CertProg.b48P` … `CertProg.b52P`: the six constructors, on the entries of the children;
* `CertProg.stepC`, `CertProg.decodeCP`, `CertProg.checkCP`: one round, the decoder and the
  checker, for either value of the padding flag.

The checker reads formulas by the acceptance test of the instance machine of M18
(`InstProg.acceptAtP`), numerals by `numer`, and tests closedness as `inst(F, 0̄) = F`. The
specialization and bounded quotation nodes compare their ends with instances computed by the
machine (`InstProg.instP`). So inside PA only the instance machine runs over words that contain
the budget numeral (M20b, owner decision of 2026-12-08). In ℕ the checker is unchanged.

## Main results

* `CertProg.decodeCP_nat`: `decodeCP` computes `decode` on codes;
* `CertProg.checkCP_nat`: `checkCP pad (gsCode gs)` computes `checkC pad gs`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL b2n ifEq ifEq₂ ltP wordC varCodeP numcodeP instP acceptAtP)
open SubstProg (nthP finstP fmanyP tshiftP fscopeLeP tscopeLeP termsCode)
open WireProg (byteAt optN optNB hexFieldP numerP sliceP decodeP optB)
open ReadProg (readTermAllP readFormulaAllP optW)
open TrProg (gsCode)

namespace CertProg

/-! ## The checker, restated -/

section Restate

open Formula

/-- The zero padding after the end `fend` read from `raw`, at `p`. -/
def padR (w : Bytes) (pad : Bool) (fend : Formula) (raw : Bytes) (p : ℕ) : Option ℕ :=
  if pad && isConj fend then
    (if w.length < p + 2 ^ raw.length then none
    else if (slice w p (p + 2 ^ raw.length)).all (· == 48) then some (p + 2 ^ raw.length)
    else none)
  else some p

/-- A base node. -/
def b48 (w : Bytes) (gs : List Formula) (fend : Formula) (p : ℕ) : Option (ℕ × Formula) := do
  let (q, pl) ← hexField w p
  if payload pl (lower (tr gs fend)) then pure (q, fend) else none

/-- A modus ponens node, on the results `c` of the children. -/
def b49 (c : ℕ → Option (ℕ × Formula)) (fend : Formula) (p : ℕ) : Option (ℕ × Formula) := do
  let (q, ea) ← c p
  match ea with
  | imp h f =>
    if f ≠ fend then none
    let (q, eb) ← c q
    if eb = h then pure (q, fend) else none
  | _ => none

/-- An exact quotation node. -/
def b53 (w : Bytes) (vf : Formula) (c : ℕ → Option (ℕ × Formula)) (fend : Formula) (p : ℕ) :
    Option (ℕ × Formula) := do
  let (q, ea) ← c p
  let want := vf.many [Term.num (wordnum (slice w p q)), Term.num (wordnum ea.encode)]
  if fend = want then pure (q, fend) else none

/-- A specialization node, after its term field. -/
def b50 (c : ℕ → Option (ℕ × Formula)) (fend : Formula) (p : ℕ) (a : Bytes) :
    Option (ℕ × Formula) := do
  let term ← readTermAll a
  if term.scope ≠ 0 then none
  let (q, eb) ← c p
  match eb with
  | all h => if h.instantiate term = fend then pure (q, fend) else none
  | _ => none

/-- A comparison node, after its two fields. -/
def b51 (fend : Formula) (p : ℕ) (a b : Bytes) : Option (ℕ × Formula) := do
  let x ← readTermAll a
  let y ← readTermAll b
  let m ← x.numer
  let n ← y.numer
  if m < n ∧ fend = lt x y then pure (p, fend) else none

/-- A bounded quotation node, after its formula and numeral fields. -/
def b52 (w : Bytes) (vf : Formula) (c : ℕ → Option (ℕ × Formula)) (fend : Formula) (p : ℕ)
    (a b : Bytes) : Option (ℕ × Formula) := do
  let phi ← readFormulaAll a
  if 1 < phi.scope then none
  let t ← readTermAll b
  let k ← t.numer
  let (p, ib) ← hexField w p
  let ins := ib.headD 0
  let t ← readTermAll (ib.drop 1)
  if ins ≠ 48 ∧ ins ≠ 49 then none
  let m ← t.numer
  let (bound, term) ← if ins = 49 then
      (if m = 0 then none else some (k / m, Term.quot (Term.num k) t))
    else some (m, t)
  let (q, ec) ← c p
  if bound < q - p ∨ ec ≠ phi.instantiate (Term.num k) then none
  if boxend vf phi k term = fend then pure (q, fend) else none

/-- The constructors after the end and its padding. -/
def dispR (w : Bytes) (vf : Formula) (gs : List Formula) (c : ℕ → Option (ℕ × Formula))
    (tag : UInt8) (fend : Formula) (p : ℕ) : Option (ℕ × Formula) :=
  if tag = 48 then b48 w gs fend p
  else if tag = 49 then b49 c fend p
  else if tag = 53 then b53 w vf c fend p
  else do
    let (p, a) ← hexField w p
    if tag = 50 then b50 c fend p a
    else do
      let (p, b) ← hexField w p
      if tag = 51 then b51 fend p a b
      else b52 w vf c fend p a b

/-- **One node of the checker**, on the results `c` of the nodes to its right. -/
def certBody (w : Bytes) (vf : Formula) (gs : List Formula) (pad : Bool)
    (c : ℕ → Option (ℕ × Formula)) (p : ℕ) : Option (ℕ × Formula) := do
  let tag ← w[p]?
  if tag < 48 ∨ 53 < tag then none
  let (p, raw) ← hexField w (p + 1)
  let fend ← readFormulaAll raw
  if fend.scope ≠ 0 then none
  let p ← if pad && isConj fend then
      (if w.length < p + 2 ^ raw.length then none
      else if (slice w p (p + 2 ^ raw.length)).all (· == 48) then some (p + 2 ^ raw.length)
      else none)
    else some p
  dispR w vf gs c tag fend p

theorem cert_succ (w : Bytes) (vf : Formula) (gs : List Formula) (pad : Bool) (fuel p : ℕ) :
    cert w vf gs pad (fuel + 1) p = certBody w vf gs pad (cert w vf gs pad fuel) p := by
  rw [cert]
  rfl

end Restate

/-! ## Programs -/

section Programs

variable {k : ℕ}

/-- The code of a node result `(q, F)`. -/
def resC (q f : Fn k) : Fn k := .add (.pr q f) .one

/-- `readTermAll` without declarations or template parameters. A numeral is recognized by
`numer`. -/
def rta (a : Fn k) : Fn k :=
  .ite (.call₁ numerP a) (.add a .one) (.call₃ readTermAllP a .zero (wordC []))

/-- `readFormulaAll` without declarations or template parameters, by the acceptance test of the
instance machine: on a word it accepts exactly the formulas without template arguments. -/
def rfa (a : Fn k) : Fn k := .ite (.call₁ acceptAtP a) (.add a .one) .zero

/-- `1` if the formula coded by `a` is closed, else `0`: its instance at `0̄` is itself. -/
def closedP (a : Fn k) : Fn k := ifEq₂ (.call₂ instP a .zero) a .one .zero

/-- The code of the two-term list `[a, b]` with its length, as `fmanyP` reads it. -/
def pair2 (a b : Fn k) : Fn k := .pr (.num 2) (.add (.pr a (.add (.pr b .zero) .one)) .one)

/-- The code of `lt a b`. -/
def ltC (a b : Fn k) : Fn k := .cat (wordC [49]) (.cat a b)

/-- `1` if the word coded by `a` holds only the byte `48` among its first `j` (inputs `j`,
`a`). -/
def zerosG : Fn 2 := .prec .one (.mul (.var 0) (ifEq (byteAt (.var 2) (.var 1)) 48 .one .zero))

/-- `1` if the word coded by the input holds only the byte `48`. -/
def zerosP : Fn 1 := .call₂ zerosG (.len (.var 0)) (.var 0)

/-- **The zero padding** of the padded checker (inputs `a`, `p`, `⟪F, |raw|⟫`): plus one, the
position after `2^|raw|` zeros if the end `F` is a conjunction, else `p`; `0` if the zeros are
missing. -/
def padP : Fn 3 :=
  let e : Fn 3 := .add (.var 1) (.pow2 (.snd (.var 2)))
  .ite (ifEq (byteAt (.fst (.var 2)) .zero) 52 .one .zero)
    (.ite (ltP (.len (.var 0)) e) .zero
      (.ite (.call₁ zerosP (.call₃ sliceP (.var 0) (.var 1) e)) (.add e .one) .zero))
    (.add (.var 1) .one)

/-! The six constructors read inputs `x = ⟪a, ⟪⌜v⌝, gs⟫⟫`, the table `T` of the round below
and `⟪F, p⟫`: the end and the position after the end (and its padding). -/

/-- The certificate word. -/
def bW : Fn 3 := .fst (.var 0)
/-- The verifier code. -/
def bVF : Fn 3 := .fst (.snd (.var 0))
/-- The registry code. -/
def bGS : Fn 3 := .snd (.snd (.var 0))
/-- The end. -/
def bF : Fn 3 := .fst (.var 2)
/-- The position. -/
def bP : Fn 3 := .snd (.var 2)
/-- The entry of the child at `pos`. -/
def child (pos : Fn 3) : Fn 3 := .call₂ nthP pos (.var 1)
/-- The first field. -/
def bH1 : Fn 3 := .call₂ hexFieldP bW bP
/-- The second field. -/
def bH2 : Fn 3 := .call₂ hexFieldP bW (.fst (.sub bH1 .one))

/-- **A base node.** -/
noncomputable def b48P : Fn 3 :=
  .ite bH1
    (.ite (.call₂ PayloadProg.payloadP (.snd (.sub bH1 .one))
        (.call₁ AttrProg.lowerP (.call₂ TrProg.trP bF bGS)))
      (resC (.fst (.sub bH1 .one)) bF) .zero)
    .zero

/-- The first child of a node. -/
def bA : Fn 3 := child bP
/-- The second child of a modus ponens node. -/
def b49B : Fn 3 := child (.fst (.sub bA .one))

/-- **A modus ponens node.** -/
def b49P : Fn 3 :=
  .ite bA
    (.ite b49B
      (ifEq₂ (.snd (.sub bA .one)) (PayloadProg.impC (.snd (.sub b49B .one)) bF)
        (resC (.fst (.sub b49B .one)) bF) .zero)
      .zero)
    .zero

/-- The prescribed end of an exact quotation node. -/
def b53W : Fn 3 :=
  .call₂ fmanyP bVF
    (pair2 (.call₁ numcodeP (.call₃ sliceP bW bP (.fst (.sub bA .one))))
      (.call₁ numcodeP (.snd (.sub bA .one))))

/-- **An exact quotation node.** -/
def b53P : Fn 3 := .ite bA (ifEq₂ bF b53W (resC (.fst (.sub bA .one)) bF) .zero) .zero

/-- The term of a specialization node. -/
def b50T : Fn 3 := rta (.snd (.sub bH1 .one))
/-- Its numeral value, plus one, else `0`. -/
def b50N : Fn 3 := .call₁ numerP (.sub b50T .one)
/-- The child of a specialization node. -/
def b50B : Fn 3 := child (.fst (.sub bH1 .one))
/-- The end of that child. -/
def b50E : Fn 3 := .snd (.sub b50B .one)
/-- The body of that end. -/
def b50H : Fn 3 := .call₃ sliceP b50E .one (.len b50E)
/-- The body at the term; at a numeral, by the instance machine. -/
def b50I : Fn 3 :=
  .ite b50N (.call₂ instP b50H (.sub b50N .one)) (.call₂ finstP b50H (.sub b50T .one))

/-- **A specialization node.** A numeral term is closed. -/
def b50P : Fn 3 :=
  .ite bH1
    (.ite b50T
      (.ite (.ite b50N .one (.call₂ tscopeLeP (.sub b50T .one) .zero))
        (.ite b50B
          (ifEq (byteAt b50E .zero) 54
            (ifEq₂ b50I bF (resC (.fst (.sub b50B .one)) bF) .zero)
            .zero)
          .zero)
        .zero)
      .zero)
    .zero

/-- The terms of a comparison node. -/
def b51X : Fn 3 := rta (.snd (.sub bH1 .one))
/-- The second term. -/
def b51Y : Fn 3 := rta (.snd (.sub bH2 .one))
/-- Its numeral values, plus one. -/
def b51M : Fn 3 := .call₁ numerP (.sub b51X .one)
/-- The second value. -/
def b51N : Fn 3 := .call₁ numerP (.sub b51Y .one)

/-- **A comparison node.** -/
def b51P : Fn 3 :=
  .ite bH1 (.ite bH2 (.ite b51X (.ite b51Y (.ite b51M (.ite b51N
    (.ite (ltP (.sub b51M .one) (.sub b51N .one))
      (ifEq₂ bF (ltC (.sub b51X .one) (.sub b51Y .one)) (resC (.fst (.sub bH2 .one)) bF) .zero)
      .zero)
    .zero) .zero) .zero) .zero) .zero) .zero

/-- The formula `φ` of a bounded quotation node, plus one. -/
def b52Phi : Fn 3 := rfa (.snd (.sub bH1 .one))
/-- The numeral term, plus one. -/
def b52T : Fn 3 := rta (.snd (.sub bH2 .one))
/-- Its value `k`, plus one. -/
def b52K : Fn 3 := .call₁ numerP (.sub b52T .one)
/-- The budget field. -/
def b52H3 : Fn 3 := .call₂ hexFieldP bW (.fst (.sub bH2 .one))
/-- Its bytes. -/
def b52IB : Fn 3 := .snd (.sub b52H3 .one)
/-- The position of the child. -/
def b52P5 : Fn 3 := .fst (.sub b52H3 .one)
/-- The instruction byte, `0` for an empty field. -/
def b52Ins : Fn 3 := .ite (.len b52IB) (byteAt b52IB .zero) .zero
/-- The term after it, plus one. -/
def b52T2 : Fn 3 := rta (.call₃ sliceP b52IB .one (.len b52IB))
/-- Its value `m`, plus one. -/
def b52M : Fn 3 := .call₁ numerP (.sub b52T2 .one)
/-- The byte bound. -/
def b52Bd : Fn 3 := ifEq b52Ins 49 (.div (.sub b52K .one) (.sub b52M .one)) (.sub b52M .one)
/-- The limit term. -/
def b52Lim : Fn 3 :=
  ifEq b52Ins 49 (.cat (wordC [56]) (.cat (.call₁ numcodeP (.sub b52K .one)) (.sub b52T2 .one)))
    (.sub b52T2 .one)
/-- The limit as a term under the binder, with the budget in slot `1`: `quot(#1, t)` for the
instruction `49`, else `t`. -/
def b52L : Fn 3 :=
  ifEq b52Ins 49 (.cat (wordC [56]) (.cat (.call₁ varCodeP .one) (.sub b52T2 .one)))
    (.sub b52T2 .one)
/-- The child. -/
def b52C : Fn 3 := child b52P5

/-- The code of `boxend v φ k t` from the codes of `v`, `φ`, the value `k` and the code of
`t`. -/
def boxC (vf ph kv lim : Fn k) : Fn k :=
  let v0 : Fn k := .call₁ varCodeP .zero
  .cat (wordC [55]) (.cat (wordC [52])
    (.cat (ltC (.cat (wordC [55]) v0) (.cat (wordC [50]) (.call₃ tshiftP lim .one .zero)))
      (.call₂ fmanyP vf (pair2 v0 (.cat (wordC [97])
        (.cat (.call₁ numcodeP ph) (.call₃ tshiftP (.call₁ numcodeP kv) .one .zero)))))))

/-- The code of the template `boxT v φ L` (`Lob.boxT`) from the codes of `v`, `φ` and `L`. -/
def boxTP (vf ph lt : Fn k) : Fn k :=
  let v0 : Fn k := .call₁ varCodeP .zero
  .cat (wordC [55]) (.cat (wordC [52])
    (.cat (ltC (.cat (wordC [55]) v0) (.cat (wordC [50]) lt))
      (.call₂ fmanyP vf (pair2 v0 (.cat (wordC [97])
        (.cat (.call₁ numcodeP ph) (.call₁ varCodeP .one)))))))

/-- `1` if the verifier has no template arguments and at most two free slots, else `0`. -/
def b52G : Fn 3 := .ite (.call₁ acceptAtP bVF) (.call₂ fscopeLeP bVF (.num 2)) .zero

/-- The prescribed end of a bounded quotation node. For a verifier with at most two free slots it
is the template `boxT v φ L` at `k`, by the instance machine. -/
def b52End : Fn 3 :=
  .ite b52G (.call₂ instP (boxTP bVF (.sub b52Phi .one) b52L) (.sub b52K .one))
    (boxC bVF (.sub b52Phi .one) (.sub b52K .one) b52Lim)

/-- The last checks of a bounded quotation node: the child ends in `φ(k̄)`, by the instance
machine, and the end is the prescribed one. -/
def b52Fin : Fn 3 :=
  ifEq₂ (.snd (.sub b52C .one)) (.call₂ instP (.sub b52Phi .one) (.sub b52K .one))
    (ifEq₂ b52End bF (resC (.fst (.sub b52C .one)) bF) .zero) .zero

/-- **A bounded quotation node.** -/
def b52P : Fn 3 :=
  .ite bH1 (.ite bH2 (.ite b52Phi (.ite (.call₂ fscopeLeP (.sub b52Phi .one) .one)
    (.ite b52T (.ite b52K (.ite b52H3 (.ite b52T2
      (.ite (ifEq b52Ins 48 .one (ifEq b52Ins 49 .one .zero))
        (.ite b52M (.ite (ifEq b52Ins 49 (.sub b52M .one) .one) (.ite b52C
          (.ite (ltP b52Bd (.sub (.fst (.sub b52C .one)) b52P5)) .zero b52Fin)
          .zero) .zero) .zero)
        .zero) .zero) .zero) .zero) .zero)
    .zero) .zero) .zero) .zero

/-- **The six constructors** (inputs `x`, `T`, `⟪tag, ⟪F, p⟫⟫`). -/
noncomputable def dispP : Fn 3 :=
  let y : Fn 3 := .snd (.var 2)
  let tag : Fn 3 := .fst (.var 2)
  ifEq tag 48 (.call₃ b48P (.var 0) (.var 1) y)
    (ifEq tag 49 (.call₃ b49P (.var 0) (.var 1) y)
      (ifEq tag 53 (.call₃ b53P (.var 0) (.var 1) y)
        (ifEq tag 50 (.call₃ b50P (.var 0) (.var 1) y)
          (ifEq tag 51 (.call₃ b51P (.var 0) (.var 1) y) (.call₃ b52P (.var 0) (.var 1) y)))))

/-! One round of the table reads inputs `e` (the position), `T` and `x`. -/

/-- The certificate word. -/
def sW : Fn 3 := .fst (.var 2)
/-- The tag. -/
def sTag : Fn 3 := byteAt sW (.var 0)
/-- The end field. -/
def sH : Fn 3 := .call₂ hexFieldP sW (.add (.var 0) .one)
/-- The end, plus one. -/
def sR : Fn 3 := rfa (.snd (.sub sH .one))
/-- The position after the end and its padding, plus one. -/
def sPad (pad : Bool) : Fn 3 :=
  if pad then .call₃ padP sW (.fst (.sub sH .one)) (.pr (.sub sR .one) (.len (.snd (.sub sH .one))))
  else .add (.fst (.sub sH .one)) .one

/-- **One round of the checker table.** -/
noncomputable def stepC (pad : Bool) : Fn 3 :=
  .ite (ltP (.var 0) (.len sW))
    (.ite (ltP sTag (.num 48)) .zero (.ite (ltP (.num 53) sTag) .zero
      (.ite sH (.ite sR (.ite (closedP (.sub sR .one))
        (.ite (sPad pad)
          (.call₃ dispP (.var 2) (.var 1) (.pr sTag (.pr (.sub sR .one) (.sub (sPad pad) .one))))
          .zero)
        .zero) .zero) .zero)))
    .zero

/-- The number of entries: one per byte. -/
def sizeC : Fn 1 := .len (.fst (.var 0))

/-- **The checker table** (inputs `f`, `x`). -/
noncomputable def tabC (pad : Bool) : Fn 2 := TableProg.tableP (stepC pad) sizeC

/-- **The closed decoder** (input `x`): plus one, the code of the end of the certificate `a`. -/
noncomputable def decodeCP (pad : Bool) : Fn 1 :=
  let r : Fn 1 := .call₂ nthP .zero (.call₂ (tabC pad) (.add (.len (.fst (.var 0))) .one) (.var 0))
  .ite r (ifEq₂ (.fst (.sub r .one)) (.len (.fst (.var 0))) (.add (.snd (.sub r .one)) .one) .zero)
    .zero

/-- **The checker** `C(v, w, F)` for the registry code `gsC` (inputs `v`, `w`, `F`). -/
noncomputable def checkCP (pad : Bool) (gsC : ℕ) : Fn 3 :=
  let vf : Fn 3 := rfa (.var 0)
  let dec : Fn 3 := .call₁ (decodeCP pad) (.pr (.var 1) (.pr (.sub vf .one) (.num gsC)))
  .ite (.call₁ decodeP (.var 0)) (.ite (.call₁ decodeP (.var 1)) (.ite (.call₁ decodeP (.var 2))
    (.ite vf (.ite (.call₂ fscopeLeP (.sub vf .one) (.num 2))
      (.ite dec (ifEq₂ (.sub dec .one) (.var 2) .one .zero) .zero) .zero) .zero)
    .zero) .zero) .zero

end Programs

/-! ## Values in ℕ -/

section Nat

open TrialC InstProg

variable {k : ℕ}

/-- The code of a node result. -/
noncomputable def optC : Option (ℕ × Formula) → ℕ
  | none => 0
  | some (q, f) => pair q (wordnum f.encode) + 1

theorem fcode_inj {a b : Formula} : wordnum a.encode = wordnum b.encode ↔ a = b :=
  ⟨fun h => Syn.fencode_injective (wordnum_injective h), fun h => h ▸ rfl⟩

theorem tcode_inj {a b : Term} : wordnum a.encode = wordnum b.encode ↔ a = b :=
  ⟨fun h => Syn.tencode_injective (wordnum_injective h), fun h => h ▸ rfl⟩

/-- The search for a numeral finds one. -/
theorem numerG_word (a : ℕ) : ∀ m, WireProg.numerG.eval ![m, a] = 0 ∨
    wordnum (Term.num (WireProg.numerG.eval ![m, a] - 1)).encode = a
  | 0 => by
    left
    simp only [WireProg.numerG, Fn.eval_prec_zero, Fn.eval_zero]
  | m + 1 => by
    have h1 : WireProg.numerG.eval ![m + 1, a] =
        if wordnum (Term.num m).encode = a then m + 1 else WireProg.numerG.eval ![m, a] := by
      simp only [WireProg.numerG, Fn.eval_prec_succ, eval_ifEq₂_nat, Fn.eval_call₁, Fn.eval_var,
        Fn.eval_add, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, numcodeP_nat]
    rw [h1]
    split_ifs with h
    · exact Or.inr (by simpa using h)
    · exact numerG_word a m

/-- A code with a numeral value codes that numeral. -/
theorem numerP_word {a n : ℕ} (h : numerP.eval ![a] = n + 1) :
    a = wordnum (Term.num n).encode := by
  have e : numerP.eval ![a] = WireProg.numerG.eval ![a + 1, a] := by
    simp [numerP]
  rcases numerG_word a (a + 1) with h0 | h1
  · omega
  · rw [← e, h, Nat.add_sub_cancel] at h1
    exact h1.symm

theorem rta_nat {v : Fin k → ℕ} (a : Fn k) (u : Bytes) (h : a.eval v = wordnum u) :
    (rta a).eval v = optW Term.encode (readTermAll u) := by
  rcases hn : numerP.eval ![wordnum u] with _ | n
  · have := ReadProg.readTermAllP_nat u [] []
    simp only [ReadProg.dsCode, List.map_nil, encL] at this
    have e : (rta a).eval v = (Fn.call₃ readTermAllP a .zero (wordC []) : Fn k).eval v := by
      simp only [rta, Fn.eval_ite, Fn.eval_call₁, h, hn, ↓reduceIte]
    rw [e]
    simp only [Fn.eval_call₃, h, Fn.eval_zero, eval_wordC_nat, this]
  · have hu : u = (Term.num n).encode := wordnum_injective (numerP_word hn)
    subst hu
    have hr : readTermAll (Term.num n).encode = some (Term.num n) :=
      Scan.readTermAll_eq_some_iff.mpr ⟨rfl, Lob.Term.noParam_num n⟩
    simp only [rta, Fn.eval_ite, Fn.eval_call₁, h, hn, Nat.add_one_ne_zero, ↓reduceIte,
      Fn.eval_add, Fn.eval_one, hr, optW]

theorem rfa_nat {v : Fin k → ℕ} (a : Fn k) (u : Bytes) (h : a.eval v = wordnum u) :
    (rfa a).eval v = optW Formula.encode (readFormulaAll u) := by
  rcases hr : readFormulaAll u with _ | f
  · have : ¬ Machine.accepts (Machine.runS Machine.init u) := by
      rw [Machine.accepts_iff, hr]; simp
    simp [rfa, h, acceptAtP_nat, this, optW]
  · obtain ⟨rfl, -⟩ := readFormulaAll_eq_some_iff.mp hr
    have : Machine.accepts (Machine.runS Machine.init f.encode) :=
      (Machine.accepts_iff _).mpr ⟨f, hr⟩
    simp [rfa, h, acceptAtP_nat, this, optW]

/-- The machine accepts the encoding of a formula exactly when it has no template arguments. -/
theorem accepts_encode (f : Formula) :
    Machine.accepts (Machine.runS Machine.init f.encode) ↔ f.noParam = true := by
  rw [Machine.accepts_iff, Lob.Formula.noParam_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨he, hg'⟩ := readFormulaAll_eq_some_iff.mp hg
    rwa [Syn.fencode_injective he]
  · exact fun hf => ⟨f, readFormulaAll_eq_some_iff.mpr ⟨rfl, hf⟩⟩

/-- `instP` at the code of a formula read from a word. -/
theorem instP_read {u : Bytes} {f : Formula} (h : readFormulaAll u = some f) (n : ℕ) :
    instP.eval ![wordnum u, n] = wordnum (f.instantiate (Term.num n)).encode := by
  rw [instP_nat]
  unfold instcode
  rw [decodeWord_wordnum]
  simp [h]

/-- `instP` is `0` at the code of a formula with template arguments. -/
theorem instP_param {f : Formula} (hf : ¬ Abstract.fNoParam f) (n : ℕ) :
    instP.eval ![wordnum f.encode, n] = 0 := by
  rw [instP_nat]
  unfold instcode
  rw [decodeWord_wordnum]
  rcases hr : readFormulaAll f.encode with _ | g
  · simp [hr]
  · obtain ⟨he, hg⟩ := readFormulaAll_eq_some_iff.mp hr
    exact absurd (by rw [Syn.fencode_injective he]; exact hg) hf

/-- **The closedness test.** -/
theorem closedP_nat {v : Fin k → ℕ} (a : Fn k) {f : Formula} (hf : Abstract.fNoParam f)
    (h : a.eval v = wordnum f.encode) : (closedP a).eval v = if f.scope = 0 then 1 else 0 := by
  have hr : readFormulaAll f.encode = some f := readFormulaAll_eq_some_iff.mpr ⟨rfl, hf⟩
  have hi : (Fn.call₂ instP a .zero : Fn k).eval v =
      wordnum (f.instantiate (Term.num 0)).encode := by
    simp only [Fn.eval_call₂, h, Fn.eval_zero]
    exact instP_read hr 0
  simp only [closedP, eval_ifEq₂_nat, hi, h, fcode_inj, Fn.eval_one, Fn.eval_zero]
  by_cases hs : f.scope = 0
  · simp [hs]
  · have hne : f.instantiate (Term.num 0) ≠ f := by
      intro e
      have := Lob.Formula.scope_instantiate_le (f := f) (t := Term.num 0) (B := f.scope - 1)
        (by omega) (Term.scope_num 0)
      rw [e] at this
      omega
    simp [hs, hne]

theorem zerosG_nat (u : Bytes) : ∀ j ≤ u.length,
    zerosG.eval ![j, wordnum u] = b2n ((u.take j).all (· == 48))
  | 0, _ => by simp [zerosG, b2n]
  | j + 1, hj => by
    have ih := zerosG_nat u j (by omega)
    rw [zerosG] at ih
    have hb : ∀ y, (byteAt (.var 2) (.var 1) : Fn 3).eval ![y, j, wordnum u] =
        (u[j]'(by omega)).toNat := fun y =>
      WireProg.byteAt_nat u (by omega) _ _ _ (by simp) (by simp)
    rw [zerosG, Fn.eval_prec_succ, List.take_succ_eq_append_getElem (by omega)]
    simp only [Fn.eval_mul, Fn.eval_var, Matrix.cons_val_zero, ih, eval_ifEq_nat, hb,
      Fn.eval_one, Fn.eval_zero, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    by_cases h : u[j] = 48
    · simp [h, b2n]
    · have h' : (u[j]'(by omega)).toNat ≠ 48 := fun e => h (UInt8.toNat_inj.mp (by rw [e]; rfl))
      simp [h, h', b2n]

theorem zerosP_nat (u : Bytes) : zerosP.eval ![wordnum u] = b2n (u.all (· == 48)) := by
  have h := zerosG_nat u u.length le_rfl
  rw [List.take_length] at h
  simp only [zerosP, Fn.eval_call₂, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero, wlen_wordnum]
  exact h

theorem encode_pos (f : Formula) : 0 < f.encode.length := by
  cases f <;> simp [Formula.encode]

theorem encode_head (f : Formula) : (f.encode[0]'(encode_pos f)) =
    match f with
    | .eq _ _ => 48 | .lt _ _ => 49 | .falsum => 50 | .imp _ _ => 51 | .and _ _ => 52
    | .or _ _ => 53 | .all _ => 54 | .ex _ => 55 | .param _ => 63 := by
  cases f <;> rfl

theorem isConj_iff (f : Formula) : isConj f = true ↔ (f.encode[0]'(encode_pos f)).toNat = 52 := by
  rw [encode_head]
  cases f <;> simp [isConj]

theorem padP_nat (w : Bytes) (fend : Formula) (raw : Bytes) (p : ℕ) :
    padP.eval ![wordnum w, p, pair (wordnum fend.encode) raw.length] =
      optN (padR w true fend raw p) := by
  have hb : (byteAt (.fst (.var 2)) .zero : Fn 3).eval
      ![wordnum w, p, pair (wordnum fend.encode) raw.length] =
      (fend.encode[0]'(encode_pos fend)).toNat :=
    WireProg.byteAt_nat _ (encode_pos fend) _ _ _ (by simp) (by simp)
  simp only [padP, Fn.eval_ite, eval_ifEq_nat, hb, Fn.eval_one, Fn.eval_zero, eval_ltP_nat,
    Fn.eval_len, Fn.eval_var, Fn.eval_add, Fn.eval_pow2, Fn.eval_snd, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₂_pair,
    wlen_wordnum, exp_nat, Fn.eval_call₁, Fn.eval_call₃, WireProg.sliceP_nat, zerosP_nat, padR,
    Bool.true_and]
  by_cases hc : isConj fend = true
  · have hc' := (isConj_iff fend).mp hc
    simp only [hc', hc, ↓reduceIte, Nat.one_ne_zero]
    by_cases hl : w.length < p + 2 ^ raw.length
    · simp [hl, optN]
    · simp only [hl, ↓reduceIte, slice, Nat.add_sub_cancel_left]
      by_cases ha : ((w.drop p).take (2 ^ raw.length)).all (· == 48) = true
      · simp [ha, b2n, optN]
      · simp [ha, b2n, optN]
  · have hc' : (fend.encode[0]'(encode_pos fend)).toNat ≠ 52 := fun e =>
      hc ((isConj_iff fend).mpr e)
    simp [hc', hc, optN]

/-! ### The constructors -/

/-- The input of the table. -/
noncomputable def xC (w : Bytes) (vf : Formula) (gs : List Formula) : ℕ :=
  pair (wordnum w) (pair (wordnum vf.encode) (gsCode gs))

/-- The inputs of a constructor. -/
noncomputable def bv (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) : Fin 3 → ℕ :=
  ![xC w vf gs, T, pair (wordnum fend.encode) p]

section Ctx

variable {w : Bytes} {vf : Formula} {gs : List Formula} {T : ℕ} {fend : Formula} {p : ℕ}

theorem bW_nat : bW.eval (bv w vf gs T fend p) = wordnum w := by simp [bW, bv, xC]
theorem bVF_nat : bVF.eval (bv w vf gs T fend p) = wordnum vf.encode := by simp [bVF, bv, xC]
theorem bGS_nat : bGS.eval (bv w vf gs T fend p) = gsCode gs := by simp [bGS, bv, xC]
theorem bF_nat : bF.eval (bv w vf gs T fend p) = wordnum fend.encode := by simp [bF, bv]
theorem bP_nat : bP.eval (bv w vf gs T fend p) = p := by simp [bP, bv]

theorem child_nat {c : ℕ → Option (ℕ × Formula)} (hT : ∀ e, nthP.eval ![e, T] = optC (c e))
    {pos : Fn 3} {e : ℕ} (h : pos.eval (bv w vf gs T fend p) = e) :
    (child pos).eval (bv w vf gs T fend p) = optC (c e) := by
  simp only [child, Fn.eval_call₂, h, Fn.eval_var]
  exact hT e

theorem bH1_nat : bH1.eval (bv w vf gs T fend p) = optNB (hexField w p) := by
  simp only [bH1, Fn.eval_call₂, bW_nat, bP_nat]
  exact WireProg.hexFieldP_nat w p

theorem bH2_nat {q : ℕ} {a : Bytes} (h : hexField w p = some (q, a)) :
    bH2.eval (bv w vf gs T fend p) = optNB (hexField w q) := by
  simp only [bH2, Fn.eval_call₂, bW_nat, Fn.eval_fst, Fn.eval_sub, Fn.eval_one, bH1_nat, h,
    optNB, fsub_nat, Nat.add_sub_cancel, pi₁_pair]
  exact WireProg.hexFieldP_nat w q

end Ctx

theorem b48P_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) : b48P.eval (bv w vf gs T fend p) = optC (b48 w gs fend p) := by
  have h1 := bH1_nat (w := w) (vf := vf) (gs := gs) (T := T) (fend := fend) (p := p)
  unfold b48
  rcases hh : hexField w p with _ | ⟨q, pl⟩
  · rw [hh] at h1
    simp [b48P, h1, optNB, optC]
  rw [hh] at h1
  have hR : (resC (.fst (.sub bH1 .one)) bF).eval (bv w vf gs T fend p) =
      pair q (wordnum fend.encode) + 1 := by
    simp [resC, h1, optNB, bF_nat]
  simp only [b48P, Fn.eval_ite, h1, hR, optNB, Nat.add_one_ne_zero, ↓reduceIte, Fn.eval_call₂,
    Fn.eval_call₁, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, fsub_nat,
    Nat.add_sub_cancel, pi₂_pair, bF_nat, bGS_nat, TrProg.trP_nat, AttrProg.lowerP_nat,
    PayloadProg.payloadP_nat, Fn.eval_zero]
  by_cases hp : payload pl (tr gs fend).lower = true
  · simp [hp, optC]
  · simp [hp, optC]

/-- Modus ponens, restated. -/
theorem b49_eq (c : ℕ → Option (ℕ × Formula)) (fend : Formula) (p : ℕ) :
    b49 c fend p = (c p).bind fun a => (c a.1).bind fun b =>
      if a.2 = .imp b.2 fend then some (b.1, fend) else none := by
  unfold b49
  simp only [Option.bind_eq_bind, Option.pure_def]
  rcases c p with _ | ⟨q, ea⟩
  · rfl
  simp only [Option.bind_some]
  cases ea with
  | imp h f =>
    by_cases hf : f = fend
    · subst hf
      rcases c q with _ | ⟨q2, eb⟩
      · simp
      · by_cases he : eb = h
        · subst he; simp
        · simp [he, Ne.symm he]
    · rcases c q with _ | ⟨q2, eb⟩
      · simp [hf]
      · simp [hf]
  | _ => rcases c q with _ | ⟨q2, eb⟩ <;> simp

theorem b49P_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) {c : ℕ → Option (ℕ × Formula)} (hT : ∀ e, nthP.eval ![e, T] = optC (c e)) :
    b49P.eval (bv w vf gs T fend p) = optC (b49 c fend p) := by
  have hA : bA.eval (bv w vf gs T fend p) = optC (c p) := child_nat hT bP_nat
  rw [b49_eq]
  rcases hc : c p with _ | ⟨q, ea⟩
  · rw [hc] at hA
    simp [b49P, hA, optC]
  rw [hc] at hA
  have hB : b49B.eval (bv w vf gs T fend p) = optC (c q) :=
    child_nat hT (by simp [hA, optC])
  simp only [Option.bind_some]
  rcases hc2 : c q with _ | ⟨q2, eb⟩
  · rw [hc2] at hB
    simp [b49P, hA, hB, optC]
  rw [hc2] at hB
  have hR : (resC (.fst (.sub b49B .one)) bF).eval (bv w vf gs T fend p) =
      pair q2 (wordnum fend.encode) + 1 := by
    simp [resC, hB, optC, bF_nat]
  simp only [b49P, Fn.eval_ite, hA, hB, hR, optC, Nat.add_one_ne_zero, ↓reduceIte, eval_ifEq₂_nat,
    Fn.eval_snd, Fn.eval_sub, Fn.eval_one, fsub_nat, Nat.add_sub_cancel, pi₂_pair,
    PayloadProg.eval_impC, bF_nat, ← PayloadProg.fc_imp, fcode_inj, Option.bind_some]
  by_cases he : ea = eb.imp fend
  · simp [he]
  · simp [he]

theorem termsCode_two (a b : Term) :
    termsCode [a, b] = pair (wordnum a.encode) (pair (wordnum b.encode) 0 + 1) + 1 := by
  simp [termsCode, encL]

theorem b53P_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) {c : ℕ → Option (ℕ × Formula)} (hT : ∀ e, nthP.eval ![e, T] = optC (c e)) :
    b53P.eval (bv w vf gs T fend p) = optC (b53 w vf c fend p) := by
  have hA : bA.eval (bv w vf gs T fend p) = optC (c p) := child_nat hT bP_nat
  unfold b53
  rcases hc : c p with _ | ⟨q, ea⟩
  · rw [hc] at hA
    simp [b53P, hA, optC]
  rw [hc] at hA
  have hW : b53W.eval (bv w vf gs T fend p) =
      wordnum (vf.many [Term.num (wordnum (slice w p q)),
        Term.num (wordnum ea.encode)]).encode := by
    have := SubstProg.fmanyP_nat vf [Term.num (wordnum (slice w p q)), Term.num (wordnum ea.encode)]
    rw [termsCode_two] at this
    simp only [b53W, pair2, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_pr, Fn.eval_add,
      Fn.eval_one, Fn.eval_zero, eval_num_nat, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub, hA, optC,
      fsub_nat, Nat.add_sub_cancel, pi₁_pair, pi₂_pair, bVF_nat, bW_nat, bP_nat,
      WireProg.sliceP_nat, numcodeP_nat]
    simpa [slice] using this
  have hR : (resC (.fst (.sub bA .one)) bF).eval (bv w vf gs T fend p) =
      pair q (wordnum fend.encode) + 1 := by
    simp [resC, hA, optC, bF_nat]
  simp only [b53P, Fn.eval_ite, hA, hR, optC, Nat.add_one_ne_zero, ↓reduceIte, eval_ifEq₂_nat, hW,
    bF_nat, fcode_inj]
  by_cases he : fend = vf.many [Term.num (wordnum (slice w p q)), Term.num (wordnum ea.encode)]
  · simp [he]
  · simp [he]

theorem encode_head_nat (f : Formula) : (f.encode[0]'(encode_pos f)).toNat =
    match f with
    | .eq _ _ => 48 | .lt _ _ => 49 | .falsum => 50 | .imp _ _ => 51 | .and _ _ => 52
    | .or _ _ => 53 | .all _ => 54 | .ex _ => 55 | .param _ => 63 := by
  cases f <;> rfl

theorem b50P_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) {c : ℕ → Option (ℕ × Formula)} (hT : ∀ e, nthP.eval ![e, T] = optC (c e))
    (hf : Abstract.fNoParam fend) :
    b50P.eval (bv w vf gs T fend p) =
      optC ((hexField w p).bind fun y => b50 c fend y.1 y.2) := by
  have h1 := bH1_nat (w := w) (vf := vf) (gs := gs) (T := T) (fend := fend) (p := p)
  rcases hh : hexField w p with _ | ⟨p3, a⟩
  · rw [hh] at h1
    simp [b50P, h1, optNB, optC]
  rw [hh] at h1
  simp only [Option.bind_some]
  unfold b50
  simp only [Option.bind_eq_bind, Option.pure_def]
  have hTm : b50T.eval (bv w vf gs T fend p) = optW Term.encode (readTermAll a) :=
    rta_nat _ a (by simp [h1, optNB])
  rcases hr : readTermAll a with _ | term
  · rw [hr] at hTm
    simp [b50P, h1, hTm, optNB, optW, optC]
  rw [hr] at hTm
  simp only [Option.bind_some]
  have hN : b50N.eval (bv w vf gs T fend p) = optN term.numer := by
    simp only [b50N, Fn.eval_call₁, Fn.eval_sub, Fn.eval_one, hTm, optW, fsub_nat,
      Nat.add_sub_cancel]
    exact WireProg.numerP_nat term
  have hsc : (Fn.ite b50N .one (.call₂ tscopeLeP (.sub b50T .one) .zero) : Fn 3).eval
      (bv w vf gs T fend p) = if term.scope ≤ 0 then 1 else 0 := by
    rcases hn : term.numer with _ | m
    · have e : (Fn.ite b50N .one (.call₂ tscopeLeP (.sub b50T .one) .zero) : Fn 3).eval
          (bv w vf gs T fend p) =
          (Fn.call₂ tscopeLeP (.sub b50T .one) .zero : Fn 3).eval (bv w vf gs T fend p) := by
        rw [Fn.eval_ite, hN, hn]
        simp [optN]
      rw [e]
      simp only [Fn.eval_call₂, Fn.eval_sub, Fn.eval_one, hTm, optW, fsub_nat,
        Nat.add_sub_cancel, Fn.eval_zero]
      exact SubstProg.tscopeLeP_nat term 0
    · obtain rfl := WireProg.num_of_numer term m hn
      simp [hN, optN]
  by_cases hs : term.scope = 0
  swap
  · have hs' : ¬ term.scope ≤ 0 := by omega
    simp [b50P, h1, hTm, hsc, hs', hs, optNB, optW, optC]
  have hs' : term.scope ≤ 0 := by omega
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
  have hB : b50B.eval (bv w vf gs T fend p) = optC (c p3) := child_nat hT (by simp [h1, optNB])
  rcases hc : c p3 with _ | ⟨q, eb⟩
  · rw [hc] at hB
    simp [b50P, h1, hTm, hsc, hs', hB, optNB, optW, optC]
  rw [hc] at hB
  simp only [Option.bind_some]
  have hE : b50E.eval (bv w vf gs T fend p) = wordnum eb.encode := by simp [b50E, hB, optC]
  have hb : (byteAt b50E .zero : Fn 3).eval (bv w vf gs T fend p) =
      (eb.encode[0]'(encode_pos eb)).toNat :=
    WireProg.byteAt_nat _ (encode_pos eb) _ _ _ hE (by simp)
  have hR : (resC (.fst (.sub b50B .one)) bF).eval (bv w vf gs T fend p) =
      pair q (wordnum fend.encode) + 1 := by
    simp [resC, hB, optC, bF_nat]
  rw [encode_head_nat] at hb
  cases eb with
  | all h =>
    have hsl : b50H.eval (bv w vf gs T fend p) = wordnum h.encode := by
      simp only [b50H, Fn.eval_call₃, hE, Fn.eval_one, Fn.eval_len, wlen_wordnum,
        WireProg.sliceP_nat]
      simp [Formula.encode]
    have hfi : b50I.eval (bv w vf gs T fend p) = wordnum fend.encode ↔
        h.instantiate term = fend := by
      rcases hn : term.numer with _ | m
      · have e : b50I.eval (bv w vf gs T fend p) =
            (Fn.call₂ finstP b50H (.sub b50T .one) : Fn 3).eval (bv w vf gs T fend p) := by
          simp only [b50I]
          rw [Fn.eval_ite, hN, hn]
          simp [optN]
        rw [e, Fn.eval_call₂, hsl, Fn.eval_sub, Fn.eval_one, hTm]
        simp only [optW, fsub_nat, Nat.add_sub_cancel, SubstProg.finstP_nat, fcode_inj]
      · obtain rfl := WireProg.num_of_numer term m hn
        have hI : b50I.eval (bv w vf gs T fend p) = instP.eval ![wordnum h.encode, m] := by
          simp [b50I, hN, optN, hsl]
        rw [hI]
        by_cases hh : Abstract.fNoParam h
        · rw [instP_read (readFormulaAll_eq_some_iff.mpr ⟨rfl, hh⟩), fcode_inj]
        · rw [instP_param hh]
          constructor
          · intro e
            have := one_le_wordnum fend.encode
            omega
          · intro e
            exact absurd ((Lob.Formula.noParam_iff h).1 (Lob.noParam_of_instantiate
              (e ▸ (Lob.Formula.noParam_iff fend).2 hf))) hh
    simp only [b50P, Fn.eval_ite, h1, hTm, hsc, hs', hB, hb, hR, optNB, optW, optC,
      Nat.add_one_ne_zero, ↓reduceIte, eval_ifEq_nat, eval_ifEq₂_nat, bF_nat]
    by_cases he : h.instantiate term = fend
    · simp [he, hfi.mpr he]
    · simp [he, mt hfi.mp he]
  | _ =>
    simp [b50P, h1, hTm, hsc, hs', hB, hb, optNB, optW, optC, eval_ifEq_nat]

theorem fc_lt (a b : Term) : wordnum (Formula.lt a b).encode =
    catCode (wordnum [49]) (catCode (wordnum a.encode) (wordnum b.encode)) := by
  simp [Formula.encode, catCode_wordnum]

theorem b51P_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) : b51P.eval (bv w vf gs T fend p) =
      optC ((hexField w p).bind fun y => (hexField w y.1).bind fun z => b51 fend z.1 y.2 z.2) := by
  have h1 := bH1_nat (w := w) (vf := vf) (gs := gs) (T := T) (fend := fend) (p := p)
  rcases hh : hexField w p with _ | ⟨p3, a⟩
  · rw [hh] at h1
    simp [b51P, h1, optNB, optC]
  have h2 := bH2_nat (vf := vf) (gs := gs) (T := T) (fend := fend) hh
  rw [hh] at h1
  simp only [Option.bind_some]
  rcases hh2 : hexField w p3 with _ | ⟨p4, b⟩
  · rw [hh2] at h2
    simp [b51P, h1, h2, optNB, optC]
  rw [hh2] at h2
  simp only [Option.bind_some]
  unfold b51
  simp only [Option.bind_eq_bind, Option.pure_def]
  have hX : b51X.eval (bv w vf gs T fend p) = optW Term.encode (readTermAll a) :=
    rta_nat _ a (by simp [h1, optNB])
  have hY : b51Y.eval (bv w vf gs T fend p) = optW Term.encode (readTermAll b) :=
    rta_nat _ b (by simp [h2, optNB])
  rcases hra : readTermAll a with _ | x
  · rw [hra] at hX
    simp [b51P, h1, h2, hX, optNB, optW, optC]
  rw [hra] at hX
  rcases hrb : readTermAll b with _ | y
  · rw [hrb] at hY
    simp [b51P, h1, h2, hX, hY, optNB, optW, optC]
  rw [hrb] at hY
  have hM : b51M.eval (bv w vf gs T fend p) = optN x.numer := by
    simp only [b51M, Fn.eval_call₁, Fn.eval_sub, Fn.eval_one, hX, optW, fsub_nat,
      Nat.add_sub_cancel]
    exact WireProg.numerP_nat x
  have hN : b51N.eval (bv w vf gs T fend p) = optN y.numer := by
    simp only [b51N, Fn.eval_call₁, Fn.eval_sub, Fn.eval_one, hY, optW, fsub_nat,
      Nat.add_sub_cancel]
    exact WireProg.numerP_nat y
  simp only [Option.bind_some]
  rcases hxm : x.numer with _ | m
  · rw [hxm] at hM
    simp [b51P, h1, h2, hX, hY, hM, optNB, optW, optN, optC]
  rw [hxm] at hM
  rcases hyn : y.numer with _ | n
  · rw [hyn] at hN
    simp [b51P, h1, h2, hX, hY, hM, hN, optNB, optW, optN, optC]
  rw [hyn] at hN
  have hR : (resC (.fst (.sub bH2 .one)) bF).eval (bv w vf gs T fend p) =
      pair p4 (wordnum fend.encode) + 1 := by
    simp [resC, h2, optNB, bF_nat]
  have hL : (ltC (.sub b51X .one) (.sub b51Y .one)).eval (bv w vf gs T fend p) =
      wordnum (Formula.lt x y).encode := by
    simp only [ltC, Fn.eval_cat, wcat_nat, eval_wordC_nat, Fn.eval_sub, Fn.eval_one, hX, hY, optW,
      fsub_nat, Nat.add_sub_cancel, fc_lt]
  simp only [b51P, Fn.eval_ite, h1, h2, hX, hY, hM, hN, hR, hL, optNB, optW, optN,
    Nat.add_one_ne_zero, ↓reduceIte, eval_ltP_nat, Fn.eval_sub, Fn.eval_one, fsub_nat,
    Nat.add_sub_cancel, eval_ifEq₂_nat, bF_nat, fcode_inj, Option.bind_some]
  by_cases hmn : m < n <;> by_cases he : fend = Formula.lt x y <;> simp [hmn, he, optC]

theorem boxC_nat {v : Fin k → ℕ} (vfF phF kF limF : Fn k) (vf phi : Formula) (kk : ℕ)
    (lim : Term) (h1 : vfF.eval v = wordnum vf.encode) (h2 : phF.eval v = wordnum phi.encode)
    (h3 : kF.eval v = kk) (h4 : limF.eval v = wordnum lim.encode) :
    (boxC vfF phF kF limF).eval v = wordnum (boxend vf phi kk lim).encode := by
  have hm := SubstProg.fmanyP_nat vf [Term.var 0,
    Term.inst (Term.num (wordnum phi.encode)) ((Term.num kk).shift 1 0)]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, termsCode_two] at hm
  have hi : catCode (wordnum [97]) (catCode (wordnum (Term.num (wordnum phi.encode)).encode)
      (wordnum ((Term.num kk).shift 1 0).encode)) =
      wordnum (Term.inst (Term.num (wordnum phi.encode)) ((Term.num kk).shift 1 0)).encode := by
    simp [catCode_wordnum, Term.encode]
  simp only [boxC, ltC, pair2, Fn.eval_cat, wcat_nat, eval_wordC_nat, Fn.eval_call₁,
    Fn.eval_call₂, Fn.eval_call₃, Fn.eval_zero, Fn.eval_one, Fn.eval_pr, Fn.eval_add, eval_num_nat,
    h1, h2, h3, h4, varCodeP_nat, numcodeP_nat, SubstProg.tshiftP_nat, hi, hm]
  simp [boxend, Formula.encode, Term.encode, catCode_wordnum]

theorem boxTP_nat {v : Fin k → ℕ} (vfF phF ltF : Fn k) (vf phi : Formula) (L : Term)
    (h1 : vfF.eval v = wordnum vf.encode) (h2 : phF.eval v = wordnum phi.encode)
    (h3 : ltF.eval v = wordnum L.encode) :
    (boxTP vfF phF ltF).eval v = wordnum (Lob.boxT vf phi L).encode := by
  have hm := SubstProg.fmanyP_nat vf [Term.var 0,
    Term.inst (Term.num (wordnum phi.encode)) (Term.var 1)]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, termsCode_two] at hm
  have hi : catCode (wordnum [97]) (catCode (wordnum (Term.num (wordnum phi.encode)).encode)
      (wordnum (Term.var 1).encode)) =
      wordnum (Term.inst (Term.num (wordnum phi.encode)) (Term.var 1)).encode := by
    simp [catCode_wordnum, Term.encode]
  simp only [boxTP, ltC, pair2, Fn.eval_cat, wcat_nat, eval_wordC_nat, Fn.eval_call₁,
    Fn.eval_call₂, Fn.eval_zero, Fn.eval_one, Fn.eval_pr, Fn.eval_add, eval_num_nat, h1, h2, h3,
    varCodeP_nat, numcodeP_nat, hi, hm]
  simp [Lob.boxT, Formula.encode, Term.encode, catCode_wordnum]

theorem b52G_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) : b52G.eval (bv w vf gs T fend p) =
      if vf.noParam = true ∧ vf.scope ≤ 2 then 1 else 0 := by
  simp only [b52G, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, bVF_nat, acceptAtP_nat,
    accepts_encode, eval_num_nat, SubstProg.fscopeLeP_nat, Fn.eval_zero]
  by_cases h1 : vf.noParam = true <;> by_cases h2 : vf.scope ≤ 2 <;> simp [h1, h2]

/-- **The prescribed end** of a bounded quotation node. -/
theorem b52End_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) {phi : Formula} {kk : ℕ} {L lim : Term}
    (hPh : (Fn.sub b52Phi .one : Fn 3).eval (bv w vf gs T fend p) = wordnum phi.encode)
    (hKv : (Fn.sub b52K .one : Fn 3).eval (bv w vf gs T fend p) = kk)
    (hL : b52L.eval (bv w vf gs T fend p) = wordnum L.encode)
    (hLim : b52Lim.eval (bv w vf gs T fend p) = wordnum lim.encode)
    (hLn : L.noParam = true)
    (hLL : L.bind (Formula.substVar 0 (Term.num kk) 1 1) Term.param = lim.shift 1 0) :
    b52End.eval (bv w vf gs T fend p) = wordnum (boxend vf phi kk lim).encode := by
  by_cases hv : vf.noParam = true ∧ vf.scope ≤ 2
  · have hB : (Lob.boxT vf phi L).noParam = true := by
      have hm := Lob.Formula.noParam_many (f := vf)
        (args := [Term.var 0, Term.inst (Term.num (wordnum phi.encode)) (Term.var 1)]) hv.1
        (by simp [Term.noParam])
      simp [Lob.boxT, Formula.noParam, Term.noParam, hLn, hm]
    have hr : readFormulaAll (Lob.boxT vf phi L).encode = some (Lob.boxT vf phi L) :=
      readFormulaAll_eq_some_iff.mpr ⟨rfl, (Lob.Formula.noParam_iff _).1 hB⟩
    have e : b52End.eval (bv w vf gs T fend p) = instP.eval
        ![(boxTP bVF (.sub b52Phi .one) b52L : Fn 3).eval (bv w vf gs T fend p), kk] := by
      simp only [b52End, Fn.eval_ite, b52G_nat, hv, and_self, ↓reduceIte, _root_.one_ne_zero,
        Fn.eval_call₂, hKv]
    rw [e, boxTP_nat _ _ _ vf phi L bVF_nat hPh hL, instP_read hr,
      Lob.boxT_instantiate hv.2 hLL]
  · have e : b52End.eval (bv w vf gs T fend p) =
        (boxC bVF (.sub b52Phi .one) (.sub b52K .one) b52Lim : Fn 3).eval
          (bv w vf gs T fend p) := by
      simp only [b52End, Fn.eval_ite, b52G_nat, hv, ↓reduceIte]
    rw [e]
    exact boxC_nat _ _ _ _ vf phi kk lim bVF_nat hPh hKv hLim

set_option maxHeartbeats 1000000 in
-- the longest constructor: eleven fields and checks
theorem b52P_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ) (fend : Formula)
    (p : ℕ) {c : ℕ → Option (ℕ × Formula)} (hT : ∀ e, nthP.eval ![e, T] = optC (c e)) :
    b52P.eval (bv w vf gs T fend p) = optC ((hexField w p).bind fun y =>
      (hexField w y.1).bind fun z => b52 w vf c fend z.1 y.2 z.2) := by
  have h1 := bH1_nat (w := w) (vf := vf) (gs := gs) (T := T) (fend := fend) (p := p)
  rcases hh : hexField w p with _ | ⟨p3, a⟩
  · rw [hh] at h1
    simp [b52P, h1, optNB, optC]
  have h2 := bH2_nat (vf := vf) (gs := gs) (T := T) (fend := fend) hh
  rw [hh] at h1
  simp only [Option.bind_some]
  rcases hh2 : hexField w p3 with _ | ⟨p4, b⟩
  · rw [hh2] at h2
    simp [b52P, h1, h2, optNB, optC]
  rw [hh2] at h2
  simp only [Option.bind_some]
  unfold b52
  simp only [Option.bind_eq_bind, Option.pure_def]
  have hPhi : b52Phi.eval (bv w vf gs T fend p) = optW Formula.encode (readFormulaAll a) :=
    rfa_nat _ a (by simp [h1, optNB])
  rcases hra : readFormulaAll a with _ | phi
  · rw [hra] at hPhi
    simp [b52P, h1, h2, hPhi, optNB, optW, optC]
  rw [hra] at hPhi
  simp only [Option.bind_some]
  have hsc : (Fn.call₂ fscopeLeP (.sub b52Phi .one) .one : Fn 3).eval (bv w vf gs T fend p) =
      if phi.scope ≤ 1 then 1 else 0 := by
    simp only [Fn.eval_call₂, Fn.eval_sub, Fn.eval_one, hPhi, optW, fsub_nat, Nat.add_sub_cancel]
    exact SubstProg.fscopeLeP_nat phi 1
  by_cases hs : 1 < phi.scope
  · have hs' : ¬ phi.scope ≤ 1 := by omega
    simp [b52P, h1, h2, hPhi, hsc, hs', hs, optNB, optW, optC]
  have hs' : phi.scope ≤ 1 := by omega
  simp only [hs, ↓reduceIte]
  have hT' : b52T.eval (bv w vf gs T fend p) = optW Term.encode (readTermAll b) :=
    rta_nat _ b (by simp [h2, optNB])
  rcases hrb : readTermAll b with _ | t
  · rw [hrb] at hT'
    simp [b52P, h1, h2, hPhi, hsc, hs', hT', optNB, optW, optC]
  rw [hrb] at hT'
  simp only [Option.bind_some]
  have hK : b52K.eval (bv w vf gs T fend p) = optN t.numer := by
    simp only [b52K, Fn.eval_call₁, Fn.eval_sub, Fn.eval_one, hT', optW, fsub_nat,
      Nat.add_sub_cancel]
    exact WireProg.numerP_nat t
  rcases htk : t.numer with _ | kk
  · rw [htk] at hK
    simp [b52P, h1, h2, hPhi, hsc, hs', hT', hK, optNB, optW, optN, optC]
  rw [htk] at hK
  simp only [Option.bind_some]
  have h3 : b52H3.eval (bv w vf gs T fend p) = optNB (hexField w p4) := by
    simp only [b52H3, Fn.eval_call₂, bW_nat, Fn.eval_fst, Fn.eval_sub, Fn.eval_one, h2, optNB,
      fsub_nat, Nat.add_sub_cancel, pi₁_pair]
    exact WireProg.hexFieldP_nat w p4
  rcases hh3 : hexField w p4 with _ | ⟨p5, ib⟩
  · rw [hh3] at h3
    simp [b52P, h1, h2, hPhi, hsc, hs', hT', hK, h3, optNB, optW, optN, optC]
  rw [hh3] at h3
  simp only [Option.bind_some]
  have hIB : b52IB.eval (bv w vf gs T fend p) = wordnum ib := by simp [b52IB, h3, optNB]
  have hP5 : b52P5.eval (bv w vf gs T fend p) = p5 := by simp [b52P5, h3, optNB]
  have hIns : b52Ins.eval (bv w vf gs T fend p) = (ib.head?.getD 0).toNat := by
    rcases ib with _ | ⟨b0, ibt⟩
    · simp [b52Ins, hIB, wlen_wordnum]
    · have hb0 : (byteAt b52IB .zero : Fn 3).eval (bv w vf gs T fend p) = b0.toNat :=
        WireProg.byteAt_nat (b0 :: ibt) (i := 0) (by simp) _ _ _ hIB (by simp)
      simp [b52Ins, hIB, wlen_wordnum, hb0]
  have hT2 : b52T2.eval (bv w vf gs T fend p) = optW Term.encode (readTermAll ib.tail) := by
    apply rta_nat
    simp only [Fn.eval_call₃, hIB, Fn.eval_one, Fn.eval_len, wlen_wordnum, WireProg.sliceP_nat]
    rw [List.take_of_length_le (by simp), List.drop_one]
  simp only [List.drop_one, List.headD_eq_head?_getD]
  rcases hr2 : readTermAll ib.tail with _ | t2
  · rw [hr2] at hT2
    simp [b52P, h1, h2, hPhi, hsc, hs', hT', hK, h3, hT2, optNB, optW, optN, optC]
  rw [hr2] at hT2
  simp only [Option.bind_some]
  have hM : b52M.eval (bv w vf gs T fend p) = optN t2.numer := by
    simp only [b52M, Fn.eval_call₁, Fn.eval_sub, Fn.eval_one, hT2, optW, fsub_nat,
      Nat.add_sub_cancel]
    exact WireProg.numerP_nat t2
  have hC : b52C.eval (bv w vf gs T fend p) = optC (c p5) := child_nat hT hP5
  have hpre : b52P.eval (bv w vf gs T fend p) =
      if (ifEq b52Ins 48 .one (ifEq b52Ins 49 .one .zero) : Fn 3).eval (bv w vf gs T fend p) = 0
      then 0 else
      if b52M.eval (bv w vf gs T fend p) = 0 then 0 else
      if (ifEq b52Ins 49 (.sub b52M .one) .one : Fn 3).eval (bv w vf gs T fend p) = 0 then 0 else
      if b52C.eval (bv w vf gs T fend p) = 0 then 0 else
      if (ltP b52Bd (.sub (.fst (.sub b52C .one)) b52P5) : Fn 3).eval (bv w vf gs T fend p) = 0
      then b52Fin.eval (bv w vf gs T fend p)
      else 0 := by
    simp only [b52P, Fn.eval_ite, h1, h2, hPhi, hsc, hs', hT', hK, h3, hT2, optNB, optW, optN,
      Nat.add_one_ne_zero, ↓reduceIte, Fn.eval_zero]
    split_ifs <;> rfl
  rw [hpre]
  have hKv : (Fn.sub b52K .one : Fn 3).eval (bv w vf gs T fend p) = kk := by simp [hK, optN]
  have hPh : (Fn.sub b52Phi .one : Fn 3).eval (bv w vf gs T fend p) = wordnum phi.encode := by
    simp [hPhi, optW]
  have hT2v : (Fn.sub b52T2 .one : Fn 3).eval (bv w vf gs T fend p) = wordnum t2.encode := by
    simp [hT2, optW]
  have hFin : (Fn.call₂ instP (.sub b52Phi .one) (.sub b52K .one) : Fn 3).eval
      (bv w vf gs T fend p) = wordnum (phi.instantiate (Term.num kk)).encode := by
    have hra' : readFormulaAll phi.encode = some phi := by
      obtain ⟨he, -⟩ := readFormulaAll_eq_some_iff.mp hra
      rw [← he]
      exact hra
    simp only [Fn.eval_call₂, hPh, hKv]
    exact instP_read hra' kk
  simp only [hIns, eval_ifEq_nat, Fn.eval_one, Fn.eval_zero]
  set ins := ib.head?.getD 0 with hins
  by_cases h49 : ins = 49
  · have h49n : ins.toNat = 49 := by rw [h49]; rfl
    simp only [↓reduceIte, h49, show (49:UInt8) ≠ 48 by decide, ne_eq, not_false_eq_true,
      not_true_eq_false, and_false]
    rcases htm : t2.numer with _ | m
    · rw [htm] at hM
      simp [hM, optN, optC]
    rw [htm] at hM
    have hMv : (Fn.sub b52M .one : Fn 3).eval (bv w vf gs T fend p) = m := by simp [hM, optN]
    by_cases hm0 : m = 0
    · simp [hM, hMv, hm0, optN, optC]
    simp only [hM, hMv, hm0, optN, Nat.add_one_ne_zero, ↓reduceIte, Option.bind_some]
    have hBd : b52Bd.eval (bv w vf gs T fend p) = kk / m := by
      simp only [b52Bd, eval_ifEq_nat, hIns, h49n, ↓reduceIte, Fn.eval_div, hKv, hMv, fdiv_nat]
    have hLim : b52Lim.eval (bv w vf gs T fend p) = wordnum ((Term.num kk).quot t2).encode := by
      simp only [b52Lim, eval_ifEq_nat, hIns, h49n, ↓reduceIte, Fn.eval_cat, wcat_nat,
        eval_wordC_nat, Fn.eval_call₁, hKv, numcodeP_nat, hT2v]
      simp [Term.encode, catCode_wordnum]
    have hL : b52L.eval (bv w vf gs T fend p) = wordnum ((Term.var 1).quot t2).encode := by
      simp only [b52L, eval_ifEq_nat, hIns, h49n, ↓reduceIte, Fn.eval_cat, wcat_nat,
        eval_wordC_nat, Fn.eval_call₁, Fn.eval_one, varCodeP_nat, hT2v]
      simp [Term.encode, catCode_wordnum]
    have ht2 : t2.scope = 0 := by rw [WireProg.num_of_numer t2 m htm]; exact Term.scope_num m
    have ht2n : t2.noParam = true := by
      rw [WireProg.num_of_numer t2 m htm]; exact Lob.Term.noParam_num m
    have hLL : ((Term.var 1).quot t2).bind (Formula.substVar 0 (Term.num kk) 1 1) Term.param =
        ((Term.num kk).quot t2).shift 1 0 := by
      have hq : ((Term.num kk).quot t2).scope = 0 := by simp [Term.scope, ht2]
      rw [Lob.Term.shift_closed hq]
      simp [Term.bind, Formula.substVar, Lob.Term.bind_closed ht2,
        Lob.Term.shift_closed (Term.scope_num kk)]
    rcases hc : c p5 with _ | ⟨q, ec⟩
    · rw [hc] at hC
      simp [hC, optC]
    rw [hc] at hC
    have hBox := b52End_nat w vf gs T fend p hPh hKv hL hLim (by simp [Term.noParam, ht2n]) hLL
    have hR : (resC (.fst (.sub b52C .one)) bF).eval (bv w vf gs T fend p) =
        pair q (wordnum fend.encode) + 1 := by
      simp [resC, hC, optC, bF_nat]
    have hQ : (Fn.sub (Fn.fst (Fn.sub b52C .one)) b52P5 : Fn 3).eval (bv w vf gs T fend p) =
        q - p5 := by
      simp [hC, optC, hP5]
    have hE : (Fn.snd (Fn.sub b52C .one) : Fn 3).eval (bv w vf gs T fend p) =
        wordnum ec.encode := by
      simp [hC, optC]
    simp only [b52Fin, hC, optC, Nat.add_one_ne_zero, ↓reduceIte, eval_ltP_nat, hBd, hQ,
      eval_ifEq₂_nat, hE, hFin, hBox, hR, bF_nat, fcode_inj, Option.bind_some, Fn.eval_zero]
    by_cases hb : kk / m < q - p5 <;> by_cases he : ec = phi.instantiate (Term.num kk) <;>
      by_cases hf : boxend vf phi kk ((Term.num kk).quot t2) = fend <;> simp [hb, he, hf, hm0]
  have h49n : ins.toNat ≠ 49 := fun e => h49 (UInt8.toNat_inj.mp (by rw [e]; rfl))
  by_cases h48 : ins = 48
  · have h48n : ins.toNat = 48 := by rw [h48]; rfl
    simp only [↓reduceIte, h48, ne_eq, not_true_eq_false, false_and]
    rcases htm : t2.numer with _ | m
    · rw [htm] at hM
      simp [hM, optN, optC]
    rw [htm] at hM
    have hMv : (Fn.sub b52M .one : Fn 3).eval (bv w vf gs T fend p) = m := by simp [hM, optN]
    simp only [hM, optN, Nat.add_one_ne_zero, ↓reduceIte, Option.bind_some]
    have hBd : b52Bd.eval (bv w vf gs T fend p) = m := by
      simp only [b52Bd, eval_ifEq_nat, hIns, h49n, ↓reduceIte, hMv]
    have hLim : b52Lim.eval (bv w vf gs T fend p) = wordnum t2.encode := by
      simp only [b52Lim, eval_ifEq_nat, hIns, h49n, ↓reduceIte, hT2v]
    have hL : b52L.eval (bv w vf gs T fend p) = wordnum t2.encode := by
      simp only [b52L, eval_ifEq_nat, hIns, h49n, ↓reduceIte, hT2v]
    have ht2 : t2.scope = 0 := by rw [WireProg.num_of_numer t2 m htm]; exact Term.scope_num m
    have ht2n : t2.noParam = true := by
      rw [WireProg.num_of_numer t2 m htm]; exact Lob.Term.noParam_num m
    have hLL : t2.bind (Formula.substVar 0 (Term.num kk) 1 1) Term.param = t2.shift 1 0 := by
      rw [Lob.Term.bind_closed ht2, Lob.Term.shift_closed ht2]
    rcases hc : c p5 with _ | ⟨q, ec⟩
    · rw [hc] at hC
      simp [hC, optC]
    rw [hc] at hC
    have hBox := b52End_nat w vf gs T fend p hPh hKv hL hLim ht2n hLL
    have hR : (resC (.fst (.sub b52C .one)) bF).eval (bv w vf gs T fend p) =
        pair q (wordnum fend.encode) + 1 := by
      simp [resC, hC, optC, bF_nat]
    have hQ : (Fn.sub (Fn.fst (Fn.sub b52C .one)) b52P5 : Fn 3).eval (bv w vf gs T fend p) =
        q - p5 := by
      simp [hC, optC, hP5]
    have hE : (Fn.snd (Fn.sub b52C .one) : Fn 3).eval (bv w vf gs T fend p) =
        wordnum ec.encode := by
      simp [hC, optC]
    simp only [b52Fin, hC, optC, Nat.add_one_ne_zero, ↓reduceIte, eval_ltP_nat, hBd, hQ,
      eval_ifEq₂_nat, hE, hFin, hBox, hR, bF_nat, fcode_inj, Option.bind_some, Fn.eval_zero]
    by_cases hb : m < q - p5 <;> by_cases he : ec = phi.instantiate (Term.num kk) <;>
      by_cases hf : boxend vf phi kk t2 = fend <;> simp [hb, he, hf]
  have h48n : ins.toNat ≠ 48 := fun e => h48 (UInt8.toNat_inj.mp (by rw [e]; rfl))
  simp [h48n, h49n, h48, h49, optC]

/-! ### A node and the table -/

/-- The constructors after the end, restated. -/
theorem dispR_eq (w : Bytes) (vf : Formula) (gs : List Formula) (c : ℕ → Option (ℕ × Formula))
    (tag : UInt8) (fend : Formula) (p : ℕ) : dispR w vf gs c tag fend p =
      if tag = 48 then b48 w gs fend p
      else if tag = 49 then b49 c fend p
      else if tag = 53 then b53 w vf c fend p
      else if tag = 50 then (hexField w p).bind fun y => b50 c fend y.1 y.2
      else if tag = 51 then
        (hexField w p).bind fun y => (hexField w y.1).bind fun z => b51 fend z.1 y.2 z.2
      else (hexField w p).bind fun y => (hexField w y.1).bind fun z =>
        b52 w vf c fend z.1 y.2 z.2 := by
  unfold dispR
  split_ifs <;> rcases hexField w p with _ | ⟨p3, a⟩ <;> simp_all

theorem toNat_ne {t n : UInt8} (h : t ≠ n) : t.toNat ≠ n.toNat := fun e => h (UInt8.toNat_inj.mp e)

theorem dispP_nat (w : Bytes) (vf : Formula) (gs : List Formula) (T : ℕ)
    {c : ℕ → Option (ℕ × Formula)} (hT : ∀ e, nthP.eval ![e, T] = optC (c e)) (tag : UInt8)
    (fend : Formula) (p : ℕ) (hf : Abstract.fNoParam fend) :
    dispP.eval ![xC w vf gs, T, pair tag.toNat (pair (wordnum fend.encode) p)] =
      optC (dispR w vf gs c tag fend p) := by
  have e : ∀ P : Fn 3, (Fn.call₃ P (.var 0) (.var 1) (.snd (.var 2))).eval
      ![xC w vf gs, T, pair tag.toNat (pair (wordnum fend.encode) p)] =
      P.eval (bv w vf gs T fend p) := by
    intro P; simp [bv]
  have ht : (Fn.fst (.var 2) : Fn 3).eval
      ![xC w vf gs, T, pair tag.toNat (pair (wordnum fend.encode) p)] = tag.toNat := by simp
  simp only [dispP, eval_ifEq_nat, ht, e, b48P_nat, b49P_nat w vf gs T fend p hT,
    b53P_nat w vf gs T fend p hT, b50P_nat w vf gs T fend p hT hf, b51P_nat,
    b52P_nat w vf gs T fend p hT, dispR_eq]
  by_cases h48 : tag = 48
  · subst h48; rfl
  have h48' := toNat_ne h48
  by_cases h49 : tag = 49
  · subst h49; rfl
  have h49' := toNat_ne h49
  by_cases h53 : tag = 53
  · subst h53; rfl
  have h53' := toNat_ne h53
  by_cases h50 : tag = 50
  · subst h50; rfl
  have h50' := toNat_ne h50
  by_cases h51 : tag = 51
  · subst h51; rfl
  have h51' := toNat_ne h51
  simp only [show (48 : UInt8).toNat = 48 from rfl, show (49 : UInt8).toNat = 49 from rfl,
    show (53 : UInt8).toNat = 53 from rfl, show (50 : UInt8).toNat = 50 from rfl,
    show (51 : UInt8).toNat = 51 from rfl] at h48' h49' h53' h50' h51'
  simp [h48, h49, h53, h50, h51, h48', h49', h53', h50', h51']

/-- **A node through its end and padding.** -/
theorem certBody_eq (w : Bytes) (vf : Formula) (gs : List Formula) (pad : Bool)
    (c : ℕ → Option (ℕ × Formula)) (p : ℕ) :
    certBody w vf gs pad c p = (w[p]?).bind fun tag =>
      if tag < 48 ∨ 53 < tag then none else
      (hexField w (p + 1)).bind fun x => (readFormulaAll x.2).bind fun fend =>
        if fend.scope ≠ 0 then none else
        (padR w pad fend x.2 x.1).bind fun p2 => dispR w vf gs c tag fend p2 := by
  unfold certBody
  simp only [Option.bind_eq_bind]
  rcases w[p]? with _ | tag
  · rfl
  simp only [Option.bind_some]
  by_cases h1 : tag < 48 ∨ 53 < tag
  · simp [h1]
  simp only [h1, ↓reduceIte]
  rcases hexField w (p + 1) with _ | ⟨p1, raw⟩
  · rfl
  simp only [Option.bind_some]
  rcases readFormulaAll raw with _ | fend
  · rfl
  simp only [Option.bind_some]
  by_cases h2 : fend.scope = 0
  swap
  · simp [h2]
  simp only [h2, ne_eq, not_true_eq_false, ↓reduceIte]
  unfold padR
  by_cases hc : (pad && isConj fend) = true <;> simp [hc]

theorem stepC_nat (pad : Bool) (w : Bytes) (vf : Formula) (gs : List Formula) (T e : ℕ)
    {c : ℕ → Option (ℕ × Formula)} (hT : ∀ e, nthP.eval ![e, T] = optC (c e)) :
    (stepC pad).eval ![e, T, xC w vf gs] = optC (certBody w vf gs pad c e) := by
  rw [certBody_eq]
  have hW : sW.eval ![e, T, xC w vf gs] = wordnum w := by simp [sW, xC]
  by_cases he : e < w.length
  swap
  · simp [stepC, eval_ltP_nat, hW, wlen_wordnum, he, optC]
  have hw : w[e]? = some w[e] := List.getElem?_eq_getElem he
  have hTag : sTag.eval ![e, T, xC w vf gs] = w[e].toNat :=
    WireProg.byteAt_nat w he _ _ _ hW (by simp)
  rw [hw]
  simp only [Option.bind_some]
  by_cases hr : w[e] < 48 ∨ 53 < w[e]
  · have hr' : w[e].toNat < 48 ∨ 53 < w[e].toNat := by
      rcases hr with h | h
      · exact Or.inl (UInt8.lt_iff_toNat_lt.mp h)
      · exact Or.inr (UInt8.lt_iff_toNat_lt.mp h)
    rcases hr' with h | h <;>
      simp [stepC, eval_ltP_nat, hW, wlen_wordnum, he, hTag, h, hr, optC]
  have hr' : ¬ w[e].toNat < 48 ∧ ¬ 53 < w[e].toNat := by
    constructor
    · exact fun h => hr (Or.inl (UInt8.lt_iff_toNat_lt.mpr h))
    · exact fun h => hr (Or.inr (UInt8.lt_iff_toNat_lt.mpr h))
  simp only [stepC, Fn.eval_ite, eval_ltP_nat, Fn.eval_var, Fn.eval_len, hW, wlen_wordnum,
    Matrix.cons_val_zero, he, ↓reduceIte, hTag, eval_num_nat, Fn.eval_zero, hr'.1, hr'.2, hr]
  have hH : sH.eval ![e, T, xC w vf gs] = optNB (hexField w (e + 1)) := by
    simp only [sH, Fn.eval_call₂, hW, Fn.eval_add, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero]
    exact WireProg.hexFieldP_nat w (e + 1)
  rcases hh : hexField w (e + 1) with _ | ⟨p1, raw⟩
  · rw [hh] at hH
    simp [hH, optNB, optC]
  rw [hh] at hH
  simp only [Option.bind_some]
  have hR : sR.eval ![e, T, xC w vf gs] = optW Formula.encode (readFormulaAll raw) :=
    rfa_nat _ raw (by simp [hH, optNB])
  rcases hrf : readFormulaAll raw with _ | fend
  · rw [hrf] at hR
    simp [hH, hR, optNB, optW, optC]
  rw [hrf] at hR
  simp only [Option.bind_some]
  have hf : Abstract.fNoParam fend := (readFormulaAll_eq_some_iff.mp hrf).2
  have hsc : (closedP (.sub sR .one) : Fn 3).eval ![e, T, xC w vf gs] =
      if fend.scope ≤ 0 then 1 else 0 := by
    rw [closedP_nat _ hf (by simp [hR, optW])]
    by_cases h0 : fend.scope = 0
    · simp [h0]
    · simp [h0, show ¬ fend.scope ≤ 0 by omega]
  by_cases hs : fend.scope = 0
  swap
  · have hs' : ¬ fend.scope ≤ 0 := by omega
    simp [hH, hR, hsc, hs, hs', optNB, optW, optC]
  have hs' : fend.scope ≤ 0 := by omega
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
  have hP : (sPad pad).eval ![e, T, xC w vf gs] = optN (padR w pad fend raw p1) := by
    cases pad
    · simp [sPad, hH, optNB, padR, optN]
    · have := padP_nat w fend raw p1
      simp only [sPad, ↓reduceIte, Fn.eval_call₃, hW, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub,
        Fn.eval_one, Fn.eval_pr, Fn.eval_len, hH, hR, optNB, optW, fsub_nat, Nat.add_sub_cancel,
        pi₁_pair, pi₂_pair, wlen_wordnum]
      exact this
  rcases hpd : padR w pad fend raw p1 with _ | p2
  · rw [hpd] at hP
    simp [hH, hR, hsc, hs', hP, optNB, optW, optN, optC]
  rw [hpd] at hP
  simp only [Option.bind_some]
  have hd := dispP_nat w vf gs T hT w[e] fend p2 hf
  simp only [hH, hR, hsc, hs', hP, optNB, optW, optN, Nat.add_one_ne_zero, ↓reduceIte,
    Fn.eval_call₃, Fn.eval_var, Fn.eval_pr, hTag, Fn.eval_sub, Fn.eval_one, fsub_nat,
    Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact hd

/-- **The checker table.** -/
theorem tabC_nat (pad : Bool) (w : Bytes) (vf : Formula) (gs : List Formula) (f e : ℕ) :
    nthP.eval ![e, (tabC pad).eval ![f, xC w vf gs]] = optC (cert w vf gs pad f e) :=
  TableProg.table_spec (stepC pad) sizeC (xC w vf gs) w.length
    (by simp [sizeC, xC, wlen_wordnum]) (fun f e v => v = optC (cert w vf gs pad f e))
    (fun e v h => by simp [h, cert, optC])
    (fun f e v h he => by
      rw [h, cert_succ, certBody_eq, List.getElem?_eq_none he]
      rfl)
    (fun f T hT e v h _ => by
      rw [h, cert_succ]
      exact stepC_nat pad w vf gs T e (fun e => hT e _ rfl))
    f e _ rfl

/-- **The closed decoder as a program.** -/
theorem decodeCP_nat (pad : Bool) (w : Bytes) (vf : Formula) (gs : List Formula) :
    (decodeCP pad).eval ![xC w vf gs] = optW Formula.encode (decode w vf gs pad) := by
  have hl : (Fn.len (.fst (.var 0)) : Fn 1).eval ![xC w vf gs] = w.length := by
    simp [xC, wlen_wordnum]
  have hr : (Fn.call₂ nthP .zero (.call₂ (tabC pad) (.add (.len (.fst (.var 0))) .one) (.var 0)) :
      Fn 1).eval ![xC w vf gs] = optC (cert w vf gs pad (w.length + 1) 0) := by
    simp only [Fn.eval_call₂, Fn.eval_zero, Fn.eval_add, hl, Fn.eval_one, Fn.eval_var,
      Matrix.cons_val_zero]
    exact tabC_nat pad w vf gs (w.length + 1) 0
  unfold decode
  simp only [decodeCP, Fn.eval_ite, eval_ifEq₂_nat, Fn.eval_fst, Fn.eval_snd, Fn.eval_sub,
    Fn.eval_add, Fn.eval_one, Fn.eval_zero, hr, hl]
  rcases cert w vf gs pad (w.length + 1) 0 with _ | ⟨q, e⟩
  · simp [optC, optW]
  · by_cases hq : q = w.length <;> simp [optC, optW, hq]

/-- **The checker as a program**, for the registry `gs`. -/
theorem checkCP_nat (pad : Bool) (gs : List Formula) (u wc f : ℕ) :
    (checkCP pad (gsCode gs)).eval ![u, wc, f] = b2n (checkC pad gs u wc f) := by
  unfold checkC
  have hdu := WireProg.decodeP_nat u
  have hdw := WireProg.decodeP_nat wc
  have hdf := WireProg.decodeP_nat f
  rcases hu : decodeWord u with _ | vb
  · rw [hu] at hdu
    simp [checkCP, hdu, optB]
  rcases hw : decodeWord wc with _ | wb
  · rw [hw] at hdw
    rw [hu] at hdu
    simp [checkCP, hdu, hdw, optB]
  rcases hf : decodeWord f with _ | fb
  · rw [hf] at hdf
    rw [hu] at hdu
    rw [hw] at hdw
    simp [checkCP, hdu, hdw, hdf, optB]
  obtain rfl := wordnum_decodeWord hu
  obtain rfl := wordnum_decodeWord hw
  obtain rfl := wordnum_decodeWord hf
  simp only [decodeWord_wordnum] at hdu hdw hdf
  have hdu' : (Fn.call₁ decodeP (.var 0) : Fn 3).eval ![wordnum vb, wordnum wb, wordnum fb] =
      wordnum vb + 1 := by simp [hdu, optB]
  have hdw' : (Fn.call₁ decodeP (.var 1) : Fn 3).eval ![wordnum vb, wordnum wb, wordnum fb] =
      wordnum wb + 1 := by simp [hdw, optB]
  have hdf' : (Fn.call₁ decodeP (.var 2) : Fn 3).eval ![wordnum vb, wordnum wb, wordnum fb] =
      wordnum fb + 1 := by simp [hdf, optB]
  have hV : (rfa (.var 0) : Fn 3).eval ![wordnum vb, wordnum wb, wordnum fb] =
      optW Formula.encode (readFormulaAll vb) := rfa_nat _ vb (by simp)
  simp only [checkCP, Fn.eval_ite, hdu', hdw', hdf', Nat.add_one_ne_zero, ↓reduceIte,
    Fn.eval_zero, hV]
  rcases hr : readFormulaAll vb with _ | vf
  · simp [optW]
  have hsc : (Fn.call₂ fscopeLeP (.sub (rfa (.var 0)) .one) (.num 2) : Fn 3).eval
      ![wordnum vb, wordnum wb, wordnum fb] = if vf.scope ≤ 2 then 1 else 0 := by
    simp only [Fn.eval_call₂, Fn.eval_sub, Fn.eval_one, hV, hr, optW, fsub_nat,
      Nat.add_sub_cancel, eval_num_nat]
    exact SubstProg.fscopeLeP_nat vf 2
  by_cases hs : vf.scope ≤ 2
  swap
  · simp [hsc, hs, optW]
  have hD : (Fn.call₁ (decodeCP pad) (.pr (.var 1) (.pr (.sub (rfa (.var 0)) .one)
      (.num (gsCode gs)))) : Fn 3).eval ![wordnum vb, wordnum wb, wordnum fb] =
      optW Formula.encode (decode wb vf gs pad) := by
    simp only [Fn.eval_call₁, Fn.eval_pr, Fn.eval_var, Fn.eval_sub, Fn.eval_one, hV, hr, optW,
      fsub_nat, Nat.add_sub_cancel, eval_num_nat, Matrix.cons_val_one]
    exact decodeCP_nat pad wb vf gs
  simp only [hsc, hs, ↓reduceIte, optW, Nat.add_one_ne_zero, hD]
  rcases hdec : decode wb vf gs pad with _ | e
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, eval_ifEq₂_nat, Fn.eval_sub, Fn.eval_one, hD,
      hdec, optW, fsub_nat, Nat.add_sub_cancel, Fn.eval_var, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fn.eval_zero]
    by_cases he : e.encode = fb
    · simp [he]
    · have : wordnum e.encode ≠ wordnum fb := fun h => he (wordnum_injective h)
      simp [this, beq_false_of_ne he]

end Nat

end CertProg

end CDEBot.Arith
