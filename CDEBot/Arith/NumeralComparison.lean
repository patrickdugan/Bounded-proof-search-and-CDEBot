import CDEBot.Arith.CertificateTransform
import CDEBot.Arith.ValueProg

/-! Closed comparison certificates for arbitrary model numerals. -/

namespace CDEBot.Arith.CertProg

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC InstProg WireProg
open TrProg (gsCode)

/-- Print a comparison certificate for the numerals supplied in slots zero and one. -/
def numeralLtP : Fn 2 :=
  let x := Fn.call₁ numcodeP (.var 0)
  let y := Fn.call₁ numcodeP (.var 1)
  let field := Fn.cat (wordC b!"1") (.cat x y)
  .cat (wordC b!"3")
    (.cat (.call₁ HexProg.xfieldP field) (.cat (.call₁ HexProg.xfieldP x) (.call₁ HexProg.xfieldP y)))

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem numcodeM_injective : Function.Injective (numcodeM : V → V) := by
  intro x y h
  calc x = ValueProg.tevalM (numcodeM x) := (ValueProg.numcodeM_value x).teval.symm
    _ = ValueProg.tevalM (numcodeM y) := congrArg ValueProg.tevalM h
    _ = y := (ValueProg.numcodeM_value y).teval

theorem numerM_numcodeM (n : V) : numerM (numcodeM n) = n + 1 := by
  have hn := numerM_numcodeM_ne_zero n
  have hValue : numerM (numcodeM n) - 1 = n := numcodeM_injective (numerM_spec hn)
  have hPos : 1 ≤ numerM (numcodeM n) := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hn)
  calc numerM (numcodeM n) = numerM (numcodeM n) - 1 + 1 := (tsub_add_cancel_of_le hPos).symm
    _ = n + 1 := congrArg (· + 1) hValue

private theorem numeralLt_end (x y : V) : at₂M (.lt (.var 0) (.var 1)) x y =
    wcat (wordnum b!"1" : V) (wcat (numcodeM x) (numcodeM y)) := rfl

theorem eval_numeralLtP (x y : V) : numeralLtP.eval ![x, y] =
    cmpWordM (at₂M (.lt (.var 0) (.var 1)) x y) (numcodeM x) (numcodeM y) := by
  rw [numeralLt_end, cmpWordM]
  simp only [numeralLtP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_var, eval_wordC,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- At every pair `x < y` in a model, the checker accepts the literal comparison certificate. -/
theorem numeralLtP_accept {vf : Formula} {gs : List Formula} (hv : vf.noParam = true)
    (hvs : vf.scope ≤ 2) {x y : V} (h : x < y) :
    (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), numeralLtP.eval ![x, y],
      at₂M (.lt (.var 0) (.var 1)) x y] = 1 := by
  let F := Formula.lt (.var 0) (.var 1)
  have hF := isWord_at₂M F x y
  have hAccept : acceptM (at₂M F x y) ≠ 0 := by
    rw [acceptM_at₂M (F := F) rfl]
    exact _root_.one_ne_zero
  have hOrder : numerM (numcodeM x) - 1 < numerM (numcodeM y) - 1 := by
    simpa only [numerM_numcodeM, add_tsub_cancel_right] using h
  rw [eval_numeralLtP]
  apply accept_of_entry hv hvs (cmpWordM_word _ _ _).1 hF
  simpa only [zero_add] using entry_cmp_code hF (isWord_numcodeM x) (isWord_numcodeM y) hAccept
    (instM_at₂M_zero (F := F) rfl (by decide) x y) (numerM_numcodeM_ne_zero x)
    (numerM_numcodeM_ne_zero y) hOrder (numeralLt_end x y) (hasAt_self _)

end Model

end CDEBot.Arith.CertProg
