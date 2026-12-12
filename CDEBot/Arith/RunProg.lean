import CDEBot.Arith.StepProg
import CDEBot.Arith.RunTrace
import CDEBot.Arith.WordModel

/-!
# Iteration and the count-based trace check (M21c)

A trace check supplies the count, reads the action in a halted configuration, and verifies the
fixed menu bounds. The iteration equations hold at arbitrary counts in models of arithmetic.
-/

namespace CDEBot.Arith.RunProg

open CDEBot.Bytes CDEBot.Surface CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open StepProg (Mode configCode stepP stepP_nat runData)
open InstProg (ifEq₂ ltP wordTestP eval_ifEq₂_nat eval_ltP_nat eval_num_nat)
open ElabProg (frameCode checkData)
open MenuProg (wordsCode)

/-- Iterate a transition (inputs count, run data, starting configuration). -/
noncomputable def iterP (mode : Mode) : Fn 3 :=
  .prec (.var 1) (.call₂ (stepP mode) (.var 2) (.var 0))

private theorem iterP_nat (mode : Mode) (m : List Bytes) (x : Frame) (vf r : Formula)
    (gs : List Formula) (hr : r.noParam = true) (n : ℕ) (c : Config) :
    (iterP mode).eval ![n, runData m x vf gs r, configCode c] =
      configCode ((step (mode.install vf gs r) m x)^[n] c) := by
  induction n with
  | zero => simp [iterP]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa only [iterP, Fn.eval_prec_succ, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      (show (stepP mode).eval ![runData m x vf gs r,
        (iterP mode).eval ![n, runData m x vf gs r, configCode c]] = _ by
        rw [ih, stepP_nat mode m x vf r gs hr])

/-- The initial configuration for any run. -/
def initC {k : ℕ} : Fn k := .pr .zero .zero

/-- Check a step-count witness (inputs run data, count, action). -/
noncomputable def trCP (mode : Mode) : Fn 3 :=
  let ctx : Fn 3 := .var 0
  let n : Fn 3 := .var 1
  let a : Fn 3 := .var 2
  let x := ctx.snd.snd
  let m := ctx.fst.fst
  let endC := Fn.call₃ (iterP mode) n ctx initC
  .ite (.call₁ wordTestP x.fst) (.ite (.call₁ wordTestP x.snd)
    (.ite a (.ite (ltP (.call₁ TextProg.lenLP m) a) .zero
      (ifEq₂ endC (.pr (.num 5) a) .one .zero)) .zero) .zero) .zero

private theorem eq_halt_code (c : Config) (a : ℕ) :
    configCode c = configCode (.halt a) ↔ c = .halt a := by
  cases c <;> simp [configCode, pair_ext_iff]

/-- On encoded frames, the count check succeeds exactly at an in-range halt. -/
theorem trCP_nat (mode : Mode) (m : List Bytes) (x : Frame) (vf r : Formula)
    (gs : List Formula) (hr : r.noParam = true) (n a : ℕ) :
    (trCP mode).eval ![runData m x vf gs r, n, a] = 1 ↔
      1 ≤ a ∧ a ≤ m.length ∧ (step (mode.install vf gs r) m x)^[n] .init = .halt a := by
  have ht (w : Bytes) : wordTestP.eval ![wordnum w] ≠ 0 := by
    rw [Ne, InstProg.wordTestP_nat, decodeWord_wordnum]
    simp
  have hm : TextProg.lenLP.eval ![wordsCode m] = m.length := by
    simp [wordsCode, TextProg.lenLP_nat]
  simp only [trCP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Fn.eval_zero, Fn.eval_one, Fn.eval_pr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, initC, eval_num_nat, eval_ifEq₂_nat,
    eval_ltP_nat, runData, frameCode, pi₁_pair, pi₂_pair, ht, hm, ↓reduceIte]
  have hi := iterP_nat mode m x vf r gs hr n .init
  simp only [runData, frameCode, configCode] at hi
  rw [hi, ← show configCode (.halt a) = pair 5 a from rfl]
  simp only [eq_halt_code]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hlt : m.length < a
    · simp [ha, hlt, Nat.not_le_of_lt hlt]
    · simp [ha, hlt, Nat.one_le_iff_ne_zero, Nat.le_of_not_gt hlt]

noncomputable def rawRunData (vf : Formula) (gs : List Formula) (m : List Bytes)
    (r s t : ℕ) : ℕ := pair (pair (wordsCode m) (checkData vf gs)) (pair r (pair s t))

/-- The check on arbitrary numeric input codes rejects invalid frame words. -/
theorem trCP_codes_nat (mode : Mode) (m : List Bytes) (vf r : Formula)
    (gs : List Formula) (hr : r.noParam = true) (s t n a : ℕ) :
    (trCP mode).eval ![rawRunData vf gs m (wordnum r.encode) s t, n, a] = 1 ↔
      ∃ sb tb, decodeWord s = some sb ∧ decodeWord t = some tb ∧
        1 ≤ a ∧ a ≤ m.length ∧
          (step (mode.install vf gs r) m (sb, tb))^[n] .init = .halt a := by
  rcases hs : decodeWord s with _ | sb
  · have hz := (InstProg.wordTestP_nat s).mpr hs
    simp [trCP, rawRunData, hz]
  rcases ht : decodeWord t with _ | tb
  · have hz := (InstProg.wordTestP_nat t).mpr ht
    simp [trCP, rawRunData, hz]
  have hs' := wordnum_decodeWord hs
  have ht' := wordnum_decodeWord ht
  rw [← hs', ← ht']
  change (trCP mode).eval ![runData m (sb, tb) vf gs r, n, a] = 1 ↔ _
  rw [trCP_nat mode m (sb, tb) vf r gs hr]
  simp

/-! ## Iteration in models of arithmetic -/

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def stepM (mode : Mode) (ctx c : V) : V := (stepP mode).eval ![ctx, c]
noncomputable def iterM (mode : Mode) (n ctx c : V) : V := (iterP mode).eval ![n, ctx, c]

instance iterM_defined (mode : Mode) :
    𝚺ᴬ₁-Function₃ (iterM mode : V → V → V → V) via (iterP mode).graph :=
  Fn.defined₃ _ fun _ _ _ => rfl

instance iterM_definable (mode : Mode) :
    𝚺ᴬ₁-Function₃ (iterM mode : V → V → V → V) := (iterM_defined mode).to_definable

@[simp] theorem iterM_zero (mode : Mode) (ctx c : V) : iterM mode 0 ctx c = c := by
  simp [iterM, iterP]

theorem iterM_succ (mode : Mode) (n ctx c : V) :
    iterM mode (n + 1) ctx c = stepM mode ctx (iterM mode n ctx c) := by
  simp [iterM, iterP, stepM]

/-- The halt tag is absorbing even at nonstandard action identifiers. -/
theorem stepM_halt (mode : Mode) (ctx a : V) : stepM mode ctx (pair 5 a) = pair 5 a := by
  simp [stepM, stepP, InstProg.eval_ifEq]

/-- The sink is absorbing in every model. -/
theorem stepM_sink (mode : Mode) (ctx : V) : stepM mode ctx (pair 6 0) = pair 6 0 := by
  simp [stepM, stepP, InstProg.eval_ifEq]

/-- Composing step counts adds them. -/
theorem iterM_add (mode : Mode) (ctx c i j : V) :
    iterM mode (i + j) ctx c = iterM mode j ctx (iterM mode i ctx c) := by
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih => rw [← add_assoc, iterM_succ, iterM_succ, ih]

/-- A halt stays fixed for every model count. -/
theorem iterM_halt (mode : Mode) (ctx a n : V) :
    iterM mode n ctx (pair 5 a) = pair 5 a := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => rw [iterM_succ, ih, stepM_halt]

end Model

end CDEBot.Arith.RunProg
