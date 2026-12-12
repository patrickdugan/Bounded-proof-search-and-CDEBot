import CDEBot.Arith.ArithmeticExpansion
import CDEBot.Arith.RegisterCompiler

/-! Compile all primitives of the installed arithmetic programs to the guest instruction set. -/

namespace CDEBot.Arith.RegisterProg.Compiled

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open ArithmeticExpansion

variable {k : ℕ}

private def call₁ {p : Fn 1} {a : Fn k} (fp : Compiled p) (fa : Compiled a) :
    Compiled (.call₁ p a) :=
  (apply (args := ![a]) fp (fun i => Fin.cases fa (fun j => j.elim0) i)).convert (by
    intro M _ _ ρ
    rw [Fn.eval_applyP, Fn.eval_call₁]
    apply congrArg p.eval
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i)

private def call₂ {p : Fn 2} {a b : Fn k} (fp : Compiled p) (fa : Compiled a) (fb : Compiled b) :
    Compiled (.call₂ p a b) :=
  (apply (args := ![a, b]) fp (fun i => Fin.cases fa (fun j => Fin.cases fb (fun t => t.elim0) j) i)).convert (by
    intro M _ _ ρ
    rw [Fn.eval_applyP, Fn.eval_call₂]
    apply congrArg p.eval
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun t => t.elim0) j) i)

private def call₃ {p : Fn 3} {a b c : Fn k} (fp : Compiled p) (fa : Compiled a) (fb : Compiled b)
    (fc : Compiled c) : Compiled (.call₃ p a b c) :=
  (apply (args := ![a, b, c]) fp
    (fun i => Fin.cases fa (fun j => Fin.cases fb (fun t => Fin.cases fc (fun u => u.elim0) t) j) i)
    ).convert (by
      intro M _ _ ρ
      rw [Fn.eval_applyP, Fn.eval_call₃]
      apply congrArg p.eval
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun t => Fin.cases rfl (fun u => u.elim0) t) j) i)

private def succFn : Fn 1 := .add (.var 0) .one

private def successor : Compiled succFn where
  block inputs out next := .seq (.copy (inputs 0) out next) (.inc out)
  valid h := ⟨Block.copy_valid (h.separate 0) (h.input 0).ne, trivial⟩
  silent := by
    intro inputs out next h j hj hd hi
    simp only [Block.writes, List.mem_append, List.mem_singleton, not_or]
    exact ⟨Block.not_writes_copy (hi 0) hd hj.ne, hd⟩
  result := by
    intro M _ _ inputs out next h mem j hj
    simp only [Block.result_seq, Block.read_inc, Block.read_copy (h.separate 0) (h.input 0).ne
      h.output.ne _ _ hj.ne, succFn, Fn.eval_add, Fn.eval_var, Fn.eval_one]
    by_cases he : j = out <;> simp [he]

private def addLoop : Fn 2 := .prec (.var 0) (.call₁ succFn (.var 0))

private def addLoopCode : Compiled addLoop := recursion (projection 0) (call₁ successor (projection 0))

private theorem eval_addLoop {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    addLoop.eval ![x, y] = x + y := by
  let value (n : M) := addLoop.eval ![n, y]
  have : 𝚺ᴬ₁-Function₁ value := Fn.eval_head_definable addLoop ![y]
  change value x = x + y
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    change (Fn.prec (.var 0) (.call₁ succFn (.var 0))).eval (0 :> ![y]) = 0 + y
    rw [Fn.eval_prec_zero, Fn.eval_var, Matrix.cons_val_zero, zero_add]
  case succ n ih =>
    have h : value (n + 1) = value n + 1 := by
      change (Fn.prec (.var 0) (.call₁ succFn (.var 0))).eval ((n + 1) :> ![y]) = _
      simp only [Fn.eval_prec_succ, Fn.eval_call₁, Fn.eval_add, Fn.eval_var, Fn.eval_one, succFn,
        Matrix.cons_val_zero, value, addLoop] <;> rfl
    rw [h, ih, add_right_comm]

private def add {a b : Fn k} (ca : Compiled a) (cb : Compiled b) : Compiled (.add a b) :=
  (call₂ addLoopCode ca cb).convert (by intro M _ _ ρ; rw [Fn.eval_call₂, eval_addLoop, Fn.eval_add])

private def mulLoop : Fn 2 := .prec .zero (.add (.var 0) (.var 2))

private def mulLoopCode : Compiled mulLoop := recursion zero (add (projection 0) (projection 2))

private theorem eval_mulLoop {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    mulLoop.eval ![x, y] = x * y := by
  let value (n : M) := mulLoop.eval ![n, y]
  have : 𝚺ᴬ₁-Function₁ value := Fn.eval_head_definable mulLoop ![y]
  change value x = x * y
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    change (Fn.prec .zero (.add (.var 0) (.var 2))).eval (0 :> ![y]) = 0 * y
    rw [Fn.eval_prec_zero, Fn.eval_zero, zero_mul]
  case succ n ih =>
    have h : value (n + 1) = value n + y := by
      change (Fn.prec .zero (.add (.var 0) (.var 2))).eval ((n + 1) :> ![y]) = _
      simp only [Fn.eval_prec_succ, Fn.eval_add, Fn.eval_var, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, value, mulLoop] <;> rfl
    rw [h, ih, add_mul, one_mul]

private def mul {a b : Fn k} (ca : Compiled a) (cb : Compiled b) : Compiled (.mul a b) :=
  (call₂ mulLoopCode ca cb).convert (by intro M _ _ ρ; rw [Fn.eval_call₂, eval_mulLoop, Fn.eval_mul])

private def predecessorCode : Compiled predecessor := recursion zero (projection 1)

private def subtractCode : Compiled subtract := recursion (projection 0) (call₁ predecessorCode (projection 0))

private def sub {a b : Fn k} (ca : Compiled a) (cb : Compiled b) : Compiled (.sub a b) :=
  (call₂ subtractCode cb ca).convert (by intro M _ _ ρ; rw [Fn.eval_call₂, eval_subtract, Fn.eval_sub])

private def powerCode : Compiled powerTwo := recursion one (add (projection 0) (projection 0))

private def power {a : Fn k} (ca : Compiled a) : Compiled a.pow2 :=
  (call₁ powerCode ca).convert (by intro M _ _ ρ; rw [Fn.eval_call₁, eval_powerTwo, Fn.eval_pow2])

private def pairCode : Compiled pairKernel :=
  let x := projection (0 : Fin 2)
  let y := projection (1 : Fin 2)
  branch (sub y x) (add (mul y y) x) (add (add (mul x x) x) y)

private def pairOf {a b : Fn k} (ca : Compiled a) (cb : Compiled b) : Compiled (.pr a b) :=
  (call₂ pairCode ca cb).convert (by intro M _ _ ρ; rw [Fn.eval_call₂, eval_pairKernel, Fn.eval_pr])

private def ifEq₂ {a b p q : Fn k} (ca : Compiled a) (cb : Compiled b) (cp : Compiled p) (cq : Compiled q) :
    Compiled (InstProg.ifEq₂ a b p q) := branch (add (sub ca cb) (sub cb ca)) cq cp

private def rootCode : Compiled squareRoot :=
  let guess := add (projection (0 : Fin 2)) one
  recursion zero (ifEq₂ (add (projection 1) one) (mul guess guess) guess (projection 0))

private def unpairCode (left : Bool) : Compiled (unpairKernel left) := by
  let offset := sub (projection (0 : Fin 1)) (mul rootCode rootCode)
  cases left
  · exact branch (sub rootCode offset) rootCode (sub offset rootCode)
  · exact branch (sub rootCode offset) offset rootCode

private def first {a : Fn k} (ca : Compiled a) : Compiled a.fst :=
  (call₁ (unpairCode true) ca).convert (by
    intro M _ _ ρ; simp only [Fn.eval_call₁, eval_unpairKernel, if_true, Fn.eval_fst])

private def second {a : Fn k} (ca : Compiled a) : Compiled a.snd :=
  (call₁ (unpairCode false) ca).convert (by
    intro M _ _ ρ; simp only [Fn.eval_call₁, eval_unpairKernel, Bool.false_eq_true, if_false, Fn.eval_snd])

private def divisionStateCode : Compiled divisionState :=
  let prev := projection (0 : Fin 3)
  let r := add (second prev) one
  let nextQ := add (first prev) one
  recursion (pairOf zero zero) (ifEq₂ r (projection 2) (pairOf nextQ zero) (pairOf (first prev) r))

private def quotCode : Compiled quotient := branch (projection 1) (first divisionStateCode) zero
private def remCode : Compiled remainder := branch (projection 1) (second divisionStateCode) (projection 0)

private def quot {a b : Fn k} (ca : Compiled a) (cb : Compiled b) : Compiled (.div a b) :=
  (call₂ quotCode ca cb).convert (by intro M _ _ ρ; rw [Fn.eval_call₂, eval_quotient, Fn.eval_div])

private def rem {a b : Fn k} (ca : Compiled a) (cb : Compiled b) : Compiled (.mod a b) :=
  (call₂ remCode ca cb).convert (by intro M _ _ ρ; rw [Fn.eval_call₂, eval_remainder, Fn.eval_mod])

private def logCode : Compiled binaryLog :=
  let p := projection (0 : Fin 2)
  let next := add p one
  recursion zero (ifEq₂ (add (projection 1) one) (power next) next p)

private def logarithm {a : Fn k} (ca : Compiled a) : Compiled a.log2 :=
  (call₁ logCode ca).convert (by intro M _ _ ρ; rw [Fn.eval_call₁, eval_binaryLog, Fn.eval_log2])

private def numeral {k : ℕ} (x : ℕ) : Compiled (Fn.num x : Fn k) :=
  match x with
  | 0 => zero
  | n + 1 => add (numeral n) one

private def wordCode : Compiled wordFlag :=
  let x := projection (0 : Fin 1)
  branch x (branch (rem (logarithm x) (numeral 8)) zero one) zero

private def lengthCode : Compiled wordLength :=
  branch wordCode (quot (logarithm (projection 0)) (numeral 8)) zero

private def length {a : Fn k} (ca : Compiled a) : Compiled a.len :=
  (call₁ lengthCode ca).convert (by intro M _ _ ρ; rw [Fn.eval_call₁, eval_wordLength, Fn.eval_len])

private def concatenateCode : Compiled concatenate :=
  let a := projection (0 : Fin 2)
  let b := projection (1 : Fin 2)
  let valid := mul (call₁ wordCode a) (call₁ wordCode b)
  let shift := power (mul (numeral 8) (call₁ lengthCode b))
  branch valid (add (mul (sub a one) shift) b) zero

private def cat {a b : Fn k} (ca : Compiled a) (cb : Compiled b) : Compiled (.cat a b) :=
  (call₂ concatenateCode ca cb).convert (by intro M _ _ ρ; rw [Fn.eval_call₂, eval_concatenate, Fn.eval_cat])

/-- Compile the exact arithmetic program, with no oracle instructions. -/
def compile : {k : ℕ} → (f : Fn k) → Compiled f
  | _, .zero => zero
  | _, .one => one
  | _, .var i => projection i
  | _, .add a b => add (compile a) (compile b)
  | _, .mul a b => mul (compile a) (compile b)
  | _, .sub a b => sub (compile a) (compile b)
  | _, .div a b => quot (compile a) (compile b)
  | _, .mod a b => rem (compile a) (compile b)
  | _, .pow2 a => power (compile a)
  | _, .log2 a => logarithm (compile a)
  | _, .ite c a b => branch (compile c) (compile a) (compile b)
  | _, .call₁ p a => call₁ (compile p) (compile a)
  | _, .call₂ p a b => call₂ (compile p) (compile a) (compile b)
  | _, .call₃ p a b c => call₃ (compile p) (compile a) (compile b) (compile c)
  | _, .prec z s => recursion (compile z) (compile s)
  | _, .pr a b => pairOf (compile a) (compile b)
  | _, .fst a => first (compile a)
  | _, .snd a => second (compile a)
  | _, .cat a b => cat (compile a) (compile b)
  | _, .len a => length (compile a)

end CDEBot.Arith.RegisterProg.Compiled
