import CDEBot.Arith.FiniteStack

/-! Primitive-recursive application on tuples of any fixed arity. -/

namespace CDEBot.Arith.TrialA.Fn

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Bounding.HierarchySymbol
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SubstProg (nthP nthM)

/-- Encode a finite list of program outputs as a stack. -/
def packP {k : ℕ} : List (Fn k) → Fn k
  | [] => .zero
  | p :: ps => .add (.pr p (packP ps)) .one

private def pushP {k : ℕ} (p q : Fn k) : Fn k := .add (.pr p q) .one

private def popP {k : ℕ} (p : Fn k) : Fn k := .snd (.sub p .one)

private def headP {k : ℕ} (p : Fn k) : Fn k := .fst (.sub p .one)

private def packedRecP (initial step : Fn 1) : Fn 2 :=
  .prec initial (.call₁ step (pushP (.var 0) (pushP (.var 1) (.var 2))))

/-- Apply a fixed program to a stack containing its arguments in slot order. -/
def packedP : {k : ℕ} → Fn k → Fn 1
  | _, .zero => .zero
  | _, .one => .one
  | _, .var i => .call₂ nthP (.num i.val) (.var 0)
  | _, .add f g => .add (packedP f) (packedP g)
  | _, .mul f g => .mul (packedP f) (packedP g)
  | _, .sub f g => .sub (packedP f) (packedP g)
  | _, .div f g => .div (packedP f) (packedP g)
  | _, .mod f g => .mod (packedP f) (packedP g)
  | _, .pow2 f => .pow2 (packedP f)
  | _, .log2 f => .log2 (packedP f)
  | _, .ite c f g => .ite (packedP c) (packedP f) (packedP g)
  | _, .call₁ p a => .call₁ (packedP p) (packP [packedP a])
  | _, .call₂ p a b => .call₁ (packedP p) (packP [packedP a, packedP b])
  | _, .call₃ p a b c => .call₁ (packedP p) (packP [packedP a, packedP b, packedP c])
  | _, .prec z s =>
    .call₂ (packedRecP (packedP z) (packedP s)) (headP (.var 0)) (popP (.var 0))
  | _, .pr f g => .pr (packedP f) (packedP g)
  | _, .fst f => .fst (packedP f)
  | _, .snd f => .snd (packedP f)
  | _, .cat f g => .cat (packedP f) (packedP g)
  | _, .len f => .len (packedP f)

section Model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] theorem eval_packP {k : ℕ} (ps : List (Fn k)) (ρ : Fin k → M) :
    (packP ps).eval ρ = stackM (ps.map (·.eval ρ)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [packP, eval_add, eval_pr, eval_one, List.map_cons, stackM_cons, ih]

/-- Fixing all slots except the first leaves a definable unary function. -/
theorem eval_head_definable {k : ℕ} (f : Fn (k + 1)) (ρ : Fin k → M) :
    𝚺ᴬ₁-Function₁ (fun x : M => f.eval (x :> ρ)) := by
  change 𝚺ᴬ₁.DefinableFunction (fun v : Fin 1 → M => f.eval (v 0 :> ρ))
  let args : Fin (k + 1) → (Fin 1 → M) → M := (fun v => v 0) :> fun i _ => ρ i
  have hArgs (i : Fin (k + 1)) : 𝚺ᴬ₁.DefinableFunction (args i) := by
    cases i using Fin.cases with
    | zero => exact DefinableFunction.nth _ 0
    | succ i => exact DefinableFunction.const (ρ i)
  have hf : 𝚺ᴬ₁.DefinableFunction (f.eval : (Fin (k + 1) → M) → M) :=
    (f.eval_defined (V := M)).to_definable
  refine DefinableFunction.of_eq _ (fun v => ?_) (DefinableFunction.substitution hf hArgs)
  apply congrArg f.eval
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem packedRecP_value {k : ℕ} (z : Fn k) (s : Fn (k + 2)) (a b : Fn 1)
    (hz : ∀ ρ : Fin k → M, a.eval ![stackM (List.ofFn ρ)] = z.eval ρ)
    (hs : ∀ ρ : Fin (k + 2) → M, b.eval ![stackM (List.ofFn ρ)] = s.eval ρ)
    (ρ : Fin k → M) (n : M) :
    (packedRecP a b).eval ![n, stackM (List.ofFn ρ)] = (prec z s).eval (n :> ρ) := by
  let args := stackM (List.ofFn ρ)
  let left (i : M) := (packedRecP a b).eval ![i, args]
  let right (i : M) := (prec z s).eval (i :> ρ)
  have hLeft : 𝚺ᴬ₁-Function₁ left := eval_head_definable (packedRecP a b) ![args]
  have hRight : 𝚺ᴬ₁-Function₁ right := eval_head_definable (prec z s) ρ
  have hStep (i v : M) : b.eval ![stackM (v :: i :: List.ofFn ρ)] = s.eval (v :> i :> ρ) := by
    simpa only [List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] using hs (v :> i :> ρ)
  have hZero : left 0 = z.eval ρ :=
    (eval_prec_zero a _ ![args]).trans (hz ρ)
  have hSucc (i : M) : left (i + 1) = s.eval (left i :> i :> ρ) := by
    change (prec a _).eval ((i + 1) :> ![args]) = _
    rw [eval_prec_succ]
    simpa only [eval_call₁, pushP, eval_add, eval_pr, eval_one, eval_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      stackM_cons, left, packedRecP, args]
      using hStep i (left i)
  change left n = right n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => exact hZero.trans (eval_prec_zero z s ρ).symm
  case succ i ih =>
    rw [hSucc, ih]
    exact (eval_prec_succ z s ρ i).symm

/-- Packing the inputs preserves a program's value at arbitrary model assignments. -/
theorem eval_packedP {k : ℕ} (p : Fn k) (ρ : Fin k → M) :
    (packedP p).eval ![stackM (List.ofFn ρ)] = p.eval ρ := by
  induction p with
  | zero => rfl
  | one => rfl
  | var i =>
    simp only [packedP, eval_call₂, eval_num, eval_var, Matrix.cons_val_zero]
    change nthM (i.val : M) (stackM (List.ofFn ρ)) = ρ i
    rw [nthM_stackM, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
    rfl
  | add f g ihf ihg | mul f g ihf ihg | sub f g ihf ihg | div f g ihf ihg
  | mod f g ihf ihg | pr f g ihf ihg | cat f g ihf ihg =>
    simp only [packedP, eval_add, eval_mul, eval_sub, eval_div, eval_mod, eval_pr, eval_cat, ihf, ihg]
  | pow2 f ih | log2 f ih | fst f ih | snd f ih | len f ih =>
    simp only [packedP, eval_pow2, eval_log2, eval_fst, eval_snd, eval_len, ih]
  | ite c f g ihc ihf ihg => simp only [packedP, eval_ite, ihc, ihf, ihg]
  | call₁ p a ihp iha =>
    simpa only [packedP, eval_call₁, eval_packP, List.map_cons, List.map_nil, iha, List.ofFn_succ,
      List.ofFn_zero, Matrix.cons_val_zero] using ihp ![a.eval ρ]
  | call₂ p a b ihp iha ihb =>
    simpa only [packedP, eval_call₂, eval_call₁, eval_packP, List.map_cons, List.map_nil,
      iha, ihb, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      using ihp ![a.eval ρ, b.eval ρ]
  | call₃ p a b c ihp iha ihb ihc =>
    simpa only [packedP, eval_call₃, eval_call₁, eval_packP, List.map_cons, List.map_nil,
      iha, ihb, ihc, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      using ihp ![a.eval ρ, b.eval ρ, c.eval ρ]
  | @prec k z s ihz ihs =>
    let n := ρ 0
    let tail (i : Fin k) := ρ i.succ
    have hρ : (n :> tail) = ρ := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [← hρ]
    simp only [packedP, List.ofFn_succ, stackM_cons, Matrix.cons_val_zero, Matrix.cons_val_succ,
      eval_call₂, headP, popP, eval_fst, eval_snd, eval_sub, eval_var, eval_one,
      add_tsub_cancel_right, pi₁_pair, pi₂_pair]
    exact packedRecP_value z s (packedP z) (packedP s) ihz ihs tail n

end Model

/-- Call a program whose argument programs have a common input arity. -/
def applyP {n k : ℕ} (p : Fn n) (args : Fin n → Fn k) : Fn k :=
  .call₁ (packedP p) (packP (List.ofFn args))

theorem eval_applyP {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {n k : ℕ} (p : Fn n) (args : Fin n → Fn k) (ρ : Fin k → M) :
    (applyP p args).eval ρ = p.eval (fun i => (args i).eval ρ) := by
  rw [applyP, eval_call₁, eval_packP, List.map_ofFn]
  exact eval_packedP p _

end CDEBot.Arith.TrialA.Fn
