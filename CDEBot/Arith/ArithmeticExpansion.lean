import CDEBot.Arith.PackedProgram

/-! Arithmetic primitives expressed using simpler operations and primitive recursion. -/

namespace CDEBot.Arith.ArithmeticExpansion

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)

def predecessor : Fn 1 := .prec .zero (.var 1)

theorem eval_predecessor {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    predecessor.eval ![x] = x - 1 := by
  rcases zero_or_succ x with rfl | ⟨n, rfl⟩
  · change (Fn.prec .zero (.var 1)).eval (0 :> (![] : Fin 0 → M)) = 0 - 1
    rw [Fn.eval_prec_zero, Fn.eval_zero, zero_tsub]
  · change (Fn.prec .zero (.var 1)).eval ((n + 1) :> (![] : Fin 0 → M)) = n + 1 - 1
    rw [Fn.eval_prec_succ, Fn.eval_var, Matrix.cons_val_one, add_tsub_cancel_right]
    rfl

def subtract : Fn 2 := .prec (.var 0) (.call₁ predecessor (.var 0))

theorem eval_subtract {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    subtract.eval ![y, x] = x - y := by
  let value (n : M) := subtract.eval ![n, x]
  have : 𝚺ᴬ₁-Function₁ value := Fn.eval_head_definable subtract ![x]
  change value y = x - y
  induction y using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    change (Fn.prec (.var 0) (.call₁ predecessor (.var 0))).eval (0 :> ![x]) = x - 0
    rw [Fn.eval_prec_zero, Fn.eval_var, Matrix.cons_val_zero, tsub_zero]
  case succ n ih =>
    have he : value (n + 1) = predecessor.eval ![value n] := by
      change (Fn.prec (.var 0) (.call₁ predecessor (.var 0))).eval ((n + 1) :> ![x]) = _
      rw [Fn.eval_prec_succ, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_zero]
      rfl
    rw [he, eval_predecessor, ih, tsub_tsub]

def powerTwo : Fn 1 := .prec .one (.add (.var 0) (.var 0))

theorem eval_powerTwo {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    powerTwo.eval ![x] = Exp.exp x := by
  let value (n : M) := powerTwo.eval ![n]
  have : 𝚺ᴬ₁-Function₁ value := (Fn.defined₁ powerTwo fun _ => rfl).to_definable
  change value x = Exp.exp x
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    change (Fn.prec .one (.add (.var 0) (.var 0))).eval (0 :> (![] : Fin 0 → M)) = Exp.exp 0
    rw [Fn.eval_prec_zero, Fn.eval_one, exp_zero]
  case succ n ih =>
    have he : value (n + 1) = value n + value n := by
      change (Fn.prec .one (.add (.var 0) (.var 0))).eval ((n + 1) :> (![] : Fin 0 → M)) = _
      rw [Fn.eval_prec_succ, Fn.eval_add, Fn.eval_var, Matrix.cons_val_zero]
      rfl
    rw [he, ih, exp_succ]
    ring

def pairKernel : Fn 2 :=
  let x : Fn 2 := .var 0
  let y : Fn 2 := .var 1
  .ite (.sub y x) (.add (.mul y y) x) (.add (.add (.mul x x) x) y)

theorem eval_pairKernel {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    pairKernel.eval ![x, y] = pair x y := by
  simp only [pairKernel, Fn.eval_ite, Fn.eval_sub, Fn.eval_add, Fn.eval_mul, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, pair]
  by_cases h : x < y
  · exact by simp [h, (tsub_pos_of_lt h).ne']
  · exact by simp [h, tsub_eq_zero_of_le (le_of_not_gt h)]

def squareRootStep : Fn 2 :=
  let guess := (Fn.var 0 : Fn 2).add .one
  InstProg.ifEq₂ ((Fn.var 1 : Fn 2).add .one) (guess.mul guess) guess (.var 0)

/-- The integer square root advances exactly when the counter reaches the next square. -/
def squareRoot : Fn 1 := .prec .zero squareRootStep

theorem eval_squareRoot {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    squareRoot.eval ![x] = √x := by
  let value (n : M) := squareRoot.eval ![n]
  have hValue : 𝚺ᴬ₁-Function₁ value := Fn.eval_head_definable squareRoot ![]
  change value x = √x
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    change (Fn.prec .zero squareRootStep).eval (0 :> (![] : Fin 0 → M)) = √(0 : M)
    rw [Fn.eval_prec_zero, Fn.eval_zero, sqrt_zero]
  case succ n ih =>
    have he : value (n + 1) =
        if n + 1 = (value n + 1) * (value n + 1) then value n + 1 else value n := by
      change (Fn.prec .zero squareRootStep).eval ((n + 1) :> (![] : Fin 0 → M)) = _
      rw [Fn.eval_prec_succ]
      simp only [squareRootStep, InstProg.eval_ifEq₂, Fn.eval_add, Fn.eval_mul, Fn.eval_var,
        Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, value, squareRoot]
      first | rfl | split <;> split <;> simp_all
    rw [he, ih]
    have hBound : n + 1 ≤ (√n + 1) * (√n + 1) := lt_iff_succ_le.mp (sqrt_spec_lt n)
    rcases lt_or_eq_of_le hBound with hLt | hEq
    · rw [if_neg hLt.ne]
      exact eq_sqrt _ _ ⟨(sqrt_spec_le n).trans le_self_add, hLt⟩
    · rw [if_pos hEq]
      exact eq_sqrt _ _ ⟨hEq.ge, hEq.trans_lt (mul_self_lt_mul_self zero_le (lt_add_one _))⟩

def unpairKernel (left : Bool) : Fn 1 :=
  let root := squareRoot
  let offset := (Fn.var 0).sub (root.mul root)
  .ite (root.sub offset) (if left then offset else root)
    (if left then root else offset.sub root)

theorem eval_unpairKernel {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (left : Bool) (x : M) :
    (unpairKernel left).eval ![x] = if left then π₁ x else π₂ x := by
  cases left <;>
    simp only [unpairKernel, Bool.false_eq_true, if_false, if_true, Fn.eval_ite, Fn.eval_sub,
      Fn.eval_mul, Fn.eval_var, Matrix.cons_val_zero, eval_squareRoot, pi₁, pi₂, unpair] <;>
    by_cases h : x - √x * √x < √x
  all_goals first
    | simp [h, tsub_eq_zero_iff_le, not_le.mpr h]
    | simp [h, tsub_eq_zero_of_le (le_of_not_gt h)]

def divisionStep : Fn 3 :=
  let prev : Fn 3 := .var 0
  let divisor : Fn 3 := .var 2
  let remainder := prev.snd.add .one
  InstProg.ifEq₂ remainder divisor (.pr (prev.fst.add .one) .zero) (.pr prev.fst remainder)

def divisionState : Fn 2 := .prec (.pr .zero .zero) divisionStep

theorem divisionState_step {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (n y : M) :
    let prev := divisionState.eval ![n, y]
    let q := π₁ prev
    let r := π₂ prev
    divisionState.eval ![n + 1, y] = if r + 1 = y then pair (q + 1) 0 else pair q (r + 1) := by
  let prev := divisionState.eval ![n, y]
  let q := π₁ prev
  let r := π₂ prev
  change (Fn.prec (.pr .zero .zero) divisionStep).eval ((n + 1) :> ![y]) =
    if r + 1 = y then pair (q + 1) 0 else pair q (r + 1)
  rw [Fn.eval_prec_succ]
  simp only [divisionStep, InstProg.eval_ifEq₂, Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ← show (Fn.prec (.pr .zero .zero) divisionStep).eval
      (n :> ![y]) = prev from rfl, ← show π₁ prev = q from rfl, ← show π₂ prev = r from rfl]

theorem divisionState_invariant {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {y : M} (hy : 0 < y) (n : M) :
    let state := divisionState.eval ![n, y]
    y * π₁ state + π₂ state = n ∧ π₂ state < y := by
  let state (i : M) := divisionState.eval ![i, y]
  have : 𝚺ᴬ₁-Function₁ state := Fn.eval_head_definable divisionState ![y]
  change y * π₁ (state n) + π₂ (state n) = n ∧ π₂ (state n) < y
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    have hZero : state 0 = pair 0 0 := by
      change (Fn.prec (.pr .zero .zero) divisionStep).eval (0 :> ![y]) = _
      rw [Fn.eval_prec_zero, Fn.eval_pr, Fn.eval_zero]
    simp [hZero, hy]
  case succ i ih =>
    let q := π₁ (state i)
    let r := π₂ (state i)
    have hNext : state (i + 1) = if r + 1 = y then pair (q + 1) 0 else pair q (r + 1) :=
      divisionState_step i y
    have hr : r + 1 ≤ y := lt_iff_succ_le.mp ih.2
    rcases lt_or_eq_of_le hr with hLt | hEq
    · rw [hNext, if_neg hLt.ne, pi₁_pair, pi₂_pair]
      exact ⟨by rw [← add_assoc, ih.1], hLt⟩
    · rw [hNext, if_pos hEq, pi₁_pair, pi₂_pair]
      refine ⟨?_, hy⟩
      rw [add_zero, mul_add, mul_one]
      calc
        y * q + y = y * q + r + 1 := by rw [add_assoc, hEq]
        _ = i + 1 := congrArg (· + (1 : M)) ih.1

theorem divisionState_values {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (x y : M) (hy : 0 < y) :
    π₁ (divisionState.eval ![x, y]) = x / y ∧ π₂ (divisionState.eval ![x, y]) = x % y := by
  let q := π₁ (divisionState.eval ![x, y])
  let r := π₂ (divisionState.eval ![x, y])
  obtain ⟨hEq, hLt⟩ := divisionState_invariant hy x
  change y * q + r = x at hEq
  change r < y at hLt
  have hQ : x / y = q := by
    apply div_eq_of
    · rw [← hEq]
      exact le_self_add
    · rw [← hEq, mul_add, mul_one]
      exact add_lt_add_right hLt _
  have hR : y * q + x % y = y * q + r := calc
    y * q + x % y = y * (x / y) + x % y := by rw [hQ]
    _ = x := div_add_mod x y
    _ = y * q + r := hEq.symm
  exact ⟨hQ.symm, (add_left_cancel hR).symm⟩

def quotient : Fn 2 := .ite (.var 1) divisionState.fst .zero

def remainder : Fn 2 := .ite (.var 1) divisionState.snd (.var 0)

theorem eval_quotient {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    quotient.eval ![x, y] = x / y := by
  simp only [quotient, Fn.eval_ite, Fn.eval_var, Fn.eval_zero, Fn.eval_fst, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  by_cases h : y = 0
  · simp [h]
  · simpa only [h, ↓reduceIte] using (divisionState_values x y (pos_iff_ne_zero.mpr h)).1

theorem eval_remainder {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    remainder.eval ![x, y] = x % y := by
  simp only [remainder, Fn.eval_ite, Fn.eval_var, Fn.eval_snd, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h : y = 0
  · simp [h]
  · simpa only [h, ↓reduceIte] using (divisionState_values x y (pos_iff_ne_zero.mpr h)).2

def binaryLogStep : Fn 2 :=
  let guess : Fn 2 := .var 0
  let counter : Fn 2 := .var 1
  let next := guess.add .one
  InstProg.ifEq₂ (counter.add .one) next.pow2 next guess

def binaryLog : Fn 1 := .prec .zero binaryLogStep

theorem eval_binaryLog {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    binaryLog.eval ![x] = log x := by
  let value (n : M) := binaryLog.eval ![n]
  have : 𝚺ᴬ₁-Function₁ value := Fn.eval_head_definable binaryLog ![]
  change value x = log x
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    change (Fn.prec .zero binaryLogStep).eval (0 :> (![] : Fin 0 → M)) = log 0
    rw [Fn.eval_prec_zero, Fn.eval_zero, log_zero]
  case succ n ih =>
    have he : value (n + 1) = if n + 1 = Exp.exp (value n + 1) then value n + 1 else value n := by
      change (Fn.prec .zero binaryLogStep).eval ((n + 1) :> (![] : Fin 0 → M)) = _
      rw [Fn.eval_prec_succ]
      simp only [binaryLogStep, InstProg.eval_ifEq₂, Fn.eval_add, Fn.eval_pow2, Fn.eval_var,
        Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, value, binaryLog]
      first | rfl | split <;> split <;> simp_all
    rw [he, ih]
    by_cases hz : n = 0
    · subst n
      simp [exp_one, show (1 : M) ≠ 2 by norm_num]
    · have hPos := pos_iff_ne_zero.mpr hz
      have hUpper : n + 1 ≤ Exp.exp (log n + 1) := by
        rw [exp_succ]
        exact lt_iff_succ_le.mp (lt_two_mul_exponential_log hPos)
      rcases lt_or_eq_of_le hUpper with hLt | hEq
      · rw [if_neg hLt.ne]
        exact (log_eq_of_pos (lt_of_lt_of_le one_pos le_add_self)
          (exponential_exp (log n)) ((exp_log_le_self hPos).trans le_self_add)
          (by simpa only [exp_succ] using hLt)).symm
      · rw [if_pos hEq, hEq, log_exponential]

def wordFlag : Fn 1 :=
  let x : Fn 1 := .var 0
  .ite x (.ite (.mod x.log2 (.num 8)) .zero .one) .zero

theorem word_iff_log {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    TrialC.IsWord x ↔ x ≠ 0 ∧ log x % 8 = 0 := by
  constructor
  · rintro ⟨len, _, lo, hi⟩
    exact ⟨ne_of_gt (lt_of_lt_of_le (TrialC.pow256_pos len) lo), by
      rw [TrialC.log_of_word lo hi, mod_mul_self_right]⟩
  · rintro ⟨hx, hRem⟩
    let len := log x / 8
    have hLog : TrialC.pow256 len = Exp.exp (log x) := by
      unfold TrialC.pow256
      congr 1
      simpa only [len, hRem, add_zero] using div_add_mod (log x) (8 : M)
    have hPos := pos_iff_ne_zero.mpr hx
    apply TrialC.isWord_of (L := len)
    · rw [hLog]
      exact exp_log_le_self hPos
    · rw [hLog]
      exact lt_two_mul_exponential_log hPos

open Classical in
theorem eval_wordFlag {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    wordFlag.eval ![x] = if TrialC.IsWord x then 1 else 0 := by
  rw [word_iff_log]
  simp only [wordFlag, Fn.eval_ite, Fn.eval_var, Fn.eval_one, Fn.eval_zero, Fn.eval_mod,
    Fn.eval_log2, Fn.eval_num, Matrix.cons_val_zero, Nat.cast_ofNat]
  by_cases hx : x = 0 <;> by_cases hLog : log x % 8 = 0 <;> simp [hx, hLog]

def wordLength : Fn 1 :=
  .ite wordFlag (.div (.log2 (.var 0)) (.num 8)) .zero

theorem eval_wordLength {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) :
    wordLength.eval ![x] = TrialC.wlen x := by
  simp only [wordLength, Fn.eval_ite, Fn.eval_div, Fn.eval_log2, Fn.eval_var, Fn.eval_num,
    Fn.eval_zero, Matrix.cons_val_zero, Nat.cast_ofNat, eval_wordFlag, TrialC.wlen]
  by_cases hx : TrialC.IsWord x <;> simp [hx]

def concatenate : Fn 2 :=
  let a : Fn 2 := .var 0
  let b : Fn 2 := .var 1
  let valid : Fn 2 := (Fn.call₁ wordFlag a).mul (.call₁ wordFlag b)
  let shift : Fn 2 := (Fn.mul (.num 8) (.call₁ wordLength b)).pow2
  .ite valid (.add (.mul (.sub a .one) shift) b) .zero

theorem eval_concatenate {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    concatenate.eval ![x, y] = TrialC.wcat x y := by
  simp only [concatenate, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₁, Fn.eval_pow2, Fn.eval_len,
    Fn.eval_var, Fn.eval_num, Fn.eval_zero, Fn.eval_one, Fn.eval_add, Fn.eval_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, eval_wordFlag, eval_wordLength,
    TrialC.wcat, TrialC.pow256]
  by_cases hx : TrialC.IsWord x <;> by_cases hy : TrialC.IsWord y <;> simp [hx, hy]

end CDEBot.Arith.ArithmeticExpansion
