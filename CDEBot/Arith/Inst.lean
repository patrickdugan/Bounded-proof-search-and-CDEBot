import CDEBot.Arith.MachineComplete
import CDEBot.Arith.Ground
import CDEBot.Arith.Trial.Compiler

/-!
# The programs of `inst` and `d` (M18)

The reading machine of `Arith/Machine.lean` written as programs of the compiler of
`Arith/Trial/Compiler.lean` (decision 2), with their values in ℕ.

* The machine state is packed with Foundation's pairing (`encS`); `stepP` is one step.
* `scanP (p, a)` is the state after the first `p` bytes of the word coded by `a`.
* `pieceP (x, b, c)` is the code of the piece a step emits, with `c` for the substituted term, and
  `outP (p, a, c)` concatenates the first `p` pieces.
* `numcodeP k` is the code of the numeral `k̄`, by Horner's rule on the bits of `k`.
* `instP (a, k)` is `inst(a, k)` and `dP a` is `d(a)`.

In ℕ each program computes the machine (`stepP_nat`, `scanP_nat`, `litFlagP_nat`, `litCodeP_nat`,
`acceptP_nat`, `varCodeP_nat`). The internal equations and the value of `instP` in ℕ are in
`Arith/InstModel.lean`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

namespace InstProg

/-! ## Combinators -/

section Combinators

variable {k : ℕ}

/-- `256`. -/
def c256 : Fn k := .mul (.num 16) (.num 16)

/-- The code of a fixed word. -/
def wordC (w : Bytes) : Fn k :=
  w.foldl (fun acc c => .add (.mul c256 acc) (.num c.toNat)) .one

/-- `if f = n then g else h`. -/
def ifEq (f : Fn k) (n : ℕ) (g h : Fn k) : Fn k :=
  .ite (.add (.sub f (.num n)) (.sub (.num n) f)) h g

/-- `if f = f' then g else h`. -/
def ifEq₂ (f f' g h : Fn k) : Fn k := .ite (.add (.sub f f') (.sub f' f)) h g

/-- `1` if `f < g`, else `0`. -/
def ltP (f g : Fn k) : Fn k := .ite (.sub g f) .one .zero

/-- The component `i` of a tuple `⟪x₀, ⟪x₁, …⟫⟫`. -/
def proj : ℕ → Fn k → Fn k
  | 0, x => .fst x
  | i + 1, x => proj i (.snd x)

/-- The bit `j` of `n`. -/
def bitP (n j : Fn k) : Fn k := .mod (.div n (.pow2 j)) (.num 2)

/-- `256^j`. -/
def pow256P (j : Fn k) : Fn k := .pow2 (.mul (.num 8) j)

end Combinators

/-! ## The packed state -/

/-- `0` for `false`, `1` for `true`. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem b2n_true : b2n true = 1 := rfl
@[simp] theorem b2n_false : b2n false = 0 := rfl

/-- A stack of numbers: `0` for the empty stack, `⟪n, S⟫ + 1` for `n` on top of `S`. -/
noncomputable def encL : List ℕ → ℕ
  | [] => 0
  | n :: S => pair n (encL S) + 1

/-- A machine state as a number. -/
noncomputable def encS (s : Machine.St) : ℕ :=
  pair (b2n s.err) (pair s.tc (pair s.td (pair (encL s.fs) (pair (b2n s.iv) (pair s.va
    (pair s.vl (pair s.vf 0)))))))

/-! ## One step

The inputs of a step are the state `x` (slot `0`) and the byte `b` (slot `1`). -/

section Step

/-- The components of the state. -/
def eS : Fn 2 := proj 0 (.var 0)
def tcS : Fn 2 := proj 1 (.var 0)
def tdS : Fn 2 := proj 2 (.var 0)
def fsS : Fn 2 := proj 3 (.var 0)
def ivS : Fn 2 := proj 4 (.var 0)
def vaS : Fn 2 := proj 5 (.var 0)
def vlS : Fn 2 := proj 6 (.var 0)
def vfS : Fn 2 := proj 7 (.var 0)

/-- The byte. -/
def bS : Fn 2 := .var 1

/-- A state from its components. -/
def mk (e tc td fs iv va vl vf : Fn 2) : Fn 2 :=
  .pr e (.pr tc (.pr td (.pr fs (.pr iv (.pr va (.pr vl (.pr vf .zero)))))))

/-- Reject. -/
def failS : Fn 2 := mk .one tcS tdS fsS ivS vaS vlS vfS

/-- `Machine.tArity` of a byte. -/
def tArityP {k : ℕ} (b : Fn k) : Fn k :=
  ifEq b 49 .zero (ifEq b 50 .one (ifEq b 54 .one (ifEq b 55 .one (ifEq b 57 .one
    (ifEq b 98 .one (ifEq b 51 (.num 2) (ifEq b 52 (.num 2) (ifEq b 53 (.num 2)
      (ifEq b 56 (.num 2) (ifEq b 97 (.num 2) (ifEq b 99 (.num 4) (.num 5))))))))))))

/-- A digit of a variable field. -/
def digitS : Fn 2 :=
  mk eS tcS tdS fsS ivS (.add (.mul (.num 2) vaS) (.sub bS (.num 48))) (.add vlS .one)
    (.ite vlS vfS (.sub bS (.num 48)))

/-- A step inside a variable field. -/
def ivStep : Fn 2 :=
  ifEq bS 46 (.ite vlS (mk eS tcS tdS fsS .zero .zero .zero .zero) failS)
    (ifEq bS 48 (.ite vlS (.ite vfS digitS failS) digitS)
      (ifEq bS 49 (.ite vlS (.ite vfS digitS failS) digitS) failS))

/-- A step with pending terms. -/
def tcStep : Fn 2 :=
  ifEq bS 48 (mk eS (.sub tcS .one) tdS fsS .one .zero .zero .zero)
    (ifEq (tArityP bS) 5 failS (mk eS (.add (.sub tcS .one) (tArityP bS)) tdS fsS ivS vaS vlS vfS))

/-- The top and the rest of the formula stack. -/
def topS : Fn 2 := .fst (.sub fsS .one)
def restS : Fn 2 := .snd (.sub fsS .one)

/-- Push on a stack. -/
def consP (n S : Fn 2) : Fn 2 := .add (.pr n S) .one

/-- A step at a formula tag. -/
def fsStep : Fn 2 :=
  let atom := mk eS (.num 2) topS restS ivS vaS vlS vfS
  let bin := mk eS tcS tdS (consP topS (consP topS restS)) ivS vaS vlS vfS
  let quant := mk eS tcS tdS (consP (.add topS .one) restS) ivS vaS vlS vfS
  .ite fsS
    (ifEq bS 48 atom (ifEq bS 49 atom (ifEq bS 50 (mk eS tcS tdS restS ivS vaS vlS vfS)
      (ifEq bS 51 bin (ifEq bS 52 bin (ifEq bS 53 bin (ifEq bS 54 quant
        (ifEq bS 55 quant failS))))))))
    failS

/-- **One step** of the machine. -/
def stepP : Fn 2 := .ite eS (.var 0) (.ite ivS ivStep (.ite tcS tcStep fsStep))

end Step

/-! ## The run of the machine on a word -/

section Programs

/-- The byte at position `p` of the word coded by `a` (inputs `a`, `p`). -/
def byteP : Fn 2 := .mod (.div (.var 0) (pow256P (.sub (.sub (.len (.var 0)) .one) (.var 1)))) c256

/-- The initial state. -/
def initS : Fn 1 :=
  .pr .zero (.pr .zero (.pr .zero (.pr (.add (.pr .zero .zero) .one) (.pr .zero (.pr .zero
    (.pr .zero (.pr .zero .zero)))))))

/-- **The state after the first `p` bytes** of the word coded by `a` (inputs `p`, `a`). -/
def scanP : Fn 2 :=
  .prec initS (.call₂ stepP (.var 0) (.call₂ byteP (.var 2) (.var 1)))

/-- The bits of `i` from bit `0` up to bit `j`, as digits `0`, `1` in base `256`
(inputs `j`, `i`). -/
def binDigits : Fn 2 :=
  .prec .zero (.add (.var 0) (.mul (.add (.num 48) (bitP (.var 2) (.var 1))) (pow256P (.var 1))))

/-- The number of binary digits of `i`, at least one. -/
def binLen {k : ℕ} (i : Fn k) : Fn k := .ite i (.add (.log2 i) .one) .one

/-- The code of the binary field of `i`. -/
def binCodeP : Fn 1 :=
  .add (pow256P (binLen (.var 0))) (.call₂ binDigits (binLen (.var 0)) (.var 0))

/-- The code of the encoding of the variable `i`. -/
def varCodeP : Fn 1 := .cat (.cat (wordC [48]) (.call₁ binCodeP (.var 0))) (wordC [46])

/-- `0` exactly when the step emits the substituted term. -/
def litFlagP : Fn 2 :=
  .ite eS .one (.ite ivS (ifEq bS 46 (.ite vlS (ifEq₂ vaS tdS .zero .one) .one) .one) .one)

/-- The code of the one-byte word `[b]`. -/
def byteC : Fn 2 := .add c256 bS

/-- The code of the fixed word a step emits (`litOf`). -/
def litCodeP : Fn 2 :=
  .ite eS .one
    (.ite ivS
      (ifEq bS 46 (.ite vlS (.call₁ varCodeP (.sub vaS (ltP tdS vaS))) .one) .one)
      (.ite tcS
        (ifEq bS 48 .one (ifEq (tArityP bS) 5 .one byteC))
        (.ite fsS (.ite (.sub bS (.num 47)) (.ite (.sub (.num 56) bS) byteC .one) .one) .one)))

/-- **The code of the piece** a step emits from state `x` on byte `b`, with `c` for the
substituted term (inputs `x`, `b`, `c`). -/
def pieceP : Fn 3 :=
  .ite (.call₂ litFlagP (.var 0) (.var 1)) (.call₂ litCodeP (.var 0) (.var 1)) (.var 2)

/-- **The output after the first `p` bytes** of the word coded by `a`, with `c` for the
substituted term (inputs `p`, `a`, `c`). -/
def outP : Fn 3 :=
  .prec .one (.cat (.var 0)
    (.call₃ pieceP (.call₂ scanP (.var 1) (.var 2)) (.call₂ byteP (.var 2) (.var 1)) (.var 3)))

/-- `1` on an accepting state, else `0`. -/
def acceptP : Fn 1 :=
  .ite (proj 0 (.var 0)) .zero (.ite (proj 4 (.var 0)) .zero (.ite (proj 1 (.var 0)) .zero
    (.ite (proj 3 (.var 0)) .zero .one)))

/-- Not `0` exactly on a word code. -/
def wordTestP : Fn 1 := .cat (.var 0) .one

/-- The length of a word code. -/
def lenP : Fn 1 := .len (.var 0)

/-- Not `0` exactly when the machine accepts the word coded by `a`. -/
def acceptAtP : Fn 1 := .call₁ acceptP (.call₂ scanP (.call₁ lenP (.var 0)) (.var 0))

/-- The number of binary digits of `n`, `0` for `n = 0` (Foundation's `‖n‖`). -/
def lenB {k : ℕ} (n : Fn k) : Fn k := .ite n (.add (.log2 n) .one) .zero

/-- The code of the digit term of a bit: `0` or `S0`. -/
def digP {k : ℕ} (b : Fn k) : Fn k := .ite b (wordC [50, 49]) (wordC [49])

/-- Horner's rule on the top `s` bits of `n` (inputs `s`, `n`). -/
def numG : Fn 2 :=
  .prec (wordC [49]) (.cat (.cat (wordC [51, 52, 50, 50, 49]) (.var 0))
    (digP (bitP (.var 2) (.sub (.sub (lenB (.var 2)) .one) (.var 1)))))

/-- **The code of the numeral `k̄`.** -/
def numcodeP : Fn 1 := .call₂ numG (lenB (.var 0)) (.var 0)

/-- **`inst(a, k)`**: the code of `φ(k̄)` for the formula `φ` coded by `a`, else `0`
(inputs `a`, `k`). -/
def instP : Fn 2 :=
  .ite (.call₁ wordTestP (.var 0))
    (.ite (.call₁ acceptAtP (.var 0))
      (.call₃ outP (.call₁ lenP (.var 0)) (.var 0) (.call₁ numcodeP (.var 1))) .zero) .zero

/-- **`d(a) = inst(a, a)`.** -/
def dP : Fn 1 := .call₂ instP (.var 0) (.var 0)

end Programs

/-! ## Values in ℕ -/

section Nat

open TrialC

variable {k : ℕ}

@[simp] theorem eval_num_nat (n : ℕ) (v : Fin k → ℕ) : (Fn.num n : Fn k).eval v = n := by
  rw [Fn.eval_num]; exact fcast_nat n

@[simp] theorem eval_c256_nat (v : Fin k → ℕ) : (c256 : Fn k).eval v = 256 := by
  simp [c256]

theorem eval_ifEq_nat (f : Fn k) (n : ℕ) (g h : Fn k) (v : Fin k → ℕ) :
    (ifEq f n g h).eval v = if f.eval v = n then g.eval v else h.eval v := by
  simp only [ifEq, Fn.eval_ite, Fn.eval_add, Fn.eval_sub, eval_num_nat, fsub_nat]
  by_cases hf : f.eval v = n
  · simp [hf]
  · have : ¬ (f.eval v - n + (n - f.eval v) = 0) := by omega
    simp only [hf, this, ↓reduceIte]

theorem eval_ifEq₂_nat (f f' g h : Fn k) (v : Fin k → ℕ) :
    (ifEq₂ f f' g h).eval v = if f.eval v = f'.eval v then g.eval v else h.eval v := by
  simp only [ifEq₂, Fn.eval_ite, Fn.eval_add, Fn.eval_sub, fsub_nat]
  by_cases hf : f.eval v = f'.eval v
  · simp [hf]
  · have : ¬ (f.eval v - f'.eval v + (f'.eval v - f.eval v) = 0) := by omega
    simp only [hf, this, ↓reduceIte]

theorem eval_ltP_nat (f g : Fn k) (v : Fin k → ℕ) :
    (ltP f g).eval v = if f.eval v < g.eval v then 1 else 0 := by
  simp only [ltP, Fn.eval_ite, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, fsub_nat]
  by_cases h : f.eval v < g.eval v
  · have : ¬ (g.eval v - f.eval v = 0) := by omega
    simp [h, this]
  · have : g.eval v - f.eval v = 0 := by omega
    simp [h, this]

theorem eval_wordC_nat (w : Bytes) (v : Fin k → ℕ) : (wordC w : Fn k).eval v = wordnum w := by
  have key : ∀ (w : Bytes) (acc : Fn k), (w.foldl (fun acc c => Fn.add (.mul c256 acc)
      (.num c.toNat)) acc).eval v = w.foldl (fun n c => 256 * n + c.toNat) (acc.eval v) := by
    intro w
    induction w with
    | nil => intro acc; rfl
    | cons c w ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      simp
  rw [wordC, key]
  rfl

theorem tArity_le (x : ℕ) : Machine.tArity x ≤ 5 := by
  unfold Machine.tArity; split_ifs <;> omega

theorem eval_tArityP_nat (f : Fn k) (v : Fin k → ℕ) :
    (tArityP f).eval v = Machine.tArity (f.eval v) := by
  simp only [tArityP, eval_ifEq_nat, Fn.eval_zero, Fn.eval_one, eval_num_nat]
  generalize f.eval v = x
  unfold Machine.tArity
  by_cases h49 : x = 49; · simp [h49]
  by_cases h50 : x = 50; · simp [h50]
  by_cases h54 : x = 54; · simp [h54]
  by_cases h55 : x = 55; · simp [h55]
  by_cases h57 : x = 57; · simp [h57]
  by_cases h98 : x = 98; · simp [h98]
  by_cases h51 : x = 51; · simp [h51]
  by_cases h52 : x = 52; · simp [h52]
  by_cases h53 : x = 53; · simp [h53]
  by_cases h56 : x = 56; · simp [h56]
  by_cases h97 : x = 97; · simp [h97]
  by_cases h99 : x = 99; · simp [h99]
  simp [*]

/-- The components of a packed state. -/
theorem eval_comps (s : Machine.St) (b : ℕ) :
    eS.eval ![encS s, b] = b2n s.err ∧ tcS.eval ![encS s, b] = s.tc ∧
      tdS.eval ![encS s, b] = s.td ∧ fsS.eval ![encS s, b] = encL s.fs ∧
      ivS.eval ![encS s, b] = b2n s.iv ∧ vaS.eval ![encS s, b] = s.va ∧
      vlS.eval ![encS s, b] = s.vl ∧ vfS.eval ![encS s, b] = s.vf ∧ bS.eval ![encS s, b] = b := by
  simp [eS, tcS, tdS, fsS, ivS, vaS, vlS, vfS, bS, proj, encS]

theorem eval_mk (v : Fin 2 → ℕ) (e tc td fs iv va vl vf : Fn 2) :
    (mk e tc td fs iv va vl vf).eval v = pair (e.eval v) (pair (tc.eval v) (pair (td.eval v)
      (pair (fs.eval v) (pair (iv.eval v) (pair (va.eval v) (pair (vl.eval v)
        (pair (vf.eval v) 0))))))) := by
  simp [mk]

theorem eval_failS (s : Machine.St) (b : ℕ) : failS.eval ![encS s, b] = encS s.fail := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, -⟩ := eval_comps s b
  rw [failS, eval_mk, Fn.eval_one, h1, h2, h3, h4, h5, h6, h7]
  simp [encS, Machine.St.fail]

set_option maxHeartbeats 2000000 in
-- The step program has eight components with nested case splits on the byte; elaborating
-- their evaluation at once needs more than the default budget.
/-- **One step in ℕ.** -/
theorem stepP_nat (s : Machine.St) (b : UInt8) :
    stepP.eval ![encS s, b.toNat] = encS (Machine.step s b).1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := eval_comps s b.toNat
  have hf := eval_failS s b.toNat
  rcases s with ⟨err, tc, td, fs, iv, va, vl, vf⟩
  simp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 hf
  generalize hx : encS ⟨err, tc, td, fs, iv, va, vl, vf⟩ = x at h0 h1 h2 h3 h4 h5 h6 h7 h8 hf ⊢
  cases err
  swap
  · simp only [stepP, Fn.eval_ite, h0, b2n_true, ↓reduceIte, Nat.one_ne_zero, Fn.eval_var,
      Matrix.cons_val_zero, Machine.step]
    exact hx.symm
  cases iv
  · by_cases htc : tc = 0
    · subst htc
      rcases fs with _ | ⟨n, S⟩
      · simp only [stepP, fsStep, Fn.eval_ite, h0, h4, h1, h3, encL, b2n_false,
          Bool.false_eq_true, ↓reduceIte, hf, Machine.step, lt_self_iff_false]
      · have hfs : encL (n :: S) ≠ 0 := by simp [encL]
        have htop : topS.eval ![x, b.toNat] = n := by simp [topS, h3, encL]
        have hrest : restS.eval ![x, b.toNat] = encL S := by simp [restS, h3, encL]
        simp only [stepP, fsStep, Fn.eval_ite, h0, h4, h1, h3, b2n_false,
          ↓reduceIte, hfs, eval_ifEq_nat, h8, Machine.step, lt_self_iff_false]
        split_ifs <;>
          simp only [eval_mk, consP, Fn.eval_add, Fn.eval_pr, Fn.eval_one, eval_num_nat, h0, h1,
            h2, h4, h5, h6, h7, htop, hrest, hf] <;>
          simp_all [encS, encL]
    · have htc' : 0 < tc := Nat.pos_of_ne_zero htc
      have ha := tArity_le b.toNat
      simp only [stepP, tcStep, Fn.eval_ite, h0, h4, h1, b2n_false, ↓reduceIte,
        htc, eval_ifEq_nat, h8, eval_tArityP_nat, Machine.step, htc']
      split_ifs <;>
        simp only [eval_mk, Fn.eval_add, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, fsub_nat,
          eval_tArityP_nat, h0, h1, h2, h3, h4, h5, h6, h7, h8, hf] <;>
        simp_all [encS]
      omega
  · simp only [stepP, ivStep, Fn.eval_ite, h0, h4, b2n_false, b2n_true, ↓reduceIte,
      eval_ifEq_nat, h8, Machine.step, Nat.one_ne_zero]
    split_ifs <;>
      simp only [eval_mk, digitS, Fn.eval_add, Fn.eval_sub, Fn.eval_mul, Fn.eval_one,
        Fn.eval_zero, Fn.eval_ite, eval_num_nat, fsub_nat, h0, h1, h2, h3, h4, h5, h6, h7, h8,
        hf] <;>
      simp_all [encS]

/-! ### More combinators -/

theorem eval_pow256P_nat (j : Fn k) (v : Fin k → ℕ) : (pow256P j).eval v = 256 ^ j.eval v := by
  simp [pow256P, exp_nat, pow_mul]

theorem eval_bitP_nat (n j : Fn k) (v : Fin k → ℕ) :
    (bitP n j).eval v = n.eval v / 2 ^ j.eval v % 2 := by
  simp [bitP, exp_nat]

theorem catCode_wordnum (u v : Bytes) : catCode (wordnum u) (wordnum v) = wordnum (u ++ v) := by
  simp [catCode]

theorem encL_eq_zero (l : List ℕ) : encL l = 0 ↔ l = [] := by
  cases l <;> simp [encL]

/-! ### Bytes and the scan -/

theorem wordnum_div_mod (w : Bytes) {p : ℕ} (hp : p < w.length) :
    wordnum w / 256 ^ (w.length - 1 - p) % 256 = w[p].toNat := by
  have hlen : (w.drop (p + 1)).length = w.length - 1 - p := by simp; omega
  obtain ⟨hb1, hb2⟩ := wordnum_bounds (w.drop (p + 1))
  rw [hlen] at hb1 hb2
  have hA := one_le_wordnum (w.take (p + 1))
  have e : wordnum w = wordnum (w.take (p + 1)) * 256 ^ (w.length - 1 - p) +
      (wordnum (w.drop (p + 1)) - 256 ^ (w.length - 1 - p)) := by
    conv_lhs => rw [← List.take_append_drop (p + 1) w, wordnum_append, hlen]
    generalize wordnum (w.take (p + 1)) = A at hA ⊢
    generalize 256 ^ (w.length - 1 - p) = P at hb1 hb2 ⊢
    generalize wordnum (w.drop (p + 1)) = W at hb1 hb2 ⊢
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, one_mul, Nat.add_assoc, Nat.add_sub_cancel' hb1]
  have hP : 0 < 256 ^ (w.length - 1 - p) := by positivity
  rw [e, Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega), Nat.add_zero,
    List.take_succ_eq_append_getElem hp, wordnum_append_singleton]
  have := (w[p]).toNat_lt
  omega

theorem byteP_nat (w : Bytes) {p : ℕ} (hp : p < w.length) :
    byteP.eval ![wordnum w, p] = w[p].toNat := by
  simp only [byteP, Fn.eval_mod, Fn.eval_div, eval_pow256P_nat, Fn.eval_sub, Fn.eval_len,
    Fn.eval_var, Fn.eval_one, eval_c256_nat, Matrix.cons_val_zero, Matrix.cons_val_one,
    wlen_wordnum, fsub_nat, fdiv_nat, fmod_nat]
  exact wordnum_div_mod w hp

/-- **The scan in ℕ.** -/
theorem scanP_nat (w : Bytes) : ∀ p ≤ w.length,
    scanP.eval ![p, wordnum w] = encS (Machine.runS Machine.init (w.take p))
  | 0, _ => by
    simp [scanP, initS, encS, encL, Machine.init]
  | p + 1, hp => by
    have h1 : scanP.eval ![p + 1, wordnum w] =
        stepP.eval ![scanP.eval ![p, wordnum w], byteP.eval ![wordnum w, p]] := by
      simp [scanP]
    rw [h1, scanP_nat w p (by omega), byteP_nat w (by omega), stepP_nat,
      List.take_succ_eq_append_getElem (by omega), Machine.runS_append]
    rfl

/-! ### The pieces -/

/-- The fixed word a step emits; the substituted term is emitted when `step_snd` says so. -/
def litOf (s : Machine.St) (b : UInt8) : Bytes :=
  if s.err then []
  else if s.iv then
    (if b.toNat = 46 ∧ s.vl ≠ 0 then (Term.var (if s.td < s.va then s.va - 1 else s.va)).encode
      else [])
  else if 0 < s.tc then (if b.toNat ≠ 48 ∧ Machine.tArity b.toNat < 5 then [b] else [])
  else if s.fs ≠ [] ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 55 then [b] else []

/-- **The piece of a step.** -/
theorem step_snd (s : Machine.St) (b : UInt8) :
    (Machine.step s b).2 = if s.err = false ∧ s.iv = true ∧ b.toNat = 46 ∧ s.vl ≠ 0 ∧
      s.va = s.td then none else some (litOf s b) := by
  rcases s with ⟨err, tc, td, fs, iv, va, vl, vf⟩
  cases err
  · cases iv
    · by_cases htc : 0 < tc
      · have ha := tArity_le b.toNat
        simp only [Machine.step, litOf, htc, Bool.false_eq_true, ↓reduceIte, false_and, and_false]
        split_ifs <;> simp_all
      · rcases fs with _ | ⟨n, S⟩
        · simp [Machine.step, litOf, htc]
        · simp only [Machine.step, litOf, htc, Bool.false_eq_true, ↓reduceIte, false_and,
            and_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          split_ifs <;> simp_all <;> omega
    · simp only [Machine.step, litOf, Machine.varPiece, Bool.false_eq_true, ↓reduceIte, true_and]
      split_ifs <;> simp_all <;> omega
  · simp [Machine.step, litOf]

theorem litFlagP_nat (s : Machine.St) (b : UInt8) :
    litFlagP.eval ![encS s, b.toNat] = 0 ↔
      (s.err = false ∧ s.iv = true ∧ b.toNat = 46 ∧ s.vl ≠ 0 ∧ s.va = s.td) := by
  obtain ⟨h0, -, h2, -, h4, h5, h6, -, h8⟩ := eval_comps s b.toNat
  simp only [litFlagP, Fn.eval_ite, eval_ifEq_nat, eval_ifEq₂_nat, Fn.eval_one, Fn.eval_zero, h0,
    h2, h4, h5, h6, h8]
  rcases s with ⟨err, tc, td, fs, iv, va, vl, vf⟩
  cases err <;> cases iv
  all_goals simp
  split_ifs
  all_goals simp_all

theorem binDigits_zero (i : ℕ) : binDigits.eval ![0, i] = 0 := by
  simp [binDigits]

theorem binDigits_succ (j i : ℕ) :
    binDigits.eval ![j + 1, i] = binDigits.eval ![j, i] + (48 + i / 2 ^ j % 2) * 256 ^ j := by
  simp [binDigits, eval_bitP_nat, eval_pow256P_nat]

theorem binDigits_shift (i : ℕ) : ∀ j,
    binDigits.eval ![j + 1, i] = 48 + i % 2 + 256 * binDigits.eval ![j, i / 2]
  | 0 => by simp [binDigits_succ, binDigits_zero]
  | j + 1 => by
    rw [binDigits_succ (j + 1) i, binDigits_shift i j, binDigits_succ j (i / 2),
      Nat.div_div_eq_div_mul, ← pow_succ']
    ring

/-- The value of `binLen` in ℕ. -/
noncomputable def binLenN (i : ℕ) : ℕ := if i = 0 then 1 else Arithmetic.log i + 1

theorem eval_binLen_nat (f : Fn k) (v : Fin k → ℕ) : (binLen f).eval v = binLenN (f.eval v) := by
  simp [binLen, binLenN]

theorem log_nat_half {i : ℕ} (hi : 2 ≤ i) : Arithmetic.log i = Arithmetic.log (i / 2) + 1 := by
  have hpos : 0 < i / 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have e := log_two_mul_of_pos (V := ℕ) hpos
    simp only [fofNat_nat] at e
    rw [← e]
    congr 1
    omega
  · have e := log_two_mul_add_one_of_pos (V := ℕ) hpos
    simp only [fofNat_nat] at e
    rw [← e]
    congr 1
    omega

theorem binCodeP_nat (i : ℕ) : binCodeP.eval ![i] = wordnum (Term.binary i) := by
  have hval : ∀ i : ℕ, binCodeP.eval ![i] = 256 ^ binLenN i + binDigits.eval ![binLenN i, i] := by
    intro i
    simp [binCodeP, eval_pow256P_nat, eval_binLen_nat]
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [hval, Abstract.binary_eq]
    by_cases hi : i < 2
    · have hl : binLenN i = 1 := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [binLenN]
        · simp [binLenN, log_one]
      simp only [hi, ↓reduceIte, hl, binDigits_succ, binDigits_zero]
      rw [show ([UInt8.ofNat (48 + i)] : Bytes) = [] ++ [UInt8.ofNat (48 + i)] from rfl,
        wordnum_append_singleton, UInt8.toNat_ofNat']
      simp [wordnum]
      omega
    · have hl : binLenN i = binLenN (i / 2) + 1 := by
        simp only [binLenN, show i ≠ 0 by omega, show i / 2 ≠ 0 by omega, ↓reduceIte,
          log_nat_half (by omega : 2 ≤ i)]
      simp only [hi, ↓reduceIte, hl, binDigits_shift, wordnum_append_singleton,
        UInt8.toNat_ofNat', ← ih (i / 2) (by omega), hval (i / 2)]
      have : (48 + i % 2) % 256 = 48 + i % 2 := by omega
      rw [this, pow_succ]
      ring

theorem varCodeP_nat (i : ℕ) : varCodeP.eval ![i] = wordnum (Term.var i).encode := by
  simp only [varCodeP, Fn.eval_cat, Fn.eval_call₁, eval_wordC_nat, Fn.eval_var,
    Matrix.cons_val_zero, binCodeP_nat, wcat_nat, catCode_wordnum, Term.encode]
  rfl

theorem litCodeP_nat (s : Machine.St) (b : UInt8) :
    litCodeP.eval ![encS s, b.toNat] = wordnum (litOf s b) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -, h8⟩ := eval_comps s b.toNat
  simp only [litCodeP, byteC, Fn.eval_ite, eval_ifEq_nat, Fn.eval_one, Fn.eval_add,
    eval_c256_nat, Fn.eval_call₁, Fn.eval_sub, eval_ltP_nat, eval_tArityP_nat, eval_num_nat,
    fsub_nat, h0, h1, h2, h3, h4, h5, h6, h8]
  have hw0 : wordnum ([] : Bytes) = 1 := rfl
  have hw1 : wordnum [b] = 256 + b.toNat := by simp [wordnum]
  rcases s with ⟨err, tc, td, fs, iv, va, vl, vf⟩
  cases err
  · cases iv
    · have ha := tArity_le b.toNat
      by_cases htc : tc = 0
      · subst htc
        rcases fs with _ | ⟨n, S⟩
        · simp [litOf, encL, hw0]
        · simp only [litOf, encL, b2n_false, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false,
            ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          split_ifs <;> simp_all <;> omega
      · simp only [litOf, b2n_false, Bool.false_eq_true, ↓reduceIte, htc,
          Nat.pos_of_ne_zero htc]
        split_ifs <;> simp_all
        omega
    · simp only [litOf, b2n_false, b2n_true, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero]
      split_ifs <;> simp_all [varCodeP_nat]
  · simp [litOf, hw0]

/-! ### Acceptance -/

theorem acceptP_nat (s : Machine.St) :
    acceptP.eval ![encS s] = if Machine.accepts s then 1 else 0 := by
  rcases s with ⟨err, tc, td, fs, iv, va, vl, vf⟩
  simp only [acceptP, proj, Fn.eval_ite, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_zero,
    Fn.eval_one, Matrix.cons_val_zero, encS, pi₁_pair, pi₂_pair, Machine.accepts, encL_eq_zero]
  cases err <;> cases iv
  all_goals simp
  split_ifs
  all_goals simp_all

theorem wordTestP_nat (a : ℕ) : wordTestP.eval ![a] = 0 ↔ decodeWord a = none := by
  have h1 : decodeWord 1 = some [] := decodeWord_wordnum []
  simp only [wordTestP, Fn.eval_cat, Fn.eval_var, Fn.eval_one, Matrix.cons_val_zero, wcat_nat,
    catCode, h1]
  rcases decodeWord a with _ | v
  · simp
  · have := one_le_wordnum (v ++ [])
    simp only [reduceCtorEq, iff_false]
    omega

theorem lenP_nat (w : Bytes) : lenP.eval ![wordnum w] = w.length := by
  simp [lenP, wlen_wordnum]

theorem acceptAtP_nat (w : Bytes) : acceptAtP.eval ![wordnum w] =
    if Machine.accepts (Machine.runS Machine.init w) then 1 else 0 := by
  simp only [acceptAtP, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero, lenP_nat,
    scanP_nat w w.length le_rfl, List.take_length, acceptP_nat]

end Nat

end InstProg

end CDEBot.Arith
