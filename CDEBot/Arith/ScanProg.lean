import CDEBot.Arith.ScanComplete
import CDEBot.Arith.Inst

/-!
# The scanner as programs (M20a)

The scanner of `Arith/Scan.lean` written as programs of the compiler of
`Arith/Trial/Compiler.lean` (decision 2), with their values in ℕ.

* The state is packed with Foundation's pairing (`encS`); `stepP` is one step.
* `scanP (p, a, s₀)` is the state after the first `p` bytes of the word coded by `a`, from the
  state coded by `s₀`.
* A hole is rendered by a program `H` with inputs `(k, i, ⟪n, y⟫)`, where `y` is a parameter of
  the caller. `pieceP H (x, b, y)` is the code of the piece a step emits, and
  `outP H (p, a, ⟪s₀, y⟫)` concatenates the first `p` pieces.
* `acceptP`, `ordP`, `npP` read acceptance and the two flags off a state.

In ℕ each program computes the scanner (`stepP_nat`, `scanP_nat`, `pieceP_nat`, `outP_nat`).
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (b2n encL proj ifEq ifEq₂ c256 wordC tArityP)

namespace ScanProg

/-! ## The packed state -/

/-- A scanner state as a number. -/
noncomputable def encS (s : Scan.St) : ℕ :=
  pair (b2n s.err) (pair s.tc (pair s.td (pair (encL s.fs) (pair (b2n s.iv) (pair s.ik
    (pair s.va (pair s.vl (pair s.vf (pair (b2n s.ord) (pair (b2n s.np) 0))))))))))

/-! ## One step

The state is input `0` and the byte input `1`. -/

section Step

variable {k : ℕ}

/-- The components of the state. -/
def eS : Fn (k + 1) := proj 0 (.var 0)
def tcS : Fn (k + 1) := proj 1 (.var 0)
def tdS : Fn (k + 1) := proj 2 (.var 0)
def fsS : Fn (k + 1) := proj 3 (.var 0)
def ivS : Fn (k + 1) := proj 4 (.var 0)
def ikS : Fn (k + 1) := proj 5 (.var 0)
def vaS : Fn (k + 1) := proj 6 (.var 0)
def vlS : Fn (k + 1) := proj 7 (.var 0)
def vfS : Fn (k + 1) := proj 8 (.var 0)
def ordS : Fn (k + 1) := proj 9 (.var 0)
def npS : Fn (k + 1) := proj 10 (.var 0)

/-- The byte. -/
def bS : Fn (k + 2) := .var 1

/-- A state from its components. -/
def mk (e tc td fs iv ik va vl vf ord np : Fn k) : Fn k :=
  .pr e (.pr tc (.pr td (.pr fs (.pr iv (.pr ik (.pr va (.pr vl (.pr vf (.pr ord
    (.pr np .zero))))))))))

/-- Reject. -/
def failS : Fn (k + 2) := mk .one tcS tdS fsS ivS ikS vaS vlS vfS ordS npS

/-- The end of a binary field. -/
def endField : Fn (k + 2) := mk eS tcS tdS fsS .zero .zero .zero .zero .zero ordS npS

/-- A digit of a binary field. -/
def digitS : Fn (k + 2) :=
  mk eS tcS tdS fsS ivS ikS (.add (.mul (.num 2) vaS) (.sub bS (.num 48))) (.add vlS .one)
    (.ite vlS vfS (.sub bS (.num 48))) ordS npS

/-- A step inside a binary field. -/
def ivStep : Fn (k + 2) :=
  ifEq bS 46 (.ite vlS endField failS)
    (ifEq bS 48 (.ite vlS (.ite vfS digitS failS) digitS)
      (ifEq bS 49 (.ite vlS (.ite vfS digitS failS) digitS) failS))

/-- `Scan.tOrd` of a byte. -/
def tOrdP (b : Fn k) : Fn k :=
  ifEq b 49 .one (ifEq b 50 .one (ifEq b 51 .one (ifEq b 52 .one .zero)))

/-- A step with pending terms. -/
def tcStep : Fn (k + 2) :=
  ifEq bS 48 (mk eS (.sub tcS .one) tdS fsS .one .zero .zero .zero .zero ordS npS)
    (ifEq bS 63 (mk eS (.sub tcS .one) tdS fsS .one .one .zero .zero .zero .zero .zero)
      (ifEq (tArityP bS) 5 failS
        (mk eS (.add (.sub tcS .one) (tArityP bS)) tdS fsS ivS ikS vaS vlS vfS
          (.mul ordS (tOrdP bS)) npS)))

/-- The top and the rest of the formula stack. -/
def topS : Fn (k + 1) := .fst (.sub fsS .one)
def restS : Fn (k + 1) := .snd (.sub fsS .one)

/-- Push on a stack. -/
def consP (n S : Fn k) : Fn k := .add (.pr n S) .one

/-- An atomic formula tag. -/
def atomS (o : Fn (k + 2)) : Fn (k + 2) := mk eS (.num 2) topS restS ivS ikS vaS vlS vfS o npS

/-- A binary connective. -/
def binS (o : Fn (k + 2)) : Fn (k + 2) :=
  mk eS tcS tdS (consP topS (consP topS restS)) ivS ikS vaS vlS vfS o npS

/-- A quantifier. -/
def quantS (o : Fn (k + 2)) : Fn (k + 2) :=
  mk eS tcS tdS (consP (.add topS .one) restS) ivS ikS vaS vlS vfS o npS

/-- A step at a formula tag. -/
def fsStep : Fn (k + 2) :=
  .ite fsS
    (ifEq bS 48 (atomS ordS) (ifEq bS 49 (atomS .zero)
      (ifEq bS 50 (mk eS tcS tdS restS ivS ikS vaS vlS vfS ordS npS)
        (ifEq bS 51 (binS ordS) (ifEq bS 52 (binS .zero) (ifEq bS 53 (binS .zero)
          (ifEq bS 54 (quantS ordS) (ifEq bS 55 (quantS .zero)
            (ifEq bS 63 (mk eS tcS topS restS .one (.num 2) .zero .zero .zero .zero .zero)
              failS)))))))))
    failS

/-- **One step** of the scanner. -/
def stepP : Fn 2 := .ite eS (.var 0) (.ite ivS ivStep (.ite tcS tcStep fsStep))

end Step

/-! ## Runs, pieces and the output -/

section Programs

/-- **The state after the first `p` bytes** of the word coded by `a`, from the state coded by
`s₀` (inputs `p`, `a`, `s₀`). -/
def scanP : Fn 3 :=
  .prec (.var 1) (.call₂ stepP (.var 0) (.call₂ InstProg.byteP (.var 2) (.var 1)))

/-- `1` exactly when the step emits a hole. -/
def holeFlagP {k : ℕ} : Fn (k + 2) :=
  .ite eS .zero (.ite ivS (ifEq bS 46 (.ite vlS .one .zero) .zero) .zero)

/-- The code of the one-byte word `[b]`. -/
def byteC {k : ℕ} : Fn (k + 2) := .add c256 bS

/-- The code of the fixed word a step emits. -/
def litCodeP {k : ℕ} : Fn (k + 2) :=
  .ite eS .one
    (.ite ivS .one
      (.ite tcS (ifEq bS 48 .one (ifEq bS 63 .one (ifEq (tArityP bS) 5 .one byteC)))
        (.ite fsS (.ite (.sub bS (.num 47)) (.ite (.sub (.num 56) bS) byteC .one) .one) .one)))

/-- **The code of the piece** a step emits from state `x` on byte `b`, with holes rendered by
`H` at the parameter `y` (inputs `x`, `b`, `y`). -/
def pieceP (H : Fn 3) : Fn 3 :=
  .ite holeFlagP (.call₃ H ikS vaS (.pr tdS (.var 2))) litCodeP

/-- **The output after the first `p` bytes** of the word coded by `a`, from the state coded by
`s₀`, with holes rendered by `H` at `y` (inputs `p`, `a`, `⟪s₀, y⟫`). -/
def outP (H : Fn 3) : Fn 3 :=
  .prec .one (.cat (.var 0)
    (.call₃ (pieceP H) (.call₃ scanP (.var 1) (.var 2) (.fst (.var 3)))
      (.call₂ InstProg.byteP (.var 2) (.var 1)) (.snd (.var 3))))

/-- `1` on an accepting state, else `0`. -/
def acceptP : Fn 1 :=
  .ite eS .zero (.ite ivS .zero (.ite tcS .zero (.ite fsS .zero .one)))

/-- The flag `ord` of a state. -/
def ordP : Fn 1 := ordS

/-- The flag `np` of a state. -/
def npP : Fn 1 := npS

end Programs

/-! ## Values in ℕ -/

section Nat

open TrialC InstProg

variable {k : ℕ}

theorem eval_comps (s : Scan.St) (v : Fin k → ℕ) :
    (eS : Fn (k + 1)).eval (encS s :> v) = b2n s.err ∧
    (tcS : Fn (k + 1)).eval (encS s :> v) = s.tc ∧
    (tdS : Fn (k + 1)).eval (encS s :> v) = s.td ∧
    (fsS : Fn (k + 1)).eval (encS s :> v) = encL s.fs ∧
    (ivS : Fn (k + 1)).eval (encS s :> v) = b2n s.iv ∧
    (ikS : Fn (k + 1)).eval (encS s :> v) = s.ik ∧
    (vaS : Fn (k + 1)).eval (encS s :> v) = s.va ∧
    (vlS : Fn (k + 1)).eval (encS s :> v) = s.vl ∧
    (vfS : Fn (k + 1)).eval (encS s :> v) = s.vf ∧
    (ordS : Fn (k + 1)).eval (encS s :> v) = b2n s.ord ∧
    (npS : Fn (k + 1)).eval (encS s :> v) = b2n s.np := by
  simp [eS, tcS, tdS, fsS, ivS, ikS, vaS, vlS, vfS, ordS, npS, proj, encS]

theorem eval_mk (v : Fin k → ℕ) (s : Scan.St) {e tc td fs iv ik va vl vf ord np : Fn k}
    (h0 : e.eval v = b2n s.err) (h1 : tc.eval v = s.tc) (h2 : td.eval v = s.td)
    (h3 : fs.eval v = encL s.fs) (h4 : iv.eval v = b2n s.iv) (h5 : ik.eval v = s.ik)
    (h6 : va.eval v = s.va) (h7 : vl.eval v = s.vl) (h8 : vf.eval v = s.vf)
    (h9 : ord.eval v = b2n s.ord) (h10 : np.eval v = b2n s.np) :
    (mk e tc td fs iv ik va vl vf ord np).eval v = encS s := by
  simp [mk, encS, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem b2n_and (a b : Bool) : b2n (a && b) = b2n a * b2n b := by
  cases a <;> cases b <;> rfl

theorem eval_tOrdP_nat (f : Fn k) (v : Fin k → ℕ) :
    (tOrdP f).eval v = b2n (Scan.tOrd (f.eval v)) := by
  simp only [tOrdP, eval_ifEq_nat, Fn.eval_one, Fn.eval_zero]
  generalize f.eval v = x
  unfold Scan.tOrd
  by_cases h49 : x = 49; · simp [h49]
  by_cases h50 : x = 50; · simp [h50]
  by_cases h51 : x = 51; · simp [h51]
  by_cases h52 : x = 52; · simp [h52]
  simp [*]

set_option maxHeartbeats 4000000 in
-- The step program has eleven components with nested case splits on the byte.
/-- **One step in ℕ.** -/
theorem stepP_nat (s : Scan.St) (b : UInt8) :
    stepP.eval ![encS s, b.toNat] = encS (Scan.step s b).1 := by
  rcases s with ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩
  have hv : (![encS ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩, b.toNat] : Fin 2 → ℕ) =
      encS ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩ :> ![b.toNat] := rfl
  rw [hv]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    eval_comps (k := 1) ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩ ![b.toNat]
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hb : (bS : Fn 2).eval (encS ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩ :>
      ![b.toNat]) = b.toNat := rfl
  have hfail : (failS : Fn 2).eval (encS ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩ :>
      ![b.toNat]) = encS (Scan.St.fail ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩) :=
    eval_mk _ _ (by simp [Scan.St.fail]) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  cases err
  swap
  · simp only [stepP, Fn.eval_ite, h0, b2n_true, Nat.one_ne_zero, ↓reduceIte, Fn.eval_var,
      Matrix.cons_val_zero, Scan.step]
  cases iv
  · by_cases htc : tc = 0
    · subst htc
      rcases fs with _ | ⟨n, S⟩
      · simp only [stepP, fsStep, Fn.eval_ite, h0, h4, h1, h3, encL, b2n_false,
          Bool.false_eq_true, ↓reduceIte, hfail, Scan.step, lt_self_iff_false]
      · have hfs : encL (n :: S) ≠ 0 := by simp [encL]
        have htop : (topS : Fn 2).eval (encS ⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord,
            np⟩ :> ![b.toNat]) = n := by simp [topS, h3, encL]
        have hrest : (restS : Fn 2).eval (encS ⟨false, 0, td, n :: S, false, ik, va, vl, vf, ord,
            np⟩ :> ![b.toNat]) = encL S := by simp [restS, h3, encL]
        simp only [stepP, fsStep, Fn.eval_ite, h0, h4, h1, h3, b2n_false,
          ↓reduceIte, hfs, eval_ifEq_nat, hb, Scan.step, lt_self_iff_false]
        split_ifs <;> (try contradiction) <;>
          first
          | exact hfail
          | (apply eval_mk <;>
              simp [consP, h0, h1, h2, h4, h5, h6, h7, h8, h9, h10, htop,
                hrest, encL] <;> simp_all)
    · have htc' : 0 < tc := Nat.pos_of_ne_zero htc
      have ha := tArity_le b.toNat
      simp only [stepP, tcStep, Fn.eval_ite, h0, h4, h1, b2n_false, ↓reduceIte,
        htc, eval_ifEq_nat, hb, eval_tArityP_nat, Scan.step, htc']
      split_ifs <;> (try contradiction) <;>
        first
        | exact hfail
        | (apply eval_mk <;>
            simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, eval_tArityP_nat, eval_tOrdP_nat,
              b2n_and, hb] <;> omega)
  · simp only [stepP, ivStep, Fn.eval_ite, h0, h4, b2n_false, b2n_true, ↓reduceIte,
      eval_ifEq_nat, hb, Scan.step, Nat.one_ne_zero]
    split_ifs <;> (try contradiction) <;>
      first
      | exact hfail
      | (apply eval_mk <;>
          simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hb] <;>
          simp_all)

/-- **The scan in ℕ.** -/
theorem scanP_nat (w : Bytes) (s₀ : Scan.St) : ∀ p ≤ w.length,
    scanP.eval ![p, wordnum w, encS s₀] = encS (Scan.runS s₀ (w.take p))
  | 0, _ => by simp [scanP]
  | p + 1, hp => by
    have h1 : scanP.eval ![p + 1, wordnum w, encS s₀] =
        stepP.eval ![scanP.eval ![p, wordnum w, encS s₀], byteP.eval ![wordnum w, p]] := by
      simp [scanP]
    rw [h1, scanP_nat w s₀ p (by omega), byteP_nat w (by omega), stepP_nat,
      List.take_succ_eq_append_getElem (by omega), Scan.runS_append]
    rfl

/-- The steps that emit a hole. -/
def IsHole (s : Scan.St) (b : UInt8) : Prop :=
  s.err = false ∧ s.iv = true ∧ b.toNat = 46 ∧ s.vl ≠ 0

instance (s : Scan.St) (b : UInt8) : Decidable (IsHole s b) := by
  unfold IsHole; infer_instance

/-- The fixed word a step emits when it emits no hole. -/
def litOf (s : Scan.St) (b : UInt8) : Bytes :=
  if s.err then []
  else if s.iv then []
  else if 0 < s.tc then
    (if b.toNat ≠ 48 ∧ b.toNat ≠ 63 ∧ Machine.tArity b.toNat < 5 then [b] else [])
  else if s.fs ≠ [] ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 55 then [b] else []

/-- **The piece of a step.** -/
theorem step_snd (s : Scan.St) (b : UInt8) :
    (Scan.step s b).2 = if IsHole s b then .hole s.ik s.va s.td else .lit (litOf s b) := by
  rcases s with ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩
  cases err
  · cases iv
    · by_cases htc : 0 < tc
      · simp only [Scan.step, litOf, IsHole, htc, Bool.false_eq_true, ↓reduceIte, false_and,
          and_false]
        split_ifs <;> simp_all
      · rcases fs with _ | ⟨n, S⟩
        · simp [Scan.step, litOf, IsHole, htc]
        · simp only [Scan.step, litOf, IsHole, htc, Bool.false_eq_true, ↓reduceIte, false_and,
            and_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          split_ifs <;> simp_all <;> omega
    · simp only [Scan.step, litOf, IsHole, Bool.false_eq_true, ↓reduceIte, true_and]
      split_ifs <;> simp_all
  · simp [Scan.step, litOf, IsHole]

theorem holeFlagP_nat (s : Scan.St) (b : UInt8) (v : Fin k → ℕ) :
    (holeFlagP : Fn (k + 2)).eval (encS s :> b.toNat :> v) = if IsHole s b then 1 else 0 := by
  rcases s with ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩
  have hb : ∀ x, (bS : Fn (k + 2)).eval (x :> b.toNat :> v) = b.toNat := fun _ => rfl
  simp only [holeFlagP, Fn.eval_ite, eval_ifEq_nat, Fn.eval_one, Fn.eval_zero, hb, eS, ivS, vlS,
    proj, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Matrix.cons_val_zero, encS, pi₁_pair, pi₂_pair,
    IsHole]
  cases err <;> cases iv <;> simp
  by_cases h46 : b.toNat = 46 <;> by_cases hvl : vl = 0 <;> simp [h46, hvl]

theorem litCodeP_nat (s : Scan.St) (b : UInt8) (v : Fin k → ℕ) :
    (litCodeP : Fn (k + 2)).eval (encS s :> b.toNat :> v) = wordnum (litOf s b) := by
  have hw0 : wordnum ([] : Bytes) = 1 := rfl
  have hw1 : wordnum [b] = 256 + b.toNat := by simp [wordnum]
  have ha := tArity_le b.toNat
  rcases s with ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩
  have hb : ∀ x, (bS : Fn (k + 2)).eval (x :> b.toNat :> v) = b.toNat := fun _ => rfl
  simp only [litCodeP, byteC, Fn.eval_ite, eval_ifEq_nat, Fn.eval_one, Fn.eval_add,
    Fn.eval_sub, eval_c256_nat, eval_tArityP_nat, eval_num_nat, fsub_nat, hb, eS, ivS, tcS, fsS,
    proj, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Matrix.cons_val_zero, encS, pi₁_pair, pi₂_pair]
  cases err
  · cases iv
    · by_cases htc : tc = 0
      · subst htc
        rcases fs with _ | ⟨n, S⟩
        · simp [litOf, encL, hw0]
        · have hne : encL (n :: S) ≠ 0 := by simp [encL]
          simp only [litOf, b2n_false, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false,
            ne_eq, reduceCtorEq, not_false_eq_true, true_and, hne]
          split_ifs <;> simp_all <;> omega
      · simp only [litOf, b2n_false, Bool.false_eq_true, ↓reduceIte, htc,
          Nat.pos_of_ne_zero htc]
        split_ifs <;> simp_all
        omega
    · simp [litOf, hw0]
  · simp [litOf, hw0]

/-- The code of the piece of a step, with holes rendered by `h`. -/
theorem pieceP_nat (H : Fn 3) (h : ℕ → ℕ → ℕ → Bytes) (y : ℕ)
    (hH : ∀ k i n, H.eval ![k, i, pair n y] = wordnum (h k i n)) (s : Scan.St) (b : UInt8) :
    (pieceP H).eval ![encS s, b.toNat, y] = wordnum ((Scan.step s b).2.out h) := by
  have hv : (![encS s, b.toNat, y] : Fin 3 → ℕ) = encS s :> b.toNat :> ![y] := rfl
  obtain ⟨-, -, h2, -, -, h5, h6, -⟩ := eval_comps (k := 2) s (b.toNat :> ![y])
  have hy : (encS s :> b.toNat :> ![y] : Fin 3 → ℕ) 2 = y := rfl
  rw [hv, pieceP, Fn.eval_ite, holeFlagP_nat, litCodeP_nat, step_snd]
  by_cases hh : IsHole s b
  · simp only [hh, ↓reduceIte, Nat.one_ne_zero, Fn.eval_call₃, Fn.eval_pr, Fn.eval_var, h2, h5, h6,
      hy, hH, Scan.Piece.out]
  · simp [hh, Scan.Piece.out]

/-- **The output in ℕ.** -/
theorem outP_nat (H : Fn 3) (h : ℕ → ℕ → ℕ → Bytes) (y : ℕ)
    (hH : ∀ k i n, H.eval ![k, i, pair n y] = wordnum (h k i n)) (w : Bytes) (s₀ : Scan.St) :
    ∀ p ≤ w.length, (outP H).eval ![p, wordnum w, pair (encS s₀) y] =
      wordnum (Scan.render h (Scan.runP s₀ (w.take p)))
  | 0, _ => by simp [outP]; rfl
  | p + 1, hp => by
    have h1 : (outP H).eval ![p + 1, wordnum w, pair (encS s₀) y] =
        wcat ((outP H).eval ![p, wordnum w, pair (encS s₀) y])
          ((pieceP H).eval ![scanP.eval ![p, wordnum w, encS s₀], byteP.eval ![wordnum w, p],
            y]) := by
      simp [outP]
    rw [h1, outP_nat H h y hH w s₀ p (by omega), scanP_nat w s₀ p (by omega),
      byteP_nat w (by omega), pieceP_nat H h y hH, wcat_nat, catCode_wordnum,
      List.take_succ_eq_append_getElem (by omega), Scan.runP_append, Scan.render_append]
    simp [Scan.runP, Scan.render]

theorem acceptP_nat (s : Scan.St) :
    acceptP.eval ![encS s] = if Scan.accepts s then 1 else 0 := by
  rcases s with ⟨err, tc, td, fs, iv, ik, va, vl, vf, ord, np⟩
  simp only [acceptP, eS, ivS, tcS, fsS, proj, Fn.eval_ite, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
    Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, encS, pi₁_pair, pi₂_pair, Scan.accepts,
    encL_eq_zero]
  cases err <;> cases iv
  all_goals simp
  split_ifs
  all_goals simp_all

theorem ordP_nat (s : Scan.St) : ordP.eval ![encS s] = b2n s.ord :=
  (eval_comps (k := 0) s ![]).2.2.2.2.2.2.2.2.2.1

theorem npP_nat (s : Scan.St) : npP.eval ![encS s] = b2n s.np :=
  (eval_comps (k := 0) s ![]).2.2.2.2.2.2.2.2.2.2

end Nat

end ScanProg

end CDEBot.Arith
