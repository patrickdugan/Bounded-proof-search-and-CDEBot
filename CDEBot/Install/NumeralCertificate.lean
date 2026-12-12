import CDEBot.Install.GroundCertificate

/-! Primitive-recursive arithmetic certificates for the checker's binary numerals. -/

namespace CDEBot.Install.NumeralCertificate

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC (isWord_cast wcat wcat_assoc wcat_cast)
open InstProg (eval_wordC fPrintM numcodeM tPrintM wordC)
open SubstProg (nthM nthP)
open CertProg (atM at₂M at₂P checkCP)
open GroundCertificate (fixedCertificate verifier)

/-- The two slots hold the input of successor and its value. -/
def successorEq : Formula := .eq (.succ (.var 0)) (.var 1)

private def digit (t : Term) (bit : Bool) : Term :=
  .add (.mul Term.two t) (if bit then .succ .zero else .zero)

private def zeroEq : Formula := .eq (.succ .zero) (digit .zero true)

private def evenEq : Formula := .eq (.succ (digit (.var 0) false)) (digit (.var 0) true)

private def carryEq : Formula := .eq (.succ (digit (.var 0) true)) (digit (.var 1) false)

private def successorInitialP (zero : Bytes) : Fn 0 := .add (.pr (wordC zero) .zero) .one

private def successorStepP (even carry : Bytes) : Fn 2 :=
  let words : Fn 2 := .var 0
  let last : Fn 2 := .var 1
  let n := last.add .one
  let half := n.div (.num 2)
  let previous := Fn.call₂ nthP (last.sub half) words
  let next := Fn.ite (n.mod (.num 2))
    (.call₃ (CertProg.transformAt₂P successorEq carryEq carry) half (half.add .one) previous)
    (.call₁ (CertProg.specializeP evenEq even) half)
  .add (.pr next words) .one

private def successorTableP (zero even carry : Bytes) : Fn 1 :=
  .prec (successorInitialP zero) (successorStepP even carry)

private def successorP (zero even carry : Bytes) : Fn 1 :=
  .call₂ nthP .zero (.call₁ (successorTableP zero even carry) (.var 0))

private theorem zeroCertificate : ∃ w, decode w verifier gsC false = some zeroEq := by
  refine fixedCertificate rfl rfl fun M _ _ => ?_
  norm_num [zeroEq, digit, Term.two, sat, tval]

private theorem evenCertificate : ∃ w, decode w verifier gsC false = some (.all evenEq) := by
  refine fixedCertificate rfl rfl fun M _ _ => ?_
  change ∀ x : M, (0 + 1 + 1) * x + 0 + 1 = (0 + 1 + 1) * x + (0 + 1)
  intro x
  ring

private theorem carryCertificate :
    ∃ w, decode w verifier gsC false = some (.all (.all (.imp successorEq carryEq))) := by
  refine fixedCertificate rfl rfl fun M _ _ => ?_
  change ∀ y x : M, x + 1 = y → (0 + 1 + 1) * x + (0 + 1) + 1 = (0 + 1 + 1) * y + 0
  rintro _ x rfl
  ring

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def digitWord (q : M) (bit : Bool) : M :=
  wcat (wcat (wordnum b!"34221" : M) (numcodeM q)) (wordnum (if bit then b!"21" else b!"1") : M)

private theorem print_digit (L : List (Option M)) (t : Term) (q : M) (bit : Bool)
    (hq : tPrintM L 0 t = numcodeM q) : tPrintM L 0 (digit t bit) = digitWord q bit := by
  have hTwo : tPrintM L 0 Term.two = (wordnum b!"221" : M) := by
    simp only [Term.two, tPrintM, wcat_cast]
    rfl
  have hDigit : tPrintM L 0 (if bit then .succ .zero else .zero) =
      (wordnum (if bit then b!"21" else b!"1") : M) := by
    cases bit with
    | false => rfl
    | true => exact wcat_cast b!"2" b!"1"
  have hQ := InstProg.isWord_numcodeM q
  have hMul : wcat (wordnum b!"4" : M) (wcat (wordnum b!"221" : M) (numcodeM q)) =
      wcat (wordnum b!"4221" : M) (numcodeM q) := by
    rw [← wcat_assoc (isWord_cast b!"4").1 (isWord_cast b!"221").1 hQ, wcat_cast]
    rfl
  have hDigitWord := (isWord_cast (V := M) (if bit then b!"21" else b!"1")).1
  change wcat (wordnum b!"3" : M)
    (wcat (wcat (wordnum b!"4" : M) (wcat (tPrintM L 0 Term.two) (tPrintM L 0 t)))
      (tPrintM L 0 (if bit then .succ .zero else .zero))) = _
  rw [hTwo, hq, hDigit, hMul]
  unfold digitWord
  rw [← wcat_assoc (isWord_cast b!"3").1 (TrialC.isWord_wcat (isWord_cast b!"4221").1 hQ)
    hDigitWord, ← wcat_assoc (isWord_cast b!"3").1 (isWord_cast b!"4221").1 hQ, wcat_cast]
  rfl

private theorem numeral_even (q : M) (hq : 0 < q) :
    numcodeM (2 * q) = digitWord q false := by
  rw [InstProg.numcodeM_horner (mul_pos (by norm_num) hq),
    Arithmetic.div_mul_right q (by norm_num : (0 : M) < 2)]
  simp only [Arithmetic.mod_mul_self_right, ↓reduceIte, digitWord, Bool.false_eq_true]

private theorem numeral_odd (q : M) : numcodeM (2 * q + 1) = digitWord q true := by
  have hMod : (2 * q + 1) % (2 : M) = 1 := by
    rw [mul_comm 2 q, Arithmetic.mod_mul_add_of_lt q 2 (by norm_num : (1 : M) < 2)]
  rw [InstProg.numcodeM_horner (lt_of_lt_of_le one_pos (le_add_self : (1 : M) ≤ 2 * q + 1)),
    Arithmetic.div_mul_add' q 2 (by norm_num : (1 : M) < 2), hMod]
  simp only [digitWord, _root_.one_ne_zero, ↓reduceIte]

private theorem successor_end (n a : M) : at₂M successorEq n a =
    wcat (wordnum b!"0" : M) (wcat (wcat (wordnum b!"2" : M) (numcodeM n)) (numcodeM a)) := rfl

private theorem zero_end : at₂M successorEq (0 : M) 1 = (wordnum zeroEq.encode : M) := by
  have h0 : numcodeM (0 : M) = (wordnum (Term.num 0).encode : M) := by
    simpa only [Nat.cast_zero] using CertProg.numcodeM_natCast (V := M) 0
  have h1 : numcodeM (1 : M) = (wordnum (Term.num 1).encode : M) := by
    simpa only [Nat.cast_one] using CertProg.numcodeM_natCast (V := M) 1
  have hn0 : Term.num 0 = .zero := by rw [Term.num, ite_eq_left rfl]
  have hn1 : Term.num 1 = digit .zero true := by
    rw [WireProg.num_succ_eq (by decide : (1 : ℕ) ≠ 0)]
    change Term.add (.mul Term.two (Term.num 0)) (.succ .zero) = _
    rw [hn0]
    rfl
  rw [successor_end, h0, h1, hn0, hn1, wcat_cast, wcat_cast, wcat_cast]
  rfl

private theorem even_end (q : M) (hq : 0 < q) :
    atM evenEq q = at₂M successorEq (2 * q) (2 * q + 1) := by
  rw [successor_end, numeral_even q hq, numeral_odd]
  let L : List (Option M) := [some (numcodeM q)]
  change wcat (wordnum b!"0" : M) (wcat (wcat (wordnum b!"2" : M)
    (tPrintM L 0 (digit (.var 0) false))) (tPrintM L 0 (digit (.var 0) true))) = _
  rw [print_digit L (.var 0) q false rfl, print_digit L (.var 0) q true rfl]

private theorem carry_end (q : M) : at₂M carryEq q (q + 1) =
    at₂M successorEq (2 * q + 1) (2 * q + 1 + 1) := by
  rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring, successor_end, numeral_odd,
    numeral_even (q + 1) (lt_of_lt_of_le one_pos le_add_self)]
  let L : List (Option M) := [some (numcodeM q), some (numcodeM (q + 1))]
  change wcat (wordnum b!"0" : M) (wcat (wcat (wordnum b!"2" : M)
    (tPrintM L 0 (digit (.var 0) true))) (tPrintM L 0 (digit (.var 1) false))) = _
  rw [print_digit L (.var 0) q true rfl, print_digit L (.var 1) (q + 1) false rfl]

private noncomputable def successorCode (n : M) := at₂M successorEq n (n + 1)

private instance successorCode_definable : 𝚺ᴬ₁-Function₁ (successorCode : M → M) := by
  let p : Fn 1 := .call₂ (at₂P successorEq) (.var 0) (.add (.var 0) .one)
  apply (Fn.defined₁ p ?_).to_definable
  intro n
  simp only [p, successorCode, Fn.eval_call₂, Fn.eval_add, Fn.eval_var, Fn.eval_one,
    Matrix.cons_val_zero]
  exact CertProg.eval_at₂P (F := successorEq) rfl n (n + 1)

private noncomputable def evalCheck (gs : ℕ) (v w endCode : M) : M :=
  (checkCP false gs).eval ![v, w, endCode]

private instance (gs : ℕ) : 𝚺ᴬ₁-Function₃ (evalCheck gs : M → M → M → M) :=
  (Fn.defined₃ (checkCP false gs) fun _ _ _ => rfl).to_definable

private noncomputable abbrev checkM : M → M → M :=
  evalCheck (TrProg.gsCode gsC) (wordnum verifier.encode : M)

private theorem check_zero {zero : Bytes} (h : decode zero verifier gsC false = some zeroEq) :
    checkM (wordnum zero : M) (successorCode 0) = 1 := by
  rw [checkM, evalCheck, successorCode, zero_add, zero_end]
  exact CertProg.accept_of_entry (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC) (isWord_cast zero).1 (isWord_cast zeroEq.encode).1
    (CertProg.word_leaf h)

private noncomputable def nextWord (even carry : Bytes) (n previous : M) : M :=
  if n % 2 = 0 then (CertProg.specializeP evenEq even).eval ![n / 2]
  else (CertProg.transformAt₂P successorEq carryEq carry).eval ![n / 2, n / 2 + 1, previous]

private theorem check_next {even carry : Bytes}
    (he : decode even verifier gsC false = some (.all evenEq))
    (hc : decode carry verifier gsC false = some (.all (.all (.imp successorEq carryEq))))
    (n previous : M) (hn : 0 < n) (hPrevious : checkM previous (successorCode (n / 2)) = 1) :
    checkM (nextWord even carry n previous) (successorCode n) = 1 := by
  let q := n / 2
  rcases Arithmetic.mod_two n with hEven | hOdd
  · have hEq : 2 * q = n := by
      simpa only [hEven, add_zero] using Arithmetic.div_add_mod n 2
    have hq : 0 < q := by
      by_contra h
      have hz : q = 0 := le_antisymm (le_of_not_gt h) zero_le
      rw [hz, mul_zero] at hEq
      exact hn.ne' hEq.symm
    have hProof := CertProg.specializeP_accept q (Verifier.verifier_noParam false gsC)
      (Verifier.verifier_scope false gsC) (F := evenEq) rfl (by decide) he
    rw [even_end q hq, hEq] at hProof
    simpa only [nextWord, hEven, ↓reduceIte, successorCode, checkM, evalCheck] using hProof
  · have hEq : 2 * q + 1 = n := by
      simpa only [hOdd] using Arithmetic.div_add_mod n 2
    have hProof := CertProg.transformAt₂P_accept q (q + 1) previous
      (Verifier.verifier_noParam false gsC) (Verifier.verifier_scope false gsC)
      (F := successorEq) (G := carryEq) (by decide) rfl hc hPrevious
    rw [carry_end, hEq] at hProof
    simpa only [nextWord, hOdd, _root_.one_ne_zero, ↓reduceIte, successorCode, checkM, evalCheck]
      using hProof

private noncomputable def tableM (zero even carry : Bytes) (n : M) : M :=
  (successorTableP zero even carry).eval ![n]

private instance (zero even carry : Bytes) : 𝚺ᴬ₁-Function₁ (tableM zero even carry : M → M) :=
  (Fn.defined₁ (successorTableP zero even carry) fun _ => rfl).to_definable

private theorem table_zero (zero even carry : Bytes) :
    tableM zero even carry (0 : M) = pair (wordnum zero : M) 0 + 1 := by
  simp only [tableM, successorTableP, Fn.eval_prec_zero, successorInitialP, Fn.eval_pr,
    Fn.eval_add, Fn.eval_one, Fn.eval_zero, eval_wordC]

private theorem table_succ (zero even carry : Bytes) (n : M) :
    let prev := tableM zero even carry n
    tableM zero even carry (n + 1) =
      pair (nextWord even carry (n + 1) (nthM (n - (n + 1) / 2) prev)) prev + 1 := by
  dsimp only
  rw [show tableM zero even carry (n + 1) =
    (successorStepP even carry).eval ![tableM zero even carry n, n] from
      Fn.eval_prec_succ (successorInitialP zero) (successorStepP even carry) ![] n]
  simp only [successorStepP, nextWord, Fn.eval_pr, Fn.eval_add, Fn.eval_one, Fn.eval_ite,
    Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_div, Fn.eval_mod, Fn.eval_sub,
    Fn.eval_var, Fn.eval_num, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  rfl

private theorem check_table {zero even carry : Bytes}
    (hz : decode zero verifier gsC false = some zeroEq)
    (he : decode even verifier gsC false = some (.all evenEq))
    (hc : decode carry verifier gsC false = some (.all (.all (.imp successorEq carryEq)))) :
    ∀ n j : M, j ≤ n →
      checkM (nthM (n - j) (tableM zero even carry n)) (successorCode j) = 1 := by
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · unfold checkM
    definability
  case zero =>
    intro j hj
    have hJ : j = 0 := le_antisymm hj zero_le
    subst j
    rw [tsub_self, table_zero, SubstProg.nthM_push_zero]
    exact check_zero hz
  case succ n ih =>
    intro j hj
    by_cases hOld : j ≤ n
    · have hIndex : n + 1 - j = (n - j) + 1 := by
        obtain ⟨r, hr⟩ := le_iff_exists_add.mp hOld
        rw [hr, add_assoc, add_tsub_cancel_left, add_tsub_cancel_left]
      rw [table_succ, hIndex, SubstProg.nthM_push_succ]
      exact ih j hOld
    · have hJ : j = n + 1 := le_antisymm hj (succ_le_iff_lt.mpr (lt_of_not_ge hOld))
      subst j
      rw [tsub_self, table_succ, SubstProg.nthM_push_zero]
      have hPos : 0 < n + 1 := lt_of_lt_of_le one_pos le_add_self
      have hHalf : (n + 1) / 2 ≤ n :=
        lt_succ_iff_le.mp (Arithmetic.div_lt_of_pos_of_one_lt hPos (by norm_num))
      exact check_next he hc _ _ hPos (ih _ hHalf)

end Model

/-- The installed checker accepts the printed successor equation at every PA-model numeral.
The program uses the even step or a certificate at the smaller half to carry a trailing one. -/
theorem successor_printer : ∃ p : Fn 1, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ n : M,
    (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum verifier.encode : M), p.eval ![n], at₂M successorEq n (n + 1)] = 1 := by
  obtain ⟨zero, hz⟩ := zeroCertificate
  obtain ⟨even, he⟩ := evenCertificate
  obtain ⟨carry, hc⟩ := carryCertificate
  refine ⟨successorP zero even carry, ?_⟩
  intro M _ _ n
  simpa only [successorP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_zero, Fn.eval_var,
    Matrix.cons_val_zero, checkM, evalCheck, SubstProg.nthM, tableM, successorCode, tsub_self]
    using check_table hz he hc n n le_rfl

/-- The slots hold the left operand, right operand, and value of addition. -/
def additionEq : Formula := .eq (.add (.var 0) (.var 1)) (.var 2)

private def addZero : Formula := .eq (.add (.var 0) .zero) (.var 0)

private def rightSuccessor : Formula := .eq (.succ (.var 1)) (.var 3)

private def sumSuccessor : Formula := .eq (.succ (.var 2)) (.var 4)

private def addNext : Formula := .eq (.add (.var 0) (.var 3)) (.var 4)

private def addStep : Formula := chain [additionEq, rightSuccessor, sumSuccessor] addNext

private theorem addZeroCertificate : ∃ w, decode w verifier gsC false = some (.all addZero) := by
  refine fixedCertificate rfl rfl fun M _ _ => ?_
  change ∀ x : M, x + 0 = x
  exact add_zero

private theorem addStepCertificate :
    ∃ w, decode w verifier gsC false = some (foralln 5 addStep) := by
  refine fixedCertificate rfl rfl fun M _ _ => ?_
  change ∀ (s' y' s y x : M), x + y = s → y + 1 = y' → s + 1 = s' → x + y' = s'
  rintro _ _ _ y x rfl rfl rfl
  ring

private def stepValues : List (Fn 3) :=
  let y : Fn 3 := .var 1
  let x : Fn 3 := .var 2
  let sum := x.add y
  [sum.add .one, y.add .one, sum, y, x]

private def stepPremises (successor : Fn 1) : List (Formula × Fn 3) :=
  [(additionEq, .var 0), (rightSuccessor, .call₁ successor (.var 1)),
    (sumSuccessor, .call₁ successor (.add (.var 2) (.var 1)))]

private def addStepP (word : Bytes) (successor : Fn 1) : Fn 3 :=
  let initial := (CertProg.specializeManyP addStep word stepValues).2
  CertProg.applyPremisesP stepValues addNext (stepPremises successor) initial

private def additionP (zero step : Bytes) (successor : Fn 1) : Fn 2 :=
  .prec (CertProg.specializeP addZero zero) (addStepP step successor)

section Addition

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def additionCode (x y : M) : M := CertProg.instanceM additionEq [x, y, x + y]

private instance : 𝚺ᴬ₁-Function₂ (additionCode : M → M → M) := by
  let values : List (Fn 2) := [.add (.var 0) (.var 1), .var 1, .var 0]
  apply (Fn.defined₂ (CertProg.numeralInstanceP additionEq values) ?_).to_definable
  intro x y
  rw [CertProg.eval_numeralInstanceP ![x, y] values rfl (by decide)]
  simp only [values, additionCode, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, Fn.eval_add, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem add_zero_end (x : M) : atM addZero x = additionCode x 0 := by
  change wcat (wordnum b!"0" : M)
      (wcat (wcat (wordnum b!"3" : M) (wcat (numcodeM x) (wordnum b!"1" : M))) (numcodeM x)) =
    wcat (wordnum b!"0" : M)
      (wcat (wcat (wordnum b!"3" : M) (wcat (numcodeM x) (numcodeM 0))) (numcodeM (x + 0)))
  rw [InstProg.numcodeM_zero, add_zero]

private theorem stepPremises_shape (successor : Fn 1) :
    ∀ p ∈ stepPremises successor, p.1.noParam = true ∧ p.1.scope ≤ stepValues.length := by
  intro p hp
  simp only [stepPremises, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hFormula : p.1 = additionEq ∨ p.1 = rightSuccessor ∨ p.1 = sumSuccessor :=
    hp.elim (fun h => Or.inl (congrArg Prod.fst h))
      (fun h => Or.inr (h.elim (fun h => Or.inl (congrArg Prod.fst h))
        (fun h => Or.inr (congrArg Prod.fst h))))
  rcases hFormula with h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide

private theorem add_right_code (x y : M) :
    CertProg.instanceM rightSuccessor [x, y, x + y, y + 1, x + y + 1] = successorCode y := by
  change CertProg.instanceM (.eq (.succ (.var 1)) (.var 3)) [x, y, x + y, y + 1, x + y + 1] =
    CertProg.instanceM (.eq (.succ (.var 0)) (.var 1)) [y, y + 1]
  rw [CertProg.instanceM_eq_succ (xs := [x, y, x + y, y + 1, x + y + 1]) (i := 1) (j := 3) rfl rfl,
    CertProg.instanceM_eq_succ (xs := [y, y + 1]) (i := 0) (j := 1) rfl rfl]

private theorem add_sum_code (x y : M) :
    CertProg.instanceM sumSuccessor [x, y, x + y, y + 1, x + y + 1] = successorCode (x + y) := by
  change CertProg.instanceM (.eq (.succ (.var 2)) (.var 4)) [x, y, x + y, y + 1, x + y + 1] =
    CertProg.instanceM (.eq (.succ (.var 0)) (.var 1)) [x + y, x + y + 1]
  rw [CertProg.instanceM_eq_succ (xs := [x, y, x + y, y + 1, x + y + 1]) (i := 2) (j := 4) rfl rfl,
    CertProg.instanceM_eq_succ (xs := [x + y, x + y + 1]) (i := 0) (j := 1) rfl rfl]

private theorem add_step_end (x y : M) :
    CertProg.instanceM addNext [x, y, x + y, y + 1, x + y + 1] = additionCode x (y + 1) := by
  change wcat (wordnum b!"0" : M)
    (wcat (wcat (wordnum b!"3" : M) (wcat (numcodeM x) (numcodeM (y + 1))))
      (numcodeM (x + y + 1))) =
    wcat (wordnum b!"0" : M)
      (wcat (wcat (wordnum b!"3" : M) (wcat (numcodeM x) (numcodeM (y + 1))))
        (numcodeM (x + (y + 1))))
  rw [add_assoc]

private theorem check_add_step {step : Bytes}
    (hs : decode step verifier gsC false = some (foralln 5 addStep))
    (successor : Fn 1) (hSucc : ∀ n : M, checkM (successor.eval ![n]) (successorCode n) = 1)
    (old x y : M) (hOld : checkM old (additionCode x y) = 1) :
    checkM ((addStepP step successor).eval ![old, y, x]) (additionCode x (y + 1)) = 1 := by
  let ρ := (![old, y, x] : Fin 3 → M)
  let initial := (CertProg.specializeManyP addStep step stepValues).2
  let premises := stepPremises successor
  let values := [x, y, x + y, y + 1, x + y + 1]
  have hValues : stepValues.reverse.map (·.eval ρ) = values := by
    simp only [stepValues, ρ, values, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, Fn.eval_add, Fn.eval_var, Fn.eval_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have hInit := CertProg.specializeManyP_accept (vf := verifier) (gs := gsC)
    (Verifier.verifier_noParam false gsC) (Verifier.verifier_scope false gsC)
    (F := addStep) (word := step) rfl ρ stepValues (by decide) hs
  have hChain : checkM (initial.eval ρ) (CertProg.instanceM (chain (premises.map Prod.fst) addNext)
      (stepValues.reverse.map (·.eval ρ))) = 1 := by
    have hAccepted := hInit.2
    rw [hInit.1] at hAccepted
    exact hAccepted
  have hPremises : ∀ p ∈ premises,
      checkM (p.2.eval ρ) (CertProg.instanceM p.1 (stepValues.reverse.map (·.eval ρ))) = 1 := by
    intro p hp
    simp only [premises, stepPremises, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hValues]
    rcases hp with h | h | h
    · rw [h]
      exact hOld
    · rw [h]
      simpa only [values, add_right_code, ρ, Fn.eval_call₁, Fn.eval_var,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hSucc y
    · rw [h]
      simpa only [values, ρ, Fn.eval_call₁, Fn.eval_add, Fn.eval_var, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, add_sum_code]
        using hSucc (x + y)
  have hAccepted : checkM ((addStepP step successor).eval ρ)
      (CertProg.instanceM addNext (stepValues.reverse.map (·.eval ρ))) = 1 :=
    CertProg.applyPremisesP_accept (vf := verifier) (gs := gsC)
    (Verifier.verifier_noParam false gsC) (Verifier.verifier_scope false gsC)
    (F := addNext) ρ stepValues premises initial (by decide) (stepPremises_shape successor)
    hPremises hChain
  simpa only [hValues, values, add_step_end] using hAccepted

private noncomputable def additionWord (zero step : Bytes) (successor : Fn 1) (x y : M) : M :=
  (additionP zero step successor).eval ![y, x]

private instance (zero step : Bytes) (successor : Fn 1) :
    𝚺ᴬ₁-Function₂ (additionWord zero step successor : M → M → M) :=
  (Fn.defined₂' (additionP zero step successor) fun _ _ => rfl).to_definable

private theorem check_addition {zero step : Bytes}
    (hz : decode zero verifier gsC false = some (.all addZero))
    (hs : decode step verifier gsC false = some (foralln 5 addStep))
    (successor : Fn 1) (hSucc : ∀ n : M, checkM (successor.eval ![n]) (successorCode n) = 1)
    (x : M) : ∀ y : M, checkM (additionWord zero step successor x y) (additionCode x y) = 1 := by
  intro y
  induction y using ISigma1.sigma1_succ_induction
  · unfold checkM
    definability
  case zero =>
    have h : additionWord zero step successor x 0 = (CertProg.specializeP addZero zero).eval ![x] :=
      Fn.eval_prec_zero (CertProg.specializeP addZero zero) (addStepP step successor) ![x]
    rw [h, ← add_zero_end x]
    exact CertProg.specializeP_accept x (Verifier.verifier_noParam false gsC)
      (Verifier.verifier_scope false gsC) (F := addZero) rfl (by decide) hz
  case succ y ih =>
    have h : additionWord zero step successor x (y + 1) =
        (addStepP step successor).eval ![additionWord zero step successor x y, y, x] :=
      Fn.eval_prec_succ (CertProg.specializeP addZero zero) (addStepP step successor) ![x] y
    rw [h]
    exact check_add_step hs successor hSucc _ x y ih

end Addition

/-- The installed checker accepts a primitive-recursive printer for addition of binary numerals.
The recursion counter is the right operand, in input slot zero. -/
theorem addition_printer : ∃ p : Fn 2, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ x y : M,
    (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), p.eval ![y, x],
      CertProg.instanceM additionEq [x, y, x + y]] = 1 := by
  obtain ⟨zero, hz⟩ := addZeroCertificate
  obtain ⟨step, hs⟩ := addStepCertificate
  obtain ⟨successor, hSucc⟩ := successor_printer
  refine ⟨additionP zero step successor, ?_⟩
  intro M _ _ x y
  exact check_addition hz hs successor (hSucc M) x y

/-- The slots hold the left operand, right operand, and value of multiplication. -/
def multiplicationEq : Formula := .eq (.mul (.var 0) (.var 1)) (.var 2)

private def mulZero : Formula := .eq (.mul (.var 0) .zero) .zero

private def productAdd : Formula := .eq (.add (.var 2) (.var 0)) (.var 4)

private def mulNext : Formula := .eq (.mul (.var 0) (.var 3)) (.var 4)

private def mulStepValues : List (Fn 3) :=
  let x : Fn 3 := .var 2
  let y : Fn 3 := .var 1
  let product := x.mul y
  [product.add x, y.add .one, product, y, x]

private def mulEnd : Fn 2 := CertProg.numeralInstanceP multiplicationEq
  [.mul (.var 1) (.var 0), .var 0, .var 1]

section Multiplication

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem eval_mulEnd (x y : M) :
    mulEnd.eval ![y, x] = CertProg.instanceM multiplicationEq [x, y, x * y] := by
  rw [mulEnd, CertProg.eval_numeralInstanceP _ _ rfl (by decide)]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Fn.eval_var, Fn.eval_mul, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem mulZero_end (x : M) :
    CertProg.instanceM mulZero [x] = CertProg.instanceM multiplicationEq [x, 0, x * 0] := by
  change wcat (wordnum b!"0" : M)
    (wcat (wcat (wordnum b!"4" : M) (wcat (numcodeM x) (wordnum b!"1" : M))) (wordnum b!"1" : M)) =
    CertProg.instanceM (.eq (.mul (.var 0) (.var 1)) (.var 2)) [x, 0, x * 0]
  rw [CertProg.instanceM_eq_mul (xs := [x, 0, x * 0]) (i := 0) (j := 1) (l := 2) rfl rfl rfl,
    mul_zero, InstProg.numcodeM_zero]

private theorem mulNext_end (x y : M) :
    CertProg.instanceM mulNext [x, y, x * y, y + 1, x * y + x] =
      CertProg.instanceM multiplicationEq [x, y + 1, x * (y + 1)] := by
  change CertProg.instanceM (.eq (.mul (.var 0) (.var 3)) (.var 4))
    [x, y, x * y, y + 1, x * y + x] =
    CertProg.instanceM (.eq (.mul (.var 0) (.var 1)) (.var 2)) [x, y + 1, x * (y + 1)]
  rw [CertProg.instanceM_eq_mul (xs := [x, y, x * y, y + 1, x * y + x])
      (i := 0) (j := 3) (l := 4) rfl rfl rfl,
    CertProg.instanceM_eq_mul (xs := [x, y + 1, x * (y + 1)])
      (i := 0) (j := 1) (l := 2) rfl rfl rfl, mul_add, mul_one]

end Multiplication

/-- The installed checker accepts a recursive printer for products of model numerals. -/
theorem multiplication_printer : ∃ p : Fn 2,
    ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ x y : M,
    (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum verifier.encode : M), p.eval ![y, x],
      CertProg.instanceM multiplicationEq [x, y, x * y]] = 1 := by
  obtain ⟨addPrinter, hAdd⟩ := addition_printer
  obtain ⟨successor, hSuccessor⟩ := successor_printer
  let premises : List (Formula × Fn 3) := [(multiplicationEq, .var 0),
    (rightSuccessor, .call₁ successor (.var 1)),
    (productAdd, .call₂ addPrinter (.var 2) (.mul (.var 2) (.var 1)))]
  have hShapes : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ mulStepValues.length := by
    intro p hp
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [congrArg Prod.fst h]
      exact (show multiplicationEq.noParam = true ∧ multiplicationEq.scope ≤ mulStepValues.length by decide)
    · rw [congrArg Prod.fst h]
      exact (show rightSuccessor.noParam = true ∧ rightSuccessor.scope ≤ mulStepValues.length by decide)
    · rw [congrArg Prod.fst h]
      exact (show productAdd.noParam = true ∧ productAdd.scope ≤ mulStepValues.length by decide)
  obtain ⟨step, hStep⟩ := GroundCertificate.implicationPrinter (F := mulNext) mulStepValues premises
    (by decide) hShapes (by
      intro M _ _ ρ
      change ρ 0 * ρ 1 = ρ 2 → ρ 1 + 1 = ρ 3 → ρ 2 + ρ 0 = ρ 4 → ρ 0 * ρ 3 = ρ 4
      intro hOld hY hSum
      rw [← hY, mul_add, mul_one, hOld, hSum])
  obtain ⟨zero, hZero⟩ := GroundCertificate.specializeCertificate (k := 1) (F := mulZero) [.var 0]
    rfl (by decide) (fun M _ _ ρ => show ρ 0 * 0 = 0 from mul_zero _)
  refine ⟨Fn.prec zero step, fun M _ _ x y => ?_⟩
  rw [← eval_mulEnd]
  apply GroundCertificate.check_recursion zero step mulEnd ![x] y
  · rw [eval_mulEnd, ← mulZero_end]
    simpa only [List.reverse_singleton, List.map_cons, List.map_nil, Fn.eval_var,
      Matrix.cons_val_zero] using hZero M ![x]
  · intro n old hOld
    let ρ := (![old, n, x] : Fin 3 → M)
    let values := [x, n, x * n, n + 1, x * n + x]
    have hVal : mulStepValues.reverse.map (·.eval ρ) = values := by
      simp only [mulStepValues, ρ, values, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, Fn.eval_add, Fn.eval_mul, Fn.eval_var,
        Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    have hPrem : ∀ p ∈ premises, (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum verifier.encode : M), p.2.eval ρ, CertProg.instanceM p.1 values] = 1 := by
      intro p hp
      simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h
      · rw [h]
        rw [eval_mulEnd] at hOld
        have hInst : CertProg.instanceM multiplicationEq values =
            CertProg.instanceM multiplicationEq [x, n, x * n] := by
          change CertProg.instanceM multiplicationEq ([x, n, x * n] ++ [n + 1, x * n + x]) = _
          exact CertProg.instanceM_append _ _ (show multiplicationEq.scope ≤ 3 by decide)
        simpa only [hInst, ρ, Fn.eval_var, Matrix.cons_val_zero] using hOld
      · rw [h]
        have hEnd : CertProg.instanceM rightSuccessor values = at₂M successorEq n (n + 1) := by
          change CertProg.instanceM (.eq (.succ (.var 1)) (.var 3)) values =
            CertProg.instanceM (.eq (.succ (.var 0)) (.var 1)) [n, n + 1]
          rw [CertProg.instanceM_eq_succ (xs := values) (i := 1) (j := 3) rfl rfl,
            CertProg.instanceM_eq_succ (xs := [n, n + 1]) (i := 0) (j := 1) rfl rfl]
        simpa only [hEnd, ρ, Fn.eval_call₁, Fn.eval_var, Matrix.cons_val_one, Matrix.cons_val_zero]
          using hSuccessor M n
      · rw [h]
        have hEnd : CertProg.instanceM productAdd values =
            CertProg.instanceM additionEq [x * n, x, x * n + x] := by
          change CertProg.instanceM (.eq (.add (.var 2) (.var 0)) (.var 4)) values =
            CertProg.instanceM (.eq (.add (.var 0) (.var 1)) (.var 2)) [x * n, x, x * n + x]
          rw [CertProg.instanceM_eq_add (xs := values) (i := 2) (j := 0) (l := 4) rfl rfl rfl,
            CertProg.instanceM_eq_add (xs := [x * n, x, x * n + x])
              (i := 0) (j := 1) (l := 2) rfl rfl rfl]
        simpa only [hEnd, ρ, Fn.eval_call₂, Fn.eval_mul, Fn.eval_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          using hAdd M (x * n) x
    have hAccepted := hStep M ρ (by simpa only [hVal] using hPrem)
    simpa only [hVal, values, mulNext_end, eval_mulEnd, ρ] using hAccepted

end CDEBot.Install.NumeralCertificate
