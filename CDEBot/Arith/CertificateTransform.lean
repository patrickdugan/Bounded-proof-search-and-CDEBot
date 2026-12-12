import CDEBot.Arith.SchemeModel

/-!
# Certificate transformations with independent inputs

Specialization of a fixed accepted word and modus ponens work at every budget, including
for inputs longer than the budget. Only fitting the resulting word into a search requires
a cutoff. The two-input construction uses each supplied word once.
-/

namespace CDEBot.Arith.CertProg

open Bytes Surface Surface.Wire Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialC InstProg SubstProg WireProg
open TrialA (Fn)
open TrProg (gsCode)

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Combine certificates whose ends contain numerals of the ambient model. -/
theorem checkCP_mp_code {vf : Formula} {gs : List Formula} {H F u w : V}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hF : IsWord F) (hAccept : acceptM F ≠ 0) (hClosed : instM F 0 = F)
    (hu : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), u, impM H F] = 1)
    (hw : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), w, H] = 1) :
    (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), mpWordM F u w, F] = 1 := by
  obtain ⟨huWord, huEntry⟩ := input_leaf hu
  obtain ⟨hwWord, hwEntry⟩ := input_leaf hw
  apply accept_of_entry hv hvs (mpWordM_word huWord hwWord).1 hF
  simpa only [zero_add] using
    (entry_mp_code hF hAccept hClosed huWord hwWord (hasAt_self _) le_rfl
      (fun _ _ hAt hFuel => entry_leaf hAt huEntry hFuel)
      (fun _ _ hAt hFuel => entry_leaf hAt hwEntry hFuel))

/-- A modus ponens node combines two independently checked closed words in the model. -/
theorem checkCP_mp {vf F G : Formula} {gs : List Formula} {k u w : V}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hG : G.noParam = true) (hGs : G.scope ≤ 1)
    (hu : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), u, atM (.imp F G) k] = 1)
    (hw : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), w, atM F k] = 1) :
    (checkCP false (gsCode gs)).eval
      ![(wordnum vf.encode : V), mpWordM (atM G k) u w, atM G k] = 1 := by
  exact checkCP_mp_code hv hvs (isWord_atM G k)
    (by rw [acceptM_atM hG]; exact _root_.one_ne_zero) (instM_atM_zero hG hGs k) hu hw

/-- Specialize an accepted universal certificate at a model-valued numeral code. -/
theorem checkCP_spec_code {vf : Formula} {gs : List Formula} {E F n u : V}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hF : IsWord F) (hAccept : acceptM F ≠ 0) (hClosed : instM F 0 = F)
    (hE : byteM E 0 = 54) (hn : IsWord n) (hNum : numerM n ≠ 0)
    (hInst : instM (sliceM E 1 (wlen E)) (numerM n - 1) = F)
    (hu : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), u, E] = 1) :
    (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), specWordM F n u, F] = 1 := by
  obtain ⟨huWord, huEntry⟩ := input_leaf hu
  apply accept_of_entry hv hvs (specWordM_word huWord).1 hF
  simpa only [zero_add] using
    (entry_spec_code hF hAccept hClosed hE hn hNum hInst huWord (hasAt_self _) le_rfl
      (fun _ _ hAt hFuel => entry_leaf hAt huEntry hFuel))

/-- Specialize a fixed universally quantified certificate at the model's binary numeral. -/
theorem checkCP_spec_word {vf H : Formula} {gs : List Formula} {word : Bytes} (k : V)
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2) (hH : H.noParam = true) (hs : H.scope ≤ 1)
    (hword : decode word vf gs false = some (.all H)) :
    (checkCP false (gsCode gs)).eval
      ![(wordnum vf.encode : V), specWordM (atM H k) (numcodeM k) (wordnum word : V),
        atM H k] = 1 := by
  have hw := (isWord_cast (V := V) word).1
  have hout := (specWordM_word (F := atM H k) (n := numcodeM k) hw).1
  apply accept_of_entry hv hvs hout (isWord_atM H k)
  have hentry := word_leaf (V := V) hword
  rw [← atM_closed (G := .all H) (Nat.sub_eq_zero_of_le hs) k] at hentry
  simpa only [Lob.Formula.instantiate_var0 hs, zero_add] using
    (entry_spec (H := H) (k := k) (a := 0)
      (f := wlen (specWordM (atM (H.instantiate (.var 0)) k) (numcodeM k) (wordnum word : V))) hH
      (by simpa only [Lob.Formula.instantiate_var0 hs] using hs) hw
      (hasAt_self _)
      le_rfl (fun _ _ hAt hFuel => entry_leaf hAt hentry hFuel))

/-- Print a formula with two free slots filled by numerals of the model. -/
noncomputable def at₂M (F : Formula) (n k : V) : V :=
  fPrintM [some (numcodeM n), some (numcodeM k)] 0 F

private theorem numeralSlots (n k : V) :
    BlockSlots [some (numcodeM n), some (numcodeM k)] :=
  blockSlots_fillFirst (blockSlots_single (isBlock_numcodeM n)) (isBlock_numcodeM k)

theorem isWord_at₂M (F : Formula) (n k : V) : IsWord (at₂M F n k) :=
  isWord_fPrintM (numeralSlots n k).wordSlots 0 F

theorem acceptM_at₂M {F : Formula} (hF : F.noParam = true) (n k : V) :
    acceptM (at₂M F n k) = 1 :=
  acceptAtP_fPrintM (numeralSlots n k) (fNoParam_of_noParam hF)

theorem instM_at₂M_zero {F : Formula} (hF : F.noParam = true) (hs : F.scope ≤ 2) (n k : V) :
    instM (at₂M F n k) 0 = at₂M F n k := by
  unfold at₂M
  rw [instM_fPrintM (numeralSlots n k) (fNoParam_of_noParam hF)]
  exact fPrintM_append_of_scope [some (numcodeM n), some (numcodeM k)] [some (numcodeM 0)]
    (by simpa using hs)

private theorem instM_atM_all_body {F : Formula} (hF : F.noParam = true) (n k : V) :
    instM (sliceM (atM (.all F) k) 1 (wlen (atM (.all F) k))) n = at₂M F n k := by
  have hSlots : BlockSlots [none, some (numcodeM k)] :=
    fun i c h => by
      cases i with
      | zero => simp at h
      | succ i => exact blockSlots_single (isBlock_numcodeM k) i c h
  rw [sliceM_atM_all, fPrintM_succ [some (numcodeM k)] 0 F,
    instM_fPrintM hSlots (fNoParam_of_noParam hF)]
  rfl

/-- A fixed certificate of `∀ k ∀ n, F(n,k)` can be specialized at both model numerals. -/
theorem checkCP_spec_two_word {vf F : Formula} {gs : List Formula} {word : Bytes} (n k : V)
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2) (hF : F.noParam = true) (hs : F.scope ≤ 2)
    (hword : decode word vf gs false = some (.all (.all F))) :
    (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V),
      specWordM (at₂M F n k) (numcodeM n)
        (specWordM (atM (.all F) k) (numcodeM k) (wordnum word : V)), at₂M F n k] = 1 := by
  have hNum := numerM_numcodeM_ne_zero n
  refine checkCP_spec_code hv hvs (isWord_at₂M F n k)
    (by rw [acceptM_at₂M hF]; exact _root_.one_ne_zero) (instM_at₂M_zero hF hs n k)
    (byteM_atM_all F k) (isWord_numcodeM n) hNum ?_ ?_
  · rw [instM_atM_all_body hF, at₂M, numerM_spec hNum]; rfl
  · exact checkCP_spec_word k hv hvs hF (Nat.sub_le_sub_right hs 1) hword

/-- Printing an instance costs a fixed affine function of the binary length. -/
theorem wlen_atM_le (F : Formula) (k : V) :
    wlen (atM F k) ≤ ((formulaPrinter 0 F).lam.a : V) + ((formulaPrinter 0 F).lam.d : V) * ‖k‖ := by
  have h := printerM_len k (isWord_one (V := V)) (formulaPrinter 0 F)
  rw [printerM_formulaPrinter, Lob.formulaPrinter_m, Nat.cast_zero, zero_mul, add_zero] at h
  exact h

end Model

/-- One fixed proof, specialized at `k`, followed by one copy of the supplied certificate. -/
noncomputable def transformM {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F G : Formula) (word : Bytes) (k w : V) : V :=
  mpWordM (atM G k) (specWordM (atM (.imp F G) k) (numcodeM k) (wordnum word : V)) w

private def instanceP {n : ℕ} (F : Formula) (k : Fn n) : Fn n :=
  .call₂ instP (wordC F.encode) k

private def mpNodeP {n : ℕ} (endCode u v : Fn n) : Fn n :=
  .cat (wordC b!"1") (.cat (.call₁ HexProg.xfieldP endCode) (.cat u v))

private def specNodeP {n : ℕ} (endCode numeral u : Fn n) : Fn n :=
  .cat (wordC b!"2")
    (.cat (.call₁ HexProg.xfieldP endCode) (.cat (.call₁ HexProg.xfieldP numeral) u))

/-- Prefix a modus ponens node. Its inputs are the end code and the two certificates. -/
def modusPonensP : Fn 3 := mpNodeP (.var 0) (.var 1) (.var 2)

theorem eval_modusPonensP {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (F u v : V) :
    modusPonensP.eval ![F, u, v] = mpWordM F u v := by
  simp only [modusPonensP, mpNodeP, mpWordM, Fn.eval_cat, Fn.eval_call₁, Fn.eval_var, eval_wordC,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rfl

/-- The body of a universal end instantiated at the model numeral in slot zero. -/
def specializationEndP : Fn 2 :=
  let E : Fn 2 := .var 1
  .call₂ instP (.call₃ sliceP E .one E.len) (.var 0)

theorem eval_specializationEndP {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n E : V) :
    specializationEndP.eval ![n, E] = instM (sliceM E 1 (wlen E)) n := by
  simp only [specializationEndP, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_one, Fn.eval_len, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- Prefix a specialization node. Its inputs are the value, universal end and certificate. -/
def specializeCodeP : Fn 3 :=
  let n : Fn 3 := .var 0
  let E : Fn 3 := .var 1
  specNodeP (.call₂ specializationEndP n E) (.call₁ numcodeP n) (.var 2)

theorem eval_specializeCodeP {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n E u : V) :
    specializeCodeP.eval ![n, E, u] =
      specWordM (instM (sliceM E 1 (wlen E)) n) (numcodeM n) u := by
  simp only [specializeCodeP, specNodeP, specWordM, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_var, eval_wordC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    eval_specializationEndP]
  rfl

/-- Specialize a fixed certificate at one model numeral. -/
def specializeP (F : Formula) (word : Bytes) : Fn 1 :=
  specNodeP (instanceP F (.var 0)) (.call₁ numcodeP (.var 0)) (wordC word)

theorem eval_specializeP {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {F : Formula} (hF : F.noParam = true) (word : Bytes) (k : V) :
    (specializeP F word).eval ![k] = specWordM (atM F k) (numcodeM k) (wordnum word : V) := by
  simp only [specializeP, specNodeP, instanceP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_var, Matrix.cons_val_zero, eval_wordC]
  change specWordM (instM (wordnum F.encode : V) k) (numcodeM k) (wordnum word : V) = _
  rw [instM_cast_atM hF]

theorem specializeP_accept {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {vf F : Formula} {gs : List Formula} {word : Bytes} (k : V)
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2) (hF : F.noParam = true) (hs : F.scope ≤ 1)
    (hword : decode word vf gs false = some (.all F)) :
    (checkCP false (gsCode gs)).eval
      ![(wordnum vf.encode : V), (specializeP F word).eval ![k], atM F k] = 1 := by
  rw [eval_specializeP hF]
  exact checkCP_spec_word k hv hvs hF hs hword

/-- The exact end code for a two-slot instance, with inputs in slot order. -/
def at₂P (F : Formula) : Fn 2 :=
  let allF := instanceP (.all F) (.var 1)
  .call₂ instP (.call₃ sliceP allF .one allF.len) (.var 0)

theorem eval_at₂P {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {F : Formula} (hF : F.noParam = true) (n k : V) : (at₂P F).eval ![n, k] = at₂M F n k := by
  simp only [at₂P, instanceP, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var, Fn.eval_one, Fn.eval_len,
    eval_wordC, Matrix.cons_val_zero, Matrix.cons_val_one]
  change instM (sliceM (instM (wordnum (Formula.all F).encode : V) k) 1
    (wlen (instM (wordnum (Formula.all F).encode : V) k))) n = _
  rw [instM_cast_atM (G := .all F) hF, instM_atM_all_body hF]

/-- Print both specialization nodes around a fixed certificate of `∀ k ∀ n, F(n,k)`. -/
def specializeTwoP (F : Formula) (word : Bytes) : Fn 2 :=
  let n : Fn 2 := .var 0
  let k : Fn 2 := .var 1
  specNodeP (.call₂ (at₂P F) n k) (.call₁ numcodeP n)
    (.call₁ (specializeP (.all F) word) k)

theorem eval_specializeTwoP {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {F : Formula} (hF : F.noParam = true) (word : Bytes) (n k : V) :
    (specializeTwoP F word).eval ![n, k] =
      specWordM (at₂M F n k) (numcodeM n)
        (specWordM (atM (.all F) k) (numcodeM k) (wordnum word : V)) := by
  simp only [specializeTwoP, specNodeP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, eval_wordC, eval_at₂P hF,
    eval_specializeP (F := .all F) hF]
  rfl

/-- Apply a fixed binary implication to an accepted instance in both slots. -/
def transformAt₂P (F G : Formula) (word : Bytes) : Fn 3 :=
  let n : Fn 3 := .var 0
  let k : Fn 3 := .var 1
  mpNodeP (.call₂ (at₂P G) n k) (.call₂ (specializeTwoP (.imp F G) word) n k) (.var 2)

theorem transformAt₂P_accept {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {vf F G : Formula} {gs : List Formula} {word : Bytes} (n k w : V)
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hs : (Formula.imp F G).scope ≤ 2) (hn : (Formula.imp F G).noParam = true)
    (hword : decode word vf gs false = some (.all (.all (.imp F G))))
    (hw : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), w, at₂M F n k] = 1) :
    (checkCP false (gsCode gs)).eval
      ![(wordnum vf.encode : V), (transformAt₂P F G word).eval ![n, k, w], at₂M G n k] = 1 := by
  have hG := (Bool.and_eq_true_iff.mp hn).2
  have hGs := (Nat.le_max_right _ _).trans hs
  simp only [transformAt₂P, mpNodeP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, eval_wordC,
    eval_at₂P hG, eval_specializeTwoP hn]
  exact checkCP_mp_code hv hvs (isWord_at₂M G n k)
    (by rw [acceptM_at₂M hG]; exact _root_.one_ne_zero) (instM_at₂M_zero hG hGs n k)
    (checkCP_spec_two_word n k hv hvs hn hs hword) hw

/-- The primitive-recursive certificate map, with inputs budget and certificate word. -/
def transformP (F G : Formula) (word : Bytes) : Fn 2 :=
  let k : Fn 2 := .var 0
  let specialized := Fn.call₁ (specializeP (.imp F G) word) k
  mpNodeP (instanceP G k) specialized (.var 1)

/-- The two-input program uses distinct input slots for the two certificate words. -/
def transformTwoP (F G B : Formula) (word : Bytes) : Fn 3 :=
  mpNodeP (instanceP B (.var 0)) (.call₂ (transformP F (.imp G B) word) (.var 0) (.var 1)) (.var 2)

theorem eval_transformP {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {F G : Formula} (hn : (Formula.imp F G).noParam = true) (word : Bytes) (k w : V) :
    (transformP F G word).eval ![k, w] = transformM F G word k w := by
  have hG := (Bool.and_eq_true_iff.mp hn).2
  simp only [transformP, mpNodeP, instanceP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, eval_wordC, eval_specializeP hn]
  change mpWordM (instM (wordnum G.encode : V) k)
    (specWordM (atM (.imp F G) k) (numcodeM k) (wordnum word : V)) w = _
  rw [instM_cast_atM hG, transformM]

theorem eval_transformTwoP {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {F G B : Formula} (hn : (Formula.imp F (.imp G B)).noParam = true) (word : Bytes) (k w v : V) :
    (transformTwoP F G B word).eval ![k, w, v] =
      mpWordM (atM B k) (transformM F (.imp G B) word k w) v := by
  have hB := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hn).2).2
  simp only [transformTwoP, mpNodeP, instanceP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, eval_wordC]
  change mpWordM (instM (wordnum B.encode : V) k)
    ((transformP F (.imp G B) word).eval ![k, w]) v = _
  rw [instM_cast_atM hB, eval_transformP hn]

/-- Certificate transformation with no bound on either the input or the output. -/
theorem transformM_accept {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {vf F G : Formula} {gs : List Formula} {word : Bytes} {k w : V}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hs : (Formula.imp F G).scope ≤ 1) (hn : (Formula.imp F G).noParam = true)
    (hword : decode word vf gs false = some (.all (.imp F G)))
    (hw : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), w, atM F k] = 1) :
    (checkCP false (gsCode gs)).eval
      ![(wordnum vf.encode : V), transformM F G word k w, atM G k] = 1 :=
  checkCP_mp hv hvs (Bool.and_eq_true_iff.mp hn).2 ((Nat.le_max_right _ _).trans hs)
    (checkCP_spec_word k hv hvs hn hs hword) hw

/-- The fixed overhead of specialization followed by modus ponens. -/
def transformCost (F G : Formula) (word : Bytes) : Cost :=
  let premise := (formulaPrinter 0 (.imp F G)).lam
  let endCode := (formulaPrinter 0 G).lam
  ⟨word.length + 7 + 2 * (premise.a + endCode.a), 14 + 2 * (premise.d + endCode.d), 1⟩

/-- Exactly one input word contributes to the length bound. -/
theorem transformM_length {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F G : Formula) (word : Bytes) (k w : V) (hw : IsWord w) :
    wlen (transformM F G word k w) ≤ wlen w + ((transformCost F G word).a : V) +
      ((transformCost F G word).d : V) * ‖k‖ := by
  obtain ⟨hSpec, hSpecLen⟩ := specWordM_word (F := atM (.imp F G) k) (n := numcodeM k)
    (isWord_cast (V := V) word).1
  rw [transformM, (mpWordM_word hSpec hw).2, hSpecLen, (isWord_cast (V := V) word).2]
  have hG := wlen_atM_le G k
  have hImp := wlen_atM_le (.imp F G) k
  have hNum := wlen_numcodeM_le k
  simp only [transformCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 1 + (2 * (((formulaPrinter 0 G).lam.a : V) + ((formulaPrinter 0 G).lam.d : V) * ‖k‖) + 1) +
        (1 + (2 * (((formulaPrinter 0 (.imp F G)).lam.a : V) +
          ((formulaPrinter 0 (.imp F G)).lam.d : V) * ‖k‖) + 1) +
          (2 * (7 * ‖k‖ + 1) + 1) + (word.length : V)) + wlen w := by
        gcongr
    _ = _ := by ring

/-- Beyond the explicit overhead threshold, a half-budget input yields a full-budget word. -/
theorem transformM_fits {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F G : Formula) (word : Bytes) (k w : V) (hw : IsWord w) (hLen : wlen w ≤ k / 2)
    (hk : (Scheme.thresh 2 (transformCost F G word).a (transformCost F G word).d : V) ≤ k) :
    wlen (transformM F G word k w) ≤ k := by
  have hOverhead := thresholdM (h := 2) (by decide) hk
  have hBudget : k / 2 + k / 2 ≤ k := by
    rw [← two_mul]
    exact Arithmetic.mul_div_le k 2
  exact (transformM_length F G word k w hw).trans
    ((add_assoc _ _ _).le.trans ((add_le_add hLen hOverhead).trans hBudget))

/-- A second modus ponens combines a second input with the result of the first transformation. -/
theorem transformTwoM_accept {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {vf F G B : Formula} {gs : List Formula} {word : Bytes} {k w v : V}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hs : (Formula.imp F (.imp G B)).scope ≤ 1) (hn : (Formula.imp F (.imp G B)).noParam = true)
    (hword : decode word vf gs false = some (.all (.imp F (.imp G B))))
    (hw : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), w, atM F k] = 1)
    (hg : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), v, atM G k] = 1) :
    (checkCP false (gsCode gs)).eval
      ![(wordnum vf.encode : V), mpWordM (atM B k) (transformM F (.imp G B) word k w) v,
        atM B k] = 1 :=
  checkCP_mp hv hvs (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hn).2).2
    ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hs))
    (transformM_accept hv hvs hs hn hword hw) hg

/-- The second input adds its length and the final modus ponens header. -/
theorem transformTwoM_length {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F G B : Formula) (word : Bytes) (k w v : V) (hw : IsWord w) (hv : IsWord v) :
    let cost := transformCost F (.imp G B) word
    let endCode := (formulaPrinter 0 B).lam
    wlen (mpWordM (atM B k) (transformM F (.imp G B) word k w) v) ≤ wlen w + wlen v +
      ((cost.a + 2 + 2 * endCode.a : ℕ) : V) + ((cost.d + 2 * endCode.d : ℕ) : V) * ‖k‖ := by
  dsimp only
  have hSpec := (specWordM_word (F := atM (.imp F (.imp G B)) k) (n := numcodeM k)
    (isWord_cast (V := V) word).1).1
  have hWord : IsWord (transformM F (.imp G B) word k w) := (mpWordM_word hSpec hw).1
  rw [(mpWordM_word hWord hv).2]
  have hB := wlen_atM_le B k
  have hLength := transformM_length F (.imp G B) word k w hw
  push_cast
  calc
    _ ≤ 1 + (2 * (((formulaPrinter 0 B).lam.a : V) + ((formulaPrinter 0 B).lam.d : V) * ‖k‖) + 1) +
        (wlen w + ((transformCost F (.imp G B) word).a : V) +
          ((transformCost F (.imp G B) word).d : V) * ‖k‖) + wlen v := by
        gcongr
    _ = _ := by ring

end CDEBot.Arith.CertProg
