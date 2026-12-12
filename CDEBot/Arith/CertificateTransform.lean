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
open TrialC InstProg SubstProg
open TrialA (Fn)
open TrProg (gsCode)

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A modus ponens node combines two independently checked closed words in the model. -/
theorem checkCP_mp {vf F G : Formula} {gs : List Formula} {k u w : V}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hG : G.noParam = true) (hGs : G.scope ≤ 1)
    (hu : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), u, atM (.imp F G) k] = 1)
    (hw : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), w, atM F k] = 1) :
    (checkCP false (gsCode gs)).eval
      ![(wordnum vf.encode : V), mpWordM (atM G k) u w, atM G k] = 1 := by
  obtain ⟨huWord, huEntry⟩ := input_leaf hu
  obtain ⟨hwWord, hwEntry⟩ := input_leaf hw
  have hout := (mpWordM_word (F := atM G k) huWord hwWord).1
  apply accept_of_entry hv hvs hout (isWord_atM G k)
  simpa only [zero_add] using
    (entry_mp (H := F) (a := 0) (f := wlen (mpWordM (atM G k) u w)) hG hGs huWord hwWord
      (hasAt_self _) le_rfl (fun _ _ hAt hFuel => entry_leaf hAt huEntry hFuel)
      (fun _ _ hAt hFuel => entry_leaf hAt hwEntry hFuel))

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

/-- The primitive-recursive certificate map, with inputs budget and certificate word. -/
def transformP (F G : Formula) (word : Bytes) : Fn 2 :=
  let k : Fn 2 := .var 0
  let specialized := Fn.cat (wordC b!"2")
    (.cat (.call₁ HexProg.xfieldP (instanceP (.imp F G) k))
      (.cat (.call₁ HexProg.xfieldP (.call₁ numcodeP k)) (wordC word)))
  mpNodeP (instanceP G k) specialized (.var 1)

/-- The two-input program uses distinct input slots for the two certificate words. -/
def transformTwoP (F G B : Formula) (word : Bytes) : Fn 3 :=
  mpNodeP (instanceP B (.var 0)) (.call₂ (transformP F (.imp G B) word) (.var 0) (.var 1)) (.var 2)

theorem eval_transformP {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {F G : Formula} (hn : (Formula.imp F G).noParam = true) (word : Bytes) (k w : V) :
    (transformP F G word).eval ![k, w] = transformM F G word k w := by
  have hG := (Bool.and_eq_true_iff.mp hn).2
  simp only [transformP, mpNodeP, instanceP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, eval_wordC]
  change mpWordM (instM (wordnum G.encode : V) k)
    (specWordM (instM (wordnum (Formula.imp F G).encode : V) k) (numcodeM k) (wordnum word : V)) w = _
  rw [instM_cast_atM hG, instM_cast_atM hn, transformM]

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
