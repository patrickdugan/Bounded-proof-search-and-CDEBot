import CDEBot.Arith.Inst

/-!
# The internal equations of `inst` and the graphs of `d` and `inst` (M18)

In every model `V` of `IΣ₁`:

* **Horner's rule** for numeral codes (`numcodeM_zero`, `numcodeM_horner`): `num(0) = ⌜0⌝` and
  `num(n) = ⌜(SS0 ·⌝ ⁀ num(⌊n/2⌋) ⁀ ⌜0⌝ or ⌜S0⌝` for `n > 0`, the last by the parity of `n`;
* **the instance equation** (`instM_formula`): for a fixed formula `F` and every `k`,
  `inst(⌜F⌝, k)` is the concatenation of the fixed pieces of `F` with `num(k)` in the free slot.

The proofs are internal: Horner's rule by `Σ₁` induction in `V`, the instance equation by
absoluteness of the scan of a standard word (`eval_cast`) and an induction on its length.

In ℕ the two equations give `numcodeP_nat` and `instP_nat`. Registry entries `4` and `5`
(`dGraph`, `instGraph`) are the graphs of the programs `dP` and `instP`; they are correct in ℕ
and meet every law `GraphProvider` asks of them.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
open CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)

namespace InstProg

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Absoluteness -/

/-- **A program commutes with the embedding of ℕ** (Σ₁ absoluteness). -/
theorem eval_cast {k : ℕ} (e : Fn k) (v : Fin k → ℕ) :
    ((e.eval v : ℕ) : V) = e.eval (fun i => (v i : V)) :=
  DefinedFunction.shigmaOne_absolute_func V (Fn.eval_defined e) (Fn.eval_defined e) v

theorem eval_cast₁ (e : Fn 1) (a : ℕ) : ((e.eval ![a] : ℕ) : V) = e.eval ![(a : V)] := by
  rw [eval_cast]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  rfl

theorem eval_cast₂ (e : Fn 2) (a b : ℕ) :
    ((e.eval ![a, b] : ℕ) : V) = e.eval ![(a : V), (b : V)] := by
  rw [eval_cast]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i <;> rfl

theorem eval_wordC {k : ℕ} (w : Bytes) (v : Fin k → V) :
    (wordC w : Fn k).eval v = (wordnum w : V) := by
  have key : ∀ (w : Bytes) (acc : Fn k) (m : ℕ), acc.eval v = (m : V) →
      (w.foldl (fun acc c => Fn.add (.mul c256 acc) (.num c.toNat)) acc).eval v =
        ((w.foldl (fun n c => 256 * n + c.toNat) m : ℕ) : V) := by
    intro w
    induction w with
    | nil => intro acc m h; exact h
    | cons c w ih =>
      intro acc m h
      apply ih
      simp only [Fn.eval_add, Fn.eval_mul, Fn.eval_num, h, c256]
      push_cast
      norm_num
  exact key w .one 1 (by simp)

/-! ## Numeral codes -/

/-- Horner's rule on the top `s` bits of `n`, in `V`. -/
noncomputable def numGM (s n : V) : V := numG.eval ![s, n]

/-- **The code of the numeral `n̄`**, in `V`. -/
noncomputable def numcodeM (n : V) : V := numcodeP.eval ![n]

instance numGM_defined : 𝚺ᴬ₁-Function₂ (numGM : V → V → V) via numG.graph := .mk fun v ↦ by
  have e : (fun i : Fin 2 => v i.succ) = ![v 1, v 2] := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i <;> rfl
  simp [Fn.graph_iff, e, numGM]

instance numGM_definable : 𝚺ᴬ₁-Function₂ (numGM : V → V → V) := numGM_defined.to_definable

theorem eval_lenB {k : ℕ} (f : Fn k) (v : Fin k → V) : (lenB f).eval v = ‖f.eval v‖ := by
  simp only [lenB, Fn.eval_ite, Fn.eval_add, Fn.eval_log2, Fn.eval_one, Fn.eval_zero,
    length_eq_binaryLength]
  by_cases h : f.eval v = 0
  · simp [h]
  · simp [h, pos_iff_ne_zero.mpr h]

theorem numcodeM_eq (n : V) : numcodeM n = numGM ‖n‖ n := by
  simp [numcodeM, numGM, numcodeP, eval_lenB]

theorem numGM_zero (n : V) : numGM 0 n = (wordnum [49] : V) := by
  simp [numGM, numG, eval_wordC]

theorem numGM_succ (s n : V) : numGM (s + 1) n =
    TrialC.wcat (TrialC.wcat (wordnum [51, 52, 50, 50, 49] : V) (numGM s n))
      (if n / Exp.exp (‖n‖ - 1 - s) % 2 = 0 then (wordnum [49] : V)
        else (wordnum [50, 49] : V)) := by
  simp [numGM, numG, digP, bitP, eval_wordC, eval_lenB]

theorem length_half {n : V} (hn : 0 < n) : ‖n‖ = ‖n / 2‖ + 1 := by
  have e := div_add_mod n 2
  rcases mod_two n with h | h
  · rw [h, add_zero] at e
    have hq : 0 < n / 2 := pos_iff_ne_zero.mpr fun h0 => by
      rw [h0, mul_zero] at e
      exact hn.ne' e.symm
    conv_lhs => rw [← e]
    exact length_two_mul_of_pos hq
  · rw [h] at e
    conv_lhs => rw [← e]
    exact length_two_mul_add_one _

theorem bit_succ (n j : V) : n / Exp.exp (j + 1) % 2 = n / 2 / Exp.exp j % 2 := by
  rw [exp_succ, Arithmetic.div_mul]

theorem numGM_half {n : V} (hn : 0 < n) : ∀ s, s ≤ ‖n / 2‖ → numGM s n = numGM s (n / 2) := by
  have hl := length_half hn
  intro s
  induction s using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; rw [numGM_zero, numGM_zero]
  case succ s ih =>
    intro hs
    obtain ⟨t, ht⟩ := exists_add_of_le hs
    rw [numGM_succ, numGM_succ, ih (le_trans (le_add_of_nonneg_right zero_le_one) hs), hl, ht]
    have e1 : s + 1 + t + 1 - 1 - s = t + 1 := by
      rw [add_tsub_cancel_right, show s + 1 + t = s + (t + 1) by ring, add_tsub_cancel_left]
    have e2 : s + 1 + t - 1 - s = t := by
      rw [show s + 1 + t = s + t + 1 by ring, add_tsub_cancel_right, add_tsub_cancel_left]
    rw [e1, e2, bit_succ]

/-- **Horner's rule for numeral codes**, the base case. -/
theorem numcodeM_zero : numcodeM (0 : V) = (wordnum [49] : V) := by
  rw [numcodeM_eq, length_zero, numGM_zero]

/-- **Horner's rule for numeral codes** in every model of `IΣ₁`. -/
theorem numcodeM_horner {n : V} (hn : 0 < n) :
    numcodeM n = TrialC.wcat (TrialC.wcat (wordnum [51, 52, 50, 50, 49] : V) (numcodeM (n / 2)))
      (if n % 2 = 0 then (wordnum [49] : V) else (wordnum [50, 49] : V)) := by
  have hl := length_half hn
  rw [numcodeM_eq, hl, numGM_succ, hl, add_tsub_cancel_right, tsub_self, exp_zero,
    Arithmetic.div_one, numGM_half hn _ le_rfl, ← numcodeM_eq]

/-! ## The instance equation -/

/-- The value of a piece, with `c` for the substituted term. -/
noncomputable def pval (c : V) : Machine.Piece → V
  | none => c
  | some w => (wordnum w : V)

/-- The concatenation of pieces, with `c` for the substituted term. -/
noncomputable def joinM (c : V) (ps : List Machine.Piece) : V :=
  ps.foldl (fun acc p => TrialC.wcat acc (pval c p)) 1

theorem joinM_append_singleton (c : V) (ps : List Machine.Piece) (p : Machine.Piece) :
    joinM c (ps ++ [p]) = TrialC.wcat (joinM c ps) (pval c p) := by
  simp [joinM, List.foldl_append]

theorem pieceP_cast (s : Machine.St) (b : UInt8) (c : V) :
    pieceP.eval ![((encS s : ℕ) : V), ((b.toNat : ℕ) : V), c] = pval c (Machine.step s b).2 := by
  simp only [pieceP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, ← eval_cast₂ litFlagP, ← eval_cast₂ litCodeP,
    litCodeP_nat, step_snd]
  by_cases h : s.err = false ∧ s.iv = true ∧ b.toNat = 46 ∧ s.vl ≠ 0 ∧ s.va = s.td
  · have h0 : litFlagP.eval ![encS s, b.toNat] = 0 := (litFlagP_nat s b).mpr h
    simp only [h0, Nat.cast_zero, ↓reduceIte]
    simp [h, pval]
  · have h0 : litFlagP.eval ![encS s, b.toNat] ≠ 0 := fun h' => h ((litFlagP_nat s b).mp h')
    have h0' : ((litFlagP.eval ![encS s, b.toNat] : ℕ) : V) ≠ 0 := by exact_mod_cast h0
    simp [h0', h, pval]

/-- **The output on a standard word**, by induction on the number of bytes read. -/
theorem outP_eq (w : Bytes) (c : V) : ∀ p ≤ w.length,
    outP.eval ![(p : V), (wordnum w : V), c] = joinM c (Machine.runP Machine.init (w.take p))
  | 0, _ => by simp [outP, joinM]
  | p + 1, hp => by
    have e1 : outP.eval ![((p + 1 : ℕ) : V), (wordnum w : V), c] =
        TrialC.wcat (outP.eval ![(p : V), (wordnum w : V), c])
          (pieceP.eval ![scanP.eval ![(p : V), (wordnum w : V)],
            byteP.eval ![(wordnum w : V), (p : V)], c]) := by
      rw [Nat.cast_succ]
      simp [outP]
    rw [e1, outP_eq w c p (by omega), ← eval_cast₂ scanP, ← eval_cast₂ byteP,
      scanP_nat w p (by omega), byteP_nat w (by omega), pieceP_cast,
      List.take_succ_eq_append_getElem (by omega), Machine.runP_append, Machine.runP_cons,
      Machine.runP_nil, joinM_append_singleton]

/-- `inst(a, k)` in `V`. -/
noncomputable def instM (a k : V) : V := instP.eval ![a, k]

/-- `inst(a, k)` on a word the machine accepts. -/
theorem instM_eq (w : Bytes) (h : Machine.accepts (Machine.runS Machine.init w)) (k : V) :
    instM (wordnum w : V) k = joinM (numcodeM k) (Machine.runP Machine.init w) := by
  have h1 : wordTestP.eval ![wordnum w] ≠ 0 := by
    rw [Ne, wordTestP_nat]
    simp
  have h1' : ((wordTestP.eval ![wordnum w] : ℕ) : V) ≠ 0 := by exact_mod_cast h1
  have h2 : acceptAtP.eval ![wordnum w] = 1 := by
    rw [acceptAtP_nat]
    simp [h]
  simp only [instM, instP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← eval_cast₁ wordTestP, ← eval_cast₁ acceptAtP,
    ← eval_cast₁ lenP, lenP_nat, h2, h1', ↓reduceIte, Nat.cast_one, Arithmetic.one_ne_zero]
  rw [outP_eq w _ w.length le_rfl, List.take_length]
  rfl

theorem fNoParam_of_noParam : ∀ {F : Formula}, F.noParam = true → Abstract.fNoParam F := by
  have ht : ∀ {t : Term}, t.noParam = true → Abstract.tNoParam t := by
    intro t
    induction t <;>
      simp_all [Term.noParam, Abstract.tNoParam]
  intro F
  induction F <;> simp_all [Formula.noParam, Abstract.fNoParam]

/-- **The instance equation** in every model of `IΣ₁`: for a fixed formula `F` without template
arguments and every `k`, `inst(⌜F⌝, k)` concatenates the fixed pieces of the encoding of `F`,
with `num(k)` for each occurrence of the free slot. -/
theorem instM_formula (F : Formula) (hF : F.noParam = true) (k : V) :
    instM (wordnum F.encode : V) k = joinM (numcodeM k) (Machine.runP Machine.init F.encode) :=
  instM_eq _ ((Machine.accepts_iff _).mpr ⟨F, Abstract.readFormulaAll_encode
    (fNoParam_of_noParam hF)⟩) k

end Model

/-! ## Values in ℕ -/

section Nat

open TrialC

theorem numcodeP_nat (k : ℕ) : numcodeP.eval ![k] = wordnum (Term.num k).encode := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h := numcodeM_zero (V := ℕ)
      rw [fcast_nat] at h
      change numcodeP.eval ![0] = _ at h
      rw [h, Term.num]
      rfl
    · have h := numcodeM_horner (V := ℕ) hk
      simp only [fcast_nat, fdiv_nat, fmod_nat, fofNat_nat] at h
      have ih' : numcodeP.eval ![k / 2] = wordnum (Term.num (k / 2)).encode := ih _ (by omega)
      rw [show numcodeM (k / 2) = numcodeP.eval ![k / 2] from rfl, ih'] at h
      have hnum : Term.num k = .add (.mul Term.two (Term.num (k / 2)))
          (if k % 2 = 1 then .succ .zero else .zero) := by
        rw [Term.num]
        simp only [Nat.pos_iff_ne_zero.mp hk, ↓reduceIte]
      change numcodeM k = _
      rw [h, hnum]
      rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
      · simp only [h2, ↓reduceIte, wcat_nat, catCode_wordnum, zero_ne_one]
        rfl
      · simp only [h2, ↓reduceIte, wcat_nat, catCode_wordnum, Nat.one_ne_zero]
        rfl

theorem pval_nat (C : Bytes) (p : Machine.Piece) : pval (wordnum C : ℕ) p = wordnum (p.getD C) := by
  cases p <;> simp [pval]

theorem joinM_nat (C : Bytes) (ps : List Machine.Piece) :
    joinM (wordnum C : ℕ) ps = wordnum (Machine.render C ps) := by
  have key : ∀ (ps : List Machine.Piece) (u : Bytes),
      ps.foldl (fun acc p => TrialC.wcat acc (pval (wordnum C : ℕ) p)) (wordnum u) =
        wordnum (u ++ Machine.render C ps) := by
    intro ps
    induction ps with
    | nil => intro u; simp
    | cons p ps ih =>
      intro u
      rw [List.foldl_cons, pval_nat, wcat_nat, catCode_wordnum, ih, Machine.render_cons,
        List.append_assoc]
  have := key ps []
  simp only [List.nil_append] at this
  exact this

/-- **`instP` computes `inst` in ℕ.** -/
theorem instP_nat (a k : ℕ) : instP.eval ![a, k] = instcode a k := by
  rw [Machine.instcode_eq]
  rcases hd : decodeWord a with _ | w
  · have h1 : wordTestP.eval ![a] = 0 := (wordTestP_nat a).mpr hd
    simp [instP, h1]
  · obtain rfl : a = wordnum w := (wordnum_decodeWord hd).symm
    by_cases hacc : Machine.accepts (Machine.runS Machine.init w)
    · have h := instM_eq (V := ℕ) w hacc k
      simp only [fcast_nat] at h
      simp only [hacc, ↓reduceIte]
      change instM (wordnum w) k = _
      rw [h, show numcodeM k = numcodeP.eval ![k] from rfl, numcodeP_nat, joinM_nat]
    · have h1 : wordTestP.eval ![wordnum w] ≠ 0 := by
        rw [Ne, wordTestP_nat]
        simp
      have h2 : acceptAtP.eval ![wordnum w] = 0 := by
        rw [acceptAtP_nat]
        simp [hacc]
      simp [instP, h1, h2, hacc]

/-- **`dP` computes `d` in ℕ.** -/
theorem dP_nat (a : ℕ) : dP.eval ![a] = instcode a a := by
  simp [dP, instP_nat]

end Nat

end InstProg

/-! ## Registry entries `4` and `5` -/

open InstProg

/-- The graph of `d`, as a Σ₁ formula. -/
def dDef : 𝚺ᴬ₁.Semisentence 2 := dP.graph

/-- The graph of `inst`, as a Σ₁ formula. -/
def instDef : 𝚺ᴬ₁.Semisentence 3 := instP.graph

theorem dDefines : Defines dDef (fun u => instcode (u 0) (u 0)) :=
  Defines.of_eval (fun M _ _ => ⟨dP.eval, fun w => Fn.graph_iff dP w⟩)
    (fun w => (Fn.graph_iff dP w).trans (by
      have e : (fun i : Fin 1 => w i.succ) = ![w 1] := by
        funext i
        refine Fin.cases ?_ (fun j => j.elim0) i
        rfl
      rw [e, dP_nat]
      rfl))

theorem instDefines : Defines instDef (fun u => instcode (u 0) (u 1)) :=
  Defines.of_eval (fun M _ _ => ⟨instP.eval, fun w => Fn.graph_iff instP w⟩)
    (fun w => (Fn.graph_iff instP w).trans (by
      have e : (fun i : Fin 2 => w i.succ) = ![w 1, w 2] := by
        funext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i <;> rfl
      rw [e, instP_nat]
      rfl))

/-- Registry entry `4`: the graph of `d`. -/
def dGraph : Formula := graphOf dDef

/-- Registry entry `5`: the graph of `inst`. -/
def instGraph : Formula := graphOf instDef

theorem dGraph_spec (a v : ℕ) : dGraph.Holds (env [a, v]) ↔ v = instcode a a :=
  holds_graphOf dDefines [a] rfl v

theorem instGraph_spec (a b v : ℕ) : instGraph.Holds (env [a, b, v]) ↔ v = instcode a b :=
  holds_graphOf instDefines [a, b] rfl v

theorem dGraph_laws : EntryLaws 4 dGraph := entryLaws_graphOf rfl dDefines

theorem instGraph_laws : EntryLaws 5 instGraph := entryLaws_graphOf rfl instDefines

end CDEBot.Arith
