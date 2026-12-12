import CDEBot.Arith.LadderProg
import CDEBot.Arith.TextModel
import CDEBot.Arith.ValueProg
import CDEBot.Statements.Surface.Name

/-!
# The naming fold as a program (M21b)

The program reads successive maximal runs of digits or nondigits. A canonical decimal run is
encoded as a decimal-printing term, and all other runs are encoded as numerals of their word codes.
-/

namespace CDEBot.Arith.NameProg

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (wordC numcodeP b2n byteP_nat eval_wordC_nat catCode_wordnum)
open TextProg (digitC digitC_nat scanP scanP_nat dropWordP sliceP_end_nat)
open WireProg (byteAt sliceP sliceP_nat optN)
open LadderProg (iterateP iterateP_zero iterateP_head)
open TrialC (fsub_nat wlen_wordnum)

/-- A single naming chunk (input the word code of a run). -/
def nameChunkP : Fn 1 :=
  let d : Fn 1 := .call₁ DecProg.canonP (.var 0)
  .ite d (.cat (wordC b!"6") (.call₁ numcodeP (.sub d .one))) (.call₁ numcodeP (.var 0))

theorem nameChunkP_nat (w : Bytes) :
    nameChunkP.eval ![wordnum w] = wordnum (chunk w).encode := by
  simp only [nameChunkP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_cat, Fn.eval_sub, Fn.eval_var,
    Fn.eval_one, Matrix.cons_val_zero, DecProg.canonP_nat, fsub_nat, chunk]
  rcases readCanonical w with _ | n
  · simp [optN, InstProg.numcodeP_nat]
  · simp [optN, InstProg.numcodeP_nat, eval_wordC_nat, wcat_nat, catCode_wordnum, Term.encode]

/-- The complement of the ASCII digit test. -/
def nondigitC : Fn 1 := .ite (.call₁ digitC (.var 0)) .zero .one

private theorem nondigitC_nat (c : UInt8) : nondigitC.eval ![c.toNat] = b2n (!isDigit c) := by
  cases h : isDigit c <;> simp [nondigitC, digitC_nat, h]

/-- Split the word into its first maximal byte-class run and the remaining suffix. -/
def leadRunP : Fn 1 :=
  let w : Fn 1 := .var 0
  let n : Fn 1 := .ite (.call₁ digitC (byteAt w .zero))
    (.call₂ (scanP digitC) w .zero) (.call₂ (scanP nondigitC) w .zero)
  .pr (.call₃ sliceP w .zero n) (dropWordP w n)

private theorem leadRunP_nat (c : UInt8) (w : Bytes) :
    leadRunP.eval ![wordnum (c :: w)] =
      let a := (c :: w).takeWhile (fun b => isDigit b == isDigit c)
      pair (wordnum a) (wordnum ((c :: w).drop a.length)) := by
  have hb := byteP_nat (c :: w) (p := 0) (by simp)
  have hd := scanP_nat digitC_nat (c :: w) 0
  have hn := scanP_nat nondigitC_nat (c :: w) 0
  have hdrop (i : ℕ) : ((c :: w).drop i).take ((c :: w).length - i) = (c :: w).drop i := by
    rw [← List.length_drop, List.take_length]
  simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add, List.drop_zero] at hd hn
  simp only [leadRunP, dropWordP, Fn.eval_pr, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁,
    Fn.eval_ite, Fn.eval_var, Fn.eval_zero, Fn.eval_len, Matrix.cons_val_zero, byteAt, hb,
    List.getElem_cons_zero, digitC_nat, hd, hn, wlen_wordnum, sliceP_nat,
    List.drop_zero, Nat.sub_zero, hdrop]
  cases h : isDigit c <;> simp [h, take_length_takeWhile]

/-- Consume one maximal run and append its naming chunk to the syntax accumulator. -/
def nameStepP : Fn 1 :=
  let s : Fn 1 := .var 0
  let w : Fn 1 := .fst s
  let t : Fn 1 := .snd s
  let run : Fn 1 := .call₁ leadRunP w
  .ite (.len w)
    (.pr (.snd run) (.cat (wordC b!"5") (.cat t (.call₁ nameChunkP (.fst run))))) s

private theorem nameStepP_cons (c : UInt8) (w : Bytes) (t : Term) :
    nameStepP.eval ![pair (wordnum (c :: w)) (wordnum t.encode)] =
      let a := (c :: w).takeWhile (fun b => isDigit b == isDigit c)
      pair (wordnum ((c :: w).drop a.length)) (wordnum (.cat t (chunk a) : Term).encode) := by
  simp [nameStepP, leadRunP_nat, nameChunkP_nat, eval_wordC_nat, wlen_wordnum,
    wcat_nat, catCode_wordnum, Term.encode]

private theorem nameStepP_nil (t : Term) :
    nameStepP.eval ![pair (wordnum []) (wordnum t.encode)] =
      pair (wordnum []) (wordnum t.encode) := by
  simp only [nameStepP, Fn.eval_ite, Fn.eval_len, Fn.eval_fst, Fn.eval_var, Matrix.cons_val_zero,
    pi₁_pair, wlen_wordnum, List.length_nil, ↓reduceIte]

private theorem nameIter_nat (f : ℕ) (w : Bytes) (t : Term) (h : w.length ≤ f) :
    π₂ ((iterateP nameStepP).eval ![f, pair (wordnum w) (wordnum t.encode)]) =
      wordnum ((runs w).foldl (fun s a => Term.cat s (chunk a)) t).encode := by
  induction f generalizing w t with
  | zero =>
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
    simp [iterateP_zero, runs.eq_1]
  | succ f ih =>
    rw [iterateP_head]
    cases w with
    | nil => rw [nameStepP_nil, ih [] t (by simp)]
    | cons c w =>
      let a := (c :: w).takeWhile (fun b => isDigit b == isDigit c)
      have ha : ((c :: w).drop a.length).length ≤ f := by
        dsimp [a]
        simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
          List.drop_succ_cons, List.length_drop] at h ⊢
        omega
      rw [nameStepP_cons, ih _ _ ha, runs.eq_2, List.foldl_cons]

/-- **`name`** on source codes (input the word code). -/
def nameP : Fn 1 :=
  .snd (.call₂ (iterateP nameStepP) (.len (.var 0)) (.pr (.var 0) (wordC (Term.num 1).encode)))

theorem nameP_nat (w : Bytes) :
    nameP.eval ![wordnum w] = wordnum (name w).encode := by
  simpa [nameP, eval_wordC_nat, wlen_wordnum, name] using
    nameIter_nat w.length w (Term.num 1) le_rfl


/-! ## The naming fold inside a model -/

section Model

open scoped FFL.FirstOrder.Bounding
open TrialC (IsWord wcat wlen prefM byteM isWord_one wcat_one_left wcat_one_right
  wcat_assoc isWord_wcat wlen_wcat prefM_zero)
open WireProg (sliceM)
open ValueProg (IsValueBlock)
open TextModel (sliceM_split prefM_at_join scanP_zero_bounds word_eq_one_of_wlen_zero)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem nameChunk_value (u : V) : IsValueBlock (nameChunkP.eval ![u]) u := by
  let d := TrialC.rdec u
  have hc : DecProg.canonP.eval ![u] = if d ≠ 0 ∧ TrialC.dec (d - 1) = u then d else 0 :=
    DecProg.canonP_eval u
  by_cases h : d ≠ 0 ∧ TrialC.dec (d - 1) = u
  · rw [ite_eq_left h] at hc
    have hd : nameChunkP.eval ![u] =
        wcat ((wordnum [54] : ℕ) : V) (InstProg.numcodeM (d - 1)) := by
      simp [nameChunkP, hc, h.1, InstProg.eval_wordC, InstProg.numcodeM]
    rw [hd]
    simpa only [h.2] using (ValueProg.numcodeM_value (d - 1)).dec
  · rw [ite_eq_right h] at hc
    have hd : nameChunkP.eval ![u] = InstProg.numcodeM u := by
      simp [nameChunkP, hc, InstProg.numcodeM]
    rw [hd]
    exact ValueProg.numcodeM_value u

/-- The two parts of the next run split are nonempty on the left and shorter on the right. -/
private theorem leadRunM_split {w : V} (hw : IsWord w) (hl : 0 < wlen w) :
    let r := leadRunP.eval ![w]
    IsWord (π₁ r) ∧ IsWord (π₂ r) ∧ 0 < wlen (π₁ r) ∧ wcat (π₁ r) (π₂ r) = w := by
  let n := if digitC.eval ![byteM w 0] = 0 then (scanP nondigitC).eval ![w, 0]
    else (scanP digitC).eval ![w, 0]
  have hn : 0 < n ∧ n ≤ wlen w := by
    unfold n
    split
    · rename_i h
      have hp : nondigitC.eval ![byteM w 0] ≠ 0 := by simp [nondigitC, h]
      exact scanP_zero_bounds nondigitC hw hl hp
    · exact scanP_zero_bounds digitC hw hl ‹_›
  have hr : leadRunP.eval ![w] = pair (sliceM w 0 n) (sliceM w n (wlen w)) := by
    have hb : InstProg.byteP.eval ![w, 0] = byteM w 0 := rfl
    simp [leadRunP, WireProg.byteAt, hb, n, dropWordP, sliceM]
  have h := sliceM_split hw hn.2
  simp only [hr, pi₁_pair, pi₂_pair]
  exact ⟨h.1, h.2.1, h.2.2.1.symm ▸ hn.1, h.2.2.2.2⟩

private theorem nameStepM_eq {w t : V} (hl : 0 < wlen w) :
    let r := leadRunP.eval ![w]
    nameStepP.eval ![pair w t] =
      pair (π₂ r) (wcat ((wordnum [53] : ℕ) : V) (wcat t (nameChunkP.eval ![π₁ r]))) := by
  simp [nameStepP, hl.ne', InstProg.eval_wordC]

private def nameStateP : Fn 2 :=
  .call₂ (iterateP nameStepP) (.var 0) (.pr (.var 1) (wordC (Term.num 1).encode))

private noncomputable def nameStateM (j w : V) : V := nameStateP.eval ![j, w]

private instance nameStateM_definable :
    𝚺ᴬ₁-Function₂ (nameStateM : V → V → V) :=
  (Fn.defined₂ nameStateP (fun _ _ => rfl)).to_definable

private theorem nameStateM_zero (w : V) :
    nameStateM 0 w = pair w (InstProg.numcodeM 1) := by
  have h := InstProg.eval_cast₁ (V := V) numcodeP 1
  rw [InstProg.numcodeP_nat, Nat.cast_one] at h
  simp [nameStateM, nameStateP, iterateP, InstProg.eval_wordC, InstProg.numcodeM, ← h]

private theorem nameStateM_succ (j w : V) :
    nameStateM (j + 1) w = nameStepP.eval ![nameStateM j w] := by
  simp [nameStateM, nameStateP, iterateP, InstProg.eval_wordC]

private theorem nameStateM_inv (w : V) (hw : IsWord w) :
    ∀ j ≤ wlen w,
      let r := nameStateM j w
      let rem := π₁ r
      let pref := prefM w (wlen w - wlen rem)
      IsWord rem ∧ j + wlen rem ≤ wlen w ∧ wcat pref rem = w ∧ IsValueBlock (π₂ r) pref := by
  intro j
  induction j using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro _
    simp only [nameStateM_zero, pi₁_pair, pi₂_pair, zero_add, tsub_self, prefM_zero hw]
    exact ⟨hw, le_rfl, wcat_one_left hw, ValueProg.numcodeM_value 1⟩
  case succ j ih =>
    intro hj
    obtain ⟨hW, hbound, hjoint, hval⟩ := ih (le_trans (le_self_add : j ≤ j + 1) hj)
    let rem := π₁ (nameStateM j w)
    let pref := prefM w (wlen w - wlen rem)
    have he : nameStateM j w = pair rem (π₂ (nameStateM j w)) := (pair_unpair _).symm
    by_cases hz : wlen rem = 0
    · have hn : nameStepP.eval ![nameStateM j w] = nameStateM j w := by
        simp [nameStepP, show wlen (π₁ (nameStateM j w)) = 0 from hz]
      rw [nameStateM_succ, hn]
      exact ⟨hW, by simpa only [show wlen (π₁ (nameStateM j w)) = 0 from hz, add_zero]
        using hj, hjoint, hval⟩
    · have hl : 0 < wlen rem := pos_iff_ne_zero.mpr hz
      let run := leadRunP.eval ![rem]
      obtain ⟨hA, hB, hL, hS⟩ := leadRunM_split hW hl
      have hn := nameStepM_eq (t := π₂ (nameStateM j w)) hl
      rw [nameStateM_succ, he, hn]
      simp only [pi₁_pair, pi₂_pair]
      have hP : IsWord pref := (TrialC.prefM_spec hw tsub_le_self).1
      have hwA : IsWord (wcat pref (π₁ run)) := isWord_wcat hP hA
      have heq : wcat (wcat pref (π₁ run)) (π₂ run) = w := by
        rw [wcat_assoc hP hA hB, hS]
        exact hjoint
      have hlw : wlen w = wlen (wcat pref (π₁ run)) + wlen (π₂ run) := by
        rw [← heq, wlen_wcat hwA hB]
      have hp : prefM w (wlen w - wlen (π₂ run)) = wcat pref (π₁ run) := by
        rw [hlw, add_tsub_cancel_right]
        conv_lhs => rw [← heq]
        exact prefM_at_join hwA hB
      have hb : (j + 1) + wlen (π₂ run) ≤ wlen w := by
        have hr : wlen (π₁ run) + wlen (π₂ run) = wlen rem := by
          rw [← wlen_wcat hA hB, hS]
        calc j + 1 + wlen (π₂ run) ≤ j + wlen (π₁ run) + wlen (π₂ run) :=
              (add_le_add_iff_right _).mpr ((add_le_add_iff_left j).mpr (pos_iff_one_le.mp hL))
          _ = j + wlen rem := by rw [add_assoc, hr]
          _ ≤ wlen w := hbound
      rw [hp]
      exact ⟨hB, hb, heq, hval.cat (nameChunk_value (π₁ run))⟩

/-- The naming program of M21b in any model of arithmetic. -/
noncomputable def nameM (w : V) : V := nameP.eval ![w]

theorem nameM_value {w : V} (hw : IsWord w) : IsValueBlock (nameM w) w := by
  obtain ⟨hr, hb, hj, h⟩ := nameStateM_inv w hw (wlen w) le_rfl
  let rem := π₁ (nameStateM (wlen w) w)
  let pref := prefM w (wlen w - wlen rem)
  have hl : wlen rem = 0 :=
    le_antisymm ((add_le_add_iff_left (wlen w)).mp (by simpa only [add_zero] using hb))
      _root_.zero_le
  have he := word_eq_one_of_wlen_zero hr hl
  have hp : wcat pref 1 = w := (congrArg (wcat pref) he).symm.trans hj
  have hP : IsWord pref := (TrialC.prefM_spec hw tsub_le_self).1
  rw [wcat_one_right hP] at hp
  change IsValueBlock _ pref at h
  rw [hp] at h
  simpa [nameStateM, nameStateP, nameM, nameP, InstProg.eval_wordC] using h

/-- **Literal retraction in a model**: evaluation of the emitted name gives the original word. -/
theorem tevalM_nameM {w : V} (hw : IsWord w) : ValueProg.tevalM (nameM w) = w :=
  (nameM_value hw).teval

private theorem nameStateM_after_end {j w t : V} (h : nameStateM j w = pair 1 t) :
    ∀ d, nameStateM (j + d) w = pair 1 t := by
  intro d
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using h
  case succ d ih =>
    rw [← add_assoc, nameStateM_succ, ih]
    simp [nameStepP, TrialC.wlen_one]

/-- Once a finite sequence of runs consumes the word, its accumulator is the final name. -/
theorem nameM_of_iterate {w t j : V} (hw : IsWord w)
    (h : (iterateP nameStepP).eval ![j, pair w (wordnum (Term.num 1).encode : V)] = pair 1 t) :
    nameM w = t := by
  have he : nameStateM j w = pair 1 t := by
    simpa [nameStateM, nameStateP, InstProg.eval_wordC] using h
  have ho : nameM w = π₂ (nameStateM (wlen w) w) := by
    simp [nameM, nameP, nameStateM, nameStateP, InstProg.eval_wordC]
  rw [ho]
  rcases le_total j (wlen w) with hj | hj
  · obtain ⟨d, hd⟩ := le_iff_exists_add.mp hj
    rw [hd, nameStateM_after_end he, pi₂_pair]
  · obtain ⟨hr, hb, _, _⟩ := nameStateM_inv w hw (wlen w) le_rfl
    let s := nameStateM (wlen w) w
    have hlen : wlen (π₁ s) = 0 :=
      le_antisymm ((add_le_add_iff_left (wlen w)).mp (by simpa only [add_zero] using hb))
        _root_.zero_le
    have hh : s = pair 1 (π₂ s) := by
      rw [← word_eq_one_of_wlen_zero hr hlen, pair_unpair]
    obtain ⟨d, hd⟩ := le_iff_exists_add.mp hj
    rw [hd, nameStateM_after_end hh] at he
    exact (pair_ext_iff.mp he).2

end Model

end CDEBot.Arith.NameProg
