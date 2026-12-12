import CDEBot.Arith.TextFold
import CDEBot.Arith.StackModel
import CDEBot.Arith.TableTransport

/-!
# Success conditions for the model text reader (M22b)

A successful prefix test splits the input into the recognized prefix and a word suffix.
The line reader stores words at each occupied position of its stack.
-/

namespace CDEBot.Arith.TextModel

open CDEBot.Bytes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC WireProg
open SubstProg (nthM)
open TextProg (foldWordRP lineStep lenLP linesP atP stripPrefixP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem sliceM_prefix {w : V} (hw : IsWord w) (n : V) :
    sliceM w 0 n = prefM w (min (wlen w) n) := by
  have he : ∀ j ≤ wlen w, sliceGM j w (pair 0 n) = prefM w (min j n) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp [prefM_zero hw]
    case succ j ih =>
      intro hj
      have hj' := succ_le_iff_lt.mp hj
      rw [sliceGM_succ, ih hj'.le]
      by_cases h : j < n
      · rw [ite_eq_left ⟨zero_le, h⟩, min_eq_left h.le, min_eq_left (succ_le_iff_lt.mpr h),
          prefM_succ hw hj']
      · have hn := le_of_not_gt h
        rw [ite_eq_right (fun he => h he.2), min_eq_right hn,
          min_eq_right (hn.trans le_self_add)]
  rw [sliceM_eq, he _ le_rfl]

/-- If a word has the recognized prefix, the rest is also a word. -/
theorem atP_prefix {w pre : V} (hw : IsWord w) (h : atP.eval ![w, 0, pre] ≠ 0) :
    ∃ rest, IsWord rest ∧ w = wcat pre rest := by
  have hslice : sliceM w 0 (wlen pre) = pre := by
    by_contra he
    apply h
    have he' : sliceP.eval ![w, (0 : V), wlen pre] ≠ pre := he
    simp [atP, he']
  have hs := congrArg wlen ((sliceM_prefix hw (wlen pre)).symm.trans hslice)
  rw [wlen_prefM hw (min_le_left ..)] at hs
  have hlen : wlen pre ≤ wlen w := by rw [← hs]; exact min_le_left ..
  obtain ⟨_, hrest, _, _, hsplit⟩ := sliceM_split hw hlen
  exact ⟨_, hrest, by simpa only [hslice] using hsplit.symm⟩

/-- Success of the installed prefix stripper witnesses the prefix decomposition. -/
theorem stripPrefixP_prefix {w pre : V} (hw : IsWord w)
    (h : stripPrefixP.eval ![pre, w] ≠ 0) : ∃ rest, IsWord rest ∧ w = wcat pre rest := by
  apply atP_prefix hw
  intro hz
  exact h (by simp [stripPrefixP, hz])

/-- A request for a different initial byte makes a nonempty prefix test fail. -/
theorem atP_first_byte {w pre : V} (hw : IsWord w) (hp : IsWord pre)
    (hn : 0 < wlen pre) (h : byteM w 0 ≠ byteM pre 0) : atP.eval ![w, 0, pre] = 0 := by
  by_contra hn'
  obtain ⟨r, hr, he⟩ := atP_prefix hw hn'
  apply h
  rw [he, byteM_wcat_left hp hr hn]

/-- A stack of standard finite length can be read as a list of model elements. -/
theorem exists_stackM_of_len (n : ℕ) (s : V) (h : lenLP.eval ![s] = (n : V)) :
    ∃ l : List V, l.length = n ∧ s = stackM l := by
  induction n generalizing s with
  | zero =>
    have hz : s = 0 := by
      have he : lenLP.eval ![s] ≤ (0 : V) := by rw [h, Nat.cast_zero]
      simpa using (lenLP_le_iff_dropM_eq_zero s 0).mp he
    exact ⟨[], rfl, hz⟩
  | succ n ih =>
    have hn : s ≠ 0 := by
      intro e
      have he : lenLP.eval ![(0 : V)] = 0 := lenLP_stackM ([] : List V)
      rw [e, he, Nat.cast_succ] at h
      exact (ne_of_gt (lt_of_lt_of_le one_pos le_add_self)) h.symm
    let a := π₁ (s - 1)
    let rest := π₂ (s - 1)
    have he : s = pair a rest + 1 := CertProg.eq_pair_of_ne_zero hn
    have hr : lenLP.eval ![rest] = (n : V) := by
      rw [he, lenLP_push, Nat.cast_succ] at h
      exact add_right_cancel h
    obtain ⟨l, hl, hl'⟩ := ih rest hr
    exact ⟨a :: l, by simp [hl], by simpa only [stackM_cons, hl'] using he⟩

private def WordRows (rows : V) : Prop :=
  rows ≠ 0 ∧ ∀ i < lenLP.eval ![rows], IsWord (nthM i rows)

private noncomputable def rowLen (s : V) : V := lenLP.eval ![s]

private instance rowLen_definable : 𝚺ᴬ₁-Function₁ (rowLen : V → V) :=
  (Fn.defined₁ lenLP (fun _ => rfl)).to_definable

private theorem wordRows_push {w rows : V} (hw : IsWord w)
    (h : ∀ i < lenLP.eval ![rows], IsWord (nthM i rows)) : WordRows (pair w rows + 1) := by
  refine ⟨ne_of_gt (lt_of_lt_of_le one_pos le_add_self), fun i hi => ?_⟩
  rcases eq_zero_or_pos i with rfl | hip
  · simpa using hw
  obtain ⟨j, hj⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr hip)
  have hj' : i = j + 1 := by simpa only [zero_add, add_comm (1 : V) j] using hj
  rw [hj', SubstProg.nthM_push_succ]
  rw [lenLP_push, hj'] at hi
  exact h j (lt_of_add_lt_add_right hi)

private theorem lineStep_wordRows {w b : V} (h : WordRows w) (hb : b < 256) :
    WordRows (lineStep.eval ![w, b]) := by
  obtain ⟨hw, hall⟩ := h
  let s := π₁ (w - 1)
  let rows := π₂ (w - 1)
  have he : w = pair s rows + 1 := CertProg.eq_pair_of_ne_zero hw
  have hS : IsWord s := by
    have h0 : (0 : V) < lenLP.eval ![w] := by
      rw [he, lenLP_push]
      exact lt_of_le_of_lt zero_le (lt_add_one _)
    simpa only [he, SubstProg.nthM_push_zero] using hall 0 h0
  have hR (j : V) (hj : j < lenLP.eval ![rows]) : IsWord (nthM j rows) := by
    have hlt : j + 1 < lenLP.eval ![w] := by rw [he, lenLP_push]; exact add_lt_add_left hj 1
    simpa only [he, SubstProg.nthM_push_succ] using hall (j + 1) hlt
  by_cases hnl : b = (newline.toNat : V)
  · have he' : lineStep.eval ![w, b] = pair 1 w + 1 := by
      simp [lineStep, ReadProg.pushP, hnl]
    rw [he']
    exact wordRows_push isWord_one hall
  · have he' : lineStep.eval ![w, b] = pair (wcat (256 + b) s) rows + 1 := by
      simp [lineStep, ReadProg.pushP, hnl, s, rows]
    rw [he']
    exact wordRows_push (isWord_wcat (byte_word hb).1 hS) hR

/-- Every in-bounds row of a model line stack is a word. -/
theorem nthM_linesP_word (t : V) {i : V} (hi : i < lenLP.eval ![linesP.eval ![t]]) :
    IsWord (nthM i (linesP.eval ![t])) := by
  have he : ∀ j, WordRows (foldSuffixM lineStep j t (pair 1 0 + 1)) := by
    intro j
    induction j using ISigma1.pi1_succ_induction
    · unfold WordRows
      change 𝚷ᴬ₁.DefinablePred (fun j =>
        let s := foldSuffixM lineStep j t (pair 1 0 + 1)
        s ≠ 0 ∧ ∀ i < rowLen s, IsWord (nthM i s))
      definability
    case zero =>
      rw [foldSuffixM_zero]
      apply wordRows_push isWord_one
      intro i hi
      have h : lenLP.eval ![(0 : V)] = 0 := lenLP_stackM ([] : List V)
      rw [h] at hi
      exact (not_lt_of_ge zero_le hi).elim
    case succ j ih =>
      rw [foldSuffixM_succ]
      exact lineStep_wordRows ih (byteM_lt _ _)
  have hs : linesP.eval ![t] = foldSuffixM lineStep (wlen t) t (pair 1 0 + 1) := rfl
  rw [hs] at hi ⊢
  exact (he _).2 i hi

end CDEBot.Arith.TextModel
