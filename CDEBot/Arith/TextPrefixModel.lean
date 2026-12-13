import CDEBot.Arith.TextFold
import CDEBot.Arith.StackModel
import CDEBot.Arith.TableTransport

/-!
# Success conditions for the model text reader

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

/-- A request for a different initial byte makes a nonempty prefix test fail. -/
theorem atP_first_byte {w pre : V} (hw : IsWord w) (hp : IsWord pre)
    (hn : 0 < wlen pre) (h : byteM w 0 ≠ byteM pre 0) : atP.eval ![w, 0, pre] = 0 := by
  by_contra hn'
  obtain ⟨r, hr, he⟩ := atP_prefix hw hn'
  apply h
  rw [he, byteM_wcat_left hp hr hn]

end CDEBot.Arith.TextModel
