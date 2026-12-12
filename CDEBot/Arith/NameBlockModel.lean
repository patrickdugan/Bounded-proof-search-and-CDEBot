import CDEBot.Arith.IterationModel
import CDEBot.Arith.NameProg
import CDEBot.Arith.RunModel

/-!
# The scanner reads a model name as one closed term

The naming fold builds a closed numeral, decimal, or concatenation term at each step. These
blocks are read and copied by the instance machine even at model-sized counters.
-/

namespace CDEBot.Arith.InstProg

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open LadderProg (iterateM iterateM_zero iterateM_succ)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem run_tag (b : UInt8) (t td fs : V)
    (h48 : b.toNat ≠ 48) (ha : Machine.tArity b.toNat < 5) :
    runA (NM (t + 1) td fs) (wordnum [b] : V) = NM (t + (Machine.tArity b.toNat : V)) td fs := by
  rw [runA_byte, mstep_NM_tc _ _ _ _ h48 ha]

private theorem out_tag (b : UInt8) (t td fs : V) {c : V} (hc : IsWord c)
    (h48 : b.toNat ≠ 48) (ha : Machine.tArity b.toNat < 5) :
    outA (NM (t + 1) td fs) (wordnum [b] : V) c = (wordnum [b] : V) := by
  rw [outA_byte _ _ hc, pieceM_NM_tc _ _ _ _ h48 ha]
  simp [wordnum]

/-- A decimal tag followed by a closed block is a closed block. -/
theorem IsBlock.dec {u : V} (hu : IsBlock u) : IsBlock (wcat (wordnum [54] : V) u) := by
  have ht := (isWord_cast (V := V) [54]).1
  have hrun (t td fs : V) : runA (NM (t + 1) td fs) (wordnum [54] : V) = NM (t + 1) td fs := by
    rw [run_tag 54 _ _ _ (by decide) (by decide)]
    norm_num [Machine.tArity]
  refine ⟨isWord_wcat ht hu.1, fun t td fs => ⟨?_, fun c hc => ?_⟩⟩
  · rw [runA_wcat ht hu.1, hrun, (hu.2 t td fs).1]
  · rw [outA_wcat ht hu.1 _ hc, out_tag 54 _ _ _ hc (by decide) (by decide), hrun,
      (hu.2 t td fs).2 c hc]

/-- A concatenation tag followed by two closed blocks is a closed block. -/
theorem IsBlock.cat {u w : V} (hu : IsBlock u) (hw : IsBlock w) :
    IsBlock (wcat (wordnum [53] : V) (wcat u w)) := by
  have ht := (isWord_cast (V := V) [53]).1
  have hs := isWord_wcat hu.1 hw.1
  have hrun (t td fs : V) : runA (NM (t + 1) td fs) (wordnum [53] : V) =
      NM (t + 1 + 1) td fs := by
    rw [run_tag 53 _ _ _ (by decide) (by decide)]
    simp only [show Machine.tArity (53 : UInt8).toNat = 2 by decide, Nat.cast_ofNat]
    rw [add_assoc, show (1 : V) + 1 = 2 by norm_num]
  refine ⟨isWord_wcat ht hs, fun t td fs => ⟨?_, fun c hc => ?_⟩⟩
  · rw [runA_wcat ht hs, hrun, runA_wcat hu.1 hw.1, (hu.2 (t + 1) td fs).1, (hw.2 t td fs).1]
  · rw [outA_wcat ht hs _ hc, out_tag 53 _ _ _ hc (by decide) (by decide), hrun,
      outA_wcat hu.1 hw.1 _ hc, (hu.2 (t + 1) td fs).2 c hc, (hu.2 (t + 1) td fs).1,
      (hw.2 t td fs).2 c hc]

private theorem nameChunk_block (w : V) : IsBlock (NameProg.nameChunkP.eval ![w]) := by
  let d := DecProg.canonP.eval ![w]
  have h : NameProg.nameChunkP.eval ![w] = if d = 0 then numcodeM w else
      wcat (wordnum [54] : V) (numcodeM (d - 1)) := by
    simp [NameProg.nameChunkP, d, numcodeM, eval_wordC]
  rw [h]
  split
  · exact isBlock_numcodeM w
  · exact (isBlock_numcodeM _).dec

/-- The naming program outputs a closed term block, including for sources of model length. -/
theorem nameM_block (w : V) : IsBlock (NameProg.nameM w) := by
  let s := pair w (numcodeM (1 : V))
  have h : ∀ j : V, IsBlock (π₂ (iterateM NameProg.nameStepP j s)) := by
    intro j
    induction j using ISigma1.pi1_succ_induction
    · unfold IsBlock
      definability
    case zero => simpa [s] using isBlock_numcodeM (1 : V)
    case succ j ih =>
      rw [iterateM_succ]
      let a := iterateM NameProg.nameStepP j s
      change IsBlock (π₂ (NameProg.nameStepP.eval ![a]))
      by_cases hlen : wlen (π₁ a) = 0
      · have he : π₂ (NameProg.nameStepP.eval ![a]) = π₂ a := by
          simp [NameProg.nameStepP, hlen]
        rw [he]
        exact ih
      · have hh := (show IsBlock (π₂ a) from ih).cat
          (nameChunk_block (π₁ (NameProg.leadRunP.eval ![π₁ a])))
        have e : π₂ (NameProg.nameStepP.eval ![a]) =
            wcat (wordnum [53] : V) (wcat (π₂ a)
              (NameProg.nameChunkP.eval ![π₁ (NameProg.leadRunP.eval ![π₁ a])])) := by
          simp [NameProg.nameStepP, hlen, eval_wordC]
        rw [e]
        exact hh
  have he := eval_cast₁ (V := V) numcodeP 1
  rw [numcodeP_nat, Nat.cast_one] at he
  simpa [s, NameProg.nameM, NameProg.nameP, iterateM, numcodeM, eval_wordC, ← he] using h (wlen w)

end CDEBot.Arith.InstProg
