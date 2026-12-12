import CDEBot.Arith.TextProg
import CDEBot.Arith.WireModel

/-!
# Word splits and byte-run bounds in models (M21d)

A nonempty run advances the naming fold. These facts apply to words and positions of a model,
including positions beyond all standard naturals.
-/

namespace CDEBot.Arith.TextModel

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open WireProg (sliceM sliceM_hasAt)
open TextProg (scanP scanStep foldWordRG foldWordRP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Reading a prefix of a concatenation up to the join recovers its first word. -/
theorem prefM_at_join {a b : V} (ha : IsWord a) (hb : IsWord b) :
    prefM (wcat a b) (wlen a) = a := by
  rw [prefM, wlen_wcat ha hb, add_tsub_cancel_left, wcat_eq ha hb,
    div_mul_add_self _ _ (pow256_pos _), div_pow256_wlen hb,
    tsub_add_cancel_of_le (one_le_of_isWord ha)]

/-- Splitting a word at a valid position gives two words with the corresponding lengths. -/
theorem sliceM_split {w n : V} (hw : IsWord w) (hn : n ≤ wlen w) :
    let a := sliceM w 0 n
    let b := sliceM w n (wlen w)
    IsWord a ∧ IsWord b ∧ wlen a = n ∧ wlen b = wlen w - n ∧ wcat a b = w := by
  let p := prefM w n
  let d := wlen w - n
  let s := pow256 d + w % pow256 d
  have hpd : IsWord p ∧ wlen p = n := prefM_spec hw hn
  have hsd : IsWord s ∧ wlen s = d :=
    isWord_iff_split rfl (mod_lt _ (pow256_pos _))
  have hcat : wcat p s = w := by
    rw [wcat_eq hpd.1 hsd.1, hsd.2]
    change (p - 1) * pow256 d + (pow256 d + w % pow256 d) = w
    rw [← add_assoc, ← add_one_mul, tsub_add_cancel_of_le (one_le_of_isWord hpd.1)]
    change (w / pow256 d) * pow256 d + w % pow256 d = w
    rw [mul_comm, div_add_mod]
  have ha : sliceM w 0 n = p := by
    rw [← hpd.2, ← zero_add (wlen p), ← hcat]
    exact sliceM_hasAt hpd.1 (hasAt_wcat_left hpd.1 hsd.1)
  have hb : sliceM w n (wlen w) = s := by
    have hlen : n + wlen s = wlen w := by rw [hsd.2, add_tsub_cancel_of_le hn]
    rw [← hlen, ← hpd.2, ← hcat]
    exact sliceM_hasAt hsd.1 (hasAt_wcat_right hpd.1 hsd.1)
  dsimp only
  rw [ha, hb]
  exact ⟨hpd.1, hsd.1, hpd.2, hsd.2, hcat⟩

/-- A word of zero length is the empty word code. -/
theorem word_eq_one_of_wlen_zero {w : V} (hw : IsWord w) (h : wlen w = 0) : w = 1 := by
  have e := prefM_zero hw
  rw [← h, prefM_wlen] at e
  exact e

private def scanRunP (cls : Fn 1) : Fn 2 :=
  .call₃ (foldWordRG (scanStep cls)) (.var 0) (.var 1) .zero

private noncomputable def scanRunM (cls : Fn 1) (j w : V) : V :=
  (scanRunP cls).eval ![j, w]

private instance scanRunM_definable (cls : Fn 1) :
    𝚺ᴬ₁-Function₂ (scanRunM cls : V → V → V) :=
  (Fn.defined₂ (scanRunP cls) (fun _ _ => rfl)).to_definable

private theorem scanRunM_succ (cls : Fn 1) (j w : V) :
    scanRunM cls (j + 1) w =
      if cls.eval ![byteM w (wlen w - 1 - j)] = 0 then 0 else scanRunM cls j w + 1 := by
  simp [scanRunM, scanRunP, foldWordRG, scanStep, WireProg.byteAt, byteM]

private theorem scanRunM_le (cls : Fn 1) (w : V) : ∀ j, scanRunM cls j w ≤ j := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [scanRunM, scanRunP, foldWordRG]
  case succ j ih =>
    rw [scanRunM_succ]
    split
    · exact zero_le
    · exact (add_le_add_iff_right _).mpr ih

private theorem scanRunM_extend (cls : Fn 1) (n w : V) :
    ∀ j, scanRunM cls (n + j) w ≤ scanRunM cls n w + j := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih =>
    rw [← add_assoc, scanRunM_succ, ← add_assoc]
    split
    · exact zero_le
    · exact add_le_add_left ih 1

private theorem scanP_zero_eq_run (cls : Fn 1) {w : V} (hw : IsWord w) (hl : 0 < wlen w) :
    (scanP cls).eval ![w, 0] = scanRunM cls (wlen w) w := by
  have hs : WireProg.sliceP.eval ![w, 0, wlen w] = w := by
    change sliceM w 0 (wlen w) = w
    simpa using sliceM_hasAt hw (hasAt_self w)
  simp [scanP, hl, TextProg.dropWordP, hs, foldWordRP, scanRunM, scanRunP]

/-- A scan that consumes the whole word has checked every byte in the word. -/
theorem scanP_zero_all (cls : Fn 1) {w : V} (hw : IsWord w)
    (hscan : (scanP cls).eval ![w, 0] = wlen w) {i : V} (hi : i < wlen w) :
    cls.eval ![byteM w i] ≠ 0 := by
  intro hbad
  obtain ⟨j, hj⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr hi)
  have hlen : wlen w = j + 1 + i := by rw [hj]; ring
  have hidx : wlen w - 1 - j = i := by
    rw [hlen, show j + 1 + i = i + j + 1 by ring, add_tsub_cancel_right, add_tsub_cancel_right]
  have hzero : scanRunM cls (j + 1) w = 0 := by
    rw [scanRunM_succ, hidx, ite_eq_left hbad]
  have hle := scanRunM_extend cls (j + 1) w i
  rw [← hlen, hzero, zero_add, ← scanP_zero_eq_run cls hw (zero_le.trans_lt hi), hscan] at hle
  exact (not_le_of_gt hi) hle

/-- A scan from the left is bounded by the word length and advances when its first byte passes. -/
theorem scanP_zero_bounds (cls : Fn 1) {w : V} (hw : IsWord w) (hl : 0 < wlen w)
    (h : cls.eval ![byteM w 0] ≠ 0) :
    0 < (scanP cls).eval ![w, 0] ∧ (scanP cls).eval ![w, 0] ≤ wlen w := by
  have he := scanP_zero_eq_run cls hw hl
  have hle : (scanP cls).eval ![w, 0] ≤ wlen w := he.symm ▸ scanRunM_le cls w (wlen w)
  refine ⟨?_, hle⟩
  obtain ⟨j, hj⟩ := exists_add_of_le (pos_iff_one_le.mp hl)
  have hlen : wlen w = j + 1 := by rw [hj, add_comm]
  rw [he, hlen, scanRunM_succ]
  simp [hlen, h]

end CDEBot.Arith.TextModel
