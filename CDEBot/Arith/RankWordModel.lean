import CDEBot.Arith.RankLocatorModel
import CDEBot.Arith.TextModel

/-!
# A printable model word occurs in the shortlex scan (M22c)

The value fold reads the alphabet indices in base 100. The installed digit printer recovers
the word by taking the last digit first and prepending each digit it reads.
-/

namespace CDEBot.Arith.RankProg

open CDEBot.Bytes CDEBot.Words
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open LadderProg (iterateM iterateM_head)
open InstProg (eval_cast₁ eval_wordC)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private def alphabetIndexP : List UInt8 → ℕ → Fn 1
  | [], n => .num n
  | b :: bs, n => InstProg.ifEq (.var 0) b.toNat (.num n) (alphabetIndexP bs (n + 1))

private theorem alphabetIndexP_nat (bs : List UInt8) (n : ℕ) (b : UInt8) :
    (alphabetIndexP bs n).eval ![b.toNat] = n + bs.idxOf b := by
  induction bs generalizing n with
  | nil => simp [alphabetIndexP]
  | cons a bs ih =>
    by_cases h : a = b
    · subst a
      simp [alphabetIndexP]
    · have hn : b.toNat ≠ a.toNat := fun e => h (UInt8.toNat_inj.1 e.symm)
      simp [alphabetIndexP, hn, List.idxOf_cons_ne _ h, ih, Nat.add_right_comm, Nat.add_assoc]

private theorem ascii_mem_alphabet (b : UInt8) (hl : 32 ≤ b.toNat) (hr : b.toNat ≤ 126) :
    b ∈ alphabet := by
  have h : (List.range' 32 95).all (fun n => decide (UInt8.ofNat n ∈ alphabet)) = true :=
    by decide
  have hb : b.toNat ∈ List.range' 32 95 := List.mem_range'_1.mpr ⟨hl, by omega⟩
  simpa using List.all_eq_true.mp h b.toNat hb

private noncomputable def digitM (b : V) : V := (alphabetIndexP alphabet 0).eval ![b]

private theorem digitM_reads (a i : V) (hl : 32 ≤ byteM a i) (hr : byteM a i ≤ 126) :
    digitM (byteM a i) < 100 ∧
      byteM (wordnum alphabet : V) (digitM (byteM a i)) = byteM a i := by
  obtain ⟨b, hb⟩ := HexProg.byteM_std a i
  rw [hb] at hl hr ⊢
  have hm := ascii_mem_alphabet b (by exact_mod_cast hl) (by exact_mod_cast hr)
  have hn : alphabet.idxOf b < alphabet.length := List.idxOf_lt_length_iff.mpr hm
  have hd : digitM (b.toNat : V) = (alphabet.idxOf b : V) := by
    rw [digitM, ← eval_cast₁, alphabetIndexP_nat, zero_add]
  rw [hd, byteM_cast alphabet hn, List.getElem_idxOf hn]
  exact ⟨by exact_mod_cast (alphabet_length ▸ hn), rfl⟩

private def valueP : Fn 2 := .prec .zero
  (.add (.mul (.var 0) (.num 100))
    (.call₁ (alphabetIndexP alphabet 0) (.call₂ InstProg.byteP (.var 2) (.var 1))))

private noncomputable def valueM (j w : V) : V := valueP.eval ![j, w]

private instance valueM_definable : 𝚺ᴬ₁-Function₂ (valueM : V → V → V) :=
  (Fn.defined₂ valueP fun _ _ => rfl).to_definable

@[simp] private theorem valueM_zero (w : V) : valueM 0 w = 0 := by simp [valueM, valueP]

private theorem valueM_succ (j w : V) :
    valueM (j + 1) w = valueM j w * 100 + digitM (byteM w j) := by
  simp [valueM, valueP, digitM, byteM]

private theorem valueM_bound (w : V) (ha : ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126) :
    ∀ j ≤ wlen w, valueM j w < powerM j := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp
  case succ j ih =>
    intro h
    have hj := succ_le_iff_lt.mp h
    obtain ⟨hl, hr⟩ := ha j hj
    rw [valueM_succ, powerM_succ]
    calc
      valueM j w * 100 + digitM (byteM w j) < valueM j w * 100 + 100 := by
        gcongr
        exact (digitM_reads w j hl hr).1
      _ = (valueM j w + 1) * 100 := by ring
      _ ≤ powerM j * 100 :=
        mul_le_mul_of_nonneg_right (succ_le_iff_lt.mpr (ih hj.le)) zero_le

private theorem digitStepM_eq (v w : V) : digitStepP.eval ![pair v w] =
    pair (v / 100) (wcat (256 + byteM (wordnum alphabet : V) (v % 100)) w) := by
  simp [digitStepP, WireProg.byteAt, byteM, InstProg.eval_c256, eval_wordC]

private theorem digitIter_length : ∀ j v w : V, IsWord w →
    IsWord (π₂ (iterateM digitStepP j (pair v w))) ∧
      wlen (π₂ (iterateM digitStepP j (pair v w))) = j + wlen w := by
  intro j
  induction j using ISigma1.pi1_succ_induction
  · definability
  case zero => intro v w hw; simpa using hw
  case succ j ih =>
    intro v w hw
    have hb := byte_word (byteM_lt (wordnum alphabet : V) (v % 100))
    obtain ⟨hWord, hLength⟩ := hb.1.wcat hw
    rw [hb.2] at hLength
    rw [iterateM_head, digitStepM_eq]
    obtain ⟨hOut, hOutLength⟩ := ih _ _ hWord
    exact ⟨hOut, by rw [hOutLength, hLength]; ring⟩

/-- A word printed at an in-range shortlex rank fits the allotted budget. -/
theorem rankwordP_word {k j : V} (hj : j < wordCountM k) :
    ∃ w, rankwordP.eval ![k, j] = w + 1 ∧ IsWord w ∧ wlen w ≤ k := by
  obtain ⟨d, u, hd, hu, rfl⟩ := rankClass hj
  refine ⟨rankDigitsP.eval ![d + 1, u], rankwordP_at_class hd hu, ?_⟩
  obtain ⟨hWord, hLen⟩ := digitIter_length (V := V) (d + 1) u 1 isWord_one
  have hLen' : wlen (rankDigitsP.eval ![d + 1, u]) = d + 1 := by
    simpa [rankDigitsP, iterateM, wlen_one] using hLen
  exact ⟨hWord, hLen'.trans_le hd⟩

private theorem digitIter_prefix {w : V} (hw : IsWord w)
    (ha : ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126) :
    ∀ j ≤ wlen w, ∀ z, IsWord z →
      π₂ (iterateM digitStepP j (pair (valueM j w) z)) = wcat (prefM w j) z := by
  intro j
  induction j using ISigma1.pi1_succ_induction
  · definability
  case zero => intro _ z hz; simp [prefM_zero hw, wcat_one_left hz]
  case succ j ih =>
    intro hj z hz
    have h := succ_le_iff_lt.mp hj
    obtain ⟨hl, hr⟩ := ha j h
    obtain ⟨hd, hbyte⟩ := digitM_reads w j hl hr
    have hdiv : valueM (j + 1) w / 100 = valueM j w := by
      rw [valueM_succ, div_mul_add_self _ _ (by norm_num), div_eq_zero_of_lt _ hd, add_zero]
    have hmod : valueM (j + 1) w % 100 = digitM (byteM w j) := by
      rw [valueM_succ, mod_mul_add_of_lt _ _ hd]
    have hb := (byte_word (byteM_lt w j)).1
    rw [iterateM_head, digitStepM_eq, hdiv, hmod, hbyte,
      ih h.le _ (isWord_wcat hb hz), prefM_succ hw h,
      wcat_assoc (prefM_spec hw h.le).1 hb hz]

/-- Every nonempty printable word that fits its model budget has a rank below the scan bound. -/
theorem rankwordP_bounded_of_printable {w k : V} (hw : IsWord w) (hp : 0 < wlen w)
    (hk : wlen w ≤ k) (ha : ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126) :
    ∃ r < wordCountM k, rankwordP.eval ![k, r] = w + 1 := by
  obtain ⟨d, hd⟩ := zero_or_succ (wlen w) |>.resolve_left (ne_of_gt hp)
  let r := wordCountM d + valueM (wlen w) w
  have hvalue : valueM (wlen w) w < powerM (d + 1) := by
    rw [← hd]
    exact valueM_bound w ha _ le_rfl
  have hdigits : rankDigitsP.eval ![d + 1, valueM (wlen w) w] = w := by
    rw [← hd]
    change π₂ (iterateM digitStepP (wlen w) (pair (valueM (wlen w) w) 1)) = w
    rw [digitIter_prefix hw ha _ le_rfl 1 isWord_one, prefM_wlen, wcat_one_right hw]
  have hr : r < wordCountM (d + 1) := by
    rw [wordCountM_succ]
    exact add_lt_add_right hvalue _
  refine ⟨r, hr.trans_le (wordCountM_mono (hd ▸ hk)), ?_⟩
  change rankwordP.eval ![k, wordCountM d + valueM (wlen w) w] = _
  rw [rankwordP_at_class (hd ▸ hk) hvalue, hdigits]

/-- The scan contains every nonempty printable word that fits its model budget, and every
earlier rank contains a word. -/
theorem rankwordP_of_printable {w k : V} (hw : IsWord w) (hp : 0 < wlen w)
    (hk : wlen w ≤ k) (ha : ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126) :
    ∃ r, rankwordP.eval ![k, r] = w + 1 ∧ ∀ i ≤ r, rankwordP.eval ![k, i] ≠ 0 := by
  obtain ⟨r, hr, hw⟩ := rankwordP_bounded_of_printable hw hp hk ha
  exact ⟨r, hw, fun _ hi => rankwordP_live (hi.trans_lt hr)⟩

end CDEBot.Arith.RankProg
