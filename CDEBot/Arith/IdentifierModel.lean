import CDEBot.Arith.MenuProg
import CDEBot.Arith.TextModel

/-!
# Canonical identifiers in a model (M22b)

The installed identifier test excludes reserved names and opening parentheses, even when the
identifier has nonstandard length.
-/

namespace CDEBot.Arith.TextModel

open CDEBot.Bytes CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC WireProg TextProg
open InstProg (eval_cast₁)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A slice builds a word from the bytes it visits. -/
theorem isWord_sliceM (a p q : V) : IsWord (sliceM a p q) := by
  have h : ∀ j, IsWord (sliceGM j a ⟪p, q⟫) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      rw [sliceGM_zero]
      exact isWord_one
    case succ j ih =>
      rw [sliceGM_succ]
      split
      · exact isWord_wcat ih (byte_word (byteM_lt _ _)).1
      · exact ih
  rw [sliceM_eq]
  exact h _

/-- The installed identifier test recognizes a word without an opening parenthesis. -/
theorem valididP_word {p m : V} (h : MenuProg.valididP.eval ![p, m] ≠ 0) :
    IsWord p ∧ p ≠ (wordnum b!"opp" : V) ∧ ∀ i < wlen p, byteM p i ≠ 40 := by
  have hi : identP.eval ![p] ≠ 0 := by
    intro he
    apply h
    simp [MenuProg.valididP, he]
  have hr : p ≠ (wordnum b!"opp" : V) := by
    intro he
    apply h
    have hn : reservedP.eval ![(wordnum b!"opp" : V)] = 1 := by
      rw [← eval_cast₁, reservedP_nat]
      norm_num [show b!"opp" ∈ reserved by decide, InstProg.b2n]
    rw [he]
    simp [MenuProg.valididP, hn]
  have hlen : 0 < wlen p := by
    by_contra! he
    have hz := le_antisymm he zero_le
    exact hi (by simp [identP, hz])
  have hp : identPrefixP.eval ![p] = p := by
    by_contra he
    exact hi (by simp [identP, ne_of_gt hlen, he])
  let n := (scanP identCharC).eval ![p, 0]
  have hfirst : alphaC.eval ![byteM p 0] ≠ 0 := by
    intro he
    have he' : alphaC.eval ![InstProg.byteP.eval ![p, 0]] = 0 := he
    have h₁ : identPrefixP.eval ![p] = 1 := by
      simp [identPrefixP, byteAt, he']
    have hp' : p = 1 := hp.symm.trans h₁
    have e : wlen (1 : V) = 0 := by simpa [wordnum] using (isWord_cast (V := V) []).2
    rw [hp', e] at hlen
    exact (_root_.lt_irrefl _) hlen
  have hfirst' : alphaC.eval ![InstProg.byteP.eval ![p, 0]] ≠ 0 := hfirst
  have hs : sliceM p 0 n = p := by
    simpa [identPrefixP, byteAt, hfirst', ne_of_gt hlen, n, sliceM] using hp
  have hw : IsWord p := hs ▸ isWord_sliceM p 0 n
  have hchar : identCharC.eval ![byteM p 0] ≠ 0 := by
    simp [identCharC, orP, hfirst]
  have hn : n ≤ wlen p := (scanP_zero_bounds identCharC hw hlen hchar).2
  obtain ⟨_, _, hn', -, -⟩ := sliceM_split hw hn
  have he : n = wlen p := hn'.symm.trans (congrArg wlen hs)
  refine ⟨hw, hr, fun i hil hbyte => ?_⟩
  have hclear := scanP_zero_all identCharC hw he hil
  rw [hbyte, ← show ((40 : ℕ) : V) = 40 by norm_num, ← eval_cast₁] at hclear
  have hc : identCharC.eval ![(40 : ℕ)] = 0 := by
    simpa [show isIdentChar (40 : UInt8) = false by decide, InstProg.b2n] using
      identCharC_nat (40 : UInt8)
  exact hclear (by rw [hc, Nat.cast_zero])

/-- The first opening parenthesis of a word is at its join with a parenthesized suffix. -/
theorem sepM_open_at_join {a b : V} (ha : IsWord a) (hb : IsWord b)
    (hlen : 0 < wlen b) (hbyte : byteM b 0 = 40) (hclear : ∀ i < wlen a, byteM a i ≠ 40) :
    sepM (wcat a b) 0 40 = wlen a := by
  apply sepM_eq zero_le
  · rw [wlen_wcat ha hb]
    simpa only [add_zero] using (add_lt_add_iff_left (wlen a)).mpr hlen
  · simpa only [add_zero, hbyte] using byteM_wcat_right ha hb hlen
  · intro i _ hi
    rw [byteM_wcat_left ha hb hi]
    exact hclear i hi

/-- Equal words with the same valid prefix have equal suffixes. -/
theorem wcat_suffix_inj {pre a b : V} (hp : IsWord pre) (ha : IsWord a) (hb : IsWord b)
    (h : wcat pre a = wcat pre b) : a = b := by
  have hx := sliceM_hasAt ha (hasAt_wcat_right hp ha)
  have hy := sliceM_hasAt hb (hasAt_wcat_right hp hb)
  change sliceM (wcat pre a) (wlen pre) (wlen pre + wlen a) = a at hx
  change sliceM (wcat pre b) (wlen pre) (wlen pre + wlen b) = b at hy
  have hlen := congrArg wlen h
  rw [wlen_wcat hp ha, wlen_wcat hp hb] at hlen
  rw [h, hlen] at hx
  exact hx.symm.trans hy

end CDEBot.Arith.TextModel
