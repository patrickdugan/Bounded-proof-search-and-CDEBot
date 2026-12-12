import CDEBot.Arith.TableTransport
import CDEBot.Arith.TextModel

/-!
# Bytes consumed by a hexadecimal field (M22c)

The checker accepts a field only when its payload consists of digit pairs and its last byte
is the field terminator. The field positions can be arbitrary values of the model.
-/

namespace CDEBot.Arith.HexProg

open CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC WireProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem printable_hd {w i : V} (h : hdM (byteM w i) < 16) :
    32 ≤ byteM w i ∧ byteM w i ≤ 126 := by
  obtain ⟨b, hb⟩ := byteM_std w i
  rw [hb, hdM_cast] at h
  have hn : hexDigit b < 16 := by exact_mod_cast h
  have hprint : 32 ≤ b.toNat ∧ b.toNat ≤ 126 := by
    unfold hexDigit at hn
    split at hn
    · rename_i hd
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hd
      exact ⟨(by decide : 32 ≤ (48 : ℕ)).trans hd.1, hd.2.trans (by decide)⟩
    · split at hn
      · rename_i hd
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hd
        exact ⟨(by decide : 32 ≤ (97 : ℕ)).trans hd.1, hd.2.trans (by decide)⟩
      · exact False.elim ((Nat.lt_irrefl _) hn)
  rw [hb]
  exact_mod_cast hprint

private theorem hbGM_ne_zero_prefix {c j n : V} (hj : j ≤ n) (h : hbGM n c ≠ 0) :
    hbGM j c ≠ 0 := by
  intro hz
  have hs : ∀ d : V, hbGM (j + d) c = 0 := by
    intro d
    induction d using ISigma1.sigma1_succ_induction
    · definability
    case zero => simpa using hz
    case succ d ih => rw [← add_assoc, hbGM_succ, ih, ite_eq_left rfl]
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hj
  exact h (hs d)

private theorem hexbytesM_printable {c : V} (h : hexbytesM c ≠ 0) :
    ∀ i < wlen c, 32 ≤ byteM c i ∧ byteM c i ≤ 126 := by
  have he : hexbytesM c = if wlen c % 2 = 0 then hbGM (wlen c / 2) c else 0 := by
    simp [hexbytesM, hbGM, hexbytesP]
  have heven : wlen c % 2 = 0 := by
    by_contra hn
    rw [he, ite_eq_right hn] at h
    exact h rfl
  have hf := div_add_mod (wlen c) 2
  rw [heven, add_zero] at hf
  rw [he, ite_eq_left heven] at h
  intro i hi
  let j := i / 2
  have hj : j < wlen c / 2 := by
    by_contra hn
    have hle : 2 * (wlen c / 2) ≤ 2 * j := mul_le_mul_of_nonneg_left (le_of_not_gt hn) zero_le
    exact not_le_of_gt hi (hf.symm.trans_le (hle.trans (mul_div_le i 2)))
  have hs := hbGM_ne_zero_prefix (succ_le_iff_lt.mpr hj) h
  rw [hbGM_succ] at hs
  have hd : hdM (byteM c (2 * j)) < 16 ∧ hdM (byteM c (2 * j + 1)) < 16 := by
    by_contra hn
    exact hs (by simp [hn])
  have hi' := div_add_mod i 2
  change 2 * j + i % 2 = i at hi'
  rcases mod_two i with hp | hp
  · rw [hp, add_zero] at hi'
    rw [← hi']
    exact printable_hd hd.1
  · rw [hp] at hi'
    rw [← hi']
    exact printable_hd hd.2

private theorem sliceM_window {w p e : V} (hw : IsWord w) (hp : p ≤ e) (he : e ≤ wlen w) :
    wlen (sliceM w p e) = e - p ∧ HasAt w (sliceM w p e) p := by
  let a := sliceM w 0 p
  let b := sliceM w p (wlen w)
  have hparts : IsWord a ∧ IsWord b ∧ wlen a = p ∧ wlen b = wlen w - p ∧ wcat a b = w :=
    TextModel.sliceM_split hw (hp.trans he)
  obtain ⟨ha, hb, hpa, hbLen, hcat⟩ := hparts
  have hbase : HasAt w b p := by simpa only [hcat, hpa] using hasAt_wcat_right ha hb
  have hcut : e - p ≤ wlen b := by
    change e - p ≤ wlen (sliceM w p (wlen w))
    rw [hbLen]
    exact tsub_le_tsub_right he _
  obtain ⟨hu, hv, hl, -, heq⟩ := TextModel.sliceM_split hb hcut
  have e1 : sliceM w p e = sliceM b 0 (e - p) := by
    simpa only [add_zero, add_tsub_cancel_of_le hp] using sliceM_shift hbase zero_le hcut
  rw [e1, hl]
  refine ⟨rfl, ?_⟩
  have hprefix : HasAt b (sliceM b 0 (e - p)) 0 := by
    simpa only [heq] using hasAt_wcat_left hu hv
  refine ⟨by rw [hl, add_tsub_cancel_of_le hp]; exact he, fun i hi => ?_⟩
  have hil : i < wlen b := lt_of_lt_of_le hi (by rw [hl]; exact hcut)
  exact (hbase.2 i hil).trans (by simpa using hprefix.2 i hi)

/-- A successfully read field covers only printable bytes, including its terminator. -/
theorem hexFieldM_printable {w p e x : V} (hw : IsWord w)
    (h : hexFieldM w p = pair e x + 1) :
    ∀ i, p ≤ i → i < e → 32 ≤ byteM w i ∧ byteM w i ≤ 126 := by
  let s := sepM w p 46
  have hs : s < wlen w := by
    apply lt_of_le_of_ne (sepM_le w p 46)
    intro he
    have hz : chunkM w p = 0 := by rw [chunkM_eq]; exact ite_eq_left he
    rw [hexFieldM_eq, ite_eq_left hz] at h
    exact succ_ne_zero_model _ h.symm
  have hs₁ := (sepM_spec hs).1
  have hchunk : chunkM w p = pair (s + 1) (sliceM w p s) + 1 := by
    rw [chunkM_eq, ite_eq_right (ne_of_lt hs)]
  have hhex : hexbytesM (sliceM w p s) ≠ 0 := by
    intro hz
    rw [hexFieldM_eq, hchunk, ite_eq_right (succ_ne_zero_model _), add_tsub_cancel_right,
      pi₂_pair, ite_eq_left hz] at h
    exact succ_ne_zero_model _ h.symm
  have hEnd : e = s + 1 := by
    rw [hexFieldM_eq, hchunk, ite_eq_right (succ_ne_zero_model _), add_tsub_cancel_right,
      pi₂_pair, pi₁_pair, ite_eq_right hhex] at h
    exact ((pair_ext_iff.mp (add_right_cancel h)).1).symm
  intro i hpi hie
  have hil : i ≤ s := lt_succ_iff_le.mp (hEnd ▸ hie)
  rcases lt_or_eq_of_le hil with hlt | rfl
  · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp hpi
    have hjs : j < s - p := lt_tsub_iff_right.mpr (by simpa [add_comm] using hlt)
    obtain ⟨hl, hwin⟩ := sliceM_window hw hs₁ hs.le
    have hj : j < wlen (sliceM w p s) := by rw [hl]; exact hjs
    rw [hwin.2 j hj]
    exact hexbytesM_printable hhex j hj
  · rw [(sepM_spec hs).2.1]
    norm_num

end CDEBot.Arith.HexProg
