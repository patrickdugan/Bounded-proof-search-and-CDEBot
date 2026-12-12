import CDEBot.Arith.TemplateText
import CDEBot.Arith.CertWordModel
import CDEBot.Arith.LengthModel

/-!
# The contextual prefix and its scan bound (M22b)

The closed word follows one delimiter. The decoder locates the prefix and the original word
even when the closed word has nonstandard length. Prefixes of at most three instructions fit
within the full budget once it is at least eight.
-/

namespace CDEBot.Arith.ElabProg

open CDEBot.Bytes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC TextModel
open WireProg (sliceM sliceM_hasAt)

/-- Attach contextual instructions and the delimiter to a model word. -/
noncomputable def contextualWord {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (ops : Bytes) (w : V) : V := wcat (wordnum (ops ++ [64]) : V) w

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A standard instruction prefix folds over a model-valued state. -/
theorem foldWordRP_instructions (step : Fn 2) (ops : Bytes) (z : V) :
    (TextProg.foldWordRP step).eval ![(wordnum ops : V), z] =
      ops.foldr (fun b acc => step.eval ![acc, (b.toNat : V)]) z := by
  induction ops generalizing z with
  | nil =>
    change foldSuffixM step (wlen (wordnum [] : V)) (wordnum [] : V) z = z
    rw [(isWord_cast ([] : Bytes)).2, List.length_nil, Nat.cast_zero, foldSuffixM_zero]
  | cons b ops ih =>
    have he : (wordnum (b :: ops) : V) = wcat (wordnum [b] : V) (wordnum ops : V) :=
      (wcat_cast [b] ops).symm
    rw [he, foldWordRP_wcat step (isWord_cast _).1 (isWord_cast _).1, ih, List.foldr_cons]
    let acc := ops.foldr (fun b acc => step.eval ![acc, (b.toNat : V)]) z
    change foldSuffixM step (wlen (wordnum [b] : V)) (wordnum [b] : V) acc = _
    have hb : byteM (wordnum [b] : V) 0 = (b.toNat : V) :=
      byteM_cast (V := V) [b] (i := 0) (by simp)
    have hlen : wlen (wordnum [b] : V) = (0 : V) + 1 := by
      rw [(isWord_cast [b]).2]
      simp
    rw [hlen, foldSuffixM_succ, foldSuffixM_zero]
    simp only [hlen, zero_add, tsub_self, hb, acc]

/-- Splitting a contextual word at the first delimiter recovers its two pieces. -/
theorem contextualWord_split (ops : Bytes) (hp : (64 : UInt8) ∉ ops) {w : V}
    (hw : IsWord w) :
    let u := contextualWord ops w
    let n := (ops.length : V)
    WireProg.sepP.eval ![u, (0 : V), 64] = n ∧
      sliceM u 0 n = (wordnum ops : V) ∧ sliceM u (n + 1) (wlen u) = w ∧ n < wlen u := by
  let p := (wordnum ops : V)
  let a := (wordnum [64] : V)
  let u := contextualWord ops w
  have hpw := (isWord_cast (V := V) ops).1
  have ha := (isWord_cast (V := V) [64]).1
  have hpa : u = wcat p (wcat a w) := by
    change wcat (wordnum (ops ++ [64]) : V) w = _
    rw [← wcat_cast, wcat_assoc hpw ha hw]
  have hlen : wlen p = (ops.length : V) := (isWord_cast ops).2
  have hwt : IsWord (wcat a w) := isWord_wcat ha hw
  have hlenA : wlen a = 1 := by simpa using (isWord_cast (V := V) [64]).2
  have hpos : (0 : V) < wlen (wcat a w) := by
    rw [wlen_wcat ha hw, hlenA]
    exact lt_of_lt_of_le one_pos le_self_add
  have hu : wlen p < wlen u := by rw [hpa, wlen_wcat hpw hwt]; exact lt_add_of_pos_right _ hpos
  refine ⟨?_, ?_, ?_, by rw [← hlen]; exact hu⟩
  · rw [← hlen]
    apply WireProg.sepM_eq zero_le hu
    · have he : byteM (wcat p (wcat a w)) (wlen p + 0) = (64 : V) := by
        rw [byteM_wcat_right hpw hwt hpos,
          byteM_wcat_left ha hw (by rw [hlenA]; exact one_pos)]
        exact byteM_cast (V := V) [64] (i := 0) (by decide)
      simpa only [hpa, add_zero] using he
    · intro i _ hi he
      rw [hpa, byteM_wcat_left hpw hwt hi] at he
      have hn : ∀ j < wlen p, byteM p j ≠ 64 := by
        apply byte_property_cast (P := fun b : V => b ≠ 64)
        intro b hb
        exact_mod_cast (show b.toNat ≠ 64 by
          intro e
          have hv : b.toNat = (64 : UInt8).toNat := e
          exact hp ((UInt8.toNat_inj.mp hv) ▸ hb))
      exact hn i hi he
  · change sliceM u 0 (ops.length : V) = p
    rw [← hlen, hpa]
    simpa only [zero_add] using sliceM_hasAt hpw (hasAt_wcat_left hpw hwt)
  · have hlen' : wlen (wordnum (ops ++ [64]) : V) = (ops.length : V) + 1 := by
      rw [(isWord_cast (ops ++ [64])).2]
      simp
    rw [← hlen']
    exact dropWordP_join (isWord_cast _).1 hw

/-- The word passed to the rank search has printable bytes and fits the full budget. -/
theorem contextualWord_scan (ops : Bytes) (hp : ops.length ≤ 3)
    (hp' : ∀ c ∈ ops, 32 ≤ c.toNat ∧ c.toNat ≤ 126) {k w : V} (hk : (7 : V) < k)
    (hw : IsWord w) (hmin : 3 ≤ wlen w) (hlen : wlen w ≤ k / 2)
    (hbyte : ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126) :
    let u := contextualWord ops w
    IsWord u ∧ 3 ≤ wlen u ∧ wlen u ≤ k ∧
      ∀ i < wlen u, 32 ≤ byteM u i ∧ byteM u i ≤ 126 := by
  let p := (wordnum (ops ++ [64]) : V)
  have hpw := (isWord_cast (V := V) (ops ++ [64])).1
  have hpLen : wlen p ≤ 4 := by
    rw [(isWord_cast (ops ++ [64])).2]
    exact_mod_cast (show (ops ++ [64]).length ≤ 4 by simp; omega)
  have hk' : (4 : V) ≤ k / 2 := by
    apply InstProg.le_div_of_mul_le (by norm_num)
    norm_num
    exact succ_le_iff_lt.mpr hk
  change IsWord (wcat p w) ∧ 3 ≤ wlen (wcat p w) ∧ wlen (wcat p w) ≤ k ∧ _
  refine ⟨isWord_wcat hpw hw, ?_, ?_, ?_⟩
  · rw [wlen_wcat hpw hw]
    exact hmin.trans le_add_self
  · rw [wlen_wcat hpw hw]
    calc
      wlen p + wlen w ≤ k / 2 + k / 2 := add_le_add (hpLen.trans hk') hlen
      _ = 2 * (k / 2) := by ring
      _ ≤ k := Arithmetic.mul_div_le k 2
  · apply byte_property_wcat (P := fun b : V => 32 ≤ b ∧ b ≤ 126) hpw hw _ hbyte
    apply byte_property_cast (ops ++ [64]) (P := fun b : V => 32 ≤ b ∧ b ≤ 126)
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact_mod_cast hp' b hb
    · obtain rfl := List.mem_singleton.mp hb
      norm_num

end CDEBot.Arith.ElabProg
