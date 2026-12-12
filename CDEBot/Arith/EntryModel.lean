import CDEBot.Arith.NodeModel
import CDEBot.Arith.TableTransport

/-!
# Entries of printed nodes inside a model

In every model of `IΣ₁`, the entry of the checker table at a node word that a certificate scheme
prints is computed once for each kind of node. The tag, the fields and the children are read off
a window `HasAt W u a`, and the positions and the fuel are worked out here, once.

* the window lemmas `HasAt.of_wcat_left`, `HasAt.of_wcat_right`, `hasAt_tag`, `hasAt_field`;
* the node words `mpWordM`, `specWordM`, `cmpWordM`, `qWordM`, as the printers of schemes print
  them, with their lengths;
* **the entries** `entry_leaf`, `entry_mp`, `entry_spec`, `entry_cmp`, `entry_qhole`: a node word
  `u` at position `a` of `W` has the entry `(a + |u|, G(k̄))` after `f + 1` rounds once
  `|u| ≤ f`. They follow from the node equations of `NodeModel` and from the transport of the
  leaves in `TableTransport`;
* **acceptance** `accept_of_entry`: a word with the entry `(|W|, y)` at its first position in its
  own table is accepted by the checker program at `(⌜vf⌝, W, y)`, the converse of `input_leaf`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open TrProg (gsCode)

namespace TrialC

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The left part of a concatenation in a window. -/
theorem HasAt.of_wcat_left {W u v a : V} (h : HasAt W (wcat u v) a) (hu : IsWord u)
    (hv : IsWord v) : HasAt W u a := by
  have h' := h.trans (hasAt_wcat_left hu hv)
  rwa [add_zero] at h'

/-- The right part of a concatenation in a window. -/
theorem HasAt.of_wcat_right {W u v a : V} (h : HasAt W (wcat u v) a) (hu : IsWord u)
    (hv : IsWord v) : HasAt W v (a + wlen u) := by
  exact h.trans (hasAt_wcat_right hu hv)

end TrialC

namespace CertProg

open WireProg HexProg SubstProg TableProg InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Reading a node off a window -/

/-- A one-byte word. -/
private theorem tag_word (b : UInt8) :
    IsWord ((wordnum [b] : ℕ) : V) ∧ wlen ((wordnum [b] : ℕ) : V) = 1 := by
  simpa using isWord_cast (V := V) [b]

/-- A one-byte tag at the start of a window. -/
theorem hasAt_tag {W v a : V} {b : UInt8} (h : HasAt W (wcat ((wordnum [b] : ℕ) : V) v) a)
    (hv : IsWord v) : byteM W a = ((b.toNat : ℕ) : V) ∧ HasAt W v (a + 1) := by
  have hb := tag_word (V := V) b
  have h0 : byteM ((wordnum [b] : ℕ) : V) 0 = ((b.toNat : ℕ) : V) := by
    simpa using byteM_cast (V := V) [b] (i := 0) (by simp)
  have e := (h.of_wcat_left hb.1 hv).2 0 (by rw [hb.2]; exact one_pos)
  rw [add_zero, h0] at e
  have h2 := h.of_wcat_right hb.1 hv
  rw [hb.2] at h2
  exact ⟨e, h2⟩

/-- A hexadecimal field at the start of a window. -/
theorem hasAt_field {W u v a : V} (h : HasAt W (wcat (xfieldM u) v) a) (hu : IsWord u)
    (hv : IsWord v) :
    hexFieldM W a = ⟪a + (2 * wlen u + 1), u⟫ + 1 ∧ HasAt W v (a + (2 * wlen u + 1)) := by
  have hX := xfieldM_word u
  have h2 := h.of_wcat_right hX.1 hv
  rw [hX.2] at h2
  exact ⟨hexFieldM_hasAt hu (h.of_wcat_left hX.1 hv), h2⟩

theorem exists_succ_of_succ_le {x f : V} (h : x + 1 ≤ f) : ∃ f', f = f' + 1 ∧ x ≤ f' := by
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h
  exact ⟨x + d, by ring, le_self_add⟩

/-! ## Node words -/

/-- The word of a modus ponens node: tag `1`, the end field, then the two children. -/
noncomputable def mpWordM (F u v : V) : V :=
  wcat ((wordnum b!"1" : ℕ) : V) (wcat (xfieldM F) (wcat u v))

/-- The word of a specialization node: tag `2`, the end field, the numeral field, the child. -/
noncomputable def specWordM (F n u : V) : V :=
  wcat ((wordnum b!"2" : ℕ) : V) (wcat (xfieldM F) (wcat (xfieldM n) u))

/-- The word of a comparison node: tag `3`, the end field and the fields of the two numerals. -/
noncomputable def cmpWordM (F J n : V) : V :=
  wcat ((wordnum b!"3" : ℕ) : V) (wcat (xfieldM F) (wcat (xfieldM J) (xfieldM n)))

/-- The word of a bounded quotation node: tag `4`, the fields of the end, the template, the
numeral and the instruction, then the quoted word. -/
noncomputable def qWordM (B P n I w : V) : V :=
  wcat ((wordnum b!"4" : ℕ) : V)
    (wcat (xfieldM B) (wcat (xfieldM P) (wcat (xfieldM n) (wcat (xfieldM I) w))))

/-- The length of a modus ponens node word; the end field is a word whatever `F` is. -/
theorem mpWordM_word {F u v : V} (hu : IsWord u) (hv : IsWord v) :
    IsWord (mpWordM F u v) ∧
      wlen (mpWordM F u v) = 1 + (2 * wlen F + 1) + wlen u + wlen v := by
  have h1 := tag_word (V := V) 49
  have hX := xfieldM_word F
  have e1 := hu.wcat hv
  have e2 := hX.1.wcat e1.1
  have e3 := h1.1.wcat e2.1
  refine ⟨e3.1, ?_⟩
  rw [mpWordM, e3.2, e2.2, e1.2, h1.2, hX.2]
  ring

/-- The length of a specialization node word. -/
theorem specWordM_word {F n u : V} (hu : IsWord u) :
    IsWord (specWordM F n u) ∧
      wlen (specWordM F n u) = 1 + (2 * wlen F + 1) + (2 * wlen n + 1) + wlen u := by
  have h1 := tag_word (V := V) 50
  have hX := xfieldM_word F
  have hXn := xfieldM_word n
  have e1 := hXn.1.wcat hu
  have e2 := hX.1.wcat e1.1
  have e3 := h1.1.wcat e2.1
  refine ⟨e3.1, ?_⟩
  rw [specWordM, e3.2, e2.2, e1.2, h1.2, hX.2, hXn.2]
  ring

/-- The length of a comparison node word. -/
theorem cmpWordM_word (F J n : V) :
    IsWord (cmpWordM F J n) ∧
      wlen (cmpWordM F J n) = 1 + (2 * wlen F + 1) + (2 * wlen J + 1) + (2 * wlen n + 1) := by
  have h1 := tag_word (V := V) 51
  have hX := xfieldM_word F
  have hXJ := xfieldM_word J
  have hXn := xfieldM_word n
  have e1 := hXJ.1.wcat hXn.1
  have e2 := hX.1.wcat e1.1
  have e3 := h1.1.wcat e2.1
  refine ⟨e3.1, ?_⟩
  rw [cmpWordM, e3.2, e2.2, e1.2, h1.2, hX.2, hXJ.2, hXn.2]
  ring

/-- The length of a bounded quotation node word. -/
theorem qWordM_word {B P n I w : V} (hw : IsWord w) :
    IsWord (qWordM B P n I w) ∧
      wlen (qWordM B P n I w) = 1 + (2 * wlen B + 1) + (2 * wlen P + 1) + (2 * wlen n + 1) +
        (2 * wlen I + 1) + wlen w := by
  have h1 := tag_word (V := V) 52
  have hXB := xfieldM_word B
  have hXP := xfieldM_word P
  have hXn := xfieldM_word n
  have hXI := xfieldM_word I
  have e1 := hXI.1.wcat hw
  have e2 := hXn.1.wcat e1.1
  have e3 := hXP.1.wcat e2.1
  have e4 := hXB.1.wcat e3.1
  have e5 := h1.1.wcat e4.1
  refine ⟨e5.1, ?_⟩
  rw [qWordM, e5.2, e4.2, e3.2, e2.2, e1.2, h1.2, hXB.2, hXP.2, hXn.2, hXI.2]
  ring

/-! ## The entries -/

/-- The tag, the end field and the two children of a modus ponens node word in a window. -/
private theorem mp_window {W G u v a : V} (hG : IsWord G) (hu : IsWord u) (hv : IsWord v)
    (hW : HasAt W (mpWordM G u v) a) :
    byteM W a = 49 ∧ ∃ t, hexFieldM W (a + 1) = ⟪t, G⟫ + 1 ∧ HasAt W u t ∧
      HasAt W v (t + wlen u) ∧ t + wlen u + wlen v = a + wlen (mpWordM G u v) := by
  have huv := isWord_wcat hu hv
  have hL := (mpWordM_word (F := G) hu hv).2
  rw [mpWordM] at hW
  obtain ⟨htag, hW1⟩ := hasAt_tag hW (isWord_wcat (xfieldM_word G).1 huv)
  obtain ⟨hend, hW2⟩ := hasAt_field hW1 hG huv
  refine ⟨by rw [htag]; simp, _, hend, hW2.of_wcat_left hu hv, hW2.of_wcat_right hu hv, ?_⟩
  rw [hL]
  ring

/-- The fuel of a modus ponens node word: one round more than each child needs. -/
private theorem mp_fuel {G u v f : V} (hu : IsWord u) (hv : IsWord v)
    (hf : wlen (mpWordM G u v) ≤ f) : ∃ f', f = f' + 1 ∧ wlen u ≤ f' ∧ wlen v ≤ f' := by
  rw [(mpWordM_word hu hv).2] at hf
  obtain ⟨f', rfl, hf'⟩ := exists_succ_of_succ_le
    (x := 2 * wlen G + 1 + wlen u + wlen v) (Eq.trans_le (by ring) hf)
  exact ⟨f', rfl, le_trans (le_trans le_add_self le_self_add) hf', le_trans le_add_self hf'⟩

/-- The tag, the two fields and the child of a specialization node word in a window. -/
private theorem spec_window {W G n u a : V} (hG : IsWord G) (hn : IsWord n) (hu : IsWord u)
    (hW : HasAt W (specWordM G n u) a) :
    byteM W a = 50 ∧ ∃ t t', hexFieldM W (a + 1) = ⟪t, G⟫ + 1 ∧
      hexFieldM W t = ⟪t', n⟫ + 1 ∧ HasAt W u t' ∧
      t' + wlen u = a + wlen (specWordM G n u) := by
  have hnu := isWord_wcat (xfieldM_word n).1 hu
  have hL := (specWordM_word (F := G) (n := n) hu).2
  rw [specWordM] at hW
  obtain ⟨htag, hW1⟩ := hasAt_tag hW (isWord_wcat (xfieldM_word G).1 hnu)
  obtain ⟨hend, hW2⟩ := hasAt_field hW1 hG hnu
  obtain ⟨hnum, hW3⟩ := hasAt_field hW2 hn hu
  refine ⟨by rw [htag]; simp, _, _, hend, hnum, hW3, ?_⟩
  rw [hL]
  ring

/-- The fuel of a specialization node word. -/
private theorem spec_fuel {G n u f : V} (hu : IsWord u) (hf : wlen (specWordM G n u) ≤ f) :
    ∃ f', f = f' + 1 ∧ wlen u ≤ f' := by
  rw [(specWordM_word hu).2] at hf
  obtain ⟨f', rfl, hf'⟩ := exists_succ_of_succ_le
    (x := 2 * wlen G + 1 + (2 * wlen n + 1) + wlen u) (Eq.trans_le (by ring) hf)
  exact ⟨f', rfl, le_trans le_add_self hf'⟩

/-- The tag and the three fields of a comparison node word in a window. -/
private theorem cmp_window {W G J n a : V} (hG : IsWord G) (hJ : IsWord J) (hn : IsWord n)
    (hW : HasAt W (cmpWordM G J n) a) :
    byteM W a = 51 ∧ ∃ t t2, hexFieldM W (a + 1) = ⟪t, G⟫ + 1 ∧
      hexFieldM W t = ⟪t2, J⟫ + 1 ∧ hexFieldM W t2 = ⟪a + wlen (cmpWordM G J n), n⟫ + 1 := by
  have hXn := (xfieldM_word n).1
  have hJn := isWord_wcat (xfieldM_word J).1 hXn
  have hL := (cmpWordM_word G J n).2
  rw [cmpWordM] at hW
  obtain ⟨htag, hW1⟩ := hasAt_tag hW (isWord_wcat (xfieldM_word G).1 hJn)
  obtain ⟨hend, hW2⟩ := hasAt_field hW1 hG hJn
  obtain ⟨hJf, hW3⟩ := hasAt_field hW2 hJ hXn
  refine ⟨by rw [htag]; simp, _, _, hend, hJf, ?_⟩
  have e : a + 1 + (2 * wlen G + 1) + (2 * wlen J + 1) + (2 * wlen n + 1) =
      a + wlen (cmpWordM G J n) := by
    rw [hL]
    ring
  rw [hexFieldM_hasAt hn hW3, e]

/-- The tag, the four fields and the quoted word of a bounded quotation node word in a
window. -/
private theorem q_window {W B P n I w a : V} (hB : IsWord B) (hP : IsWord P) (hn : IsWord n)
    (hI : IsWord I) (hw : IsWord w) (hW : HasAt W (qWordM B P n I w) a) :
    byteM W a = 52 ∧ ∃ t t2 t3 p5, hexFieldM W (a + 1) = ⟪t, B⟫ + 1 ∧
      hexFieldM W t = ⟪t2, P⟫ + 1 ∧ hexFieldM W t2 = ⟪t3, n⟫ + 1 ∧
      hexFieldM W t3 = ⟪p5, I⟫ + 1 ∧ HasAt W w p5 ∧
      p5 + wlen w = a + wlen (qWordM B P n I w) := by
  have h4 := isWord_wcat (xfieldM_word I).1 hw
  have h3 := isWord_wcat (xfieldM_word n).1 h4
  have h2 := isWord_wcat (xfieldM_word P).1 h3
  have hL := (qWordM_word (B := B) (P := P) (n := n) (I := I) hw).2
  rw [qWordM] at hW
  obtain ⟨htag, hW1⟩ := hasAt_tag hW (isWord_wcat (xfieldM_word B).1 h2)
  obtain ⟨hB', hW2⟩ := hasAt_field hW1 hB h2
  obtain ⟨hP', hW3⟩ := hasAt_field hW2 hP h3
  obtain ⟨hn', hW4⟩ := hasAt_field hW3 hn h4
  obtain ⟨hI', hW5⟩ := hasAt_field hW4 hI hw
  refine ⟨by rw [htag]; simp, _, _, _, _, hB', hP', hn', hI', hW5, ?_⟩
  rw [hL]
  ring

/-- The fuel of a bounded quotation node word covers the own table of the quoted word. -/
private theorem q_fuel {B P n I w f : V} (hw : IsWord w) (hf : wlen (qWordM B P n I w) ≤ f) :
    wlen w + 1 ≤ f := by
  rw [(qWordM_word hw).2] at hf
  have e : 1 + (2 * wlen B + 1) + (2 * wlen P + 1) + (2 * wlen n + 1) + (2 * wlen I + 1) +
      wlen w = wlen w + 1 + ((2 * wlen B + 1) + (2 * wlen P + 1) + (2 * wlen n + 1) +
        (2 * wlen I + 1)) := by
    ring
  rw [e] at hf
  exact le_trans le_self_add hf

/-- **A leaf in a window.** A word with the entry `(|u|, y)` at its first position in its own
table has the entry `(a + |u|, y)` at position `a` of any word holding it there, after `f + 1`
rounds once `|u| ≤ f`. -/
theorem entry_leaf {W u a r f y : V} (hWu : HasAt W u a)
    (h : nthM 0 (tabM (wlen u + 1) ⟪u, r⟫) = ⟪wlen u, y⟫ + 1) (hf : wlen u ≤ f) :
    nthM a (tabM (f + 1) ⟪W, r⟫) = ⟪a + wlen u, y⟫ + 1 := by
  exact leaf_transport hWu ((add_le_add_iff_right 1).mpr hf) h

/-- The entry of a modus ponens node with a model-valued conclusion code. -/
theorem entry_mp_code {W r f a H F u v : V} (hF : IsWord F) (hAccept : acceptM F ≠ 0)
    (hClosed : instM F 0 = F) (hu : IsWord u) (hv : IsWord v)
    (hW : HasAt W (mpWordM F u v) a) (hf : wlen (mpWordM F u v) ≤ f)
    (ihu : ∀ a' f', HasAt W u a' → wlen u ≤ f' →
      nthM a' (tabM (f' + 1) ⟪W, r⟫) = ⟪a' + wlen u, impM H F⟫ + 1)
    (ihv : ∀ a' f', HasAt W v a' → wlen v ≤ f' →
      nthM a' (tabM (f' + 1) ⟪W, r⟫) = ⟪a' + wlen v, H⟫ + 1) :
    nthM a (tabM (f + 1) ⟪W, r⟫) = ⟪a + wlen (mpWordM F u v), F⟫ + 1 := by
  obtain ⟨htag, t, hend, hWu, hWv, hq⟩ := mp_window hF hu hv hW
  obtain ⟨f', rfl, hfu, hfv⟩ := mp_fuel hu hv hf
  rw [← hq]
  exact mp_node_code hAccept hClosed htag hend (ihu _ _ hWu hfu) (ihv _ _ hWv hfv)

/-- The entry of a modus ponens node specialized at a budget. -/
theorem entry_mp {W r f a k u v : V} {H F : Formula} (hF : F.noParam = true) (hs : F.scope ≤ 1)
    (hu : IsWord u) (hv : IsWord v) (hW : HasAt W (mpWordM (atM F k) u v) a)
    (hf : wlen (mpWordM (atM F k) u v) ≤ f)
    (ihu : ∀ a' f', HasAt W u a' → wlen u ≤ f' →
      nthM a' (tabM (f' + 1) ⟪W, r⟫) = ⟪a' + wlen u, atM (.imp H F) k⟫ + 1)
    (ihv : ∀ a' f', HasAt W v a' → wlen v ≤ f' →
      nthM a' (tabM (f' + 1) ⟪W, r⟫) = ⟪a' + wlen v, atM H k⟫ + 1) :
    nthM a (tabM (f + 1) ⟪W, r⟫) = ⟪a + wlen (mpWordM (atM F k) u v), atM F k⟫ + 1 := by
  exact entry_mp_code (isWord_atM F k) (by rw [acceptM_atM hF]; exact _root_.one_ne_zero)
    (instM_atM_zero hF hs k) hu hv hW hf ihu ihv

/-- The entry of a specialization node with a model-valued conclusion code. -/
theorem entry_spec_code {W r f a E F n u : V} (hF : IsWord F) (hAccept : acceptM F ≠ 0)
    (hClosed : instM F 0 = F) (hE : byteM E 0 = 54)
    (hn : IsWord n) (hNum : numerM n ≠ 0)
    (hInst : instM (sliceM E 1 (wlen E)) (numerM n - 1) = F)
    (hu : IsWord u) (hW : HasAt W (specWordM F n u) a) (hf : wlen (specWordM F n u) ≤ f)
    (ihu : ∀ a' f', HasAt W u a' → wlen u ≤ f' →
      nthM a' (tabM (f' + 1) ⟪W, r⟫) = ⟪a' + wlen u, E⟫ + 1) :
    nthM a (tabM (f + 1) ⟪W, r⟫) = ⟪a + wlen (specWordM F n u), F⟫ + 1 := by
  obtain ⟨htag, t, t', hend, hnum, hWu, hq⟩ := spec_window hF hn hu hW
  obtain ⟨f', rfl, hfu⟩ := spec_fuel hu hf
  rw [← hq]
  exact spec_node_code hAccept hClosed htag hend hnum hNum (ihu _ _ hWu hfu) hE hInst

/-- The entry of a specialization node at the same numeral as its child's instance. -/
theorem entry_spec {W r f a k u : V} {H : Formula} (hH : H.noParam = true)
    (hs : (H.instantiate (.var 0)).scope ≤ 1) (hu : IsWord u)
    (hW : HasAt W (specWordM (atM (H.instantiate (.var 0)) k) (numcodeM k) u) a)
    (hf : wlen (specWordM (atM (H.instantiate (.var 0)) k) (numcodeM k) u) ≤ f)
    (ihu : ∀ a' f', HasAt W u a' → wlen u ≤ f' →
      nthM a' (tabM (f' + 1) ⟪W, r⟫) = ⟪a' + wlen u, atM (.all H) k⟫ + 1) :
    nthM a (tabM (f + 1) ⟪W, r⟫) =
      ⟪a + wlen (specWordM (atM (H.instantiate (.var 0)) k) (numcodeM k) u),
        atM (H.instantiate (.var 0)) k⟫ + 1 := by
  have hHi := Lob.Formula.noParam_instantiate hH (show (Term.var 0).noParam = true from rfl)
  refine entry_spec_code (isWord_atM _ k) (by rw [acceptM_atM hHi]; exact _root_.one_ne_zero)
    (instM_atM_zero hHi hs k) (byteM_atM_all H k) (isWord_numcodeM k)
    (numerM_numcodeM_ne_zero k) ?_ hu hW hf ihu
  rw [sliceM_atM_all]
  exact instM_specBody k _ (numerM_spec (numerM_numcodeM_ne_zero k)) (fNoParam_of_noParam hH)

/-- The entry of a comparison of two model-valued numeral codes. -/
theorem entry_cmp_code {W r f a F X Y : V} (hF : IsWord F) (hX : IsWord X) (hY : IsWord Y)
    (hAccept : acceptM F ≠ 0) (hClosed : instM F 0 = F)
    (hx : numerM X ≠ 0) (hy : numerM Y ≠ 0) (hlt : numerM X - 1 < numerM Y - 1)
    (hEnd : F = wcat (wordnum b!"1" : V) (wcat X Y)) (hW : HasAt W (cmpWordM F X Y) a) :
    nthM a (tabM (f + 1) ⟪W, r⟫) = ⟪a + wlen (cmpWordM F X Y), F⟫ + 1 := by
  obtain ⟨htag, t, t', hend, hFirst, hSecond⟩ := cmp_window hF hX hY hW
  rw [nthM_tabM_succ_node hend (by rw [htag]; norm_num) (by rw [htag]; norm_num) hAccept hClosed,
    htag, dispM_51]
  exact b51P_fwd hFirst hSecond hx hy hlt hEnd

/-- **The entry of a comparison node word.** It has no children, so it needs no fuel. -/
theorem entry_cmp {W r f a k : V} {j : ℕ} (hjk : (j : V) < k)
    (hW : HasAt W (cmpWordM (atM (.lt (Term.num j) (.var 0)) k)
      ((wordnum (Term.num j).encode : ℕ) : V) (numcodeM k)) a) :
    nthM a (tabM (f + 1) ⟪W, r⟫) =
      ⟪a + wlen (cmpWordM (atM (.lt (Term.num j) (.var 0)) k)
        ((wordnum (Term.num j).encode : ℕ) : V) (numcodeM k)),
        atM (.lt (Term.num j) (.var 0)) k⟫ + 1 := by
  obtain ⟨htag, t, t2, hend, hX, hY⟩ :=
    cmp_window (isWord_atM _ k) (isWord_cast _).1 (isWord_numcodeM k) hW
  exact cmp_node hjk htag hend hX hY

/-- **The entry of a bounded quotation node word**, from the entry of the quoted word in its
own table and its length bound. -/
theorem entry_qhole {W f a k w gsc : V} {vf φ : Formula} {D : ℕ} (hvf : vf.noParam = true)
    (hvs : vf.scope ≤ 2) (hφ : φ.noParam = true) (hφs : φ.scope ≤ 1) (hD : 1 ≤ D)
    (hw : IsWord w)
    (hW : HasAt W (qWordM (atM (Claims.boxDiv vf φ D) k) ((wordnum φ.encode : ℕ) : V)
      (numcodeM k) ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V) w) a)
    (hf : wlen (qWordM (atM (Claims.boxDiv vf φ D) k) ((wordnum φ.encode : ℕ) : V)
      (numcodeM k) ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V) w) ≤ f)
    (hin : nthM 0 (tabM (wlen w + 1) ⟪w, ⟪((wordnum vf.encode : ℕ) : V), gsc⟫⟫) =
      ⟪wlen w, atM φ k⟫ + 1)
    (hlen : wlen w ≤ k / (D : V)) :
    nthM a (tabM (f + 1) ⟪W, ⟪((wordnum vf.encode : ℕ) : V), gsc⟫⟫) =
      ⟪a + wlen (qWordM (atM (Claims.boxDiv vf φ D) k) ((wordnum φ.encode : ℕ) : V)
        (numcodeM k) ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V) w),
        atM (Claims.boxDiv vf φ D) k⟫ + 1 := by
  obtain ⟨htag, t, t2, t3, p5, hend, hphi, hnum, hins, hWw, hq⟩ :=
    q_window (isWord_atM _ k) (isWord_cast _).1 (isWord_numcodeM k) (isWord_cast _).1 hw hW
  rw [← hq]
  exact qhole_node hvf hvs hφ hφs hD htag hend hphi hnum hins
    (leaf_transport hWw (q_fuel hw hf) hin) (by rw [add_tsub_cancel_left]; exact hlen)

/-! ## Acceptance -/

/-- The code of a verifier without template arguments and of scope at most `2` passes the
acceptance test and the scope test of the checker. -/
theorem vf_code_facts {vf : Formula} (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2) :
    acceptM ((wordnum vf.encode : ℕ) : V) ≠ 0 ∧
      fscopeLeP.eval ![((wordnum vf.encode : ℕ) : V), 2] ≠ 0 := by
  refine ⟨acceptM_cast_ne hvf, ?_⟩
  have h := fscopeLeP_cast (V := V) hvs
  have e : ((2 : ℕ) : V) = 2 := by norm_num
  rw [e] at h
  rw [h]
  exact _root_.one_ne_zero

/-- The decoder of words is nonzero at a word. -/
private theorem decodeP_ne_zero {x : V} (hx : IsWord x) : decodeP.eval ![x] ≠ 0 := by
  have h1 : wordTestP.eval ![x] = x := by
    change wcat x 1 = x
    exact wcat_one_right hx
  have h0 : x ≠ 0 := (lt_of_lt_of_le one_pos (one_le_of_isWord hx)).ne'
  have e : decodeP.eval ![x] = x + 1 := by
    simp only [decodeP, Fn.eval_ite, Fn.eval_call₁, Fn.eval_var, Fn.eval_add, Fn.eval_one,
      Fn.eval_zero, Matrix.cons_val_zero, h1]
    exact ite_eq_right h0
  rw [e]
  exact succ_ne_zero_model x

/-- The closed decoder at `(w, v, g)` returns `y + 1` once the word `w` has the entry `(|w|, y)`
at its first position in its own table: the converse of `decodeCP_eq_succ`. -/
private theorem decodeCP_of_entry {w v g y : V}
    (h : nthM 0 (tabM (wlen w + 1) ⟪w, ⟪v, g⟫⟫) = ⟪wlen w, y⟫ + 1) :
    (decodeCP false).eval ![⟪w, ⟪v, g⟫⟫] = y + 1 := by
  obtain ⟨x, hx⟩ : ∃ x : Fin 1 → V, x = ![⟪w, ⟪v, g⟫⟫] := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : x 0 = ⟪w, ⟪v, g⟫⟫ := by subst hx; rfl
  have er : (Fn.call₂ nthP .zero
      (.call₂ (tabC false) (.add (.len (.fst (.var 0))) .one) (.var 0)) : Fn 1).eval x =
      nthM 0 (tabM (wlen w + 1) ⟪w, ⟪v, g⟫⟫) := by
    change nthP.eval ![0, (tabC false).eval ![wlen (π₁ (x 0)) + 1, x 0]] =
      nthP.eval ![0, (tabC false).eval ![wlen w + 1, ⟪w, ⟪v, g⟫⟫]]
    rw [hx0, pi₁_pair]
  have el : (Fn.len (.fst (.var 0)) : Fn 1).eval x = wlen w := by
    change wlen (π₁ (x 0)) = wlen w
    rw [hx0, pi₁_pair]
  simp only [decodeCP, Fn.eval_ite, eval_ifEq₂, Fn.eval_zero, er, el, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_sub, Fn.eval_add, Fn.eval_one]
  rw [h, add_tsub_cancel_right, pi₁_pair, pi₂_pair, ite_eq_right (succ_ne_zero_model _),
    ite_eq_left (rfl : wlen w = wlen w)]

/-- **Acceptance from the root entry**, the converse of `input_leaf`: a word `W` with the entry
`(|W|, y)` at its first position in its own table is accepted at `(⌜vf⌝, W, y)`. -/
theorem accept_of_entry {gsC : ℕ} {vf : Formula} (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2)
    {W y : V} (hW : IsWord W) (hy : IsWord y)
    (h : nthM 0 (tabM (wlen W + 1) ⟪W, ⟪((wordnum vf.encode : ℕ) : V), (gsC : V)⟫⟫) =
      ⟪wlen W, y⟫ + 1) :
    (checkCP false gsC).eval ![((wordnum vf.encode : ℕ) : V), W, y] = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → V, u = ![((wordnum vf.encode : ℕ) : V), W, y] := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : u 0 = ((wordnum vf.encode : ℕ) : V) := by subst hu; rfl
  have hu1 : u 1 = W := by subst hu; rfl
  have hu2 : u 2 = y := by subst hu; rfl
  have hrfa : (rfa (Fn.var 0) : Fn 3).eval u = ((wordnum vf.encode : ℕ) : V) + 1 :=
    rfa_eval_acc (Fn.var 0) (by rw [Fn.eval_var, hu0]) (acceptM_cast_ne hvf)
  have hdec : (Fn.call₁ (decodeCP false)
      (.pr (.var 1) (.pr (.sub (rfa (.var 0)) .one) (.num gsC))) : Fn 3).eval u = y + 1 := by
    simp only [Fn.eval_call₁, Fn.eval_pr, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_num,
      hu1, hrfa, add_tsub_cancel_right]
    exact decodeCP_of_entry h
  have hd0 : (Fn.call₁ decodeP (Fn.var 0) : Fn 3).eval u ≠ 0 := by
    rw [Fn.eval_call₁, Fn.eval_var, hu0]
    exact decodeP_ne_zero (isWord_cast _).1
  have hd1 : (Fn.call₁ decodeP (Fn.var 1) : Fn 3).eval u ≠ 0 := by
    rw [Fn.eval_call₁, Fn.eval_var, hu1]
    exact decodeP_ne_zero hW
  have hd2 : (Fn.call₁ decodeP (Fn.var 2) : Fn 3).eval u ≠ 0 := by
    rw [Fn.eval_call₁, Fn.eval_var, hu2]
    exact decodeP_ne_zero hy
  have hr : (rfa (Fn.var 0) : Fn 3).eval u ≠ 0 := by
    rw [hrfa]
    exact succ_ne_zero_model _
  have hsc : (Fn.call₂ fscopeLeP (.sub (rfa (.var 0)) .one) (.num 2) : Fn 3).eval u ≠ 0 := by
    rw [Fn.eval_call₂, Fn.eval_sub, Fn.eval_one, hrfa, add_tsub_cancel_right, Fn.eval_num,
      fscopeLeP_cast (V := V) hvs]
    exact _root_.one_ne_zero
  have hd : (Fn.call₁ (decodeCP false)
      (.pr (.var 1) (.pr (.sub (rfa (.var 0)) .one) (.num gsC))) : Fn 3).eval u ≠ 0 := by
    rw [hdec]
    exact succ_ne_zero_model _
  simp only [checkCP, Fn.eval_ite, Fn.eval_zero]
  rw [ite_eq_right hd0, ite_eq_right hd1, ite_eq_right hd2, ite_eq_right hr, ite_eq_right hsc,
    ite_eq_right hd, eval_ifEq₂, Fn.eval_sub, hdec, Fn.eval_one, add_tsub_cancel_right,
    Fn.eval_var, hu2]
  exact ite_eq_left rfl

end CertProg

end CDEBot.Arith
