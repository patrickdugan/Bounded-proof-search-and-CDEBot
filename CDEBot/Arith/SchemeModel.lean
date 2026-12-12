import CDEBot.Arith.EntryModel
import CDEBot.Arith.LengthModel
import CDEBot.Lob.Schemes

/-!
# Certificate schemes inside a model (M20e)

In every model of `IΣ₁`, a well-typed certificate scheme printed at the budget `k` and an input
word `w` is accepted by the checker program with its end `χ(k̄)`, and its length is at most
`⌊k/D'⌋` beyond its cutoff.

* the printers of the constructors as the node words of `EntryModel` (`printerM_mp`,
  `printerM_spec`, `printerM_cmp`, `printerM_qhole`);
* **the induction on schemes** `scheme_entry`: the printed scheme at position `a` of any word
  `W` has the entry `(a + |P|, χ(k̄))` after `f + 1` rounds once `|P| ≤ f`, given the entry of
  the input word in its own table when the scheme uses its input;
* **acceptance at the root** `scheme_accept`: the checker program accepts the printed scheme
  with its end, and its length is at most `⌊k/D'⌋` beyond the cutoff.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open TrProg (gsCode)

namespace CertProg

open WireProg HexProg SubstProg TableProg InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## The printers of the constructors -/

private theorem printerM_str_eq (c w : V) (s : Bytes) :
    printerM c w (.str s) = ((wordnum s : ℕ) : V) := rfl

private theorem printerM_numeral_eq (c w : V) : printerM c w .numeral = c := rfl

private theorem printerM_hole_eq (c w : V) : printerM c w .hole = w := rfl

private theorem printerM_cat_eq (c w : V) (U U' : Claims.Printer) :
    printerM c w (.cat U U') = wcat (printerM c w U) (printerM c w U') := rfl

private theorem printerM_hex_eq (c w : V) (U : Claims.Printer) :
    printerM c w (.hex U) = xfieldM (printerM c w U) := rfl

private theorem fPrintM_eq_atM (G : Formula) (k : V) :
    fPrintM [some (numcodeM k)] 0 G = atM G k := rfl

theorem printerM_mp {vf φ : Formula} {gs : List Formula} {D : ℕ} {S T : Claims.Scheme}
    {χ : Formula} (k w : V) (h : (Claims.Scheme.mp S T).typed vf gs φ D = some χ) :
    printerM (numcodeM k) w ((Claims.Scheme.mp S T).printer vf gs φ D) =
      mpWordM (atM χ k) (printerM (numcodeM k) w (S.printer vf gs φ D))
        (printerM (numcodeM k) w (T.printer vf gs φ D)) := by
  simp only [Claims.Scheme.printer, h, Option.getD_some, printerM_cat_eq, printerM_str_eq,
    printerM_hex_eq, printerM_formulaPrinter, fPrintM_eq_atM, mpWordM]

theorem printerM_spec {vf φ : Formula} {gs : List Formula} {D : ℕ} {S : Claims.Scheme}
    {χ : Formula} (k w : V) (h : (Claims.Scheme.spec S).typed vf gs φ D = some χ) :
    printerM (numcodeM k) w ((Claims.Scheme.spec S).printer vf gs φ D) =
      specWordM (atM χ k) (numcodeM k) (printerM (numcodeM k) w (S.printer vf gs φ D)) := by
  simp only [Claims.Scheme.printer, h, Option.getD_some, printerM_cat_eq, printerM_str_eq,
    printerM_hex_eq, printerM_numeral_eq, printerM_formulaPrinter, fPrintM_eq_atM, specWordM]

theorem printerM_cmp {vf φ : Formula} {gs : List Formula} {D : ℕ} (j : ℕ) (k w : V) :
    printerM (numcodeM k) w ((Claims.Scheme.cmp j).printer vf gs φ D) =
      cmpWordM (atM (.lt (Term.num j) (.var 0)) k) ((wordnum (Term.num j).encode : ℕ) : V)
        (numcodeM k) := by
  simp only [Claims.Scheme.printer, printerM_cat_eq, printerM_str_eq, printerM_hex_eq,
    printerM_numeral_eq, printerM_formulaPrinter, fPrintM_eq_atM, cmpWordM]

theorem printerM_qhole {vf φ : Formula} {gs : List Formula} {D : ℕ} (k w : V) :
    printerM (numcodeM k) w (Claims.Scheme.qhole.printer vf gs φ D) =
      qWordM (atM (Claims.boxDiv vf φ D) k) ((wordnum φ.encode : ℕ) : V) (numcodeM k)
        ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V) w := by
  simp only [Claims.Scheme.printer, printerM_cat_eq, printerM_str_eq, printerM_hex_eq,
    printerM_numeral_eq, printerM_hole_eq, printerM_formulaPrinter, fPrintM_eq_atM, qWordM]

/-! ## The induction on schemes -/

/-- **The entry of a printed scheme**, by induction on the scheme: at position `a` of any word
`W`, after `f + 1` rounds once its length is at most `f`. The input word `w` enters through its
entry in its own table, which is assumed only when the scheme uses its input. -/
theorem scheme_entry {gs : List Formula} {vf φ : Formula} {D : ℕ}
    (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2) (hφ : φ.noParam = true) (hφs : φ.scope ≤ 1)
    (hD : 1 ≤ D) {k w W : V} (hw : IsWord w) :
    ∀ (S : Claims.Scheme) {χ : Formula} {a f : V}, S.typed vf gs φ D = some χ →
      ((S.maxCmp : ℕ) : V) < k →
      ((S.printer vf gs φ D).lam.m ≠ 0 →
        nthM 0 (tabM (wlen w + 1) ⟪w, ⟪((wordnum vf.encode : ℕ) : V), ((gsCode gs : ℕ) : V)⟫⟫) =
          ⟪wlen w, atM φ k⟫ + 1 ∧ wlen w ≤ k / (D : V)) →
      HasAt W (printerM (numcodeM k) w (S.printer vf gs φ D)) a →
      wlen (printerM (numcodeM k) w (S.printer vf gs φ D)) ≤ f →
      nthM a (tabM (f + 1) ⟪W, ⟪((wordnum vf.encode : ℕ) : V), ((gsCode gs : ℕ) : V)⟫⟫) =
        ⟪a + wlen (printerM (numcodeM k) w (S.printer vf gs φ D)), atM χ k⟫ + 1 := by
  intro S
  induction S with
  | word e =>
    intro χ a f hty _ _ hW hf
    have hdec : Surface.decode e vf gs false = some χ := hty
    have hP : printerM (numcodeM k) w ((Claims.Scheme.word e).printer vf gs φ D) =
        ((wordnum e : ℕ) : V) := rfl
    rw [hP] at hW hf ⊢
    rw [atM_closed (Lob.end_of_decode hdec).2 k]
    exact entry_leaf hW (word_leaf hdec) hf
  | hole =>
    intro χ a f hty _ hin hW hf
    simp only [Claims.Scheme.typed, Option.some.injEq] at hty
    have hP : printerM (numcodeM k) w (Claims.Scheme.hole.printer vf gs φ D) = w := rfl
    rw [hP] at hW hf ⊢
    rw [← hty]
    exact entry_leaf hW (hin (by rw [Lob.lam_m_hole]; exact Nat.one_ne_zero)).1 hf
  | qhole =>
    intro χ a f hty _ hin hW hf
    simp only [Claims.Scheme.typed, Option.some.injEq] at hty
    obtain ⟨hin1, hlen⟩ := hin (by rw [Lob.lam_m_qhole]; exact Nat.one_ne_zero)
    rw [printerM_qhole] at hW hf ⊢
    rw [← hty]
    exact entry_qhole hvf hvs hφ hφs hD hw hW hf hin1 hlen
  | mp S T ihS ihT =>
    intro χ a f hty hcmp hin hW hf
    obtain ⟨H, hS, hT⟩ := Lob.typed_mp_inv hty
    have hmax : (Claims.Scheme.mp S T).maxCmp = max S.maxCmp T.maxCmp := rfl
    rw [hmax] at hcmp
    have hcS : ((S.maxCmp : ℕ) : V) < k :=
      lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left _ _)) hcmp
    have hcT : ((T.maxCmp : ℕ) : V) < k :=
      lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right _ _)) hcmp
    have hχ := Lob.typed_wf hvf hvs hφ hφs (Claims.Scheme.mp S T) hty
    rw [printerM_mp k w hty] at hW hf ⊢
    exact entry_mp (H := H) hχ.1 hχ.2 (isWord_printerM (isWord_numcodeM k) hw _)
      (isWord_printerM (isWord_numcodeM k) hw _) hW hf
      (fun _ _ h1 h2 => ihS hS hcS (fun h => hin (by rw [Lob.lam_m_mp]; omega)) h1 h2)
      (fun _ _ h1 h2 => ihT hT hcT (fun h => hin (by rw [Lob.lam_m_mp]; omega)) h1 h2)
  | spec S ihS =>
    intro χ a f hty hcmp hin hW hf
    obtain ⟨H, hS, rfl⟩ := Lob.typed_spec_inv hty
    have hmax : (Claims.Scheme.spec S).maxCmp = S.maxCmp := rfl
    rw [hmax] at hcmp
    have hH := (Lob.typed_wf hvf hvs hφ hφs S hS).1
    simp only [Formula.noParam] at hH
    have hsc := (Lob.typed_wf hvf hvs hφ hφs (Claims.Scheme.spec S) hty).2
    rw [printerM_spec k w hty] at hW hf ⊢
    exact entry_spec hH hsc (isWord_printerM (isWord_numcodeM k) hw _) hW hf
      (fun _ _ h1 h2 => ihS hS hcmp (fun h => hin (by rw [Lob.lam_m_spec]; exact h)) h1 h2)
  | cmp j =>
    intro χ a f hty hcmp _ hW _
    simp only [Claims.Scheme.typed, Option.some.injEq] at hty
    have hmax : (Claims.Scheme.cmp j).maxCmp = j := rfl
    rw [hmax] at hcmp
    rw [printerM_cmp] at hW ⊢
    rw [← hty]
    exact entry_cmp hcmp hW

/-- **Acceptance of a printed scheme**: beyond the cutoff, the checker program accepts the
scheme printed at `k` and `w` with its end `χ(k̄)`, and its length is at most `⌊k/D'⌋`. -/
theorem scheme_accept {gs : List Formula} {vf φ χ : Formula} {D D' : ℕ}
    (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2) (hφ : φ.noParam = true) (hφs : φ.scope ≤ 1)
    (hD : 1 ≤ D) (hD' : 1 ≤ D') (S : Claims.Scheme) (hm : (S.printer vf gs φ D).lam.m * D' < D)
    (hty : S.typed vf gs φ D = some χ) {k w : V} (hw : IsWord w)
    (hk : ((S.cutoff vf gs φ D D' : ℕ) : V) < k)
    (hin : (S.printer vf gs φ D).lam.m ≠ 0 →
      nthM 0 (tabM (wlen w + 1) ⟪w, ⟪((wordnum vf.encode : ℕ) : V), ((gsCode gs : ℕ) : V)⟫⟫) =
        ⟪wlen w, atM φ k⟫ + 1 ∧ wlen w ≤ k / (D : V)) :
    wlen (printerM (numcodeM k) w (S.printer vf gs φ D)) ≤ k / (D' : V) ∧
      (checkCP false (gsCode gs)).eval
        ![((wordnum vf.encode : ℕ) : V), printerM (numcodeM k) w (S.printer vf gs φ D),
          atM χ k] = 1 := by
  refine ⟨schemeM_len S hD' hm hw hk (fun h => (hin h).2), ?_⟩
  have hcmp : ((S.maxCmp : ℕ) : V) < k :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Lob.maxCmp_le_cutoff vf gs φ D D' S)) hk
  have hE := scheme_entry (W := printerM (numcodeM k) w (S.printer vf gs φ D)) hvf hvs hφ hφs
    hD hw S hty hcmp hin (hasAt_self _) le_rfl
  rw [zero_add] at hE
  exact accept_of_entry hvf hvs (isWord_printerM (isWord_numcodeM k) hw _) (isWord_atM χ k) hE

end CertProg

end CDEBot.Arith
