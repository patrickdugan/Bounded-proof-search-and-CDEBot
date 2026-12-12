import CDEBot.Arith.WireModel
import CDEBot.Arith.TableModel
import CDEBot.Arith.CertProg

/-!
# Transport of the checker table inside a model (M20b)

A certificate placed inside a larger word keeps its checker entries, shifted by its position.
This file proves that inside an arbitrary model of `IΣ₁`, for words and positions that may be
nonstandard, as a spike for the full transport of M20e:

* `WireProg.sepM_spec`: a separator found inside the word is the first one;
* `WireProg.sliceM_shift`, `HexProg.chunkM_shift`, `HexProg.hexFieldM_shift`: slices, chunks
  and hexadecimal fields inside a window read the same bytes in the larger word;
* `CertProg.stepCM_field`, `CertProg.stepCM_nofield`: one round of the checker table, by its
  fields;
* `CertProg.mp_transport`: **the entry of a modus ponens node moves into a larger word**, when
  the entries of its children do.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC

namespace WireProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem succ_ne_zero_model (x : V) : x + 1 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one x))

/-! ## Separators -/

theorem sepM_le (a p c : V) : sepM a p c ≤ wlen a := by
  have key : ∀ j, sepGM j a ⟪p, c⟫ ≤ wlen a := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ j ih =>
      rw [sepGM_succ]
      split_ifs
      · exact le_trans tsub_le_self tsub_le_self
      · exact ih
      · exact ih
  rw [sepM_eq_sepGM]
  exact key _

/-- Without a separator from `p` on, `sep` gives the length. -/
theorem sepM_none {a p c : V} (h : ∀ i < wlen a, p ≤ i → byteM a i ≠ c) :
    sepM a p c = wlen a := by
  have key : ∀ j, j ≤ wlen a → sepGM j a ⟪p, c⟫ = wlen a := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => intro _; exact sepGM_zero a _
    case succ j ih =>
      intro hj
      rw [sepGM_succ, ih (le_trans le_self_add hj)]
      have hpos : 0 < wlen a := lt_of_lt_of_le (lt_of_le_of_lt zero_le (lt_add_one j)) hj
      have hlt : wlen a - 1 - j < wlen a := lt_of_le_of_lt tsub_le_self (tsub_lt_self hpos one_pos)
      by_cases hp : p ≤ wlen a - 1 - j
      · rw [ite_eq_left hp, ite_eq_right (h _ hlt hp)]
      · rw [ite_eq_right hp]
  rw [sepM_eq_sepGM, key _ le_rfl]

/-- **A separator found inside the word is the first one** from `p` on. -/
theorem sepM_spec {a p c : V} (hs : sepM a p c < wlen a) :
    p ≤ sepM a p c ∧ byteM a (sepM a p c) = c ∧
      ∀ i, p ≤ i → i < sepM a p c → byteM a i ≠ c := by
  have hex : ∃ i, i < wlen a ∧ p ≤ i ∧ byteM a i = c := by
    by_contra hn
    push Not at hn
    rw [sepM_none fun i hi hp => hn i hi hp] at hs
    exact _root_.lt_irrefl _ hs
  obtain ⟨i, hi⟩ := hex
  obtain ⟨t, ⟨ht, hpt, hc⟩, hmin⟩ := InductionOnHierarchy.least_number 𝚺 1
    (P := fun i => i < wlen a ∧ p ≤ i ∧ byteM a i = c) (by definability) hi
  have hne : ∀ i, p ≤ i → i < t → byteM a i ≠ c :=
    fun i hp hit hc' => hmin i hit ⟨lt_trans hit ht, hp, hc'⟩
  rw [sepM_eq hpt ht hc hne]
  exact ⟨hpt, hc, hne⟩

/-! ## Slices -/

theorem sliceGM_le_start {a p q : V} : ∀ j, j ≤ p → sliceGM j a ⟪p, q⟫ = 1 := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; exact sliceGM_zero a _
  case succ j ih =>
    intro hj
    rw [sliceGM_succ, ite_eq_right fun hh => not_le.mpr (succ_le_iff_lt.mp hj) hh.1,
      ih (le_trans le_self_add hj)]

theorem sliceGM_ge_end {a p q : V} : ∀ j, sliceGM (q + j) a ⟪p, q⟫ = sliceGM q a ⟪p, q⟫ := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => rw [add_zero]
  case succ j ih =>
    rw [← add_assoc, sliceGM_succ, ite_eq_right fun hh => not_lt.mpr le_self_add hh.2, ih]

theorem sliceM_eq_end {a p q : V} (hq : q ≤ wlen a) : sliceM a p q = sliceGM q a ⟪p, q⟫ := by
  obtain ⟨j, hj⟩ := le_iff_exists_add.mp hq
  rw [sliceM_eq, hj, sliceGM_ge_end]

/-- **A slice inside a window** reads the same bytes in the larger word. -/
theorem sliceM_shift {W u a p q : V} (h : HasAt W u a) (hpq : p ≤ q) (hq : q ≤ wlen u) :
    sliceM W (a + p) (a + q) = sliceM u p q := by
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hpq
  have key : ∀ j, j ≤ d →
      sliceGM (a + (p + j)) W ⟪a + p, a + (p + d)⟫ = sliceGM (p + j) u ⟪p, p + d⟫ := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      intro _
      rw [add_zero, sliceGM_le_start _ le_rfl, sliceGM_le_start _ le_rfl]
    case succ j ih =>
      intro hj
      have hjd : j < d := succ_le_iff_lt.mp hj
      have hlt : p + j < p + d := (add_lt_add_iff_left p).mpr hjd
      rw [← add_assoc p j 1, ← add_assoc a (p + j) 1, sliceGM_succ, sliceGM_succ,
        ih (le_of_lt hjd),
        ite_eq_left ⟨(add_le_add_iff_left a).mpr le_self_add, (add_lt_add_iff_left a).mpr hlt⟩,
        ite_eq_left ⟨le_self_add, hlt⟩, h.2 _ (lt_of_lt_of_le hlt hq)]
  have hW : a + (p + d) ≤ wlen W := le_trans ((add_le_add_iff_left a).mpr hq) h.1
  rw [sliceM_eq_end hW, sliceM_eq_end hq, key d le_rfl]

end WireProg

namespace HexProg

open WireProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Chunks and hexadecimal fields -/

theorem chunkM_eq (a p : V) : chunkM a p =
    if sepM a p 46 = wlen a then 0 else ⟪sepM a p 46 + 1, sliceM a p (sepM a p 46)⟫ + 1 := by
  simp only [chunkM, chunkP, sepM, sliceM, InstProg.eval_ifEq₂, Fn.eval_call₃, Fn.eval_var,
    Fn.eval_len, Fn.eval_num, Fn.eval_zero, Fn.eval_add, Fn.eval_pr, Fn.eval_one]
  split_ifs <;> simp_all

theorem hexFieldM_eq (a p : V) : hexFieldM a p =
    if chunkM a p = 0 then 0 else
    if hexbytesM (π₂ (chunkM a p - 1)) = 0 then 0 else
    ⟪π₁ (chunkM a p - 1), hexbytesM (π₂ (chunkM a p - 1)) - 1⟫ + 1 := by
  simp [hexFieldM, hexFieldP, chunkM, hexbytesM]
  split_ifs <;> simp_all

/-- **A chunk inside a window** is found in the larger word, shifted. -/
theorem chunkM_shift {W u a i t s : V} (hWu : HasAt W u a) (h : chunkM u i = ⟪t, s⟫ + 1) :
    chunkM W (a + i) = ⟪a + t, s⟫ + 1 := by
  rw [chunkM_eq] at h
  split_ifs at h with hs
  · exact absurd h.symm (succ_ne_zero_model _)
  have hlt : sepM u i 46 < wlen u := lt_of_le_of_ne (sepM_le u i 46) hs
  obtain ⟨hpi, hc, hne⟩ := sepM_spec hlt
  have hsW : sepM W (a + i) 46 = a + sepM u i 46 := by
    refine sepM_eq ((add_le_add_iff_left a).mpr hpi) (hWu.lt hlt) (by rw [hWu.2 _ hlt]; exact hc) ?_
    intro j hj1 hj2
    obtain ⟨j', rfl⟩ := le_iff_exists_add.mp (le_trans le_self_add hj1)
    have h1 : i ≤ j' := le_of_add_le_add_left hj1
    have h2 : j' < sepM u i 46 := lt_of_add_lt_add_left hj2
    rw [hWu.2 _ (lt_trans h2 hlt)]
    exact hne j' h1 h2
  have hne' : a + sepM u i 46 ≠ wlen W := ne_of_lt (hWu.lt hlt)
  obtain ⟨ht, hs'⟩ := pair_ext_iff.mp (add_right_cancel h)
  rw [chunkM_eq, hsW, ite_eq_right hne', sliceM_shift hWu hpi (le_of_lt hlt), ← ht, ← hs',
    add_assoc]

/-- **A hexadecimal field inside a window** is read in the larger word, shifted. -/
theorem hexFieldM_shift {W u a i t x : V} (hWu : HasAt W u a)
    (h : hexFieldM u i = ⟪t, x⟫ + 1) : hexFieldM W (a + i) = ⟪a + t, x⟫ + 1 := by
  rw [hexFieldM_eq] at h
  split_ifs at h with hc hb
  · exact absurd h.symm (succ_ne_zero_model _)
  · exact absurd h.symm (succ_ne_zero_model _)
  obtain ⟨ht, hx⟩ := pair_ext_iff.mp (add_right_cancel h)
  have hc' : chunkM u i = ⟪π₁ (chunkM u i - 1), π₂ (chunkM u i - 1)⟫ + 1 := by
    rw [pair_unpair, tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hc))]
  have hW := chunkM_shift hWu hc'
  rw [hexFieldM_eq, hW]
  simp [hb, ← ht, ← hx]

end HexProg

namespace CertProg

open WireProg HexProg SubstProg TableProg InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## One round of the checker table -/

/-- The checker table, in a model. -/
noncomputable def tabM (f x : V) : V := (tabC false).eval ![f, x]

/-- One round of the checker table, in a model. -/
noncomputable def stepCM (e T x : V) : V := (stepC false).eval ![e, T, x]

/-- The six constructors, in a model. -/
noncomputable def dispM (x T y : V) : V := dispP.eval ![x, T, y]

/-- The acceptance test of the instance machine, in a model. -/
noncomputable def acceptM (c : V) : V := acceptAtP.eval ![c]

theorem tabM_succ {f x e : V} (he : e < wlen (π₁ x)) :
    nthM e (tabM (f + 1) x) = stepCM e (tabM f x) x :=
  nthM_tableM_succ (stepC false) sizeC (by simpa [sizeM, sizeC] using he)

theorem tabM_ge {x e : V} (he : wlen (π₁ x) ≤ e) (f : V) : nthM e (tabM f x) = 0 :=
  nthM_tableM_ge (stepC false) sizeC (by simpa [sizeM, sizeC] using he) f

theorem stepCM_nofield {e T x : V} (hH : hexFieldM (π₁ x) (e + 1) = 0) : stepCM e T x = 0 := by
  have hH' : hexFieldP.eval ![π₁ x, e + 1] = 0 := hH
  simp [stepCM, stepC, sH, sW, hH']

/-- **One round of the checker table** at a node whose end field holds `c`, ending at `t`. -/
theorem stepCM_field {e T x t c : V} (hH : hexFieldM (π₁ x) (e + 1) = ⟪t, c⟫ + 1) :
    stepCM e T x =
      if e < wlen (π₁ x) ∧ ¬ byteM (π₁ x) e < 48 ∧ ¬ 53 < byteM (π₁ x) e ∧ acceptM c ≠ 0 ∧
        instM c 0 = c
      then dispM x T ⟪byteM (π₁ x) e, ⟪c, t⟫⟫ else 0 := by
  have hH' : hexFieldP.eval ![π₁ x, e + 1] = ⟪t, c⟫ + 1 := hH
  simp only [stepCM, stepC, sH, sTag, sW, sR, sPad, rfa, closedP, Fn.eval_ite, eval_ltP,
    Fn.eval_var, Fn.eval_len, Fn.eval_fst, Fn.eval_snd, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_call₃, Fn.eval_add, Fn.eval_one, Fn.eval_sub, Fn.eval_pr, Fn.eval_num, Fn.eval_zero,
    eval_ifEq₂, byteAt, ↓reduceIte, Bool.false_eq_true]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, add_tsub_cancel_right, Nat.cast_ofNat]
  by_cases h1 : e < wlen (π₁ x) <;> by_cases h2 : byteP.eval ![π₁ x, e] < 48 <;>
    by_cases h3 : 53 < byteP.eval ![π₁ x, e] <;> by_cases h4 : acceptM c = 0 <;>
    by_cases h5 : instM c 0 = c <;>
    simp_all [acceptM, instM, dispM, byteM]

/-- The code of `h → f`, in a model. -/
noncomputable def impM (h f : V) : V := wcat ((wordnum [51] : ℕ) : V) (wcat h f)

theorem b49P_eval (x T F p : V) : b49P.eval ![x, T, ⟪F, p⟫] =
    if nthM p T = 0 then 0 else
    if nthM (π₁ (nthM p T - 1)) T = 0 then 0 else
    if π₂ (nthM p T - 1) = impM (π₂ (nthM (π₁ (nthM p T - 1)) T - 1)) F
    then ⟪π₁ (nthM (π₁ (nthM p T - 1)) T - 1), F⟫ + 1 else 0 := by
  simp only [b49P, bA, b49B, child, bP, bF, resC, PayloadProg.impC, Fn.eval_ite, Fn.eval_call₂,
    Fn.eval_snd, Fn.eval_fst, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_add, Fn.eval_pr,
    Fn.eval_cat, Fn.eval_zero, eval_ifEq₂, eval_wordC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair]
  rfl

/-- A modus ponens node on the entries of its children. -/
theorem b49P_fwd {x T F p q1 q A B : V} (hA : nthM p T = ⟪q1, A⟫ + 1)
    (hB : nthM q1 T = ⟪q, B⟫ + 1) (himp : A = impM B F) :
    b49P.eval ![x, T, ⟪F, p⟫] = ⟪q, F⟫ + 1 := by
  rw [b49P_eval, hA]
  simp [hB, himp]

/-- An accepted modus ponens node has accepted children. -/
theorem b49P_inv {x T F p q c : V} (h : b49P.eval ![x, T, ⟪F, p⟫] = ⟪q, c⟫ + 1) :
    ∃ q1 A B, nthM p T = ⟪q1, A⟫ + 1 ∧ nthM q1 T = ⟪q, B⟫ + 1 ∧ A = impM B F ∧ c = F := by
  rw [b49P_eval] at h
  split_ifs at h with h1 h2 h3
  · exact absurd h.symm (succ_ne_zero_model _)
  · exact absurd h.symm (succ_ne_zero_model _)
  · obtain ⟨hq, hc⟩ := pair_ext_iff.mp (add_right_cancel h)
    refine ⟨π₁ (nthM p T - 1), π₂ (nthM p T - 1), π₂ (nthM (π₁ (nthM p T - 1)) T - 1), ?_, ?_,
      h3, hc.symm⟩
    · rw [pair_unpair, tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h1))]
    · rw [← hq, pair_unpair, tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h2))]
  · exact absurd h.symm (succ_ne_zero_model _)

theorem dispM_49 (x T y : V) : dispM x T ⟪49, y⟫ = b49P.eval ![x, T, y] := by
  simp [dispM, dispP]

/-! ## Transport -/

/-- **Transport of a modus ponens node**: when the entries of the children of a modus ponens node
of `u` move into `W`, shifted by the position `a` of the window, so does its own entry. -/
theorem mp_transport {W u a r f fW e q c : V} (hWu : HasAt W u a)
    (he : nthM e (tabM (f + 1) ⟪u, r⟫) = ⟪q, c⟫ + 1) (htag : byteM u e = 49)
    (ih : ∀ p q' c', nthM p (tabM f ⟪u, r⟫) = ⟪q', c'⟫ + 1 →
      nthM (a + p) (tabM fW ⟪W, r⟫) = ⟪a + q', c'⟫ + 1) :
    nthM (a + e) (tabM (fW + 1) ⟪W, r⟫) = ⟪a + q, c⟫ + 1 := by
  have heu : e < wlen u := by
    by_contra hn
    rw [tabM_ge (by simpa using not_lt.mp hn)] at he
    exact absurd he.symm (succ_ne_zero_model _)
  rw [tabM_succ (by simpa using heu)] at he
  rcases eq_or_ne (hexFieldM u (e + 1)) 0 with h0 | h0
  · rw [stepCM_nofield (by simpa using h0)] at he
    exact absurd he.symm (succ_ne_zero_model _)
  obtain ⟨t, c0, hH⟩ : ∃ t c0, hexFieldM u (e + 1) = ⟪t, c0⟫ + 1 :=
    ⟨_, _, by rw [pair_unpair, tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h0))]⟩
  rw [stepCM_field (by simpa using hH)] at he
  split_ifs at he with hcond
  swap
  · exact absurd he.symm (succ_ne_zero_model _)
  obtain ⟨-, -, -, hacc, hcl⟩ := hcond
  simp only [pi₁_pair] at he
  rw [htag, dispM_49] at he
  obtain ⟨q1, A, B, hA, hB, himp, rfl⟩ := b49P_inv he
  have hAW := ih _ _ _ hA
  have hBW := ih _ _ _ hB
  have heW : a + e < wlen W := hWu.lt heu
  rw [tabM_succ (by simpa using heW)]
  have hHW : hexFieldM W (a + e + 1) = ⟪a + t, c⟫ + 1 := by
    rw [add_assoc]
    exact hexFieldM_shift hWu hH
  rw [stepCM_field (by simpa using hHW)]
  have htagW : byteM W (a + e) = 49 := by rw [hWu.2 _ heu, htag]
  simp only [pi₁_pair]
  rw [htagW, ite_eq_left ⟨heW, by norm_num, by norm_num, hacc, hcl⟩, dispM_49]
  exact b49P_fwd hAW hBW himp

end CertProg

end CDEBot.Arith
