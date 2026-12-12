import CDEBot.Arith.TransportModel

/-!
# Transport of the checker table into larger words (M20e)

A certificate placed inside a larger word keeps all its checker entries, shifted by its position,
at any larger number of rounds: the model companion of `cert_transport`. This file proves it
inside an arbitrary model of `IΣ₁`, for words, positions and fuel that may be nonstandard. A
nonzero entry `⟪q, c⟫ + 1` of a word `u` at `p` satisfies `p < q ≤ |u|`. Each of the six
constructors keeps this invariant and moves with the shift, since it reads only field values,
child entries, a slice inside a child's window and a difference of positions. A `Π₁` induction on
the fuel, with the extra rounds fixed, then moves the whole table.

* `SubstProg.nthM_defined`, `CertProg.tabM_defined`: entries and the checker table as `Σ₁`
  functions, for the definability side conditions of internal induction;
* `HexProg.hexFieldM_bounds`: a field read inside a word ends after its start and inside the word;
* `CertProg.b48P_transport` … `CertProg.b52P_transport`, `CertProg.dispM_transport`: the six
  constructors move into a larger word;
* `CertProg.node_transport`: one round of the table moves;
* `CertProg.tabM_moves`, `CertProg.tabM_transport`: **the entries of the checker table of `u` move
  into every word that holds `u`, shifted by its position, at every larger fuel**;
* `CertProg.tabM_bounds`, `CertProg.tabM_mono`, `CertProg.leaf_transport`: the invariant, fuel
  monotonicity, and the move of the root entry of a word from its own table.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC

namespace SubstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance nthM_defined : 𝚺ᴬ₁-Function₂ (nthM : V → V → V) via nthP.graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance nthM_definable : 𝚺ᴬ₁-Function₂ (nthM : V → V → V) := nthM_defined.to_definable

end SubstProg

namespace HexProg

open WireProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- **A field read inside a word** ends after its start and inside the word. -/
theorem hexFieldM_bounds {u i t x : V} (h : hexFieldM u i = ⟪t, x⟫ + 1) :
    i < t ∧ t ≤ wlen u := by
  rw [hexFieldM_eq] at h
  split_ifs at h with hc hb
  · exact absurd h.symm (succ_ne_zero_model _)
  · exact absurd h.symm (succ_ne_zero_model _)
  have ht : π₁ (chunkM u i - 1) = t := (pair_ext_iff.mp (add_right_cancel h)).1
  rw [chunkM_eq] at hc ht
  by_cases hs : sepM u i 46 = wlen u
  · rw [ite_eq_left hs] at hc
    exact absurd rfl hc
  rw [ite_eq_right hs, add_tsub_cancel_right, pi₁_pair] at ht
  have hlt : sepM u i 46 < wlen u := lt_of_le_of_ne (sepM_le u i 46) hs
  rw [← ht]
  exact ⟨lt_of_le_of_lt (sepM_spec hlt).1 (lt_add_one _), succ_le_iff_lt.mpr hlt⟩

end HexProg

namespace CertProg

open WireProg HexProg SubstProg TableProg InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Entries -/

instance tabM_defined : 𝚺ᴬ₁-Function₂ (tabM : V → V → V) via (tabC false).graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance tabM_definable : 𝚺ᴬ₁-Function₂ (tabM : V → V → V) := tabM_defined.to_definable

/-- A nonzero value is a pair plus one. -/
theorem eq_pair_of_ne_zero {z : V} (h : z ≠ 0) : z = ⟪π₁ (z - 1), π₂ (z - 1)⟫ + 1 := by
  rw [pair_unpair, tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h))]

/-- Before the first round every entry is `0`. -/
@[simp] theorem nthM_tabM_zero (e x : V) : nthM e (tabM 0 x) = 0 :=
  nthM_tableM_zero (stepC false) sizeC e x

/-- The nonzero entries of `T` lie inside `u` and move into `T'`, shifted by `a`. -/
def TabMoves (u a T T' : V) : Prop :=
  ∀ p q c, nthM p T = ⟪q, c⟫ + 1 → p < q ∧ q ≤ wlen u ∧ nthM (a + p) T' = ⟪a + q, c⟫ + 1

private theorem exists_pair_of_ne_zero {z : V} (h : z ≠ 0) : ∃ t x, z = ⟪t, x⟫ + 1 :=
  ⟨_, _, eq_pair_of_ne_zero h⟩

/-! ## The six constructors

Each constructor is unfolded at both words at once. Its reads of the word and of the table are
rewritten outermost first, by the shift lemmas and the table hypothesis; both sides are then the
same nest of tests on values, which one `split_ifs` closes. The bounded quotation node has too
many tests for `split_ifs`; its tests are passed one at a time instead. The evaluation of programs
is irreducible here, so that no test unfolds a program, and the readers of terms and formulas, the
instruction byte and the guard on the verifier stay single values. -/

private theorem succ_eq_zero_eq_false (x : V) : (x + 1 = 0) = False :=
  eq_false (succ_ne_zero_model x)

private theorem ite_ite_one_zero (P : Prop) [Decidable P] (X Y : V) :
    (if (if P then (1 : V) else 0) = 0 then X else Y) = if P then Y else X := by
  by_cases hP : P <;> simp [hP]

private theorem hexFieldP_eval (a b : V) : hexFieldP.eval ![a, b] = hexFieldM a b := rfl

private theorem nthP_eval (a b : V) : nthP.eval ![a, b] = nthM a b := rfl

private theorem sliceP_eval (a b c : V) : sliceP.eval ![a, b, c] = sliceM a b c := rfl

private theorem byteP_eval (a b : V) : byteP.eval ![a, b] = byteM a b := rfl

/-- `rta`, on a value. -/
private noncomputable def rtaM (x : V) : V := (rta (.var 0) : Fn 1).eval ![x]

/-- `rfa`, on a value. -/
private noncomputable def rfaM (x : V) : V := (rfa (.var 0) : Fn 1).eval ![x]

/-- The instruction byte of a bounded quotation node, on the value of its last field. -/
private noncomputable def insM (x : V) : V :=
  (.ite (.len (.var 0)) (byteAt (.var 0) .zero) .zero : Fn 1).eval ![x]

/-- The guard on the verifier of a bounded quotation node, on the verifier code. -/
private noncomputable def gM (x : V) : V :=
  (.ite (.call₁ acceptAtP (.var 0)) (.call₂ fscopeLeP (.var 0) (.num 2)) .zero : Fn 1).eval ![x]

private theorem eval_rta {k : ℕ} (a : Fn k) (v : Fin k → V) : (rta a).eval v = rtaM (a.eval v) := by
  simp only [rtaM, rta, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₃, Fn.eval_add, Fn.eval_one,
    Fn.eval_zero, Fn.eval_var, eval_wordC, Matrix.cons_val_zero]

private theorem eval_rfa {k : ℕ} (a : Fn k) (v : Fin k → V) : (rfa a).eval v = rfaM (a.eval v) :=
  rfl

private theorem eval_b52Ins (v : Fin 3 → V) : b52Ins.eval v = insM (b52IB.eval v) := rfl

private theorem eval_b52G (v : Fin 3 → V) : b52G.eval v = gM (π₁ (π₂ (v 0))) := by
  simp only [gM, b52G, bVF, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Fn.eval_zero, Fn.eval_num, Matrix.cons_val_zero]

/-- A test with value `0` on success fails on a nonzero value. -/
private theorem ite_zero_left {P : Prop} {inst : Decidable P} {X s : V}
    (h : @ite V P inst 0 X = s + 1) : ¬P ∧ X = s + 1 := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h
    exact absurd h.symm (succ_ne_zero_model _)
  · rw [ite_eq_right hP] at h
    exact ⟨hP, h⟩

/-- A test with value `0` on failure passes on a nonzero value. -/
private theorem ite_zero_right {P : Prop} {inst : Decidable P} {X s : V}
    (h : @ite V P inst X 0 = s + 1) : P ∧ X = s + 1 := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h
    exact ⟨hP, h⟩
  · rw [ite_eq_right hP] at h
    exact absurd h.symm (succ_ne_zero_model _)

attribute [local irreducible] Fn.eval

/-- **A base node moves** into a larger word: it reads one field. -/
theorem b48P_transport {W u a r Tu TW F p q c : V} (hWu : HasAt W u a)
    (h : b48P.eval ![⟪u, r⟫, Tu, ⟪F, p⟫] = ⟪q, c⟫ + 1) :
    p < q ∧ q ≤ wlen u ∧ b48P.eval ![⟪W, r⟫, TW, ⟪F, a + p⟫] = ⟪a + q, c⟫ + 1 := by
  simp only [b48P, bH1, bW, bP, bF, bGS, resC, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_add, Fn.eval_pr,
    Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    pi₁_pair, pi₂_pair, hexFieldP_eval] at h ⊢
  obtain ⟨t, X, hH⟩ := exists_pair_of_ne_zero (z := hexFieldM u p) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  obtain ⟨hpt, htu⟩ := hexFieldM_bounds hH
  rw [hH] at h
  rw [hexFieldM_shift hWu hH]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  split_ifs at h ⊢ <;> first
    | exact absurd h.symm (succ_ne_zero_model _)
    | (obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp (add_right_cancel h)
       exact ⟨hpt, htu, rfl⟩)

/-- **A modus ponens node moves**: it reads two children. -/
theorem b49P_transport {W u a r Tu TW F p q c : V} (hT : TabMoves u a Tu TW)
    (h : b49P.eval ![⟪u, r⟫, Tu, ⟪F, p⟫] = ⟪q, c⟫ + 1) :
    p < q ∧ q ≤ wlen u ∧ b49P.eval ![⟪W, r⟫, TW, ⟪F, a + p⟫] = ⟪a + q, c⟫ + 1 := by
  obtain ⟨q1, A, B, hA, hB, himp, rfl⟩ := b49P_inv h
  obtain ⟨hp1, -, hAW⟩ := hT _ _ _ hA
  obtain ⟨h1q, hqu, hBW⟩ := hT _ _ _ hB
  exact ⟨lt_trans hp1 h1q, hqu, b49P_fwd hAW hBW himp⟩

/-- **An exact quotation node moves**: it reads one child and the slice of the word in the
child's window. -/
theorem b53P_transport {W u a r Tu TW F p q c : V} (hWu : HasAt W u a)
    (hT : TabMoves u a Tu TW) (h : b53P.eval ![⟪u, r⟫, Tu, ⟪F, p⟫] = ⟪q, c⟫ + 1) :
    p < q ∧ q ≤ wlen u ∧ b53P.eval ![⟪W, r⟫, TW, ⟪F, a + p⟫] = ⟪a + q, c⟫ + 1 := by
  simp only [b53P, b53W, bA, child, bW, bVF, bP, bF, resC, pair2, Fn.eval_ite, Fn.eval_call₁,
    Fn.eval_call₂, Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_sub,
    Fn.eval_one, Fn.eval_add, Fn.eval_pr, Fn.eval_zero, Fn.eval_num, eval_ifEq₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair, nthP_eval, sliceP_eval] at h ⊢
  obtain ⟨q', E, hA⟩ := exists_pair_of_ne_zero (z := nthM p Tu) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  obtain ⟨hpq, hqu, hAW⟩ := hT _ _ _ hA
  rw [hA] at h
  rw [hAW]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  rw [sliceM_shift hWu (le_of_lt hpq) hqu]
  split_ifs at h ⊢ <;> first
    | exact absurd h.symm (succ_ne_zero_model _)
    | (obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp (add_right_cancel h)
       exact ⟨hpq, hqu, rfl⟩)

/-- **A specialization node moves**: it reads one field and the child after it, at a numeral
and at any other term alike. -/
theorem b50P_transport {W u a r Tu TW F p q c : V} (hWu : HasAt W u a)
    (hT : TabMoves u a Tu TW) (h : b50P.eval ![⟪u, r⟫, Tu, ⟪F, p⟫] = ⟪q, c⟫ + 1) :
    p < q ∧ q ≤ wlen u ∧ b50P.eval ![⟪W, r⟫, TW, ⟪F, a + p⟫] = ⟪a + q, c⟫ + 1 := by
  simp only [b50P, b50N, b50B, b50E, b50H, b50I, b50T, bH1, child, bW, bP, bF, resC, byteAt,
    eval_rta, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_add, Fn.eval_pr, Fn.eval_zero,
    Fn.eval_len, eval_ifEq, eval_ifEq₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, hexFieldP_eval,
    nthP_eval, sliceP_eval, byteP_eval] at h ⊢
  obtain ⟨t, X, hH⟩ := exists_pair_of_ne_zero (z := hexFieldM u p) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  rw [hH] at h
  rw [hexFieldM_shift hWu hH]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  obtain ⟨q', E, hB⟩ := exists_pair_of_ne_zero (z := nthM t Tu) fun h0 => by
    simp only [h0, ↓reduceIte, ite_self] at h
    exact succ_ne_zero_model _ h.symm
  obtain ⟨htq, hqu, hBW⟩ := hT _ _ _ hB
  rw [hB] at h
  rw [hBW]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  have hpq : p < q' := lt_trans (hexFieldM_bounds hH).1 htq
  split_ifs at h ⊢ <;> first
    | exact absurd h.symm (succ_ne_zero_model _)
    | (obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp (add_right_cancel h)
       exact ⟨hpq, hqu, rfl⟩)

/-- **A comparison node moves**: it reads two fields. -/
theorem b51P_transport {W u a r Tu TW F p q c : V} (hWu : HasAt W u a)
    (h : b51P.eval ![⟪u, r⟫, Tu, ⟪F, p⟫] = ⟪q, c⟫ + 1) :
    p < q ∧ q ≤ wlen u ∧ b51P.eval ![⟪W, r⟫, TW, ⟪F, a + p⟫] = ⟪a + q, c⟫ + 1 := by
  simp only [b51P, b51X, b51Y, b51M, b51N, bH1, bH2, bW, bP, bF, resC, ltC, eval_rta,
    Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
    Fn.eval_sub, Fn.eval_one, Fn.eval_add, Fn.eval_pr, Fn.eval_cat, Fn.eval_zero, eval_ltP,
    eval_ifEq₂, eval_wordC, ite_ite_one_zero, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, hexFieldP_eval] at h ⊢
  obtain ⟨t2, X, hH1⟩ := exists_pair_of_ne_zero (z := hexFieldM u p) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  rw [hH1] at h
  rw [hexFieldM_shift hWu hH1]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  obtain ⟨t3, Y, hH2⟩ := exists_pair_of_ne_zero (z := hexFieldM u t2) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  rw [hH2] at h
  rw [hexFieldM_shift hWu hH2]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  have hp2 := (hexFieldM_bounds hH1).1
  obtain ⟨h23, h3u⟩ := hexFieldM_bounds hH2
  split_ifs at h ⊢ <;> first
    | exact absurd h.symm (succ_ne_zero_model _)
    | (obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp (add_right_cancel h)
       exact ⟨lt_trans hp2 h23, h3u, rfl⟩)

/-- **A bounded quotation node moves**: it reads three fields, the child after them, and the
difference of the positions around the child. -/
theorem b52P_transport {W u a r Tu TW F p q c : V} (hWu : HasAt W u a)
    (hT : TabMoves u a Tu TW) (h : b52P.eval ![⟪u, r⟫, Tu, ⟪F, p⟫] = ⟪q, c⟫ + 1) :
    p < q ∧ q ≤ wlen u ∧ b52P.eval ![⟪W, r⟫, TW, ⟪F, a + p⟫] = ⟪a + q, c⟫ + 1 := by
  simp only [b52P, b52Fin, b52End, boxC, boxTP, b52L, b52Lim, b52Bd, b52M, b52T2, b52P5, b52IB,
    b52H3, b52K, b52T, b52Phi, b52C, bH1, bH2, child, bW, bVF, bP, bF, resC, ltC, pair2,
    eval_rta, eval_rfa, eval_b52Ins, eval_b52G, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_add,
    Fn.eval_pr, Fn.eval_cat, Fn.eval_len, Fn.eval_div, Fn.eval_zero, Fn.eval_num, eval_ifEq,
    eval_ifEq₂, eval_ltP, eval_wordC, ite_ite_one_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₁_pair,
    pi₂_pair, hexFieldP_eval, nthP_eval, sliceP_eval] at h ⊢
  obtain ⟨t2, Φ, hH1⟩ := exists_pair_of_ne_zero (z := hexFieldM u p) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  rw [hH1] at h
  rw [hexFieldM_shift hWu hH1]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  obtain ⟨t3, Kb, hH2⟩ := exists_pair_of_ne_zero (z := hexFieldM u t2) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  rw [hH2] at h
  rw [hexFieldM_shift hWu hH2]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  obtain ⟨p5, IB, hH3⟩ := exists_pair_of_ne_zero (z := hexFieldM u t3) fun h0 => by
    simp only [h0, ↓reduceIte, ite_self] at h
    exact succ_ne_zero_model _ h.symm
  rw [hH3] at h
  rw [hexFieldM_shift hWu hH3]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair] at h ⊢
  obtain ⟨q', E, hC⟩ := exists_pair_of_ne_zero (z := nthM p5 Tu) fun h0 => by
    simp only [h0, ↓reduceIte, ite_self] at h
    exact succ_ne_zero_model _ h.symm
  obtain ⟨h5q, hqu, hCW⟩ := hT _ _ _ hC
  rw [hC] at h
  rw [hCW]
  simp only [succ_eq_zero_eq_false, ↓reduceIte, add_tsub_cancel_right, pi₁_pair, pi₂_pair,
    add_tsub_add_eq_tsub_left] at h ⊢
  have hpq : p < q' := lt_trans (hexFieldM_bounds hH1).1
    (lt_trans (hexFieldM_bounds hH2).1 (lt_trans (hexFieldM_bounds hH3).1 h5q))
  obtain ⟨g1, h⟩ := ite_zero_left h
  obtain ⟨g2, h⟩ := ite_zero_left h
  obtain ⟨g3, h⟩ := ite_zero_left h
  obtain ⟨g4, h⟩ := ite_zero_left h
  obtain ⟨g5, h⟩ := ite_zero_left h
  obtain ⟨g6, h⟩ := ite_zero_left h
  obtain ⟨g7, h⟩ := ite_zero_left h
  obtain ⟨g8, h⟩ := ite_zero_left h
  obtain ⟨g9, h⟩ := ite_zero_left h
  obtain ⟨g10, h⟩ := ite_zero_right h
  obtain ⟨g11, h⟩ := ite_zero_right h
  rw [ite_eq_right g1, ite_eq_right g2, ite_eq_right g3, ite_eq_right g4, ite_eq_right g5,
    ite_eq_right g6, ite_eq_right g7, ite_eq_right g8, ite_eq_right g9, ite_eq_left g10,
    ite_eq_left g11]
  obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp (add_right_cancel h)
  exact ⟨hpq, hqu, rfl⟩

/-! ## One round -/

/-- The dispatch on the tag. -/
theorem dispM_eq (x T tag y : V) : dispM x T ⟪tag, y⟫ =
    if tag = 48 then b48P.eval ![x, T, y] else if tag = 49 then b49P.eval ![x, T, y] else
    if tag = 53 then b53P.eval ![x, T, y] else if tag = 50 then b50P.eval ![x, T, y] else
    if tag = 51 then b51P.eval ![x, T, y] else b52P.eval ![x, T, y] := by
  simp [dispM, dispP]

/-- **Every constructor moves** into a larger word. -/
theorem dispM_transport {W u a r Tu TW tag F p q c : V} (hWu : HasAt W u a)
    (hT : TabMoves u a Tu TW) (h : dispM ⟪u, r⟫ Tu ⟪tag, ⟪F, p⟫⟫ = ⟪q, c⟫ + 1) :
    p < q ∧ q ≤ wlen u ∧ dispM ⟪W, r⟫ TW ⟪tag, ⟪F, a + p⟫⟫ = ⟪a + q, c⟫ + 1 := by
  rw [dispM_eq] at h ⊢
  split_ifs at h ⊢
  · exact b48P_transport hWu h
  · exact b49P_transport hT h
  · exact b53P_transport hWu hT h
  · exact b50P_transport hWu hT h
  · exact b51P_transport hWu h
  · exact b52P_transport hWu hT h

/-- **One round of the table moves**: when the entries of `u` after `f` rounds move into `W`
after `fW` rounds, the entries after one more round move too, and keep the invariant. -/
theorem node_transport {W u a r f fW e q c : V} (hWu : HasAt W u a)
    (hT : TabMoves u a (tabM f ⟪u, r⟫) (tabM fW ⟪W, r⟫))
    (he : nthM e (tabM (f + 1) ⟪u, r⟫) = ⟪q, c⟫ + 1) :
    e < q ∧ q ≤ wlen u ∧ nthM (a + e) (tabM (fW + 1) ⟪W, r⟫) = ⟪a + q, c⟫ + 1 := by
  have heu : e < wlen u := by
    by_contra hn
    rw [tabM_ge (by simpa using not_lt.mp hn)] at he
    exact absurd he.symm (succ_ne_zero_model _)
  rw [tabM_succ (by simpa using heu)] at he
  obtain ⟨t, c0, hH⟩ := exists_pair_of_ne_zero (z := hexFieldM u (e + 1)) fun h0 => by
    rw [stepCM_nofield (by simpa using h0)] at he
    exact succ_ne_zero_model _ he.symm
  rw [stepCM_field (by simpa using hH)] at he
  simp only [pi₁_pair] at he
  split_ifs at he with hcond
  swap
  · exact absurd he.symm (succ_ne_zero_model _)
  obtain ⟨-, h48, h53, hacc, hcl⟩ := hcond
  obtain ⟨htq, hqu, hdW⟩ := dispM_transport hWu hT he
  have het : e < t := lt_trans (lt_add_one e) (hexFieldM_bounds hH).1
  have heW : a + e < wlen W := hWu.lt heu
  have hHW : hexFieldM W (a + e + 1) = ⟪a + t, c0⟫ + 1 := by
    rw [add_assoc]
    exact hexFieldM_shift hWu hH
  refine ⟨lt_trans het htq, hqu, ?_⟩
  rw [tabM_succ (by simpa using heW), stepCM_field (by simpa using hHW)]
  simp only [pi₁_pair]
  rw [hWu.2 _ heu, ite_eq_left ⟨heW, h48, h53, hacc, hcl⟩]
  exact hdW

/-! ## The table -/

/-- **The entries of the checker table move**, by `Π₁` induction on the fuel `f` with the extra
rounds `d` fixed: an entry of `u` after `f` rounds lies inside `u` and is found in every word `W`
holding `u` at `a`, shifted by `a`, after `f + d` rounds. -/
theorem tabM_moves {W u a r : V} (hWu : HasAt W u a) (d : V) :
    ∀ f p q c, nthM p (tabM f ⟪u, r⟫) = ⟪q, c⟫ + 1 →
      p < q ∧ q ≤ wlen u ∧ nthM (a + p) (tabM (f + d) ⟪W, r⟫) = ⟪a + q, c⟫ + 1 := by
  intro f
  induction f using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro p q c h
    rw [nthM_tabM_zero] at h
    exact absurd h.symm (succ_ne_zero_model _)
  case succ f ih =>
    intro p q c h
    rw [add_right_comm f 1 d]
    exact node_transport hWu ih h

/-- **Transport of the checker table**: an entry of `u` moves into every word holding `u`,
shifted by its position, at every larger fuel. -/
theorem tabM_transport {W u a r f f' p q c : V} (hWu : HasAt W u a) (hf : f ≤ f')
    (h : nthM p (tabM f ⟪u, r⟫) = ⟪q, c⟫ + 1) :
    nthM (a + p) (tabM f' ⟪W, r⟫) = ⟪a + q, c⟫ + 1 := by
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hf
  exact (tabM_moves hWu d f p q c h).2.2

/-- A nonzero entry at `p` ends after `p` and inside the word. -/
theorem tabM_bounds {u r f p q c : V} (h : nthM p (tabM f ⟪u, r⟫) = ⟪q, c⟫ + 1) :
    p < q ∧ q ≤ wlen u := by
  obtain ⟨hpq, hqu, -⟩ := tabM_moves (hasAt_self u) 0 f p q c h
  exact ⟨hpq, hqu⟩

/-- **Fuel monotonicity**: an entry stays at every larger fuel. -/
theorem tabM_mono {u r f f' p q c : V} (hf : f ≤ f') (h : nthM p (tabM f ⟪u, r⟫) = ⟪q, c⟫ + 1) :
    nthM p (tabM f' ⟪u, r⟫) = ⟪q, c⟫ + 1 := by
  have h' := tabM_transport (hasAt_self u) hf h
  rwa [zero_add, zero_add] at h'

/-- **A leaf moves**: the root entry of a word in its own table is found in every word holding
it, at its position, at every larger fuel. -/
theorem leaf_transport {W u a r f f' q c : V} (hWu : HasAt W u a) (hf : f ≤ f')
    (h : nthM 0 (tabM f ⟪u, r⟫) = ⟪q, c⟫ + 1) : nthM a (tabM f' ⟪W, r⟫) = ⟪a + q, c⟫ + 1 := by
  have h' := tabM_transport hWu hf h
  rwa [add_zero] at h'

end CertProg

end CDEBot.Arith
