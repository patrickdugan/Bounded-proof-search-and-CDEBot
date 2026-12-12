import CDEBot.Arith.HexReadModel
import CDEBot.Arith.NodeModel

/-!
# Accepted closed words fit the scan's alphabet (M22c)

Every checker constructor consumes its tag, hexadecimal end field, and the fields or
children of that constructor. Accepted table entries therefore span only printable bytes.
-/

namespace CDEBot.Arith.CertProg

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC InstProg WireProg HexProg SubstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private def PrintableSpan (w b e : V) : Prop :=
  b < e ∧ ∀ i, b ≤ i → i < e → 32 ≤ byteM w i ∧ byteM w i ≤ 126

private theorem PrintableSpan.append {w p q r : V}
    (h : PrintableSpan w p q) (ht : PrintableSpan w q r) : PrintableSpan w p r := by
  refine ⟨h.1.trans ht.1, fun i hp hi => ?_⟩
  by_cases hl : i < q
  · exact h.2 i hp hl
  · exact ht.2 i (le_of_not_gt hl) hi

private theorem printableSpan_field {w p q c : V} (hw : IsWord w)
    (h : hexFieldM w p = pair q c + 1) : PrintableSpan w p q :=
  ⟨(hexFieldM_bounds h).1, hexFieldM_printable hw h⟩

private theorem printableSpan_tag {w p : V} (h₁ : 48 ≤ byteM w p) (h₂ : byteM w p ≤ 53) :
    PrintableSpan w p (p + 1) := by
  refine ⟨lt_add_one p, fun i hi h => ?_⟩
  have e := le_antisymm (lt_succ_iff_le.mp h) hi
  rw [e]
  exact ⟨(by norm_num : (32 : V) ≤ 48).trans h₁, h₂.trans (by norm_num)⟩

private def PrintableEntries (w T : V) : Prop :=
  ∀ p q c, nthM p T = pair q c + 1 → PrintableSpan w p q

private theorem unpack {z : V} (h : z ≠ 0) : ∃ q c, z = pair q c + 1 :=
  ⟨π₁ (z - 1), π₂ (z - 1), eq_pair_of_ne_zero h⟩

private theorem hexFieldP_eval (a b : V) : hexFieldP.eval ![a, b] = hexFieldM a b := rfl

private theorem nthP_eval (a b : V) : nthP.eval ![a, b] = nthM a b := rfl

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem keep_else {P : Prop} [Decidable P] {v z : V} (h : (if P then 0 else v) = z)
    (hz : z ≠ 0) : v = z := by
  split at h
  · exact absurd h.symm hz
  · exact h

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem keep_then {P : Prop} [Decidable P] {v z : V} (h : (if P then v else 0) = z)
    (hz : z ≠ 0) : v = z := by
  split at h
  · exact h
  · exact absurd h.symm hz

private theorem b48_printable {w r T F p q c : V} (hw : IsWord w)
    (h : b48P.eval ![pair w r, T, pair F p] = pair q c + 1) : PrintableSpan w p q := by
  simp only [b48P, bH1, bW, bP, bF, bGS, resC, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂,
    Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_add, Fn.eval_pr,
    Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    pi₁_pair, pi₂_pair, hexFieldP_eval] at h
  obtain ⟨e, X, hf⟩ := unpack (z := hexFieldM w p) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  simp only [hf, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right,
    pi₁_pair, pi₂_pair] at h
  split at h
  · exact absurd h.symm (succ_ne_zero_model _)
  · have e := (pair_ext_iff.mp (add_right_cancel h)).1
    exact e ▸ printableSpan_field hw hf

private theorem b49_printable {w r T F p q c : V} (hT : PrintableEntries w T)
    (h : b49P.eval ![pair w r, T, pair F p] = pair q c + 1) : PrintableSpan w p q := by
  obtain ⟨q₁, A, B, hA, hB, -, rfl⟩ := b49P_inv h
  exact (hT _ _ _ hA).append (hT _ _ _ hB)

private theorem b53_printable {w r T F p q c : V} (hT : PrintableEntries w T)
    (h : b53P.eval ![pair w r, T, pair F p] = pair q c + 1) : PrintableSpan w p q := by
  simp only [b53P, b53W, bA, child, bW, bVF, bP, bF, resC, pair2, Fn.eval_ite, Fn.eval_call₁,
    Fn.eval_call₂, Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, Fn.eval_sub,
    Fn.eval_one, Fn.eval_add, Fn.eval_pr, Fn.eval_zero, Fn.eval_num, eval_ifEq₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair, nthP_eval] at h
  obtain ⟨e, E, hA⟩ := unpack (z := nthM p T) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  simp only [hA, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right,
    pi₁_pair, pi₂_pair] at h
  split at h
  · have e := (pair_ext_iff.mp (add_right_cancel h)).1
    exact e ▸ hT _ _ _ hA
  · exact absurd h.symm (succ_ne_zero_model _)

private theorem b50_printable {w r T F p q c : V} (hw : IsWord w) (hT : PrintableEntries w T)
    (h : b50P.eval ![pair w r, T, pair F p] = pair q c + 1) : PrintableSpan w p q := by
  simp only [b50P, b50B, bH1, child, bW, bP, bF, resC, byteAt,
    Fn.eval_ite, Fn.eval_call₂, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_add, Fn.eval_pr, Fn.eval_zero,
    eval_ifEq, eval_ifEq₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair,
    hexFieldP_eval, nthP_eval] at h
  obtain ⟨e, X, hf⟩ := unpack (z := hexFieldM w p) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  simp only [hf, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right,
    pi₁_pair] at h
  obtain ⟨j, E, hc⟩ := unpack (z := nthM e T) fun h0 => by
    simp only [h0, ↓reduceIte, ite_self] at h
    exact succ_ne_zero_model _ h.symm
  simp only [hc, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right, pi₁_pair] at h
  have hn := succ_ne_zero_model (pair q c)
  have he := keep_then (keep_then (keep_else (keep_else h hn) hn) hn) hn
  have e := (pair_ext_iff.mp (add_right_cancel he)).1
  exact e ▸ (printableSpan_field hw hf).append (hT _ _ _ hc)

private theorem b51_printable {w r T F p q c : V} (hw : IsWord w)
    (h : b51P.eval ![pair w r, T, pair F p] = pair q c + 1) : PrintableSpan w p q := by
  simp only [b51P, bH1, bH2, bW, bP, bF, resC, ltC,
    Fn.eval_ite, Fn.eval_call₂, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
    Fn.eval_sub, Fn.eval_one, Fn.eval_add, Fn.eval_pr, Fn.eval_cat, Fn.eval_zero, eval_ltP,
    eval_ifEq₂, eval_wordC, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, hexFieldP_eval] at h
  obtain ⟨e, X, hf⟩ := unpack (z := hexFieldM w p) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  simp only [hf, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right, pi₁_pair] at h
  obtain ⟨j, Y, hf'⟩ := unpack (z := hexFieldM w e) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  simp only [hf', succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right, pi₁_pair] at h
  have hn := succ_ne_zero_model (pair q c)
  have h₁ := keep_else (keep_else (keep_else h hn) hn) hn
  have he := keep_then (keep_else (keep_else h₁ hn) hn) hn
  have e := (pair_ext_iff.mp (add_right_cancel he)).1
  exact e ▸ (printableSpan_field hw hf).append (printableSpan_field hw hf')

private theorem b52_printable {w r T F p q c : V} (hw : IsWord w) (hT : PrintableEntries w T)
    (h : b52P.eval ![pair w r, T, pair F p] = pair q c + 1) : PrintableSpan w p q := by
  simp only [b52P, b52Fin, b52P5, b52H3, b52C, bH1, bH2, child, bW, bP, bF, resC,
    Fn.eval_ite, Fn.eval_call₂, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_add, Fn.eval_pr, Fn.eval_zero,
    eval_ifEq, eval_ifEq₂, eval_ltP,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pi₁_pair, pi₂_pair, hexFieldP_eval, nthP_eval] at h
  obtain ⟨p₁, X, h₁⟩ := unpack (z := hexFieldM w p) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  simp only [h₁, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right, pi₁_pair] at h
  obtain ⟨p₂, Y, h₂⟩ := unpack (z := hexFieldM w p₁) fun h0 => by
    simp only [h0, ↓reduceIte] at h
    exact succ_ne_zero_model _ h.symm
  simp only [h₂, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right, pi₁_pair] at h
  obtain ⟨p₃, Z, h₃⟩ := unpack (z := hexFieldM w p₂) fun h0 => by
    simp only [h0, ↓reduceIte, ite_self] at h
    exact succ_ne_zero_model _ h.symm
  simp only [h₃, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right, pi₁_pair] at h
  obtain ⟨j, E, hc⟩ := unpack (z := nthM p₃ T) fun h0 => by
    simp only [h0, ↓reduceIte, ite_self] at h
    exact succ_ne_zero_model _ h.symm
  simp only [hc, succ_ne_zero_model, ↓reduceIte, add_tsub_cancel_right,
    pi₁_pair, pi₂_pair] at h
  have hn := succ_ne_zero_model (pair q c)
  have h₄ := keep_else (keep_else (keep_else (keep_else h hn) hn) hn) hn
  have h₅ := keep_else (keep_else (keep_else (keep_else h₄ hn) hn) hn) hn
  have he := keep_then (keep_then (keep_then h₅ hn) hn) hn
  have e := (pair_ext_iff.mp (add_right_cancel he)).1
  exact e ▸ (printableSpan_field hw h₁).append ((printableSpan_field hw h₂).append
    ((printableSpan_field hw h₃).append (hT _ _ _ hc)))

private theorem dispatch_printable {w r T F tag p q c : V} (hw : IsWord w)
    (hT : PrintableEntries w T) (h : dispM (pair w r) T (pair tag (pair F p)) = pair q c + 1) :
    PrintableSpan w p q := by
  rw [dispM_eq] at h
  split_ifs at h
  · exact b48_printable hw h
  · exact b49_printable hT h
  · exact b53_printable hT h
  · exact b50_printable hw hT h
  · exact b51_printable hw h
  · exact b52_printable hw hT h

private theorem node_printable {w r f p q c : V} (hw : IsWord w)
    (hT : PrintableEntries w (tabM f (pair w r)))
    (h : nthM p (tabM (f + 1) (pair w r)) = pair q c + 1) :
    PrintableSpan w p q ∧ p + 3 ≤ q := by
  have hp := lt_of_lt_of_le (tabM_bounds h).1 (tabM_bounds h).2
  rw [tabM_succ (by simpa using hp)] at h
  obtain ⟨e, C, hf⟩ := unpack (z := hexFieldM w (p + 1)) fun h0 => by
    rw [stepCM_nofield (by simpa using h0)] at h
    exact succ_ne_zero_model _ h.symm
  rw [stepCM_field (by simpa using hf)] at h
  simp only [pi₁_pair] at h
  split at h
  · rename_i hcond
    obtain ⟨-, h48, h53, -, -⟩ := hcond
    have ht := dispatch_printable hw hT h
    have hf' := printableSpan_field hw hf
    have hb := succ_le_iff_lt.mpr hf'.1
    have hq := succ_le_iff_lt.mpr ht.1
    have htag := printableSpan_tag (le_of_not_gt h48) (le_of_not_gt h53)
    refine ⟨htag.append (hf'.append ht), ?_⟩
    have hh : p + 3 = (p + 1 + 1) + 1 := by ring
    rw [hh]
    exact (add_le_add_left hb 1).trans hq
  · exact absurd h.symm (succ_ne_zero_model _)

private theorem tabM_printable {w r : V} (hw : IsWord w) :
    ∀ f, PrintableEntries w (tabM f (pair w r)) := by
  intro f
  induction f using ISigma1.pi1_succ_induction
  · unfold PrintableEntries PrintableSpan
    definability
  case zero =>
    intro p q c h
    rw [nthM_tabM_zero] at h
    exact absurd h.symm (succ_ne_zero_model _)
  case succ f ih =>
    intro p q c h
    exact (node_printable hw ih h).1

/-- A word accepted by the installed closed checker consists of printable bytes and meets
the scan's three-byte minimum. -/
theorem checkCP_printable {gs : ℕ} {v w goal : V}
    (h : (checkCP false gs).eval ![v, w, goal] = 1) :
    IsWord w ∧ 3 ≤ wlen w ∧ ∀ i < wlen w, 32 ≤ byteM w i ∧ byteM w i ≤ 126 := by
  obtain ⟨hw, he⟩ := input_leaf h
  obtain ⟨hh, hlen⟩ := node_printable hw (tabM_printable hw (wlen w)) he
  exact ⟨hw, by simpa only [zero_add] using hlen, fun i hi => hh.2 i zero_le hi⟩

end CDEBot.Arith.CertProg
