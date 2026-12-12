import CDEBot.Arith.ParseProg
import CDEBot.Arith.StackModel

/-!
# The root separator of a canonical parse (M22b)

A successful parse beginning with a guard and a leaf must have the matching `else` in its
third row. Two applications of the parser's position-table equation suffice, regardless of
the length of the fallback.
-/

namespace CDEBot.Arith.ParseProg

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TextProg (lenLP)
open SubstProg (nthM)
open TableProg (tableM)
open MenuProg (tabulateP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem code_succ_ne_zero (x : V) : x + 1 ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le one_pos le_add_self)

private theorem parseRowsP_result (m ls : V) (hn : parseRowsP.eval ![m, ls] ≠ 0) :
    ∃ p cs, finishParseP.eval ![p, cs] = parseRowsP.eval ![m, ls] ∧
      MenuProg.valididP.eval ![p, m] ≠ 0 := by
  let rows := MenuProg.dropLastP.eval ![ls]
  let name := CanonProg.headnameP.eval ![SubstProg.nthP.eval ![(0 : V), rows]]
  let p := name - 1
  simp only [parseRowsP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_call₁,
    Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, Fn.eval_zero,
    Fn.eval_one, Fn.eval_sub] at hn ⊢
  by_cases hr : rows = 0
  · simp only [rows] at hr
    simp only [hr, ↓reduceIte] at hn
    exact (hn rfl).elim
  simp only [rows] at hr
  simp only [hr, ↓reduceIte] at hn ⊢
  by_cases hname : name = 0
  · simp only [name, rows] at hname
    simp only [hname, ↓reduceIte] at hn
    exact (hn rfl).elim
  simp only [name, rows] at hname
  simp only [hname, ↓reduceIte] at hn ⊢
  by_cases hvalid : MenuProg.valididP.eval ![p, m] = 0
  · simp only [p, name, rows] at hvalid
    simp only [hvalid, ↓reduceIte] at hn
    exact (hn rfl).elim
  simp only [p, name, rows] at hvalid
  simp only [hvalid, ↓reduceIte]
  exact ⟨_, _, rfl, hvalid⟩

theorem parseTextP_finish {m t out : V} (h : parseTextP.eval ![m, t] = out) (hn : out ≠ 0) :
    ∃ p cs, finishParseP.eval ![p, cs] = out ∧ MenuProg.valididP.eval ![p, m] ≠ 0 := by
  unfold parseTextP at h
  simp only [Fn.eval_ite, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero,
    Fn.eval_zero, InstProg.eval_ifEq] at h
  split at h
  · exact False.elim (hn h.symm)
  split at h
  · obtain ⟨p, cs, he, hv⟩ := parseRowsP_result m (TextProg.linesP.eval ![t])
      (fun e => hn (h.symm.trans e))
    exact ⟨p, cs, he.trans h, hv⟩
  · exact False.elim (hn h.symm)

/-- A successful model parse has passed the installed identifier test. -/
theorem parseTextP_validid {m t p rows : V}
    (hp : parseTextP.eval ![m, t] = pair p rows + 1) :
    MenuProg.valididP.eval ![p, m] ≠ 0 := by
  obtain ⟨id, cs, he, hv⟩ := parseTextP_finish hp (code_succ_ne_zero _)
  let n := lenLP.eval ![cs]
  let get : Fn 2 := .sub (.call₂ SubstProg.nthP (.var 0) (.var 1)) .one
  have he' : (if parseAtP.eval ![cs, pair 0 1] = n + 1 then
      pair id ((tabulateP get).eval ![n, cs]) + 1 else 0) = pair p rows + 1 := by
    simpa [finishParseP, n, get] using he
  split at he'
  · have e := congrArg (fun a : V => π₁ (a - 1)) he'
    have hid : id = p := by simpa using e
    simpa [← hid] using hv
  · exact False.elim (code_succ_ne_zero _ he'.symm)

private theorem nthM_zero_of_len_le {s i : V} (hi : lenLP.eval ![s] ≤ i) : nthM i s = 0 := by
  rw [SubstProg.nthM_eq, (lenLP_le_iff_dropM_eq_zero s i).mp hi, zero_tsub]
  exact SubstProg.pi₁_zero_model

private theorem parseAtP_root_else {cs k a : V}
    (hguard : nthM 0 cs = pair 1 (pair 1 (pair k a)) + 1)
    (hleaf : nthM 1 cs = pair 0 (pair 2 a) + 1)
    (h : parseAtP.eval ![cs, pair 0 1] ≠ 0) : nthM 2 cs = pair 2 1 + 1 := by
  let l := lenLP.eval ![cs]
  have hl : (1 : V) < l := lt_of_not_ge fun hle =>
    code_succ_ne_zero _ (hleaf ▸ nthM_zero_of_len_le hle)
  obtain ⟨j, hj⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr hl)
  have hlen : l = (j + 1) + 1 := by rw [hj]; ring
  let prev := tableM parseStepP lenLP (j + 1) cs
  have h₀ : (0 : V) < TableProg.sizeM lenLP cs := lt_trans one_pos hl
  have h₁ : (1 : V) < TableProg.sizeM lenLP cs := hl
  have hval : nthM 1 prev = (3 : V) := by
    change nthM 1 (tableM parseStepP lenLP (j + 1) cs) = _
    rw [TableProg.nthM_tableM_succ _ _ (f := j) h₁]
    simpa [TableProg.stepM, parseStepP, rowP, nthP_eval_eq_nthM, hleaf] using
      (show (1 : V) + 2 = 3 by norm_num)
  have hcheck : checkedP.eval ![prev, cs, pair 1 2] = (3 : V) := by
    simp [checkedP, firstLevelP, rowP, nthP_eval_eq_nthM, hleaf, hval]
  have hp : parseAtP.eval ![cs, pair 0 1] =
      parseStepP.eval ![(0 : V), prev, cs] := by
    simp only [parseAtP, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change checkedP.eval ![tableM parseStepP lenLP l cs, cs, pair 0 1] = _
    simp only [checkedP, InstProg.eval_ifEq₂, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var,
      Fn.eval_fst, Fn.eval_snd, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, rowP,
      nthP_eval_eq_nthM, hguard]
    rw [show firstLevelP.eval ![pair (1 : V) (pair 1 (pair k a)) + 1] = 1 by simp [firstLevelP]]
    simp only [↓reduceIte, hlen, TableProg.nthM_tableM_succ _ _ h₀]
    rfl
  by_contra he
  apply h
  rw [hp]
  have h₂ : (1 : V) + 1 = 2 := by norm_num
  have h₃ : (3 : V) - 1 = 2 := by
    simpa only [show (2 : V) + 1 = 3 by norm_num] using add_tsub_cancel_right (2 : V) 1
  simp [parseStepP, rowP, nthP_eval_eq_nthM, hguard, h₂, hcheck, h₃, he]

/-- A canonical parse with the `good` root and positive leaf has its separator at row two. -/
theorem parseTextP_else {m src id rows k a : V}
    (hp : parseTextP.eval ![m, src] = pair id rows + 1)
    (hguard : nthM 0 rows = pair 1 (pair 1 (pair k a)))
    (hleaf : nthM 1 rows = pair 0 (pair 2 a)) : nthM 2 rows = pair 2 1 := by
  obtain ⟨p, cs, hcs, -⟩ := parseTextP_finish hp (code_succ_ne_zero _)
  let l := lenLP.eval ![cs]
  let get : Fn 2 := .sub (.call₂ SubstProg.nthP (.var 0) (.var 1)) .one
  have htest : parseAtP.eval ![cs, pair 0 1] = l + 1 ∧
      rows = (tabulateP get).eval ![l, cs] := by
    have e : (if parseAtP.eval ![cs, pair 0 1] = l + 1 then
        pair p ((tabulateP get).eval ![l, cs]) + 1 else 0) = pair id rows + 1 := by
      simpa [finishParseP, l, get] using hcs
    split at e
    · rename_i h
      have e₂ := congrArg (fun x : V => π₂ (x - 1)) e
      exact ⟨h, by simpa using e₂.symm⟩
    · exact False.elim (code_succ_ne_zero _ e.symm)
  have hl : lenLP.eval ![rows] = l := by rw [htest.2, lenLP_tabulateP]
  have get_row (i : V) (hi : i < l) : nthM i rows = nthM i cs - 1 := by
    rw [htest.2, nthM_tabulateP _ hi]
    simp [get, nthM]
  have hleafpos : (0 : V) < pair 0 (pair 2 a) :=
    lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : V) < 2) (le_pair_left 2 a))
      (le_pair_right 0 _)
  have hguardpos : (0 : V) < pair 1 (pair 1 (pair k a)) :=
    lt_of_lt_of_le one_pos (le_pair_left 1 _)
  have h₁ : (1 : V) < l := by
    by_contra hn
    have he := nthM_zero_of_len_le (s := rows) (i := 1) (by rw [hl]; exact le_of_not_gt hn)
    exact (ne_of_gt hleafpos) (hleaf.symm.trans he)
  have hg := (get_row 0 (lt_trans one_pos h₁)).symm.trans hguard
  have hf := (get_row 1 h₁).symm.trans hleaf
  have unstrip (x y : V) (h : x - 1 = y) (hy : 0 < y) : x = y + 1 := by
    have hx : 1 ≤ x := by
      apply le_of_not_gt
      intro hx
      rw [tsub_eq_zero_of_le hx.le] at h
      exact (ne_of_gt hy) h.symm
    rw [← h, tsub_add_cancel_of_le hx]
  have hn : parseAtP.eval ![cs, pair 0 1] ≠ 0 := by
    rw [htest.1]
    exact code_succ_ne_zero l
  have he := parseAtP_root_else (unstrip _ _ hg hguardpos) (unstrip _ _ hf hleafpos) hn
  have h₂ : (2 : V) < l := lt_of_not_ge fun hle =>
    code_succ_ne_zero _ (he ▸ nthM_zero_of_len_le hle)
  rw [get_row 2 h₂, he, add_tsub_cancel_right]

end CDEBot.Arith.ParseProg
