import CDEBot.Arith.GoodModel
import CDEBot.Arith.TemplateRange

/-!
# Return labels in a recognized opponent's model stack (M22b)

The guard-query rewrite leaves every leaf unchanged. The root leaf admits the selected label,
and each fallback leaf must be in the strict suffix of the menu tested by `good`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open MenuProg (wordsCode tabulateP)
open SubstProg (nthM dropM)
open TextProg (lenLP)
open LiteralProg (guardQueryP queryRowsP hasLeafP avoidsLeafP treeviewP retP)
open GoodProg (GoodRows fallbackTestP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The selected label occurs in a leaf row of the internal stack. -/
def RowsReturn (rows label : V) : Prop :=
  ∃ j < lenLP.eval ![rows], π₁ (nthM j rows) = 0 ∧ π₂ (π₂ (nthM j rows)) = label

/-- The installed leaf test detects exactly the labels in the leaf rows. -/
theorem hasLeafP_rows (rows label : V) :
    hasLeafP.eval ![label, rows] ≠ 0 ↔ RowsReturn rows label := by
  let test := (MenuProg.allTailP avoidsLeafP).eval ![rows, label]
  constructor
  · intro h
    by_contra hn
    have ht : test = 1 := by
      apply allTailP_of_forall
      intro j hj
      by_cases hp : π₁ (nthM j rows) = 0
      · have ha : π₂ (π₂ (nthM j rows)) ≠ label := fun h => hn ⟨j, hj, hp, h⟩
        simp [avoidsLeafP, hp, ha]
      · simp [avoidsLeafP, hp]
    have he : (MenuProg.allTailP avoidsLeafP).eval ![rows, label] = 1 := ht
    exact h (by simp [hasLeafP, he])
  · rintro ⟨j, hj, hp, ha⟩
    have ht : test = 0 := by
      by_contra hn
      apply allTailP_apply avoidsLeafP hj hn
      simp [avoidsLeafP, hp, ha]
    simp [hasLeafP, show (MenuProg.allTailP avoidsLeafP).eval ![rows, label] = 0 from ht]

private def withQuery : Fn 2 :=
  .call₂ guardQueryP (.fst (.var 1)) (.call₂ SubstProg.nthP (.var 0) (.snd (.var 1)))

private theorem queryRowsP_tabulate (p rows : V) :
    queryRowsP.eval ![p, rows] = (tabulateP withQuery).eval ![lenLP.eval ![rows], pair p rows] := by
  simp [queryRowsP, withQuery]

theorem lenLP_queryRows (p rows : V) :
    lenLP.eval ![queryRowsP.eval ![p, rows]] = lenLP.eval ![rows] := by
  rw [queryRowsP_tabulate, lenLP_tabulateP]

theorem nthM_queryRows (p rows : V) {j : V} (hj : j < lenLP.eval ![rows]) :
    nthM j (queryRowsP.eval ![p, rows]) = guardQueryP.eval ![p, nthM j rows] := by
  rw [queryRowsP_tabulate, nthM_tabulateP _ hj]
  simp [withQuery, nthP_eval_eq_nthM]

/-- Printing each guard query preserves the leaf membership calculation. -/
theorem rowsReturn_queryRows (p rows label : V) :
    RowsReturn (queryRowsP.eval ![p, rows]) label ↔ RowsReturn rows label := by
  unfold RowsReturn
  simp only [lenLP_queryRows]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [nthM_queryRows p rows hj]
  by_cases h : π₁ (nthM j rows) = 1
  · simp [guardQueryP, h]
  · simp [guardQueryP, h]

private theorem nthM_zero_of_le {a rows : V} (h : lenLP.eval ![rows] ≤ a) : nthM a rows = 0 := by
  rw [SubstProg.nthM_eq, (lenLP_le_iff_dropM_eq_zero _ _).mp h, zero_tsub]
  exact SubstProg.pi₁_zero_model

/-- The recognized opponent's second row is within the parser's stack. -/
theorem GoodProg.GoodRows.leaf_in_bounds {m : List Bytes} {i : ℕ} {k t : V}
    (g : GoodRows m i k t) : (1 : V) < lenLP.eval ![g.rows] := by
  apply lt_of_not_ge
  intro hle
  have h := g.leaf.symm.trans (nthM_zero_of_le hle)
  have hp : (2 : V) ≤ pair 0 (pair 2 (wordnum (act m i) : V)) :=
    (le_pair_left 2 _).trans (le_pair_right 0 _)
  rw [h] at hp
  exact (by norm_num : ¬ (2 : V) ≤ 0) hp

/-- The recognized opponent admits the selected action at its positive leaf. -/
theorem GoodProg.GoodRows.returns_selected {m : List Bytes} {i : ℕ} {k t : V}
    (g : GoodRows m i k t) : RowsReturn g.rows (wordnum (act m i) : V) :=
  ⟨1, g.leaf_in_bounds, by simp [g.leaf]⟩

/-- The recognized opponent cannot return a different label outside its permitted fallback. -/
theorem GoodProg.GoodRows.no_leaf_of_not_mem {m : List Bytes} {i : ℕ} {k t : V}
    (g : GoodRows m i k t) {a : Bytes} (ha : a ≠ act m i) (ham : a ∉ m.drop i) :
    ¬ RowsReturn g.rows (wordnum a : V) := by
  rintro ⟨j, hj, ht, ha'⟩
  by_cases hl : j < (3 : V)
  · obtain ⟨n, rfl⟩ := eq_nat_of_lt_nat (n := 3) hl
    have hn : n < 3 := by exact_mod_cast hl
    have h₀ : (n : V) = 0 ∨ (n : V) = 1 ∨ (n : V) = 2 := by
      have e : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases e with rfl | rfl | rfl <;> simp
    rcases h₀ with e | e | e
    · simp [e, g.guard] at ht
    · have hn : wordnum (act m i) = wordnum a := by
        have h : (wordnum (act m i) : V) = (wordnum a : V) := by simpa [e, g.leaf] using ha'
        exact_mod_cast h
      exact ha (wordnum_injective hn.symm)
    · simp [e, g.separator] at ht
  · obtain ⟨u, rfl⟩ := le_iff_exists_add.mp (le_of_not_gt hl)
    have hlt : u < lenLP.eval ![dropM 3 g.rows] := by
      rw [lenLP_dropM]
      exact lt_tsub_iff_right.mpr (by simpa [add_comm] using hj)
    have htest := allTailP_apply fallbackTestP hlt g.fallback
    have e : nthM u (dropM 3 g.rows) = nthM (3 + u) g.rows := by
      rw [SubstProg.nthM_eq, SubstProg.nthM_eq, SubstProg.dropM_add]
    have hmem : MenuProg.memP.eval ![(wordnum a : V), (wordsCode (m.drop i) : V)] = 0 := by
      rw [← InstProg.eval_cast₂, MenuProg.memP_words]
      simp [ham]
    exact htest (by simp [fallbackTestP, e, ht, ha', hmem])

/-- The tree view of a recognized word retains its identifier and rewrites its guards. -/
theorem GoodProg.GoodRows.treeview {m : List Bytes} {i : ℕ} {k t : V}
    (g : GoodRows m i k t) :
    treeviewP.eval ![(wordsCode m : V), t] = pair g.id (queryRowsP.eval ![g.id, g.rows]) + 1 := by
  have h : pair g.id g.rows + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [treeviewP, g.parse, h]

/-- The recognized source's range is the menu filtered by its model leaf rows. -/
theorem GoodProg.GoodRows.ret_mem {m : List Bytes} {i : ℕ} {k t : V}
    (g : GoodRows m i k t) {a : Bytes} (ha : a ∈ m) :
    MenuProg.memP.eval ![(wordnum a : V), retP.eval ![(wordsCode m : V), t]] ≠ 0 ↔
      RowsReturn g.rows (wordnum a : V) := by
  classical
  let f := fun b : Bytes => decide (RowsReturn g.rows (wordnum b : V))
  have he := retP_of_treeview f g.treeview (fun b _ => by
    rw [← not_iff_not, ← ne_eq, hasLeafP_rows, rowsReturn_queryRows]
    simp [f])
  rw [he, ← InstProg.eval_cast₂, MenuProg.memP_words]
  by_cases hn : RowsReturn g.rows (wordnum a : V) <;> simp [f, ha, hn]

end CDEBot.Arith
