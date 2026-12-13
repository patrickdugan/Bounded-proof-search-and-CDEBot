import CDEBot.Install.Benchmarks
import CDEBot.Install.SharedReturn

/-!
# The literal encounters of Theorem 1.4

* `cdebot_literal`: Theorem 1.4 in the shared installation. Above one cutoff the ladder and `DU`
  both return `C`, the ladder and `EU` both return `D`, and each of the four searches finds a
  shortest word of length `Θ(ℓ(k))`;
* `budget_one` and `cupod_budget_one`: at budget one the outcomes are `(E, D)` against `DU`,
  `(E, E)` against `EU` and `(E, C)` against `CU`.

At budget one the ladder's scans exhaust their words and the printed opponent takes its
fallback branch. The proof uses the word-length bound before any arithmetic formula is read.
-/

namespace CDEBot.Install

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims CDEBot.Abstract

private theorem search_one_eq_none {I : Installation} (hr : RejectsShort I) (x : Frame)
    (H : Formula) : search I x 1 H = none := by
  cases hs : search I x 1 H with
  | none => rfl
  | some w =>
    have hw := length_le_of_mem_searchWords (search_mem hs)
    have hd := search_spec hs
    rw [hr x w (by omega)] at hd
    cases hd

private theorem ladder_defaults_one {I : Installation} {m : List Bytes}
    (hm : Installed.menugood m = true) (hr : RejectsShort I) (t : Bytes) :
    returnSet I m (ladder 1 m, t) = {dflt m} := by
  rw [actionAdequacy I m hm hr]
  have hnone : (m.dropLast.find? fun _ => false) = none := List.find?_eq_none.2 (by simp)
  simp [ladderMap, search_one_eq_none hr, hnone, dflt]

private theorem tree_defaults_one {I : Installation} {m : List Bytes} {p a b : Bytes}
    (hm : Installed.menugood m = true) (hP : Printed p m (.node 1 a (.leaf a) (.leaf b)))
    (s : Bytes) :
    returnSet I m (print p (.node 1 a (.leaf a) (.leaf b)), s) = {b} := by
  let x : Frame := (print p (.node 1 a (.leaf a) (.leaf b)), s)
  have hv : treeview m x.1 = some (p, (.node 1 (oppQuery p a) (.leaf a) (.leaf b))) :=
    treeview_print hP
  have hb : b ∈ m := hP.labels.1 b (by simp [Tree.leaves])
  have hroot : step I m x (.pc 0) = .scan (oppQuery p a) 1 0 (.pc 1) (.pc 2) p := by
    rw [step_pc_of_treeview hv]
    rfl
  have hfallback : step I m x (.pc 2) = .halt (Installed.aid b) := by
    rw [step_pc_of_treeview hv]
    rfl
  have hnone : (searchWords 1).any (trial I m x (oppQuery p a) p) = false := by
    rw [List.any_eq_false]
    intro w hw
    have hlen := length_le_of_mem_searchWords hw
    simp [trial, show ¬ 3 ≤ w.length by omega]
  obtain ⟨_, hs⟩ := path_scan_any (I := I) (m := m) (x := x) (q := oppQuery p a)
    (who := p) (k := 1) (y := .pc 1) (n := .pc 2) (Words.searchSize 100 1) 0 (by simp)
  rw [filterMap_range'_zero, hnone] at hs
  exact returnSet_eq_singleton hm hb
    (.step (by simp [Config.IsHalt]) (step_init_of_treeview hv)
      (.step (by simp [Config.IsHalt]) hroot
        (hs.trans (.step (by simp [Config.IsHalt]) hfallback (.refl _)))))

/-- The budget-one outcomes stated after Theorem 1.4: `(E, D)` against `DU` and `(E, E)` against
`EU`. -/
@[headline] theorem budget_one :
    Out (dShared cdeMenu).closedI cdeMenu (ladder 1 cdeMenu) (du b!"DU" 1) = ({b!"E"}, {b!"D"}) ∧
    Out (dShared cdeMenu).closedI cdeMenu (ladder 1 cdeMenu) (eu b!"EU" 1) = ({b!"E"}, {b!"E"}) := by
  have hm : Installed.menugood cdeMenu = true := by decide
  have hd : Printed b!"DU" cdeMenu (.node 1 b!"C" (.leaf b!"C") (.leaf b!"D")) :=
    printed_single_fallback 1 hm (by decide) (by decide) (by decide)
  have he : Printed b!"EU" cdeMenu (.node 1 b!"D" (.leaf b!"D") (.leaf b!"E")) :=
    printed_single_fallback 1 hm (by decide) (by decide) (by decide)
  exact ⟨Prod.ext (ladder_defaults_one hm (rejectsShort_closed _ _ _ _) _)
      (tree_defaults_one hm hd _),
    Prod.ext (ladder_defaults_one hm (rejectsShort_closed _ _ _ _) _)
      (tree_defaults_one hm he _)⟩

/-- The budget-one outcome `(E, C)` against literal `CUPOD`, stated after Proposition 3.7. -/
@[headline] theorem cupod_budget_one :
    Out (dShared cdeMenu).closedI cdeMenu (ladder 1 cdeMenu) (cu b!"CU" 1) =
      ({b!"E"}, {b!"C"}) := by
  have hm : Installed.menugood cdeMenu = true := by decide
  have hp : Printed b!"CU" cdeMenu (.node 1 b!"D" (.leaf b!"D") (.leaf b!"C")) :=
    printed_single_fallback 1 hm (by decide) (by decide) (by decide)
  exact Prod.ext (ladder_defaults_one hm (rejectsShort_closed _ _ _ _) _) (tree_defaults_one hm hp _)

/-- The two searches in a literal encounter find shortest words with logarithmic lengths
and the players return the same action. -/
def LiteralEncounter (t : Bytes) (a : Bytes) (k c C : ℕ) : Prop :=
  let d := dShared cdeMenu
  let x : Frame := (ladder k cdeMenu, t)
  Coordinates d.closedI cdeMenu x.1 x.2 a ∧
    ∃ w v,
      search d.closedI x k (queryJ d.ret x (Installed.aid a)) = some w ∧
      search d.closedI x.swap k (queryY d.ret x.swap (Installed.aid a)) = some v ∧
      ell k ≤ c * w.length ∧ w.length ≤ C * ell k ∧
      ell k ≤ c * v.length ∧ v.length ≤ C * ell k

/-- Theorem 1.4 for the shared return predicate. One cutoff covers the two literal
encounters and all four shortest-word estimates. The last two clauses are the budget-one
outcomes. -/
@[headline] theorem cdebot_literal :
    (∃ K c₁ C₁ c₂ C₂ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k, K < k →
      LiteralEncounter (du b!"DU" k) b!"C" k c₁ C₁ ∧
      LiteralEncounter (eu b!"EU" k) b!"D" k c₂ C₂) ∧
    Out (dShared cdeMenu).closedI cdeMenu (ladder 1 cdeMenu) (du b!"DU" 1) = ({b!"E"}, {b!"D"}) ∧
    Out (dShared cdeMenu).closedI cdeMenu (ladder 1 cdeMenu) (eu b!"EU" 1) = ({b!"E"}, {b!"E"}) := by
  have hm : Installed.menugood cdeMenu = true := by decide
  obtain ⟨K₁, c₁, C₁, hc₁, ht₁⟩ := firstEligible_tail_shared hm
    (Lob.FirstEligible.ofRecognized hm (recognized_du (by decide : validid b!"DU" cdeMenu = true)))
  obtain ⟨K₂, c₂, C₂, hc₂, ht₂⟩ := firstEligible_tail_shared hm
    (Lob.FirstEligible.ofRecognized hm (recognized_eu (by decide : validid b!"EU" cdeMenu = true)))
  refine ⟨⟨max K₁ K₂, c₁, C₁, c₂, C₂, hc₁, hc₂, fun k hk => ?_⟩,
    budget_one⟩
  have hC : act cdeMenu 1 = b!"C" := by decide
  have hD : act cdeMenu 2 = b!"D" := by decide
  have h₁ := ht₁ k ((le_max_left _ _).trans_lt hk)
  have h₂ := ht₂ k ((le_max_right _ _).trans_lt hk)
  dsimp only at h₁ h₂
  constructor
  · simpa only [LiteralEncounter, Claims.templateFrame, hC, du] using h₁
  · simpa only [LiteralEncounter, Claims.templateFrame, hD, eu] using h₂

end CDEBot.Install
