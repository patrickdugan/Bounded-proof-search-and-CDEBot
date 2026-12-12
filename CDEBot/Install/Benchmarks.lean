import CDEBot.Install.Theorems
import CDEBot.Abstract.Designer

/-!
# The benchmark encounters and designer incentives (M23)

The Section 7 rows use the canonical printers. The budget-one outcomes of Appendix D follow
from the scan's word-length bound, uniformly in the installed return formula.
-/

namespace CDEBot.Install

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims CDEBot.Abstract

/-- Cooperation, defection and encroachment in priority order. -/
def cdeMenu : List Bytes := [b!"C", b!"D", b!"E"]

/-- The four-action menu of the cascade benchmark. -/
def cdefMenu : List Bytes := [b!"C", b!"D", b!"E", b!"F"]

/-- The opponent that tests cooperation and otherwise defects. -/
def du (p : Bytes) (k : ℕ) : Bytes := opponent p b!"C" (.leaf b!"D") k

/-- The opponent that tests defection and otherwise encroaches. -/
def eu (p : Bytes) (k : ℕ) : Bytes := opponent p b!"D" (.leaf b!"E") k

/-- Literal CUPOD tests defection and cooperates on exhaustion. -/
def cu (p : Bytes) (k : ℕ) : Bytes := opponent p b!"D" (.leaf b!"C") k

private def cascadeFallback : Tree Bytes Bytes := .node 0 b!"E" (.leaf b!"E") (.leaf b!"F")

/-- The four-action opponent, testing defection before its `E/F` fallback. -/
def cascade (k : ℕ) : Bytes := opponent b!"Cascade" b!"D" cascadeFallback k

private theorem cde_good : Installed.menugood cdeMenu = true := by decide
private theorem cdef_good : Installed.menugood cdefMenu = true := by decide

/-- A root testing a menu action with a single fallback leaf is a canonical print. -/
theorem printed_single_fallback {m : List Bytes} {p a b : Bytes} (k : ℕ)
    (hm : Installed.menugood m = true) (hp : validid p m = true) (ha : a ∈ m) (hb : b ∈ m) :
    Printed p m (.node k a (.leaf a) (.leaf b)) := by
  refine ⟨hp, fun _ => Installed.ident_of_menugood hm, ?_, ?_⟩
  · intro c hc
    change c ∈ [a, b] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb
  · intro c hc
    change c ∈ [a] at hc
    rw [List.mem_singleton] at hc
    subst c
    exact ⟨ha, Installed.ident_of_menugood hm ha⟩

theorem recognized_du {p : Bytes} (hp : validid p cdeMenu = true) :
    Recognized cdeMenu p 1 (.leaf b!"D") := by
  refine ⟨by decide, by decide, printed_single_fallback 0 cde_good hp (by decide) (by decide), ?_⟩
  simp [Tree.leaves, cdeMenu]

theorem recognized_eu {p : Bytes} (hp : validid p cdeMenu = true) :
    Recognized cdeMenu p 2 (.leaf b!"E") := by
  refine ⟨by decide, by decide, printed_single_fallback 0 cde_good hp (by decide) (by decide), ?_⟩
  simp [Tree.leaves, cdeMenu]

private theorem recognized_cascade : Recognized cdefMenu b!"Cascade" 2 cascadeFallback := by
  refine ⟨by decide, by decide,
    ⟨by decide, fun _ => Installed.ident_of_menugood cdef_good, ?_, ?_⟩, ?_⟩
  · intro a ha
    change a ∈ [b!"D", b!"E", b!"F"] at ha
    exact List.mem_cons_of_mem b!"C" ha
  · intro b hb
    change b ∈ [b!"D", b!"E"] at hb
    have hmem : b ∈ cdefMenu := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide
    exact ⟨hmem, Installed.ident_of_menugood cdef_good hmem⟩
  · simp [cascadeFallback, Tree.leaves, cdefMenu]

private theorem template_tails {m : List Bytes} {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}
    (hm : Installed.menugood m = true) (hT : Recognized m p i T) :
    ∃ K, ∀ I ∈ [(dC m).closedI, (dC m).contextualI], ∀ k, K < k →
      Coordinates I m (ladder k m) (opponent p (act m i) T k) (act m i) := by
  obtain ⟨Kc, hc⟩ := closed_tail_dC hm hT
  obtain ⟨Kx, _, hx⟩ := theorem27_dC hm
  refine ⟨max Kc Kx, fun I hI k hk => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl
  · exact hc k (lt_of_le_of_lt (le_max_left _ _) hk)
  · exact ((hx k (lt_of_le_of_lt (le_max_right _ _) hk)).1 i _ hT.pos hT.lt
      (Lob.good_opponent hm hT k)).2.2

private theorem cde_tails {pd pe : Bytes} (hd : validid pd cdeMenu = true)
    (he : validid pe cdeMenu = true) :
    ∃ K, ∀ I ∈ [(dC cdeMenu).closedI, (dC cdeMenu).contextualI], ∀ k, K < k →
      Coordinates I cdeMenu (ladder k cdeMenu) (du pd k) b!"C" ∧
      Coordinates I cdeMenu (ladder k cdeMenu) (eu pe k) b!"D" := by
  obtain ⟨Kd, hKd⟩ := template_tails cde_good (recognized_du hd)
  obtain ⟨Ke, hKe⟩ := template_tails cde_good (recognized_eu he)
  exact ⟨max Kd Ke, fun I hI k hk =>
    ⟨hKd I hI k (lt_of_le_of_lt (le_max_left _ _) hk),
      hKe I hI k (lt_of_le_of_lt (le_max_right _ _) hk)⟩⟩

private theorem stage_of_coordinates {I : Installation} {m : List Bytes} {k : ℕ} {t a : Bytes}
    (hm : Installed.menugood m = true) (hr : RejectsShort I)
    (h : Coordinates I m (ladder k m) t a) :
    ladderMap I m k (ladder k m, t) = a := by
  have hret := congrArg Prod.fst h
  change returnSet I m (ladder k m, t) = {a} at hret
  rw [actionAdequacy I m hm hr] at hret
  exact Set.singleton_injective hret

/-- **Section 7**. The three computed return ranges, selected ladder actions and tail outcomes
for the concrete closed checker. -/
@[headline] theorem benchmark_table :
    let du' := du b!"DU"
    let eu' := eu b!"EU"
    let c := (dC cdeMenu).closedI
    let f := (dC cdefMenu).closedI
    (∀ k, ret cdeMenu (du' k) = [b!"C", b!"D"] ∧ ret cdeMenu (eu' k) = [b!"D", b!"E"] ∧
      ret cdefMenu (cascade k) = [b!"D", b!"E", b!"F"]) ∧
    (∃ K, ∀ k, K < k →
      (ladderMap c cdeMenu k (ladder k cdeMenu, du' k) = b!"C" ∧
        Coordinates c cdeMenu (ladder k cdeMenu) (du' k) b!"C") ∧
      (ladderMap c cdeMenu k (ladder k cdeMenu, eu' k) = b!"D" ∧
        Coordinates c cdeMenu (ladder k cdeMenu) (eu' k) b!"D") ∧
      (ladderMap f cdefMenu k (ladder k cdefMenu, cascade k) = b!"D" ∧
        Coordinates f cdefMenu (ladder k cdefMenu) (cascade k) b!"D")) := by
  have hd : validid b!"DU" cdeMenu = true := by decide
  have he : validid b!"EU" cdeMenu = true := by decide
  constructor
  · intro k
    exact ⟨
      (ret_print (Lob.printed_opponent (recognized_du hd).printed k)).trans rfl,
      (ret_print (Lob.printed_opponent (recognized_eu he).printed k)).trans rfl,
      (ret_print (Lob.printed_opponent recognized_cascade.printed k)).trans rfl⟩
  · obtain ⟨K₁, h₁⟩ := cde_tails hd he
    obtain ⟨K₂, h₂⟩ := closed_tail_dC cdef_good recognized_cascade
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    obtain ⟨hdu, heu⟩ := h₁ (dC cdeMenu).closedI List.mem_cons_self
      k (lt_of_le_of_lt (le_max_left _ _) hk)
    have hca := h₂ k (lt_of_le_of_lt (le_max_right _ _) hk)
    exact ⟨⟨stage_of_coordinates cde_good (rejectsShort_closed _ _ _ _) hdu, hdu⟩,
      ⟨stage_of_coordinates cde_good (rejectsShort_closed _ _ _ _) heu, heu⟩,
      ⟨stage_of_coordinates cdef_good (rejectsShort_closed _ _ _ _) hca, hca⟩⟩

/-- **Proposition 31** for both concrete checkers. The cooperative profile is a weak pure
Nash equilibrium. At the defective profile only the column player has a profitable deviation. -/
@[headline] theorem designer_incentives_dC {pd pe pc : Bytes}
    (hpd : validid pd cdeMenu = true) (hpe : validid pe cdeMenu = true)
    (hpc : validid pc cdeMenu = true) :
    ∃ K, ∀ I ∈ [(dC cdeMenu).closedI, (dC cdeMenu).contextualI], ∀ k, K < k →
      ∃ (hl : ladder k cdeMenu ∈ total I cdeMenu) (hd : du pd k ∈ total I cdeMenu)
        (he : eu pe k ∈ total I cdeMenu)
        (hc : print pc (.leaf b!"E") ∈ total I cdeMenu),
        PureNash I cdeMenu cdrPayoff ⟨_, hl⟩ ⟨_, hd⟩ ∧
        (∃ v : total I cdeMenu, (cdrPayoff (playE I cdeMenu (⟨_, hl⟩, ⟨_, he⟩))).2 <
          (cdrPayoff (playE I cdeMenu (⟨_, hl⟩, v))).2) ∧
        (cdrPayoff (playE I cdeMenu (⟨_, hc⟩, ⟨_, hd⟩))).1 =
          (cdrPayoff (playE I cdeMenu (⟨_, hl⟩, ⟨_, hd⟩))).1 ∧
        (∀ v : total I cdeMenu, (cdrPayoff (playE I cdeMenu (v, ⟨_, he⟩))).1 ≤
          (cdrPayoff (playE I cdeMenu (⟨_, hl⟩, ⟨_, he⟩))).1) := by
  obtain ⟨K, hK⟩ := cde_tails hpd hpe
  refine ⟨K, fun I hI => ?_⟩
  have ht := hK I hI
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl
  · exact designerIncentives _ (dC cdeMenu).ret _ pd pe pc _
      List.mem_cons_self (standardModel_closed cde_good)
      hpd hpe hpc K ht
  · exact designerIncentives _ (dC cdeMenu).retLoc _ pd pe pc _
      (List.mem_cons_of_mem _ List.mem_cons_self) (standardModel_contextual cde_good)
      hpd hpe hpc K ht

end CDEBot.Install
