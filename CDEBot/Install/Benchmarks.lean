import CDEBot.Lob.Coordinate

/-!
# The menu and the three literal benchmarks

The menu `(C, D, E)` and the benchmarks `DUPOC`, `EUPOD` and `CUPOD` of Definition 1.2, printed
by the canonical printer as `du`, `eu` and `cu`. Each is a root test with a single fallback leaf
(`printed_single_fallback`). `benchmark_return_labels` computes their return labels.
-/

namespace CDEBot.Install

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims CDEBot.Abstract

/-- Cooperation, defection and encroachment in priority order. -/
def cdeMenu : List Bytes := [b!"C", b!"D", b!"E"]

/-- The opponent that tests cooperation and otherwise defects. -/
def du (p : Bytes) (k : ℕ) : Bytes := opponent p b!"C" (.leaf b!"D") k

/-- The opponent that tests defection and otherwise encroaches. -/
def eu (p : Bytes) (k : ℕ) : Bytes := opponent p b!"D" (.leaf b!"E") k

/-- Literal CUPOD tests defection and cooperates on exhaustion. -/
def cu (p : Bytes) (k : ℕ) : Bytes := opponent p b!"D" (.leaf b!"C") k

private theorem cde_good : Installed.menugood cdeMenu = true := by decide

/-- A root testing a menu action with a single fallback leaf is a canonical print. -/
@[headline] theorem printed_single_fallback {m : List Bytes} {p a b : Bytes} (k : ℕ)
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

/-- The return labels of the three literal benchmarks. The proof of Theorem 1.4 uses the first
two. The third shows that `CUPOD` does not exclude cooperation. -/
@[headline] theorem benchmark_return_labels (k : ℕ) :
    ret cdeMenu (du b!"DU" k) = [b!"C", b!"D"] ∧
    ret cdeMenu (eu b!"EU" k) = [b!"D", b!"E"] ∧
    ret cdeMenu (cu b!"CU" k) = [b!"C", b!"D"] := by
  have hd : validid b!"DU" cdeMenu = true := by decide
  have he : validid b!"EU" cdeMenu = true := by decide
  have hc : Printed b!"CU" cdeMenu (.node 0 b!"D" (.leaf b!"D") (.leaf b!"C")) :=
    printed_single_fallback 0 cde_good (by decide) (by decide) (by decide)
  exact ⟨(ret_print (Lob.printed_opponent (recognized_du hd).printed k)).trans rfl,
    (ret_print (Lob.printed_opponent (recognized_eu he).printed k)).trans rfl,
    (ret_print (Lob.printed_opponent hc k)).trans rfl⟩

end CDEBot.Install
