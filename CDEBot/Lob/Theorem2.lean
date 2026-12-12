import CDEBot.Lob.Contextual
import CDEBot.Lob.Logarithmic

/-!
# Theorem 2 for an arbitrary installation (M16, gate G2)

`theorem2` assembles the four parts of Theorem 2 for the data of any installation, from the
interface `CertLaws`, the standard-model readings of the two installations, and Lemmas 16 and 25 as
named hypotheses:

1. protection, `Abstract.theorem2_1`, in both principal installations;
2. coordination of each recognized template with the word lengths of Corollary 19 (`theorem2_2`
   for one template, and `corollary19`), and a common cutoff for a finite collection;
3. finite support and unbounded cutoffs, `Abstract.theorem2_3`;
4. one contextual cutoff, `theorem2_4`.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Interpreter
  CDEBot.Claims

/-- **Theorem 2** for an arbitrary installation (gate G2). -/
@[headline] theorem theorem2 : Theorem2 := by
  intro d m hd hsc hsx h16 h25
  have hm := hsc.menu
  refine ⟨fun I hI k q a ha hr => ?_, fun p i T hT => ?_, fun S hS => ?_,
    (Abstract.theorem2_3 m d.vf d.ret d.gs hsc).1, (Abstract.theorem2_3 m d.vf d.ret d.gs hsc).2,
    theorem2_4 d m hd hm h25⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl
    · exact Abstract.theorem2_1 m d.vf d.ret d.gs _ (by simp [principal, LobData.closedI]) hsc
        k q a ha hr
    · exact Abstract.theorem2_1 m d.vf d.retLoc d.gs _ (by simp [principal, LobData.contextualI])
        hsx k q a ha hr
  · obtain ⟨K₁, hK₁⟩ := theorem2_2 d m hd hm [(p, i, T)] (by simpa using ⟨hT, h16 p i T hT⟩)
    obtain ⟨K₂, c, C, hc, hK₂⟩ := corollary19 d m p i T hd hm hT (h16 p i T hT)
    refine ⟨max K₁ K₂, c, C, hc, fun k hk => ⟨?_, hK₂ k (lt_of_le_of_lt (le_max_right _ _) hk)⟩⟩
    exact hK₁ k (lt_of_le_of_lt (le_max_left _ _) hk) (p, i, T) (by simp)
  · exact theorem2_2 d m hd hm S fun c hc => ⟨hS c hc, h16 c.1 c.2.1 c.2.2 (hS c hc)⟩

end CDEBot.Lob
