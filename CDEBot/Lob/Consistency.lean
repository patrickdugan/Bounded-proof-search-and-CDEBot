import CDEBot.Lob.BoundedTransform
import CDEBot.Lob.Contextual
import CDEBot.Lob.Dovetail
import CDEBot.Lob.HalfBudget

/-!
# Consistency of the certificate calculus is unprovable (M24, Appendix C)

Lemma 17 at `F := ⊥` is the second incompleteness theorem for the half-budget box: a consistent
installation does not prove, on any tail of budgets, that no half-budget certificate of `⊥`
exists. No derivability conditions are used beyond those behind Lemma 17.

The file also restates the specialization and modus ponens scheme of a fixed implication at an
arbitrary divisor of the input budget, for the contextual checker's one-byte prefix.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface CDEBot.Surface.Wire

/-- **Second incompleteness for the half-budget box.** A consistent installation with the
certificate laws does not prove `∀k > K₀ ¬□*_{⌊k/2⌋} ⊥` for any `K₀`. -/
theorem boundedSecond (d : LobData) (hd : CertLaws d) (hcon : ¬ d.Thm .falsum) (K₀ : ℕ) :
    ¬ d.Thm (tailForm K₀ (.imp (boxHalf d.vf .falsum) .falsum)) := by
  intro h
  obtain ⟨K, hK, -⟩ := lemma17 d hd .falsum K₀ (by decide) (by decide) h
  have hs := hd.spec (t := Term.num (K + 1)) (Term.ground_num _) hK
  rw [instantiate_tail_body] at hs
  have hlt : d.Thm (.lt (Term.num K) (Term.num (K + 1))) :=
    hd.groundLt (Term.ground_num _) (Term.ground_num _) (teval_num_lt (Nat.lt_succ_self K))
  exact hcon (hd.mp hs hlt)

/-- A fixed logical implication has a specialization and modus ponens scheme that copies the
input once, at every divisor of the input budget. -/
theorem implication_scheme_div {d : LobData} (hd : CertLaws d) {P Q : Formula} (D : ℕ)
    (hscope : (Formula.imp P Q).scope ≤ 1) (hparam : (Formula.imp P Q).noParam = true)
    (hlogic : PropTaut (.imp P Q)) :
    ∃ p : Bytes, let S := Scheme.mp (.spec (.word (baseWord (.all (.imp P Q)) p))) .hole
      S.typed d.vf d.gs P D = some Q ∧ (S.printer d.vf d.gs P D).lam.m = 1 := by
  have hs : (Formula.all (.imp P Q)).scope = 0 := Nat.sub_eq_zero_of_le hscope
  obtain ⟨p, hp⟩ := hd.base hs hparam (hd.taut hscope hparam hlogic)
  have hb := decode_baseWord (vf := d.vf) hs hparam hp
  refine ⟨p, ?_, ?_⟩
  · simp only [Scheme.typed, hb, Formula.instantiate_var0 hscope, ↓reduceIte]
  · rw [lam_m_mp, lam_m_spec, lam_m_hole]
    rfl

end CDEBot.Lob
