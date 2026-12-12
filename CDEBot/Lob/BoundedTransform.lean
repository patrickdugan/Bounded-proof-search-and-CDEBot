import CDEBot.Lob.Schemes

/-!
# A closed certificate transformation using its input once (M22c)

Specialize a base proof of a uniform implication, then combine it with the input using modus
ponens. The uniform certificate law bounds the resulting word by the full search budget.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface CDEBot.Surface.Wire

/-- A proved uniform implication has a specialization and modus ponens scheme that copies
the input once. -/
theorem implication_scheme_of_proof {d : LobData} (hd : CertLaws d) {P Q : Formula}
    (hscope : (Formula.imp P Q).scope ≤ 1) (hparam : (Formula.imp P Q).noParam = true)
    (hproof : d.Thm (.all (.imp P Q))) :
    ∃ p : Bytes, let S := Scheme.mp (.spec (.word (baseWord (.all (.imp P Q)) p))) .hole
      S.typed d.vf d.gs P 2 = some Q ∧ (S.printer d.vf d.gs P 2).lam.m = 1 := by
  have hs : (Formula.all (.imp P Q)).scope = 0 := Nat.sub_eq_zero_of_le hscope
  obtain ⟨p, hp⟩ := hd.base hs hparam hproof
  have hb := decode_baseWord (vf := d.vf) hs hparam hp
  refine ⟨p, ?_, ?_⟩
  · simp only [Scheme.typed, hb, Formula.instantiate_var0 hscope, ↓reduceIte]
  · rw [lam_m_mp, lam_m_spec, lam_m_hole]
    rfl

/-- The specialization scheme for a propositional implication. -/
theorem implication_scheme {d : LobData} (hd : CertLaws d) {P Q : Formula}
    (hscope : (Formula.imp P Q).scope ≤ 1) (hparam : (Formula.imp P Q).noParam = true)
    (hlogic : PropTaut (.imp P Q)) :
    ∃ p : Bytes, let S := Scheme.mp (.spec (.word (baseWord (.all (.imp P Q)) p))) .hole
      S.typed d.vf d.gs P 2 = some Q ∧ (S.printer d.vf d.gs P 2).lam.m = 1 :=
  implication_scheme_of_proof hd hscope hparam (hd.taut hscope hparam hlogic)

/-- Beyond the scheme cutoff, a half-budget certificate is transformed into a full-budget
certificate of the consequent. -/
theorem bounded_transform_of_proof {d : LobData} (hd : CertLaws d) {P Q : Formula}
    (hscope : (Formula.imp P Q).scope ≤ 1) (hparam : (Formula.imp P Q).noParam = true)
    (hproof : d.Thm (.all (.imp P Q))) :
    ∃ K, d.Thm (tailForm K (.imp (boxHalf d.vf P) (boxDiv d.vf Q 1))) := by
  obtain ⟨p, ht, hm⟩ := implication_scheme_of_proof hd hscope hparam hproof
  let S := Scheme.mp (.spec (.word (baseWord (.all (.imp P Q)) p))) .hole
  have hm' : (S.printer d.vf d.gs P 2).lam.m = 1 := hm
  have hPs : P.scope ≤ 1 := (Nat.max_le.mp hscope).1
  have hPp : P.noParam = true := (Bool.and_eq_true_iff.mp hparam).1
  refine ⟨S.cutoff d.vf d.gs P 2 1, ?_⟩
  have h := hd.uniform (D := 2) (D' := 1) S hPs hPp (by decide) le_rfl
    (by rw [hm']; decide) ht
  simpa [Scheme.internal, boxHalf, hm'] using h

/-- Beyond the scheme cutoff, a half-budget certificate implies a full-budget certificate
of the consequent of a propositional implication. -/
theorem bounded_transform {d : LobData} (hd : CertLaws d) {P Q : Formula}
    (hscope : (Formula.imp P Q).scope ≤ 1) (hparam : (Formula.imp P Q).noParam = true)
    (hlogic : PropTaut (.imp P Q)) :
    ∃ K, d.Thm (tailForm K (.imp (boxHalf d.vf P) (boxDiv d.vf Q 1))) :=
  bounded_transform_of_proof hd hscope hparam (hd.taut hscope hparam hlogic)

/-- Projection of the joint goal supplies the opponent's full-budget certificate. -/
theorem bounded_projection {d : LobData} (hd : CertLaws d) {X Y : Formula}
    (hx : X.scope ≤ 1) (hy : Y.scope ≤ 1)
    (hxp : X.noParam = true) (hyp : Y.noParam = true) :
    ∃ K, d.Thm (tailForm K (.imp (boxHalf d.vf (.and X Y)) (boxDiv d.vf X 1))) := by
  apply bounded_transform hd
  · exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hx, hy⟩, hx⟩
  · simp [Formula.noParam, hxp, hyp]
  · intro v
    simp only [propVal]
    cases propVal v X <;> cases propVal v Y <;> rfl

/-- Conjunction exchange supplies the reversed ladder frame with its full-budget certificate. -/
theorem bounded_exchange {d : LobData} (hd : CertLaws d) {X Y : Formula}
    (hx : X.scope ≤ 1) (hy : Y.scope ≤ 1)
    (hxp : X.noParam = true) (hyp : Y.noParam = true) :
    ∃ K, d.Thm (tailForm K (.imp (boxHalf d.vf (.and X Y)) (boxDiv d.vf (.and Y X) 1))) := by
  apply bounded_transform hd
  · exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hx, hy⟩, Nat.max_le.mpr ⟨hy, hx⟩⟩
  · simp [Formula.noParam, hxp, hyp]
  · intro v
    simp only [propVal]
    cases propVal v X <;> cases propVal v Y <;> rfl

end CDEBot.Lob
