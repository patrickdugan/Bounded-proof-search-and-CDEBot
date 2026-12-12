import CDEBot.Arith.Hilbert

/-!
# Propositional completeness of the payload calculus (M19)

The schemes `0`, `1`, `2` and modus ponens derive every propositional tautology in `→` and `⊥`
whose atoms are ordinary formulas (`hprov_of_taut`), by Kalmár's argument: `PDer` is the
propositional calculus with hypotheses, with the deduction theorem (`PDer.deduction`); a formula
or its negation follows from the literals of its atoms (`kalmar`); and the hypotheses of a
tautology are discharged one atom at a time (`PDer.cases`).

`hprov_of_tautCons` is the form used in the simulation of sequent derivations: a tautological
consequence of derivable formulas is derivable.
-/

namespace CDEBot.Arith

open CDEBot.Surface CDEBot.Claims

/-- Every formula of a list is ordinary. -/
def AllOrd (Γ : List Formula) : Prop := ∀ g ∈ Γ, g.ordinary = true

theorem allOrd_nil : AllOrd [] := fun _ h => absurd h List.not_mem_nil

theorem allOrd_cons {a : Formula} {Γ : List Formula} :
    AllOrd (a :: Γ) ↔ a.ordinary = true ∧ AllOrd Γ := by
  simp [AllOrd]

/-- **Propositional derivations from hypotheses**, with the schemes `0`, `1`, `2` at ordinary
formulas. -/
inductive PDer (Γ : List Formula) : Formula → Prop
  | hyp {a : Formula} : a ∈ Γ → PDer Γ a
  | k {a b : Formula} : a.ordinary = true → b.ordinary = true → PDer Γ (.imp a (.imp b a))
  | s {a b c : Formula} : a.ordinary = true → b.ordinary = true → c.ordinary = true →
      PDer Γ (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | contra {a b : Formula} : a.ordinary = true → b.ordinary = true →
      PDer Γ (.imp (.imp (.neg b) (.neg a)) (.imp a b))
  | mp {a b : Formula} : PDer Γ (.imp a b) → PDer Γ a → PDer Γ b

namespace PDer

variable {Γ Δ : List Formula} {a b c : Formula}

theorem ordinary (hΓ : AllOrd Γ) (h : PDer Γ a) : a.ordinary = true := by
  induction h with
  | hyp hm => exact hΓ _ hm
  | k h1 h2 => simp [Formula.ordinary, h1, h2]
  | s h1 h2 h3 => simp [Formula.ordinary, h1, h2, h3]
  | contra h1 h2 => simp [Formula.ordinary, Formula.neg, h1, h2]
  | mp _ _ ih1 _ =>
    simp only [Formula.ordinary, Bool.and_eq_true] at ih1
    exact ih1.2

theorem weaken (hs : Γ ⊆ Δ) (h : PDer Γ a) : PDer Δ a := by
  induction h with
  | hyp hm => exact hyp (hs hm)
  | k h1 h2 => exact k h1 h2
  | s h1 h2 h3 => exact s h1 h2 h3
  | contra h1 h2 => exact contra h1 h2
  | mp _ _ ih1 ih2 => exact mp ih1 ih2

theorem toHProv (h : PDer [] a) : HProv a := by
  induction h with
  | hyp hm => simp at hm
  | @k a b h1 h2 =>
    exact HProv.ax (j := 0) (args := [.fm a, .fm b]) (by simp [SArg.ord, h1, h2]) rfl
  | @s a b c h1 h2 h3 =>
    exact HProv.ax (j := 1) (args := [.fm a, .fm b, .fm c]) (by simp [SArg.ord, h1, h2, h3]) rfl
  | @contra a b h1 h2 =>
    exact HProv.ax (j := 2) (args := [.fm a, .fm b]) (by simp [SArg.ord, h1, h2]) rfl
  | mp _ _ ih1 ih2 => exact HProv.mp ih1 ih2

theorem id' (ha : a.ordinary = true) : PDer Γ (.imp a a) := by
  have hia : (Formula.imp a a).ordinary = true := by simp [Formula.ordinary, ha]
  exact mp (mp (s ha hia ha) (k ha hia)) (k ha ha)

/-- Weakening of the conclusion by an antecedent. -/
theorem kmp (ha : a.ordinary = true) (hb : b.ordinary = true) (h : PDer Γ b) :
    PDer Γ (.imp a b) :=
  mp (k hb ha) h

/-- **The deduction theorem.** -/
theorem deduction (ha : a.ordinary = true) (hΓ : AllOrd Γ) (h : PDer (a :: Γ) b) :
    PDer Γ (.imp a b) := by
  have hΓ' : AllOrd (a :: Γ) := allOrd_cons.2 ⟨ha, hΓ⟩
  induction h with
  | hyp hm =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact id' ha
    · exact kmp ha (hΓ _ hm) (hyp hm)
  | k h1 h2 => exact kmp ha ((k (Γ := Γ) h1 h2).ordinary hΓ) (k h1 h2)
  | s h1 h2 h3 => exact kmp ha ((s (Γ := Γ) h1 h2 h3).ordinary hΓ) (s h1 h2 h3)
  | contra h1 h2 => exact kmp ha ((contra (Γ := Γ) h1 h2).ordinary hΓ) (contra h1 h2)
  | mp h1 h2 ih1 ih2 =>
    have hc := h2.ordinary hΓ'
    have hb := (mp h1 h2).ordinary hΓ'
    exact mp (mp (s ha hc hb) ih1) ih2

theorem dne (ha : a.ordinary = true) : PDer Γ (.imp (.neg (.neg a)) a) := by
  have hn : (Formula.neg a).ordinary = true := by simp [Formula.ordinary, Formula.neg, ha]
  have hnn : (Formula.neg (.neg a)).ordinary = true := by
    simp [Formula.ordinary, Formula.neg, ha]
  have h1 : PDer [.neg (.neg a), .neg a] .falsum :=
    mp (a := .neg a) (hyp List.mem_cons_self) (hyp (List.mem_cons_of_mem _ List.mem_cons_self))
  have h2 : PDer [.neg a] (.neg (.neg (.neg a))) :=
    deduction hnn (allOrd_cons.2 ⟨hn, allOrd_nil⟩) h1
  have h3 : PDer [] (.imp (.neg a) (.neg (.neg (.neg a)))) := deduction hn allOrd_nil h2
  exact mp (contra hnn ha) (h3.weaken (List.nil_subset _))

theorem efq (hb : b.ordinary = true) : PDer Γ (.imp .falsum b) := by
  have hn : (Formula.neg b).ordinary = true := by simp [Formula.ordinary, Formula.neg, hb]
  have h1 : PDer [.falsum] (.neg (.neg b)) := mp (a := .falsum) (k rfl hn) (hyp List.mem_cons_self)
  have h2 : PDer [.falsum] b := mp (dne hb) h1
  exact (deduction rfl allOrd_nil h2).weaken (List.nil_subset _)

/-- **Proof by cases** on a formula and its negation. -/
theorem cases {x : Formula} (hx : x.ordinary = true) (hΓ : AllOrd Γ) (ha : a.ordinary = true)
    (h1 : PDer (x :: Γ) a) (h2 : PDer (.neg x :: Γ) a) : PDer Γ a := by
  have hnx : (Formula.neg x).ordinary = true := by simp [Formula.ordinary, Formula.neg, hx]
  have hna : (Formula.neg a).ordinary = true := by simp [Formula.ordinary, Formula.neg, ha]
  have d1 := deduction hx hΓ h1
  have d2 := deduction hnx hΓ h2
  have hΓ' : AllOrd (.neg a :: Γ) := allOrd_cons.2 ⟨hna, hΓ⟩
  have e1 : PDer (x :: .neg a :: Γ) .falsum :=
    mp (a := a) (hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (mp (a := x) (d1.weaken fun _ hg => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))
        (hyp List.mem_cons_self))
  have e2 : PDer (.neg a :: Γ) (.neg x) := deduction hx hΓ' e1
  have e3 : PDer (.neg a :: Γ) .falsum :=
    mp (a := a) (hyp List.mem_cons_self)
      (mp (a := .neg x) (d2.weaken fun _ hg => List.mem_cons_of_mem _ hg) e2)
  exact mp (dne ha) (deduction hna hΓ e3)

theorem impFalse {p q : Formula} (hp : p.ordinary = true) (hq : q.ordinary = true)
    (hΓ : AllOrd Γ) (h : PDer Γ (.neg p)) : PDer Γ (.imp p q) :=
  deduction hp hΓ (mp (efq hq)
    (mp (a := p) (h.weaken fun _ hg => List.mem_cons_of_mem _ hg) (hyp List.mem_cons_self)))

theorem impTrueFalse {p q : Formula} (hp : p.ordinary = true) (hq : q.ordinary = true)
    (hΓ : AllOrd Γ) (h1 : PDer Γ p) (h2 : PDer Γ (.neg q)) : PDer Γ (.neg (.imp p q)) := by
  have hpq : (Formula.imp p q).ordinary = true := by simp [Formula.ordinary, hp, hq]
  have sub : Γ ⊆ .imp p q :: Γ := fun _ hg => List.mem_cons_of_mem _ hg
  exact deduction hpq hΓ
    (mp (a := q) (h2.weaken sub) (mp (a := p) (hyp List.mem_cons_self) (h1.weaken sub)))

end PDer

/-! ## Kalmár's lemma -/

/-- The atoms of a formula in `→` and `⊥`. -/
def patoms : Formula → List Formula
  | .falsum => []
  | .imp p q => patoms p ++ patoms q
  | f => [f]

/-- A formula, or its negation when it is false under `v`. -/
def plit (v : Formula → Bool) (X : Formula) : Formula := if propVal v X then X else .neg X

theorem ordinary_lit {v : Formula → Bool} {X : Formula} (h : X.ordinary = true) :
    (plit v X).ordinary = true := by
  unfold plit; split <;> simp [Formula.ordinary, Formula.neg, h]

theorem ordinary_of_mem_patoms : ∀ {A X : Formula}, A.ordinary = true → X ∈ patoms A →
    X.ordinary = true
  | .falsum, _, _, h => by simp [patoms] at h
  | .imp p q, X, hA, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at hA
    rcases List.mem_append.1 h with h | h
    · exact ordinary_of_mem_patoms hA.1 h
    · exact ordinary_of_mem_patoms hA.2 h
  | .eq _ _, _, hA, h | .all _, _, hA, h => by
    rw [List.mem_singleton.1 h]; exact hA
  | .lt _ _, _, hA, _ | .and _ _, _, hA, _ | .or _ _, _, hA, _ | .ex _, _, hA, _
  | .param _, _, hA, _ => by simp [Formula.ordinary] at hA

/-- **Kalmár's lemma**: the literal of a formula follows from the literals of its atoms. -/
theorem kalmar (v : Formula → Bool) : ∀ (A : Formula), A.ordinary = true → ∀ Γ : List Formula,
    AllOrd Γ → (∀ X ∈ patoms A, plit v X ∈ Γ) → PDer Γ (plit v A)
  | .falsum, _, Γ, _, _ => by
    simp only [plit, propVal, Bool.false_eq_true, ↓reduceIte]
    exact PDer.id' rfl
  | .imp p q, hA, Γ, hΓ, hat => by
    simp only [Formula.ordinary, Bool.and_eq_true] at hA
    have ihp := kalmar v p hA.1 Γ hΓ fun X hX => hat X (by simp [patoms, hX])
    have ihq := kalmar v q hA.2 Γ hΓ fun X hX => hat X (by simp [patoms, hX])
    unfold plit at ihp ihq ⊢
    simp only [propVal]
    rcases Bool.eq_false_or_eq_true (propVal v p) with hpv | hpv <;>
    rcases Bool.eq_false_or_eq_true (propVal v q) with hqv | hqv <;>
      simp only [hpv, hqv, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
        Bool.or_true, Bool.or_false] at ihp ihq ⊢ <;>
      first
        | exact PDer.kmp hA.1 hA.2 ihq
        | exact PDer.impTrueFalse hA.1 hA.2 hΓ ihp ihq
        | exact PDer.impFalse hA.1 hA.2 hΓ ihp
  | .eq a b, _, Γ, _, hat => PDer.hyp (hat _ (by simp [patoms]))
  | .all p, _, Γ, _, hat => PDer.hyp (hat _ (by simp [patoms]))
  | .lt _ _, hA, _, _, _ | .and _ _, hA, _, _, _ | .or _ _, hA, _, _, _ | .ex _, hA, _, _, _
  | .param _, hA, _, _, _ => by simp [Formula.ordinary] at hA

theorem lit_update_of_ne {v : Formula → Bool} {x y : Formula} {bv : Bool} (h : y ≠ x)
    (hy : ∀ c, propVal c y = c y) : plit (Function.update v x bv) y = plit v y := by
  simp [plit, hy, Function.update_of_ne h]

/-- Discharge the hypotheses of a tautology one atom at a time. -/
theorem peel {A : Formula} (hA : A.ordinary = true) :
    ∀ (l m : List Formula), (l ++ m).Nodup → (∀ x ∈ l ++ m, x ∈ patoms A) →
      (∀ v, PDer ((l ++ m).map (plit v)) A) → ∀ v, PDer (m.map (plit v)) A
  | [], m, _, _, h => by simpa using h
  | x :: l, m, hn, hat, h => by
    refine peel hA l m (List.nodup_cons.1 hn).2 (fun y hy => hat y (by simp [hy])) fun v => ?_
    have hx : x ∉ l ++ m := (List.nodup_cons.1 hn).1
    have hxo : x.ordinary = true := ordinary_of_mem_patoms hA (hat x (by simp))
    have hatom : ∀ y ∈ x :: (l ++ m), ∀ c : Formula → Bool, propVal c y = c y := by
      intro y hy c
      have hyo := ordinary_of_mem_patoms hA (hat y (by simpa using hy))
      have hyA := hat y (by simpa using hy)
      clear hy hat h
      induction A with
      | falsum => simp [patoms] at hyA
      | imp p q ihp ihq =>
        simp only [Formula.ordinary, Bool.and_eq_true] at hA
        rcases List.mem_append.1 hyA with h | h
        · exact ihp hA.1 h
        · exact ihq hA.2 h
      | eq _ _ | all _ =>
        rw [List.mem_singleton.1 hyA]; rfl
      | lt _ _ | and _ _ | or _ _ | ex _ | param _ => simp [Formula.ordinary] at hA
    have hmap : ∀ bv : Bool, (l ++ m).map (plit (Function.update v x bv)) =
        (l ++ m).map (plit v) := by
      intro bv
      refine List.map_congr_left fun y hy => lit_update_of_ne ?_ (hatom y (by simp [hy]))
      rintro rfl; exact hx hy
    have hΓ : AllOrd ((l ++ m).map (plit v)) := by
      intro g hg
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
      exact ordinary_lit (ordinary_of_mem_patoms hA (hat y (by simp [hy])))
    have h1 := h (Function.update v x true)
    have h0 := h (Function.update v x false)
    simp only [List.cons_append, List.map_cons, hmap] at h1 h0
    have l1 : plit (Function.update v x true) x = x := by
      simp [plit, hatom x (by simp)]
    have l0 : plit (Function.update v x false) x = .neg x := by
      simp [plit, hatom x (by simp)]
    rw [l1] at h1
    rw [l0] at h0
    simpa using PDer.cases hxo hΓ hA h1 h0

/-- **Propositional completeness**: an ordinary tautology in `→` and `⊥` is derivable. -/
theorem hprov_of_taut {A : Formula} (hA : A.ordinary = true) (ht : ∀ v, propVal v A = true) :
    HProv A := by
  have hall : ∀ v, PDer ((patoms A).dedup.map (plit v)) A := by
    intro v
    have hk := kalmar v A hA ((patoms A).dedup.map (plit v)) (by
      intro g hg
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
      exact ordinary_lit (ordinary_of_mem_patoms hA (List.mem_dedup.1 hy)))
      (fun X hX => List.mem_map.2 ⟨X, List.mem_dedup.2 hX, rfl⟩)
    simpa [plit, ht v] using hk
  have := peel hA (patoms A).dedup [] (by simpa using List.nodup_dedup _)
    (fun x hx => by simpa using hx) (by simpa using hall)
  exact PDer.toHProv (by simpa using this (fun _ => true))

/-! ## Tautological consequence -/

/-- The implication chain `a₁ → ⋯ → aₙ → b`. -/
def chain (as : List Formula) (b : Formula) : Formula := as.foldr .imp b

theorem propVal_chain (v : Formula → Bool) (b : Formula) : ∀ as : List Formula,
    propVal v (chain as b) = true ↔ ((∀ a ∈ as, propVal v a = true) → propVal v b = true)
  | [] => by simp [chain]
  | a :: as => by
    have := propVal_chain v b as
    simp only [chain, List.foldr_cons] at this ⊢
    simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, this,
      List.mem_cons, forall_eq_or_imp]
    cases propVal v a <;> simp

theorem ordinary_chain {b : Formula} (hb : b.ordinary = true) : ∀ {as : List Formula},
    AllOrd as → (chain as b).ordinary = true
  | [], _ => hb
  | a :: as, h => by
    simp only [chain, List.foldr_cons, Formula.ordinary, Bool.and_eq_true]
    exact ⟨h a (by simp), ordinary_chain hb fun g hg => h g (by simp [hg])⟩

theorem hprov_of_chain {b : Formula} : ∀ {as : List Formula}, HProv (chain as b) →
    (∀ a ∈ as, HProv a) → HProv b
  | [], h, _ => h
  | a :: as, h, ha => hprov_of_chain (HProv.mp h (ha a (by simp))) fun g hg => ha g (by simp [hg])

/-- **Tautological consequence**: an ordinary formula that follows propositionally from derivable
formulas is derivable. -/
theorem hprov_of_tautCons {as : List Formula} {b : Formula} (hb : b.ordinary = true)
    (has : ∀ a ∈ as, HProv a)
    (ht : ∀ v : Formula → Bool, (∀ a ∈ as, propVal v a = true) → propVal v b = true) :
    HProv b :=
  hprov_of_chain (hprov_of_taut (ordinary_chain hb fun a ha => (has a ha).ordinary)
    fun v => (propVal_chain v b as).2 (ht v)) has

end CDEBot.Arith
