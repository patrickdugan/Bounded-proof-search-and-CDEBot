import CDEBot.Arith.Translate
import Foundation.FirstOrder.LK.Simplified

/-!
# Simulating Foundation's sequent calculus (M19)

`SThy` is the theory of the sentences whose translations are derivable in the payload calculus. A
derivation of a sequent `Γ` from `SThy` in Foundation's simplified calculus `LK2` translates into a
derivation of the disjunction `dsjF e Γ` of the translations, at every environment `e` (`sim`); the
quantifier rules take a fresh variable above the scope of everything in sight. Hence every sentence
that `SThy` proves has a derivable translation (`hprov_of_sThy`).
-/

namespace CDEBot.Arith

open CDEBot.Surface CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder

/-- The sentences whose translations are derivable. -/
def SThy : Theory ℒₒᵣ := {σ | HProv (tr2 Empty.elim σ).1}

/-- A list of formulas as a surface disjunction. -/
def dsj (e : ℕ → ℕ) (l : List (Proposition ℒₒᵣ)) : Formula :=
  l.foldr (fun φ acc => .imp (tr2 e φ).2 acc) .falsum

theorem propVal_dsj (w : Formula → Bool) (e : ℕ → ℕ) : ∀ l : List (Proposition ℒₒᵣ),
    propVal w (dsj e l) = true ↔ ∃ φ ∈ l, propVal w (tr2 e φ).1 = true
  | [] => by simp [dsj, propVal]
  | φ :: l => by
    have := propVal_dsj w e l
    simp only [dsj, List.foldr_cons] at this ⊢
    simp only [propVal, propVal_tr2_snd, Bool.not_not, Bool.or_eq_true, this, List.mem_cons,
      exists_eq_or_imp]

theorem ordinary_dsj (e : ℕ → ℕ) : ∀ l : List (Proposition ℒₒᵣ), (dsj e l).ordinary = true
  | [] => rfl
  | φ :: l => by
    have := ordinary_dsj e l
    simp only [dsj, List.foldr_cons] at this ⊢
    simp [Formula.ordinary, (ordinary_tr2 e φ).2, this]

/-- A sequent as a surface disjunction. -/
noncomputable def dsjF (e : ℕ → ℕ) (Γ : Finset (Proposition ℒₒᵣ)) : Formula := dsj e Γ.toList

theorem propVal_dsjF {w : Formula → Bool} {e : ℕ → ℕ} {Γ : Finset (Proposition ℒₒᵣ)} :
    propVal w (dsjF e Γ) = true ↔ ∃ φ ∈ Γ, propVal w (tr2 e φ).1 = true := by
  simp [dsjF, propVal_dsj, Finset.mem_toList]

theorem hprov_dsjF {e : ℕ → ℕ} {Γ : Finset (Proposition ℒₒᵣ)} {as : List Formula}
    (has : ∀ a ∈ as, HProv a)
    (ht : ∀ w, (∀ a ∈ as, propVal w a = true) → ∃ φ ∈ Γ, propVal w (tr2 e φ).1 = true) :
    HProv (dsjF e Γ) :=
  hprov_of_tautCons (ordinary_dsj e _) has fun w hw => propVal_dsjF.2 (ht w hw)

theorem propVal_instantiate_snd (w : Formula → Bool) (e : ℕ → ℕ) {n : ℕ}
    (φ : Semiproposition ℒₒᵣ n) (s : Term) :
    propVal w ((tr2 e φ).2.instantiate s) = !propVal w ((tr2 e φ).1.instantiate s) := by
  rcases tr2_negRel e φ with h | h
  · rw [h]
    change propVal w (Formula.neg ((tr2 e φ).1.instantiate s)) = _
    simp [Formula.neg, propVal]
  · rw [h]
    change _ = !propVal w (Formula.neg ((tr2 e φ).2.instantiate s))
    simp [Formula.neg, propVal]

theorem consEnv_comp_succ (v : ℕ) (e : ℕ → ℕ) : consEnv v e ∘ Nat.succ = e := rfl

/-- **The simulation**: a derivation of a sequent gives a derivable disjunction. -/
theorem sim {Γ : Finset (Proposition ℒₒᵣ)} (d : SThy ⟹₂ Γ) : ∀ e : ℕ → ℕ, HProv (dsjF e Γ) := by
  induction d with
  | closed Γ φ h1 h2 =>
    intro e
    refine hprov_dsjF (as := []) (by simp) fun w _ => ?_
    by_cases hφ : propVal w (tr2 e φ).1 = true
    · exact ⟨φ, h1, hφ⟩
    · refine ⟨∼φ, h2, ?_⟩
      rw [tr2_neg, propVal_tr2_snd]
      simpa using hφ
  | @axm Γ φ hT hΓ =>
    intro e
    refine hprov_dsjF (as := [(tr2 Empty.elim φ).1])
      (by simp only [List.mem_singleton, forall_eq]; exact hT) fun w hw => ?_
    refine ⟨_, hΓ, ?_⟩
    rw [tr2_emb]
    exact hw _ (by simp)
  | @verum Γ h =>
    intro e
    exact hprov_dsjF (as := []) (by simp) fun w _ =>
      ⟨⊤, h, by simp [tr2, propVal, Formula.neg]⟩
  | @and Γ φ ψ h _ _ ih1 ih2 =>
    intro e
    refine hprov_dsjF (as := [dsjF e (insert φ Γ), dsjF e (insert ψ Γ)])
      (by simp [ih1 e, ih2 e]) fun w hw => ?_
    have h1 := propVal_dsjF.1 (hw (dsjF e (insert φ Γ)) (by simp))
    have h2 := propVal_dsjF.1 (hw (dsjF e (insert ψ Γ)) (by simp))
    simp only [Finset.mem_insert, exists_eq_or_imp] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · refine ⟨_, h, ?_⟩
        change propVal w (Formula.neg (.imp (tr2 e φ).1 (tr2 e ψ).2)) = true
        simp [propVal, Formula.neg, propVal_tr2_snd, h1, h2]
      · exact h2
    · exact h1
  | @or Γ φ ψ h _ ih =>
    intro e
    refine hprov_dsjF (as := [dsjF e (insert φ (insert ψ Γ))]) (by simp [ih e]) fun w hw => ?_
    have h1 := propVal_dsjF.1 (hw (dsjF e (insert φ (insert ψ Γ))) (by simp))
    simp only [Finset.mem_insert, exists_eq_or_imp] at h1
    rcases h1 with h1 | h1 | h1
    · refine ⟨_, h, ?_⟩
      change propVal w (.imp (tr2 e φ).2 (tr2 e ψ).1) = true
      simp [propVal, propVal_tr2_snd, h1]
    · refine ⟨_, h, ?_⟩
      change propVal w (.imp (tr2 e φ).2 (tr2 e ψ).1) = true
      simp [propVal, h1]
    · exact h1
  | @all Γ φ h _ ih =>
    intro e
    have hX := (ordinary_tr2 e φ).1
    set D := dsjF e Γ with hD
    set X := (tr2 e φ).1 with hXdef
    have h2 : HProv (.imp (.neg D) (X.instantiate (.var (D.scope + X.scope)))) := by
      refine hprov_of_tautCons (as := [_]) ?_ (by simpa using ih (consEnv (D.scope + X.scope) e))
        fun w hw => ?_
      · simp only [Formula.neg, Formula.ordinary, Bool.and_true, Bool.and_eq_true]
        exact ⟨ordinary_dsj e _, Formula.ordinary_instantiate hX rfl⟩
      · have h1 := propVal_dsjF.1 (hw (dsjF (consEnv (D.scope + X.scope) e)
          (insert (Rewriting.free φ) (Γ.image Rewriting.shift))) (by simp))
        simp only [Finset.mem_insert, exists_eq_or_imp, Finset.mem_image, exists_exists_and_eq_and]
          at h1
        rcases h1 with h1 | ⟨ψ, hψ, h1⟩
        · rw [tr2_free] at h1
          simp only [propVal, Formula.neg, Bool.or_false, Bool.not_not, Bool.or_eq_true]
          exact Or.inr h1
        · rw [tr2_shift, consEnv_comp_succ] at h1
          have : propVal w D = true := propVal_dsjF.2 ⟨ψ, hψ, h1⟩
          simp [propVal, Formula.neg, this]
    have h3 := hprov_imp_all h2 (by simp [Formula.neg, Formula.scope]) (by omega)
    refine hprov_dsjF (as := [_]) (by simpa using h3) fun w hw => ?_
    have h4 := hw (.imp (.neg D) (.all X)) (by simp)
    by_cases hd : propVal w D = true
    · exact propVal_dsjF.1 hd
    · refine ⟨_, h, ?_⟩
      change propVal w (.all X) = true
      simpa [propVal, Formula.neg, hd] using h4
  | @exs Γ φ h t _ ih =>
    intro e
    have h2 := hprov_spec (X := (tr2 e φ).2) (ordinary_tr2 e φ).2 (ordinary_τt e t)
    refine hprov_dsjF (as := [dsjF e (insert (φ/[t]) Γ),
      .imp (.all (tr2 e φ).2) ((tr2 e φ).2.instantiate (τt e t))]) (by simp [ih e, h2])
      fun w hw => ?_
    obtain ⟨ψ, hψ, hv⟩ := propVal_dsjF.1 (hw (dsjF e (insert (φ/[t]) Γ)) (by simp))
    have a2 := hw (.imp (.all (tr2 e φ).2) ((tr2 e φ).2.instantiate (τt e t))) (by simp)
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · rw [tr2_subst] at hv
      refine ⟨_, h, ?_⟩
      change propVal w (Formula.neg (.all (tr2 e φ).2)) = true
      have := propVal_instantiate_snd w e φ (τt e t)
      simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at a2
      simp only [Formula.neg, propVal, Bool.or_false, Bool.not_eq_eq_eq_not, Bool.not_true]
      rcases a2 with a2 | a2
      · exact a2
      · rw [this, hv] at a2
        simp at a2
    · exact ⟨ψ, hψ, hv⟩
  | @wk Δ Γ _ hs ih =>
    intro e
    refine hprov_dsjF (as := [dsjF e Δ]) (by simp [ih e]) fun w hw => ?_
    obtain ⟨ψ, hψ, hv⟩ := propVal_dsjF.1 (hw (dsjF e Δ) (by simp))
    exact ⟨ψ, hs hψ, hv⟩
  | @shift Γ _ ih =>
    intro e
    refine hprov_dsjF (as := [dsjF (e ∘ Nat.succ) Γ]) (by simp [ih]) fun w hw => ?_
    obtain ⟨ψ, hψ, hv⟩ := propVal_dsjF.1 (hw (dsjF (e ∘ Nat.succ) Γ) (by simp))
    exact ⟨_, Finset.mem_image_of_mem _ hψ, by rw [tr2_shift]; exact hv⟩
  | @cut Γ φ _ _ ih1 ih2 =>
    intro e
    refine hprov_dsjF (as := [dsjF e (insert φ Γ), dsjF e (insert (∼φ) Γ)])
      (by simp [ih1 e, ih2 e]) fun w hw => ?_
    have h1 := propVal_dsjF.1 (hw (dsjF e (insert φ Γ)) (by simp))
    have h2 := propVal_dsjF.1 (hw (dsjF e (insert (∼φ) Γ)) (by simp))
    simp only [Finset.mem_insert, exists_eq_or_imp] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [tr2_neg, propVal_tr2_snd, h1] at h2
        simp at h2
      · exact h2
    · exact h1

/-- **Every theorem of `SThy` has a derivable translation.** -/
theorem hprov_of_sThy {σ : Sentence ℒₒᵣ} (h : SThy ⊢ σ) : HProv (tr2 Empty.elim σ).1 := by
  obtain ⟨d⟩ := (provable_iff_derivable2 (T := SThy)).1 h
  refine hprov_of_tautCons (as := [_]) (ordinary_tr2 _ σ).1 (by simpa using sim d id)
    fun w hw => ?_
  obtain ⟨ψ, hψ, hv⟩ := propVal_dsjF.1 (hw (dsjF id {(σ : Proposition ℒₒᵣ)}) (by simp))
  rw [Finset.mem_singleton] at hψ
  subst hψ
  rwa [tr2_emb] at hv

end CDEBot.Arith
