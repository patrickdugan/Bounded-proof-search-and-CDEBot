import CDEBot.Statements

/-!
# Truth in ℕ under the syntax operations (M10)

The substitutions of `definitions.py` (`shift`, `subst` in its three modes, `many`, `general`,
`instance`) are instances of the simultaneous replacement `Formula.bind`. This file computes the
truth value of each in the standard model: one lemma for `bind` under a family of related
assignments (`holds_bind`), then each operation as a change of assignment. It also gives the
coincidence lemmas (truth depends only on the variables that occur), the classical lowering, and
the values of the Horner numerals and of the names `Q(s)`.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Interpreter

/-! ## Assignments -/

@[simp] theorem cons_zero (n : ℕ) (ρ : ℕ → ℕ) : Env.cons n ρ 0 = n := rfl

@[simp] theorem cons_succ (n : ℕ) (ρ : ℕ → ℕ) (i : ℕ) : Env.cons n ρ (i + 1) = ρ i := by
  simp [Env.cons]

theorem cons_pos (n : ℕ) (ρ : ℕ → ℕ) {i : ℕ} (h : 0 < i) : Env.cons n ρ i = ρ (i - 1) := by
  simp [Env.cons, show i ≠ 0 by omega]

/-! ## Values under term replacement -/

theorem value_bind (ρ : ℕ → ℕ) (σ π : ℕ → Term) (hπ : ∀ j, (π j).value ρ = 0) (t : Term) :
    (t.bind σ π).value ρ = t.value fun i => (σ i).value ρ := by
  induction t <;> simp_all [Term.bind, Term.value]

theorem value_shift (ρ : ℕ → ℕ) (b dep : ℕ) (t : Term) :
    (t.shift b dep).value ρ = t.value fun i => if dep ≤ i then ρ (i + b) else ρ i := by
  rw [Term.shift, value_bind _ _ _ (fun _ => rfl)]
  congr 1
  funext i
  split <;> rfl

theorem value_shift_one (ρ : ℕ → ℕ) (k : ℕ) (t : Term) :
    (t.shift 1 0).value (Env.cons k ρ) = t.value ρ := by
  rw [value_shift]
  congr 1

theorem value_shift_zero (ρ : ℕ → ℕ) (n : ℕ) (t : Term) :
    (t.shift n 0).value ρ = t.value fun i => ρ (i + n) := by
  rw [value_shift]
  simp

/-! ## Truth under formula replacement -/

/-- **Truth under `bind`.** If the replacement of each variable at depth `n` evaluates under `ρ`
to `ρ'`, for a family of related pairs closed under adding a binder, then the replaced formula
holds at `ρ` exactly when the original holds at `ρ'`. -/
theorem holds_bind (σ πt : ℕ → ℕ → Term) (πf : ℕ → ℕ → Formula)
    (hπt : ∀ n j ρ, (πt n j).value ρ = 0) (hπf : ∀ n j ρ, ¬ (πf n j).Holds ρ)
    (Rel : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (hσ : ∀ n ρ ρ', Rel n ρ ρ' → ∀ i, (σ n i).value ρ = ρ' i)
    (hcons : ∀ n ρ ρ' k, Rel n ρ ρ' → Rel (n + 1) (Env.cons k ρ) (Env.cons k ρ')) :
    ∀ (f : Formula) (n : ℕ) (ρ ρ' : ℕ → ℕ), Rel n ρ ρ' →
      ((f.bind σ πt πf n).Holds ρ ↔ f.Holds ρ') := by
  have hv : ∀ n ρ ρ', Rel n ρ ρ' → ∀ t : Term, (t.bind (σ n) (πt n)).value ρ = t.value ρ' := by
    intro n ρ ρ' h t
    rw [value_bind _ _ _ (fun j => hπt n j ρ)]
    congr 1
    funext i
    exact hσ n ρ ρ' h i
  intro f
  induction f with
  | eq a b => intro n ρ ρ' h; simp only [Formula.bind, Formula.Holds, hv n ρ ρ' h]
  | lt a b => intro n ρ ρ' h; simp only [Formula.bind, Formula.Holds, hv n ρ ρ' h]
  | falsum => intro n ρ ρ' h; simp only [Formula.bind, Formula.Holds]
  | imp p q ihp ihq =>
    intro n ρ ρ' h; simp only [Formula.bind, Formula.Holds, ihp n ρ ρ' h, ihq n ρ ρ' h]
  | and p q ihp ihq =>
    intro n ρ ρ' h; simp only [Formula.bind, Formula.Holds, ihp n ρ ρ' h, ihq n ρ ρ' h]
  | or p q ihp ihq =>
    intro n ρ ρ' h; simp only [Formula.bind, Formula.Holds, ihp n ρ ρ' h, ihq n ρ ρ' h]
  | all p ih =>
    intro n ρ ρ' h
    simp only [Formula.bind, Formula.Holds]
    exact forall_congr' fun k => ih (n + 1) _ _ (hcons n ρ ρ' k h)
  | ex p ih =>
    intro n ρ ρ' h
    simp only [Formula.bind, Formula.Holds]
    exact exists_congr fun k => ih (n + 1) _ _ (hcons n ρ ρ' k h)
  | param j => intro n ρ ρ' _; simp only [Formula.bind, Formula.Holds, iff_false]; exact hπf n j ρ

theorem holds_shift (ρ : ℕ → ℕ) (b dep : ℕ) (f : Formula) :
    (f.shift b dep).Holds ρ ↔ f.Holds fun i => if dep ≤ i then ρ (i + b) else ρ i := by
  unfold Formula.shift
  refine holds_bind _ _ _ ?_ ?_
    (fun n ρ ρ' => ρ' = fun i => if n ≤ i then ρ (i + b) else ρ i) ?_ ?_ f dep ρ _ rfl
  · intros; rfl
  · intro _ _ _ h; exact h
  · rintro n ρ _ rfl i
    split <;> simp [Term.value, *]
  · rintro n ρ _ k rfl
    funext i
    rcases i with _ | i
    · simp
    · simp only [cons_succ, Nat.add_le_add_iff_right]
      split
      · rw [show i + 1 + b = i + b + 1 by omega, cons_succ]
      · rfl

theorem holds_shift_one (ρ : ℕ → ℕ) (k : ℕ) (f : Formula) :
    (f.shift 1 0).Holds (Env.cons k ρ) ↔ f.Holds ρ := by
  rw [holds_shift]
  simp

theorem cons_add_succ (k : ℕ) (ρ : ℕ → ℕ) (j n : ℕ) : Env.cons k ρ (j + (n + 1)) = ρ (j + n) := by
  rw [show j + (n + 1) = j + n + 1 by omega, cons_succ]

/-- Mode `0` of `subst`: replace the free variable `v` by `t`. -/
theorem holds_subst0 (ρ : ℕ → ℕ) (v : ℕ) (t : Term) (f : Formula) :
    (f.subst v t 0).Holds ρ ↔ f.Holds (Function.update ρ v (t.value ρ)) := by
  unfold Formula.subst
  refine holds_bind _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i =
      if i < n then ρ i else if i = n + v then t.value (fun j => ρ (j + n)) else ρ i)
    ?_ ?_ f 0 ρ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.substVar]
    by_cases h1 : i < n
    · simp [h1, Term.value]
    · by_cases h2 : i = n + v
      · simp [h2, value_shift_zero]
      · simp [h1, h2, Term.value]
  · intro n ρ ρ' k h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      split_ifs <;> first | omega | simp only [cons_add_succ, Nat.add_zero]
  · intro i
    by_cases h : i = v
    · subst h; simp
    · simp [h]

/-- `instance`: instantiate the outermost free slot by `t` and close it. -/
theorem holds_instantiate (ρ : ℕ → ℕ) (t : Term) (f : Formula) :
    (f.instantiate t).Holds ρ ↔ f.Holds (Env.cons (t.value ρ) ρ) := by
  unfold Formula.instantiate Formula.subst
  refine holds_bind _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i =
      if i < n then ρ i else if i = n then t.value (fun j => ρ (j + n)) else ρ (i - 1))
    ?_ ?_ f 0 ρ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.substVar]
    by_cases h1 : i < n
    · simp [h1, Term.value]
    · by_cases h2 : i = n
      · simp [h2, value_shift_zero]
      · simp [h1, h2, Term.value, show n < i by omega]
  · intro n ρ ρ' k h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      split_ifs <;> first | omega | simp only [cons_add_succ, Nat.add_zero] |
        (rw [Nat.add_sub_cancel, cons_pos k ρ (by omega)])
  · intro i
    rcases i with _ | i
    · simp
    · simp

/-- `general`: generalize the free variable `v` into a new outer binder. -/
theorem holds_general (ρ : ℕ → ℕ) (v : ℕ) (f : Formula) :
    (f.general v).Holds ρ ↔ ∀ k, f.Holds (Function.update ρ v k) := by
  simp only [Formula.general, Formula.Holds]
  refine forall_congr' fun k => ?_
  unfold Formula.subst
  refine holds_bind _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i = if i < n then ρ i else if i = n + v then ρ n else ρ (i + 1))
    ?_ ?_ f 0 _ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.substVar]
    by_cases h1 : i < n
    · simp [h1, Term.value]
    · by_cases h2 : i = n + v
      · simp [h2, Term.value]
      · simp [h1, h2, Term.value]
  · intro n ρ ρ' k h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      split_ifs <;> first | omega | simp
  · intro i
    by_cases h : i = v
    · subst h; simp
    · simp [h]

/-- `many`: substitute `args` for the free slots `0, 1, …`. -/
theorem holds_many (ρ : ℕ → ℕ) (args : List Term) (f : Formula) :
    (f.many args).Holds ρ ↔ f.Holds fun i =>
      if i < args.length then (args.getD i .zero).value ρ else ρ (i - args.length) := by
  unfold Formula.many
  refine holds_bind _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i = if i < n then ρ i
      else if i - n < args.length then (args.getD (i - n) .zero).value (fun j => ρ (j + n))
      else ρ (i - args.length))
    ?_ ?_ f 0 ρ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.manyVar]
    by_cases h1 : i < n
    · simp [h1, Term.value]
    · by_cases h2 : i - n < args.length
      · simp only [h1, ↓reduceIte, h2, List.getElem?_eq_getElem h2, value_shift_zero,
          List.getD_eq_getElem?_getD, Option.getD_some]
      · simp [h1, h2, Term.value]
  · intro n ρ ρ' k h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      split_ifs <;> first | omega |
        (simp only [show i + 1 - (n + 1) = i - n by omega, cons_add_succ, Nat.add_zero]) |
        (rw [cons_pos k ρ (by omega)]; congr 1; omega)
  · intro i
    simp

/-! ## Coincidence -/

theorem value_congr : ∀ (t : Term) (n : ℕ) (ρ ρ' : ℕ → ℕ), (∀ i < n, ρ i = ρ' i) →
    (∀ i, t.anyVar (· == n + i) = true → ρ (n + i) = ρ' (n + i)) → t.value ρ = t.value ρ' := by
  intro t n ρ ρ' h1 h2
  induction t with
  | var q =>
    simp only [Term.value]
    by_cases hq : q < n
    · exact h1 q hq
    · have := h2 (q - n) (by simp [Term.anyVar]; omega)
      rwa [show n + (q - n) = q by omega] at this
  | param j => rfl
  | zero => rfl
  | succ a ih =>
    simp only [Term.value]; rw [ih (fun i hi => h2 i (by simpa [Term.anyVar] using hi))]
  | add a b iha ihb =>
    simp only [Term.value]
    rw [iha (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihb (fun i hi => h2 i (by simp [Term.anyVar, hi]))]
  | mul a b iha ihb =>
    simp only [Term.value]
    rw [iha (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihb (fun i hi => h2 i (by simp [Term.anyVar, hi]))]
  | cat a b iha ihb =>
    simp only [Term.value]
    rw [iha (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihb (fun i hi => h2 i (by simp [Term.anyVar, hi]))]
  | quot a b iha ihb =>
    simp only [Term.value]
    rw [iha (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihb (fun i hi => h2 i (by simp [Term.anyVar, hi]))]
  | inst a b iha ihb =>
    simp only [Term.value]
    rw [iha (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihb (fun i hi => h2 i (by simp [Term.anyVar, hi]))]
  | dec a ih => simp only [Term.value]; rw [ih (fun i hi => h2 i (by simpa [Term.anyVar] using hi))]
  | len a ih => simp only [Term.value]; rw [ih (fun i hi => h2 i (by simpa [Term.anyVar] using hi))]
  | d a ih => simp only [Term.value]; rw [ih (fun i hi => h2 i (by simpa [Term.anyVar] using hi))]
  | beta a ih =>
    simp only [Term.value]; rw [ih (fun i hi => h2 i (by simpa [Term.anyVar] using hi))]
  | good a b c e iha ihb ihc ihe =>
    simp only [Term.value]
    rw [iha (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihb (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihc (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihe (fun i hi => h2 i (by simp [Term.anyVar, hi]))]

/-- **Coincidence.** Truth depends only on the bound variables and the free variables that
occur. -/
theorem holds_congr : ∀ (f : Formula) (n : ℕ) (ρ ρ' : ℕ → ℕ), (∀ i < n, ρ i = ρ' i) →
    (∀ i, f.anyVar (fun d q => q == d + i) n = true → ρ (n + i) = ρ' (n + i)) →
      (f.Holds ρ ↔ f.Holds ρ') := by
  intro f
  induction f with
  | eq a b =>
    intro n ρ ρ' h1 h2
    simp only [Formula.Holds]
    rw [value_congr a n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi])),
      value_congr b n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi]))]
  | lt a b =>
    intro n ρ ρ' h1 h2
    simp only [Formula.Holds]
    rw [value_congr a n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi])),
      value_congr b n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi]))]
  | falsum => intros; rfl
  | param j => intros; rfl
  | imp p q ihp ihq =>
    intro n ρ ρ' h1 h2
    simp only [Formula.Holds]
    rw [ihp n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi])),
      ihq n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi]))]
  | and p q ihp ihq =>
    intro n ρ ρ' h1 h2
    simp only [Formula.Holds]
    rw [ihp n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi])),
      ihq n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi]))]
  | or p q ihp ihq =>
    intro n ρ ρ' h1 h2
    simp only [Formula.Holds]
    rw [ihp n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi])),
      ihq n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi]))]
  | all p ih =>
    intro n ρ ρ' h1 h2
    simp only [Formula.Holds]
    refine forall_congr' fun k => ih (n + 1) _ _ ?_ ?_
    · intro i hi
      rcases i with _ | i
      · rfl
      · simpa using h1 i (by omega)
    · intro i hi
      rw [show n + 1 + i = n + i + 1 by omega, cons_succ, cons_succ]
      exact h2 i (by simpa [Formula.anyVar] using hi)
  | ex p ih =>
    intro n ρ ρ' h1 h2
    simp only [Formula.Holds]
    refine exists_congr fun k => ih (n + 1) _ _ ?_ ?_
    · intro i hi
      rcases i with _ | i
      · rfl
      · simpa using h1 i (by omega)
    · intro i hi
      rw [show n + 1 + i = n + i + 1 by omega, cons_succ, cons_succ]
      exact h2 i (by simpa [Formula.anyVar] using hi)

theorem lt_scope_of_anyVar_term (j : ℕ) :
    ∀ t : Term, t.anyVar (· == j) = true → j < t.scope := by
  intro t h
  induction t with
  | var i => simp [Term.anyVar, Term.scope] at h ⊢; omega
  | zero | param _ => simp [Term.anyVar] at h
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih =>
    simp only [Term.anyVar, Term.scope] at h ⊢; exact ih h
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    simp only [Term.anyVar, Term.scope, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | good a b c e iha ihb ihc ihe =>
    simp only [Term.anyVar, Term.scope, Bool.or_eq_true] at h ⊢
    rcases h with ((h | h) | h) | h
    · have := iha h; omega
    · have := ihb h; omega
    · have := ihc h; omega
    · have := ihe h; omega

theorem lt_scope_of_anyVar : ∀ (f : Formula) (n i : ℕ),
    f.anyVar (fun d q => q == d + i) n = true → n + i < f.scope := by
  intro f
  induction f with
  | eq a b =>
    intro n i h
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.scope]
    rcases h with h | h
    · have := lt_scope_of_anyVar_term _ a h; omega
    · have := lt_scope_of_anyVar_term _ b h; omega
  | lt a b =>
    intro n i h
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.scope]
    rcases h with h | h
    · have := lt_scope_of_anyVar_term _ a h; omega
    · have := lt_scope_of_anyVar_term _ b h; omega
  | falsum => intro n i h; simp [Formula.anyVar] at h
  | param j => intro n i h; simp [Formula.anyVar] at h
  | imp p q ihp ihq =>
    intro n i h
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.scope]
    rcases h with h | h
    · have := ihp n i h; omega
    · have := ihq n i h; omega
  | and p q ihp ihq =>
    intro n i h
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.scope]
    rcases h with h | h
    · have := ihp n i h; omega
    · have := ihq n i h; omega
  | or p q ihp ihq =>
    intro n i h
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.scope]
    rcases h with h | h
    · have := ihp n i h; omega
    · have := ihq n i h; omega
  | all p ih =>
    intro n i h
    have := ih (n + 1) i h
    simp only [Formula.scope]
    omega
  | ex p ih =>
    intro n i h
    have := ih (n + 1) i h
    simp only [Formula.scope]
    omega

/-- Truth depends only on the free slots below the scope. -/
theorem holds_congr_scope (f : Formula) (ρ ρ' : ℕ → ℕ) (h : ∀ i < f.scope, ρ i = ρ' i) :
    f.Holds ρ ↔ f.Holds ρ' :=
  holds_congr f 0 ρ ρ' (fun _ h => absurd h (Nat.not_lt_zero _))
    fun i hi => by simpa using h i (by simpa using lt_scope_of_anyVar f 0 i hi)

/-- A sentence is true at every assignment as soon as it is true. -/
theorem holds_of_scope_zero {f : Formula} (h : f.scope = 0) (ρ ρ' : ℕ → ℕ) :
    f.Holds ρ ↔ f.Holds ρ' :=
  holds_congr_scope f ρ ρ' fun i hi => absurd hi (by omega)

/-- Truth of `f.many args` for at most `args.length` free slots: the slots read the values of
the arguments. -/
theorem holds_many_env (ρ : ℕ → ℕ) (args : List Term) (f : Formula)
    (hf : f.scope ≤ args.length) :
    (f.many args).Holds ρ ↔ f.Holds (env (args.map fun t => t.value ρ)) := by
  rw [holds_many]
  refine holds_congr_scope f _ _ fun i hi => ?_
  have hi' : i < args.length := by omega
  simp [hi', env, List.getD_eq_getElem?_getD]

/-! ## Values of numerals, names and the lowering -/

theorem value_of_evalWord (ρ : ℕ → ℕ) : ∀ {t : Term} {n : ℕ}, t.evalWord = some n → t.value ρ = n
  | .zero, n, h => by simp [Term.evalWord] at h; simp [Term.value, h]
  | .succ t, n, h => by
    simp only [Term.evalWord, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [Term.value, value_of_evalWord ρ ha]
  | .add t u, n, h => by
    simp only [Term.evalWord, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [Term.value, value_of_evalWord ρ ha, value_of_evalWord ρ hb]
  | .mul t u, n, h => by
    simp only [Term.evalWord, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [Term.value, value_of_evalWord ρ ha, value_of_evalWord ρ hb]
  | .quot t u, n, h => by
    simp only [Term.evalWord, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [Term.value, value_of_evalWord ρ ha, value_of_evalWord ρ hb]
  | .cat t u, n, h => by
    simp only [Term.evalWord, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Term.value, value_of_evalWord ρ ha, value_of_evalWord ρ hb, catCode]
    rcases decodeWord a with _ | v <;> rcases decodeWord b with _ | w <;> rfl
  | .dec t, n, h => by
    simp only [Term.evalWord, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [Term.value, value_of_evalWord ρ ha]
  | .len t, n, h => by
    simp only [Term.evalWord, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [Term.value, value_of_evalWord ρ ha]
  | .var _, _, h | .d _, _, h | .inst _ _, _, h | .beta _, _, h | .good _ _ _ _, _, h
  | .param _, _, h => by simp [Term.evalWord] at h

@[simp] theorem value_num (ρ : ℕ → ℕ) (n : ℕ) : (Term.num n).value ρ = n :=
  value_of_evalWord ρ (Term.evalWord_num n)

@[simp] theorem value_name (ρ : ℕ → ℕ) (s : Bytes) : (name s).value ρ = wordnum s :=
  value_of_evalWord ρ (evalWord_name s)

theorem value_of_numer (ρ : ℕ → ℕ) : ∀ {t : Term} {n : ℕ}, t.numer = some n → t.value ρ = n
  | .zero, n, h => by simp [Term.numer] at h; simp [Term.value, h]
  | .add (.mul m inner) digit, n, h => by
    simp only [Term.numer] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, hd, -⟩ := hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      have := value_of_numer ρ ha
      rcases hd with rfl | rfl <;> simp [Term.value, Term.two, this]
    · simp at h
  | .var _, _, h | .succ _, _, h | .mul _ _, _, h | .cat _ _, _, h | .dec _, _, h
  | .len _, _, h | .quot _ _, _, h | .d _, _, h | .inst _ _, _, h | .beta _, _, h
  | .good _ _ _ _, _, h | .param _, _, h => by simp [Term.numer] at h
  | .add .zero _, _, h | .add (.var _) _, _, h | .add (.succ _) _, _, h
  | .add (.add _ _) _, _, h | .add (.cat _ _) _, _, h | .add (.dec _) _, _, h
  | .add (.len _) _, _, h | .add (.quot _ _) _, _, h | .add (.d _) _, _, h
  | .add (.inst _ _) _, _, h | .add (.beta _) _, _, h | .add (.good _ _ _ _) _, _, h
  | .add (.param _) _, _, h => by simp [Term.numer] at h

/-- The classical lowering preserves truth. -/
theorem holds_lower : ∀ (f : Formula) (ρ : ℕ → ℕ), (Formula.lower f).Holds ρ ↔ f.Holds ρ := by
  intro f
  induction f with
  | eq a b => intro ρ; rfl
  | falsum => intro ρ; rfl
  | param j => intro ρ; rfl
  | lt a b =>
    intro ρ
    simp only [Formula.lower, Formula.neg, Formula.Holds, Term.value, value_shift_one,
      cons_zero, imp_false, not_forall, not_not]
    constructor
    · rintro ⟨k, hk⟩; omega
    · intro h; exact ⟨b.value ρ - a.value ρ - 1, by omega⟩
  | imp p q ihp ihq => intro ρ; simp only [Formula.lower, Formula.Holds, ihp, ihq]
  | and p q ihp ihq =>
    intro ρ
    simp only [Formula.lower, Formula.lconj, Formula.neg, Formula.Holds, ihp, ihq]
    tauto
  | or p q ihp ihq =>
    intro ρ
    simp only [Formula.lower, Formula.neg, Formula.Holds, ihp, ihq]
    tauto
  | all p ih => intro ρ; simp only [Formula.lower, Formula.Holds, ih]
  | ex p ih =>
    intro ρ
    simp only [Formula.lower, Formula.neg, Formula.Holds, ih, imp_false, not_forall, not_not]

end CDEBot.Abstract
