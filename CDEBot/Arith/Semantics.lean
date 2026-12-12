import CDEBot.Arith.Syntax

/-!
# Surface formulas in an arbitrary model (M17b)

The ℕ semantics of `Statements` (`Term.value`, `Formula.Holds`) fixes the intended reading of the
eight ground symbols. To reason about provability in PA by completeness, this file reads surface
formulas in an arbitrary `ORingStructure` `M`, with the ground symbols interpreted by any
operations `o : Ops M`:

* `tval o ρ t` and `sat o ρ F`: values and truth at an assignment `ρ : ℕ → M`;
* truth under `bind` (`sat_bind`) and its instances `shift`, `instantiate`, `many`, and the
  coincidence lemmas, as `Abstract/Semantics.lean` proves them in ℕ;
* in a model of `PA⁻`: Horner numerals denote the casts of their values (`tval_num`) and the
  lowering preserves truth (`sat_lower`);
* `sat_toSemiformula`: on an ordinary formula, truth agrees with Foundation's evaluation of
  `Claims.toSemiformula`;
* `sat_of_paThm`, `paThm_of_sat`: by soundness and completeness, `PA` proves an ordinary surface
  sentence exactly when it holds in every model of `PA`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Interpretations of the eight ground symbols `cat, dec, len, quot, d, inst, β, good`. -/
structure Ops (M : Type*) where
  cat : M → M → M
  dec : M → M
  len : M → M
  quot : M → M → M
  d : M → M
  inst : M → M → M
  beta : M → M
  good : M → M → M → M → M

/-- All ground symbols read as zero; ordinary formulas do not mention them. -/
def Ops.zero (M : Type*) [Zero M] : Ops M :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ => 0, fun _ => 0,
    fun _ _ _ _ => 0⟩

section Basic

section Assignments

variable {M : Type*}

/-- An assignment extended by a value for a new innermost binder. -/
def cons (x : M) (ρ : ℕ → M) : ℕ → M
  | 0 => x
  | i + 1 => ρ i

@[simp] theorem cons_zero (x : M) (ρ : ℕ → M) : cons x ρ 0 = x := rfl

@[simp] theorem cons_succ (x : M) (ρ : ℕ → M) (i : ℕ) : cons x ρ (i + 1) = ρ i := rfl

theorem cons_pos (x : M) (ρ : ℕ → M) {i : ℕ} (h : 0 < i) : cons x ρ i = ρ (i - 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h
  simp

theorem cons_add_succ (x : M) (ρ : ℕ → M) (j n : ℕ) : cons x ρ (j + (n + 1)) = ρ (j + n) := by
  rw [show j + (n + 1) = j + n + 1 by omega, cons_succ]

/-- The assignment reading a list of values in slots `0, 1, …`, then zero. -/
def envM [Zero M] (l : List M) : ℕ → M := fun i => l.getD i 0

end Assignments

variable {M : Type*} [ORingStructure M]

/-- The value of a term; a template argument has value `0`. -/
def tval (o : Ops M) (ρ : ℕ → M) : Term → M
  | .var i => ρ i
  | .zero => 0
  | .succ t => tval o ρ t + 1
  | .add t u => tval o ρ t + tval o ρ u
  | .mul t u => tval o ρ t * tval o ρ u
  | .cat t u => o.cat (tval o ρ t) (tval o ρ u)
  | .dec t => o.dec (tval o ρ t)
  | .len t => o.len (tval o ρ t)
  | .quot t u => o.quot (tval o ρ t) (tval o ρ u)
  | .d t => o.d (tval o ρ t)
  | .inst t u => o.inst (tval o ρ t) (tval o ρ u)
  | .beta t => o.beta (tval o ρ t)
  | .good t u v w => o.good (tval o ρ t) (tval o ρ u) (tval o ρ v) (tval o ρ w)
  | .param _ => 0

/-- Truth at an assignment. A template argument is false. -/
def sat (o : Ops M) : (ℕ → M) → Formula → Prop
  | ρ, .eq a b => tval o ρ a = tval o ρ b
  | ρ, .lt a b => tval o ρ a < tval o ρ b
  | _, .falsum => False
  | ρ, .imp p q => sat o ρ p → sat o ρ q
  | ρ, .and p q => sat o ρ p ∧ sat o ρ q
  | ρ, .or p q => sat o ρ p ∨ sat o ρ q
  | ρ, .all p => ∀ x, sat o (cons x ρ) p
  | ρ, .ex p => ∃ x, sat o (cons x ρ) p
  | _, .param _ => False

variable (o : Ops M)

/-! ### Values and truth under replacement -/

theorem tval_bind (ρ : ℕ → M) (σ π : ℕ → Term) (hπ : ∀ j, tval o ρ (π j) = 0) (t : Term) :
    tval o ρ (t.bind σ π) = tval o (fun i => tval o ρ (σ i)) t := by
  induction t <;> simp_all [Term.bind, tval]

theorem tval_shift (ρ : ℕ → M) (b dep : ℕ) (t : Term) :
    tval o ρ (t.shift b dep) = tval o (fun i => if dep ≤ i then ρ (i + b) else ρ i) t := by
  rw [Term.shift, tval_bind _ _ _ _ (fun _ => rfl)]
  congr 1
  funext i
  split <;> rfl

theorem tval_shift_one (ρ : ℕ → M) (x : M) (t : Term) :
    tval o (cons x ρ) (t.shift 1 0) = tval o ρ t := by
  rw [tval_shift]
  congr 1

theorem tval_shift_zero (ρ : ℕ → M) (n : ℕ) (t : Term) :
    tval o ρ (t.shift n 0) = tval o (fun i => ρ (i + n)) t := by
  rw [tval_shift]
  simp

/-- **Truth under `bind`**, for a family of related pairs of assignments closed under adding a
binder. -/
theorem sat_bind (σ πt : ℕ → ℕ → Term) (πf : ℕ → ℕ → Formula)
    (hπt : ∀ n j ρ, tval o ρ (πt n j) = 0) (hπf : ∀ n j ρ, ¬ sat o ρ (πf n j))
    (Rel : ℕ → (ℕ → M) → (ℕ → M) → Prop)
    (hσ : ∀ n ρ ρ', Rel n ρ ρ' → ∀ i, tval o ρ (σ n i) = ρ' i)
    (hcons : ∀ n ρ ρ' x, Rel n ρ ρ' → Rel (n + 1) (cons x ρ) (cons x ρ')) :
    ∀ (f : Formula) (n : ℕ) (ρ ρ' : ℕ → M), Rel n ρ ρ' →
      (sat o ρ (f.bind σ πt πf n) ↔ sat o ρ' f) := by
  have hv : ∀ n ρ ρ', Rel n ρ ρ' → ∀ t : Term, tval o ρ (t.bind (σ n) (πt n)) = tval o ρ' t := by
    intro n ρ ρ' h t
    rw [tval_bind _ _ _ _ (fun j => hπt n j ρ)]
    congr 1
    funext i
    exact hσ n ρ ρ' h i
  intro f
  induction f with
  | eq a b => intro n ρ ρ' h; simp only [Formula.bind, sat, hv n ρ ρ' h]
  | lt a b => intro n ρ ρ' h; simp only [Formula.bind, sat, hv n ρ ρ' h]
  | falsum => intro n ρ ρ' h; simp only [Formula.bind, sat]
  | imp p q ihp ihq => intro n ρ ρ' h; simp only [Formula.bind, sat, ihp n ρ ρ' h, ihq n ρ ρ' h]
  | and p q ihp ihq => intro n ρ ρ' h; simp only [Formula.bind, sat, ihp n ρ ρ' h, ihq n ρ ρ' h]
  | or p q ihp ihq => intro n ρ ρ' h; simp only [Formula.bind, sat, ihp n ρ ρ' h, ihq n ρ ρ' h]
  | all p ih =>
    intro n ρ ρ' h
    simp only [Formula.bind, sat]
    exact forall_congr' fun x => ih (n + 1) _ _ (hcons n ρ ρ' x h)
  | ex p ih =>
    intro n ρ ρ' h
    simp only [Formula.bind, sat]
    exact exists_congr fun x => ih (n + 1) _ _ (hcons n ρ ρ' x h)
  | param j => intro n ρ ρ' _; simp only [Formula.bind, sat, iff_false]; exact hπf n j ρ

theorem sat_shift (ρ : ℕ → M) (b dep : ℕ) (f : Formula) :
    sat o ρ (f.shift b dep) ↔ sat o (fun i => if dep ≤ i then ρ (i + b) else ρ i) f := by
  unfold Formula.shift
  refine sat_bind o _ _ _ ?_ ?_
    (fun n ρ ρ' => ρ' = fun i => if n ≤ i then ρ (i + b) else ρ i) ?_ ?_ f dep ρ _ rfl
  · intros; rfl
  · intro _ _ _ h; exact h
  · rintro n ρ _ rfl i
    split <;> simp [tval, *]
  · rintro n ρ _ x rfl
    funext i
    rcases i with _ | i
    · simp
    · simp only [cons_succ, Nat.add_le_add_iff_right]
      split
      · rw [show i + 1 + b = i + b + 1 by omega, cons_succ]
      · rfl

theorem sat_shift_one (ρ : ℕ → M) (x : M) (f : Formula) :
    sat o (cons x ρ) (f.shift 1 0) ↔ sat o ρ f := by
  rw [sat_shift]
  simp

/-- `instance`: instantiate the outermost free slot by `t` and close it. -/
theorem sat_instantiate (ρ : ℕ → M) (t : Term) (f : Formula) :
    sat o ρ (f.instantiate t) ↔ sat o (cons (tval o ρ t) ρ) f := by
  unfold Formula.instantiate Formula.subst
  refine sat_bind o _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i =
      if i < n then ρ i else if i = n then tval o (fun j => ρ (j + n)) t else ρ (i - 1))
    ?_ ?_ f 0 ρ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.substVar]
    by_cases h1 : i < n
    · simp [h1, tval]
    · by_cases h2 : i = n
      · simp [h2, tval_shift_zero]
      · simp [h1, h2, tval, show n < i by omega]
  · intro n ρ ρ' x h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      split_ifs <;> first | omega | simp only [cons_add_succ, Nat.add_zero] |
        (rw [Nat.add_sub_cancel, cons_pos x ρ (by omega)])
  · intro i
    rcases i with _ | i
    · simp
    · simp

/-- `many`: substitute `args` for the free slots `0, 1, …`. -/
theorem sat_many (ρ : ℕ → M) (args : List Term) (f : Formula) :
    sat o ρ (f.many args) ↔ sat o (fun i =>
      if i < args.length then tval o ρ (args.getD i .zero) else ρ (i - args.length)) f := by
  unfold Formula.many
  refine sat_bind o _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i = if i < n then ρ i
      else if i - n < args.length then tval o (fun j => ρ (j + n)) (args.getD (i - n) .zero)
      else ρ (i - args.length))
    ?_ ?_ f 0 ρ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.manyVar]
    by_cases h1 : i < n
    · simp [h1, tval]
    · by_cases h2 : i - n < args.length
      · simp only [h1, ↓reduceIte, h2, List.getElem?_eq_getElem h2, tval_shift_zero,
          List.getD_eq_getElem?_getD, Option.getD_some]
      · simp [h1, h2, tval]
  · intro n ρ ρ' x h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      split_ifs <;> first | omega |
        (simp only [show i + 1 - (n + 1) = i - n by omega, cons_add_succ, Nat.add_zero]) |
        (rw [cons_pos x ρ (by omega)]; congr 1; omega)
  · intro i
    simp

/-! ### Coincidence -/

theorem tval_congr : ∀ (t : Term) (ρ ρ' : ℕ → M), (∀ i < t.scope, ρ i = ρ' i) →
    tval o ρ t = tval o ρ' t := by
  intro t ρ ρ' h
  induction t with
  | var q => exact h q (by simp [Term.scope])
  | zero | param _ => rfl
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih =>
    simp only [tval]; rw [ih (fun i hi => h i (by simpa [Term.scope] using hi))]
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    simp only [tval]
    rw [iha (fun i hi => h i (by simp [Term.scope]; omega)),
      ihb (fun i hi => h i (by simp [Term.scope]; omega))]
  | good a b c e iha ihb ihc ihe =>
    simp only [tval]
    rw [iha (fun i hi => h i (by simp [Term.scope]; omega)),
      ihb (fun i hi => h i (by simp [Term.scope]; omega)),
      ihc (fun i hi => h i (by simp [Term.scope]; omega)),
      ihe (fun i hi => h i (by simp [Term.scope]; omega))]

/-- **Coincidence.** Truth depends only on the free slots below the scope. -/
theorem sat_congr : ∀ (f : Formula) (ρ ρ' : ℕ → M), (∀ i < f.scope, ρ i = ρ' i) →
    (sat o ρ f ↔ sat o ρ' f) := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro ρ ρ' h
    simp only [sat]
    rw [tval_congr o a ρ ρ' (fun i hi => h i (by simp [Formula.scope]; omega)),
      tval_congr o b ρ ρ' (fun i hi => h i (by simp [Formula.scope]; omega))]
  | falsum | param _ => intros; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro ρ ρ' h
    simp only [sat]
    rw [ihp ρ ρ' (fun i hi => h i (by simp [Formula.scope]; omega)),
      ihq ρ ρ' (fun i hi => h i (by simp [Formula.scope]; omega))]
  | all p ih | ex p ih =>
    intro ρ ρ' h
    simp only [sat]
    first
      | refine forall_congr' fun x => ih _ _ fun i hi => ?_
      | refine exists_congr fun x => ih _ _ fun i hi => ?_
    rcases i with _ | i
    · rfl
    · exact h i (by simp only [Formula.scope]; omega)

theorem sat_of_scope_zero {f : Formula} (h : f.scope = 0) (ρ ρ' : ℕ → M) :
    sat o ρ f ↔ sat o ρ' f :=
  sat_congr o f ρ ρ' fun i hi => absurd hi (by omega)

theorem tval_of_scope_zero {t : Term} (h : t.scope = 0) (ρ ρ' : ℕ → M) :
    tval o ρ t = tval o ρ' t :=
  tval_congr o t ρ ρ' fun i hi => absurd hi (by omega)

/-- Truth of `f.many args` for at most `args.length` free slots. -/
theorem sat_many_env (ρ : ℕ → M) (args : List Term) (f : Formula)
    (hf : f.scope ≤ args.length) :
    sat o ρ (f.many args) ↔ sat o (envM (args.map (tval o ρ))) f := by
  rw [sat_many]
  refine sat_congr o f _ _ fun i hi => ?_
  have hi' : i < args.length := by omega
  simp [hi', envM, List.getD_eq_getElem?_getD]

/-- `n` existential binders: the assignments agreeing with `ρ` above the first `L` slots. -/
theorem sat_existn (ρ : ℕ → M) (L : ℕ) (f : Formula) :
    sat o ρ (Formula.existn L f) ↔ ∃ σ : ℕ → M, (∀ j, σ (j + L) = ρ j) ∧ sat o σ f := by
  induction L generalizing f with
  | zero => exact ⟨fun h => ⟨ρ, fun _ => rfl, h⟩, fun ⟨σ, hσ, h⟩ => by
      rwa [show σ = ρ from funext hσ] at h⟩
  | succ L ih =>
    rw [Formula.existn, ih]
    simp only [sat]
    constructor
    · rintro ⟨σ, hσ, x, h⟩
      exact ⟨cons x σ, fun j => by rw [← hσ j, show j + (L + 1) = j + L + 1 by omega, cons_succ],
        h⟩
    · rintro ⟨σ, hσ, h⟩
      refine ⟨fun j => σ (j + 1), fun j => by rw [← hσ j]; exact congrArg σ (by omega), σ 0, ?_⟩
      convert h using 2
      funext i
      rcases i with _ | i <;> rfl

/-- On formulas with ordinary terms the ground symbols are not read. -/
theorem tval_ops_congr (o' : Ops M) (ρ : ℕ → M) :
    ∀ t : Term, t.ordinary = true → tval o ρ t = tval o' ρ t := by
  intro t h
  induction t <;> simp_all [tval, Term.ordinary]

theorem sat_ops_congr (o' : Ops M) :
    ∀ (f : Formula) (ρ : ℕ → M), f.ordTerms = true → (sat o ρ f ↔ sat o' ρ f) := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro ρ h
    simp only [Formula.ordTerms, Bool.and_eq_true] at h
    simp only [sat, tval_ops_congr o o' ρ a h.1, tval_ops_congr o o' ρ b h.2]
  | falsum | param _ => intros; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro ρ h
    simp only [Formula.ordTerms, Bool.and_eq_true] at h
    simp only [sat, ihp ρ h.1, ihq ρ h.2]
  | all p ih => intro ρ h; simp only [sat]; exact forall_congr' fun x => ih _ h
  | ex p ih => intro ρ h; simp only [sat]; exact exists_congr fun x => ih _ h

/-! ### Ordinary formulas as Foundation formulas -/

theorem tval_toSemiterm {n : ℕ} : ∀ {t : Term} {τ : Semiterm ℒₒᵣ Empty n},
    toSemiterm n t = some τ → ∀ (e : Fin n → M) (ρ : ℕ → M), (∀ i : Fin n, ρ i = e i) →
      τ.valb e = tval o ρ t
  | .var i, τ, h, e, ρ, he => by
    simp only [toSemiterm] at h
    split at h
    · rename_i hi
      cases h
      exact (he ⟨i, hi⟩).symm
    · simp at h
  | .zero, τ, h, e, ρ, he => by
    simp only [toSemiterm, Option.some.injEq] at h
    subst h
    rfl
  | .succ a, τ, h, e, ρ, he => by
    simp only [toSemiterm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨τa, ha, rfl⟩ := h
    change τa.valb e + 1 = tval o ρ a + 1
    rw [tval_toSemiterm ha e ρ he]
  | .add a b, τ, h, e, ρ, he => by
    simp only [toSemiterm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨τa, ha, τb, hb, rfl⟩ := h
    change τa.valb e + τb.valb e = tval o ρ a + tval o ρ b
    rw [tval_toSemiterm ha e ρ he, tval_toSemiterm hb e ρ he]
  | .mul a b, τ, h, e, ρ, he => by
    simp only [toSemiterm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨τa, ha, τb, hb, rfl⟩ := h
    change τa.valb e * τb.valb e = tval o ρ a * tval o ρ b
    rw [tval_toSemiterm ha e ρ he, tval_toSemiterm hb e ρ he]
  | .cat _ _, _, h, _, _, _ | .dec _, _, h, _, _, _ | .len _, _, h, _, _, _
  | .quot _ _, _, h, _, _, _ | .d _, _, h, _, _, _ | .inst _ _, _, h, _, _, _
  | .beta _, _, h, _, _, _ | .good _ _ _ _, _, h, _, _, _ | .param _, _, h, _, _, _ => by
    simp [toSemiterm] at h

/-- **Truth agrees with Foundation's evaluation** on ordinary formulas. -/
theorem sat_toSemiformula : ∀ {f : Formula} {n : ℕ} {φ : Semisentence ℒₒᵣ n},
    toSemiformula n f = some φ → ∀ (e : Fin n → M) (ρ : ℕ → M), (∀ i : Fin n, ρ i = e i) →
      (Semiformula.Evalb e φ ↔ sat o ρ f)
  | .eq a b, n, φ, h, e, ρ, he => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨τa, ha, τb, hb, rfl⟩ := h
    change τa.valb e = τb.valb e ↔ tval o ρ a = tval o ρ b
    rw [tval_toSemiterm o ha e ρ he, tval_toSemiterm o hb e ρ he]
  | .falsum, n, φ, h, e, ρ, he => by
    simp only [toSemiformula, Option.some.injEq] at h
    subst h
    exact Iff.rfl
  | .imp p q, n, φ, h, e, ρ, he => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨φp, hp, φq, hq, rfl⟩ := h
    change Semiformula.Evalb e (∼φp ⋎ φq) ↔ (sat o ρ p → sat o ρ q)
    rw [← sat_toSemiformula hp e ρ he, ← sat_toSemiformula hq e ρ he]
    simp [imp_iff_not_or]
  | .all p, n, φ, h, e, ρ, he => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨φp, hp, rfl⟩ := h
    change (∀ x, Semiformula.Evalb (x :> e) φp) ↔ ∀ x, sat o (cons x ρ) p
    refine forall_congr' fun x => sat_toSemiformula hp _ _ fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · simpa using he i
  | .lt _ _, _, _, h, _, _, _ | .and _ _, _, _, h, _, _, _ | .or _ _, _, _, h, _, _, _
  | .ex _, _, _, h, _, _, _ | .param _, _, _, h, _, _, _ => by simp [toSemiformula] at h

end Basic

/-! ## Models of `PA⁻` and of `PA` -/

section PeanoMinus

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (o : Ops M)

/-- A Horner numeral denotes the cast of its value. -/
@[simp] theorem tval_num (ρ : ℕ → M) (n : ℕ) : tval o ρ (Term.num n) = (n : M) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Term.num]
    split
    · simp_all [tval]
    · rename_i hn
      have h := ih (n / 2) (by omega)
      have hdm : (n : M) = ((2 * (n / 2) + n % 2 : ℕ) : M) := by rw [Nat.div_add_mod n 2]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
      · simp only [tval, Term.two, h, h2, zero_ne_one, ↓reduceIte, add_zero, zero_add]
        rw [hdm, h2]
        push_cast
        ring
      · simp only [tval, Term.two, h, h2, ↓reduceIte, zero_add]
        rw [hdm, h2]
        push_cast
        ring

/-- The lowering preserves truth: `x < y` is `∃z (x + Sz = y)` in a model of `PA⁻`. -/
theorem sat_lower : ∀ (f : Formula) (ρ : ℕ → M), sat o ρ f.lower ↔ sat o ρ f := by
  intro f
  induction f with
  | eq a b => intro ρ; rfl
  | falsum => intro ρ; rfl
  | param j => intro ρ; rfl
  | lt a b =>
    intro ρ
    simp only [Formula.lower, Formula.neg, sat, tval, tval_shift_one, cons_zero, imp_false,
      not_forall, not_not]
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (by simp) one_pos)
    · intro h
      obtain ⟨c, hc⟩ := exists_add_of_le (lt_iff_succ_le.mp h)
      exact ⟨c, by rw [hc]; ring⟩
  | imp p q ihp ihq => intro ρ; simp only [Formula.lower, sat, ihp, ihq]
  | and p q ihp ihq =>
    intro ρ
    simp only [Formula.lower, Formula.lconj, Formula.neg, sat, ihp, ihq]
    tauto
  | or p q ihp ihq =>
    intro ρ
    simp only [Formula.lower, Formula.neg, sat, ihp, ihq]
    tauto
  | all p ih => intro ρ; simp only [Formula.lower, sat, ih]
  | ex p ih =>
    intro ρ
    simp only [Formula.lower, Formula.neg, sat, ih, imp_false, not_forall, not_not]

end PeanoMinus

/-- **Soundness**: a surface sentence that PA proves holds in every model of PA. -/
theorem sat_of_paThm {F : Formula} (h : paThm F) (M : Type*) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (o : Ops M) (ρ : ℕ → M) : sat o ρ F := by
  obtain ⟨σ, hσ, hprov⟩ := h
  have hM : Semiformula.Evalb (M := M) ![] σ := by
    have h' := consequence_iff.mp (Theory.Proof.sound hprov) M inferInstance
    simpa [models_iff] using h'
  rw [← sat_lower, ← sat_toSemiformula o hσ ![] ρ (fun i => i.elim0)]
  exact hM

/-- **Completeness**: PA proves a surface sentence with ordinary terms that holds in every model
of PA. -/
theorem paThm_of_sat {F : Formula} (ho : F.ordTerms = true) (hs : F.scope = 0)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], sat (Ops.zero M) (fun _ => 0) F) :
    paThm F := by
  obtain ⟨σ, hσ⟩ := toSemiformula_lower_isSome ho (n := 0) (by omega)
  refine ⟨σ, hσ, Arithmetic.complete.{0} 𝗣𝗔 σ fun M _ _ => ?_⟩
  rw [models_iff]
  change Semiformula.Evalb (M := M) ![] σ
  rw [sat_toSemiformula (Ops.zero M) hσ ![] (fun _ => 0) (fun i => i.elim0), sat_lower]
  exact h M

end CDEBot.Arith
