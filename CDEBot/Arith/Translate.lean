import CDEBot.Arith.Equality

/-!
# Foundation's formulas as surface formulas (M19)

The translation `tr2 e φ` of a formula of `ℒₒᵣ` into the ordinary surface signature, together with
the translation of its negation (`tr2_neg`). Bound variables keep their de Bruijn indices; a free
variable `&x` becomes the surface variable `e x` (shifted past the binders). `1` is `S0`, `x < y`
is `¬∀z ¬(x + (z + S0) = y)` (`ltT`), and the connectives are expressed by `→` and `⊥`; one of the
two components is always the negation of the other (`tr2_negRel`).

* `tr2_rew`: the translation commutes with Foundation's rewritings, read as surface
  substitutions; the instances are `tr2_shift`, `tr2_free`, `tr2_subst` and `tr2_emb`.
* `tr2_toSemiformula`: on the image of `toSemiformula` the translation is `normF`.
-/

namespace CDEBot.Arith

open CDEBot.Surface CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-! ## The translation -/

/-- A function symbol of `ℒₒᵣ` on translated arguments. -/
def funcT : {k : ℕ} → Language.ORing.Func k → (Fin k → Term) → Term
  | _, .zero, _ => .zero
  | _, .one, _ => .succ .zero
  | _, .add, a => .add (a 0) (a 1)
  | _, .mul, a => .mul (a 0) (a 1)

/-- Terms: `#i` is `var i`, and `&x` is `var (n + e x)` under `n` binders. -/
def τt {ξ : Type*} (e : ξ → ℕ) {n : ℕ} : Semiterm ℒₒᵣ ξ n → Term
  | .bvar i => .var i
  | .fvar x => .var (n + e x)
  | .func f v => funcT f fun i => τt e (v i)

/-- `a < b` as `¬∀z ¬(a + (z + S0) = b)`. -/
def ltT (a b : Term) : Formula :=
  .neg (.all (.neg (.eq (.add (a.shift 1 0) (.add (.var 0) (.succ .zero))) (b.shift 1 0))))

/-- A relation symbol of `ℒₒᵣ` on translated arguments. -/
def relT : {k : ℕ} → Language.ORing.Rel k → (Fin k → Term) → Formula
  | _, .eq, a => .eq (a 0) (a 1)
  | _, .lt, a => ltT (a 0) (a 1)

/-- The translation of a formula and of its negation. -/
def tr2 {ξ : Type*} (e : ξ → ℕ) : {n : ℕ} → Semiformula ℒₒᵣ ξ n → Formula × Formula
  | _, .verum => (.neg .falsum, .falsum)
  | _, .falsum => (.falsum, .neg .falsum)
  | _, .rel r v => (relT r fun i => τt e (v i), .neg (relT r fun i => τt e (v i)))
  | _, .nrel r v => (.neg (relT r fun i => τt e (v i)), relT r fun i => τt e (v i))
  | _, .and φ ψ => (.neg (.imp (tr2 e φ).1 (tr2 e ψ).2), .imp (tr2 e φ).1 (tr2 e ψ).2)
  | _, .or φ ψ => (.imp (tr2 e φ).2 (tr2 e ψ).1, .neg (.imp (tr2 e φ).2 (tr2 e ψ).1))
  | _, .all φ => (.all (tr2 e φ).1, .neg (.all (tr2 e φ).1))
  | _, .exs φ => (.neg (.all (tr2 e φ).2), .all (tr2 e φ).2)

variable {ξ : Type*} (e : ξ → ℕ)

theorem tr2_neg : ∀ {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n),
    tr2 e (∼φ) = ((tr2 e φ).2, (tr2 e φ).1)
  | _, .verum | _, .falsum | _, .rel _ _ | _, .nrel _ _ => rfl
  | _, .and φ ψ => by
    change tr2 e (Semiformula.or (∼φ) (∼ψ)) = _
    simp [tr2, tr2_neg φ, tr2_neg ψ]
  | _, .or φ ψ => by
    change tr2 e (Semiformula.and (∼φ) (∼ψ)) = _
    simp [tr2, tr2_neg φ, tr2_neg ψ]
  | _, .all φ => by
    change tr2 e (Semiformula.exs (∼φ)) = _
    simp [tr2, tr2_neg φ]
  | _, .exs φ => by
    change tr2 e (Semiformula.all (∼φ)) = _
    simp [tr2, tr2_neg φ]

/-- One component is the negation of the other. -/
theorem tr2_negRel : ∀ {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n),
    (tr2 e φ).2 = .neg (tr2 e φ).1 ∨ (tr2 e φ).1 = .neg (tr2 e φ).2
  | _, .verum | _, .nrel _ _ | _, .and _ _ | _, .exs _ => Or.inr rfl
  | _, .falsum | _, .rel _ _ | _, .or _ _ | _, .all _ => Or.inl rfl

theorem propVal_tr2_snd (w : Formula → Bool) {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n) :
    propVal w (tr2 e φ).2 = !propVal w (tr2 e φ).1 := by
  rcases tr2_negRel e φ with h | h
  · rw [h]; simp [Formula.neg, propVal]
  · rw [h]; simp [Formula.neg, propVal]

theorem ordinary_funcT : ∀ {k : ℕ} (f : Language.ORing.Func k) {a : Fin k → Term},
    (∀ i, (a i).ordinary = true) → (funcT f a).ordinary = true
  | _, .zero, _, _ | _, .one, _, _ => rfl
  | _, .add, _, h | _, .mul, _, h => by simp [funcT, Term.ordinary, h]

theorem ordinary_τt {n : ℕ} : ∀ t : Semiterm ℒₒᵣ ξ n, (τt e t).ordinary = true
  | .bvar _ | .fvar _ => rfl
  | .func f v => ordinary_funcT f fun i => ordinary_τt (v i)

theorem ordinary_relT : ∀ {k : ℕ} (r : Language.ORing.Rel k) {a : Fin k → Term},
    (∀ i, (a i).ordinary = true) → (relT r a).ordinary = true
  | _, .eq, _, h => by simp [relT, Formula.ordinary, h]
  | _, .lt, _, h => by
    simp [relT, ltT, Formula.neg, Formula.ordinary, Term.ordinary, Term.ordinary_shift (h 0),
      Term.ordinary_shift (h 1)]

theorem ordinary_tr2 : ∀ {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n),
    (tr2 e φ).1.ordinary = true ∧ (tr2 e φ).2.ordinary = true
  | _, .verum | _, .falsum => by simp [tr2, Formula.neg, Formula.ordinary]
  | _, .rel r v | _, .nrel r v => by
    have := ordinary_relT r fun i => ordinary_τt e (v i)
    simp [tr2, Formula.neg, Formula.ordinary, this]
  | _, .and φ ψ | _, .or φ ψ => by
    have h1 := ordinary_tr2 φ
    have h2 := ordinary_tr2 ψ
    simp [tr2, Formula.neg, Formula.ordinary, h1, h2]
  | _, .all φ | _, .exs φ => by
    have h1 := ordinary_tr2 φ
    simp [tr2, Formula.neg, Formula.ordinary, h1]

/-! ## Rewritings -/

/-- A depth-indexed surface substitution that passes a binder by shifting, as `substVar` does. -/
structure Lifts (S : ℕ → ℕ → Term) : Prop where
  zero : ∀ m, S (m + 1) 0 = .var 0
  succ : ∀ m q, S (m + 1) (q + 1) = (S m q).shift 1 0

theorem lifts_var : Lifts fun _ q => .var q :=
  ⟨fun _ => rfl, fun _ q => by simp⟩

theorem Term.shift_shift_zero (t : Term) (a b : ℕ) :
    (t.shift a 0).shift b 0 = t.shift (a + b) 0 := by
  unfold Term.shift
  rw [Lob.Term.bind_bind]
  congr 1
  funext i
  simp [Term.bind, Nat.add_assoc]

theorem lifts_substVar (i : ℕ) (t : Term) (mode : ℕ) : Lifts (Formula.substVar i t mode) := by
  refine ⟨fun m => by simp [Formula.substVar], fun m q => ?_⟩
  unfold Formula.substVar
  split_ifs <;> first | omega | (simp; done) | (simp; omega) | simp [Term.shift_shift_zero]

theorem funcT_bind {σ π : ℕ → Term} : ∀ {k : ℕ} (f : Language.ORing.Func k) (a : Fin k → Term),
    (funcT f a).bind σ π = funcT f fun i => (a i).bind σ π
  | _, .zero, _ | _, .one, _ | _, .add, _ | _, .mul, _ => rfl

theorem τt_rew {ξ₁ ξ₂ : Type*} (e₁ : ξ₁ → ℕ) (e₂ : ξ₂ → ℕ) {n₁ n₂ : ℕ}
    (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) (s : ℕ → Term)
    (hb : ∀ i : Fin n₁, τt e₂ (ω #i) = s i) (hf : ∀ x, τt e₂ (ω &x) = s (n₁ + e₁ x)) :
    ∀ t : Semiterm ℒₒᵣ ξ₁ n₁, τt e₂ (ω t) = (τt e₁ t).bind s .param
  | .bvar i => hb i
  | .fvar x => hf x
  | .func f v => by
    rw [Rew.func, τt, τt, funcT_bind]
    congr 1
    funext i
    exact τt_rew e₁ e₂ ω s hb hf (v i)

theorem τt_bShift {n : ℕ} : ∀ t : Semiterm ℒₒᵣ ξ n,
    τt e (Rew.bShift t) = (τt e t).shift 1 0
  | .bvar i => by simp [τt]
  | .fvar x => by simp [τt]; omega
  | .func f v => by
    rw [Rew.func, τt, τt]
    unfold Term.shift
    rw [funcT_bind]
    congr 1
    funext i
    exact τt_bShift (v i)

theorem shift_bind_lifts {S : ℕ → ℕ → Term} (hS : Lifts S) (m : ℕ) (a : Term) :
    (a.shift 1 0).bind (S (m + 1)) .param = (a.bind (S m) .param).shift 1 0 := by
  unfold Term.shift
  rw [Lob.Term.bind_bind, Lob.Term.bind_bind]
  congr 1
  funext i
  simp [Term.bind, hS.succ, Term.shift]

theorem relT_bind {S : ℕ → ℕ → Term} (hS : Lifts S) (m : ℕ) : ∀ {k : ℕ}
    (r : Language.ORing.Rel k) (a : Fin k → Term),
    (relT r a).bind S (fun _ j => .param j) (fun _ j => .param j) m =
      relT r fun i => (a i).bind (S m) .param
  | _, .eq, _ => rfl
  | _, .lt, a => by
    simp only [relT, ltT, Formula.neg, Formula.bind, Term.bind, hS.zero,
      shift_bind_lifts hS m]

/-- **The translation commutes with rewriting.** -/
theorem tr2_rew {ξ₁ ξ₂ : Type*} (e₁ : ξ₁ → ℕ) (e₂ : ξ₂ → ℕ) {S : ℕ → ℕ → Term} (hS : Lifts S) :
    ∀ {n₁ : ℕ} (φ : Semiformula ℒₒᵣ ξ₁ n₁) {n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) (m : ℕ),
      (∀ i : Fin n₁, τt e₂ (ω #i) = S m i) → (∀ x, τt e₂ (ω &x) = S m (n₁ + e₁ x)) →
      tr2 e₂ (ω ▹ φ) =
        ((tr2 e₁ φ).1.bind S (fun _ j => .param j) (fun _ j => .param j) m,
          (tr2 e₁ φ).2.bind S (fun _ j => .param j) (fun _ j => .param j) m)
  | _, .verum, _, _, _, _, _ | _, .falsum, _, _, _, _, _ => rfl
  | _, .rel r v, _, ω, m, hb, hf => by
    have ht := τt_rew e₁ e₂ ω (S m) hb hf
    change tr2 e₂ (Semiformula.rel r fun i => ω (v i)) = _
    simp only [tr2, ht, Formula.neg, Formula.bind, relT_bind hS]
  | _, .nrel r v, _, ω, m, hb, hf => by
    have ht := τt_rew e₁ e₂ ω (S m) hb hf
    change tr2 e₂ (Semiformula.nrel r fun i => ω (v i)) = _
    simp only [tr2, ht, Formula.neg, Formula.bind, relT_bind hS]
  | _, .and φ ψ, _, ω, m, hb, hf => by
    change tr2 e₂ (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) = _
    simp only [tr2, tr2_rew e₁ e₂ hS φ ω m hb hf, tr2_rew e₁ e₂ hS ψ ω m hb hf, Formula.neg,
      Formula.bind]
  | _, .or φ ψ, _, ω, m, hb, hf => by
    change tr2 e₂ (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) = _
    simp only [tr2, tr2_rew e₁ e₂ hS φ ω m hb hf, tr2_rew e₁ e₂ hS ψ ω m hb hf, Formula.neg,
      Formula.bind]
  | n₁, .all φ, n₂, ω, m, hb, hf => by
    change tr2 e₂ (Semiformula.all (ω.q ▹ φ)) = _
    have ih := tr2_rew e₁ e₂ hS φ ω.q (m + 1)
      (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [τt, hS.zero]
        · rw [Rew.q_bvar_succ, τt_bShift, hb j, Fin.val_succ, hS.succ])
      (fun x => by
        rw [Rew.q_fvar, τt_bShift, hf x, show n₁ + 1 + e₁ x = n₁ + e₁ x + 1 by omega, hS.succ])
    simp only [tr2, ih, Formula.neg, Formula.bind]
  | n₁, .exs φ, n₂, ω, m, hb, hf => by
    change tr2 e₂ (Semiformula.exs (ω.q ▹ φ)) = _
    have ih := tr2_rew e₁ e₂ hS φ ω.q (m + 1)
      (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [τt, hS.zero]
        · rw [Rew.q_bvar_succ, τt_bShift, hb j, Fin.val_succ, hS.succ])
      (fun x => by
        rw [Rew.q_fvar, τt_bShift, hf x, show n₁ + 1 + e₁ x = n₁ + e₁ x + 1 by omega, hS.succ])
    simp only [tr2, ih, Formula.neg, Formula.bind]

theorem bind_var_pair (A : Formula) (m : ℕ) :
    A.bind (fun _ q => .var q) (fun _ j => .param j) (fun _ j => .param j) m = A :=
  Lob.Formula.bind_var_param A m

/-- `shift` renames `&x` to `&(x + 1)`. -/
theorem tr2_shift (e : ℕ → ℕ) {n : ℕ} (φ : Semiproposition ℒₒᵣ n) :
    tr2 e (Rewriting.shift φ) = tr2 (e ∘ Nat.succ) φ := by
  rw [tr2_rew (e ∘ Nat.succ) e lifts_var φ Rew.shift 0 (fun i => by simp [τt])
    (fun x => by simp [τt]), bind_var_pair, bind_var_pair]

/-- The environment `v :: e`. -/
def consEnv (v : ℕ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => v
  | x + 1 => e x

/-- `free` instantiates the bound variable by a new free variable. -/
theorem tr2_free (e : ℕ → ℕ) (v : ℕ) (φ : Semiproposition ℒₒᵣ 1) :
    tr2 (consEnv v e) (Rewriting.free φ) =
      ((tr2 e φ).1.instantiate (.var v), (tr2 e φ).2.instantiate (.var v)) := by
  rw [tr2_rew e (consEnv v e) (lifts_substVar 0 (.var v) 1) φ Rew.free 0
    (fun i => by
      rw [Fin.fin_one_eq_zero i, Rew.free_bvar_last_zero]
      simp [τt, consEnv, Formula.substVar])
    (fun x => by
      rw [Rew.free_fvar]
      simp [τt, consEnv, Formula.substVar])]
  rfl

/-- Substitution of a term for the bound variable is instantiation. -/
theorem tr2_subst (e : ℕ → ℕ) (φ : Semiproposition ℒₒᵣ 1) (t : Semiterm ℒₒᵣ ℕ 0) :
    tr2 e (φ/[t]) = ((tr2 e φ).1.instantiate (τt e t), (tr2 e φ).2.instantiate (τt e t)) := by
  rw [tr2_rew e e (lifts_substVar 0 (τt e t) 1) φ (Rew.subst ![t]) 0
    (fun i => by
      rw [Fin.fin_one_eq_zero i, Rew.subst_bvar]
      simp [Formula.substVar, Term.shift_zero_eq])
    (fun x => by
      rw [Rew.subst_fvar]
      simp [τt, Formula.substVar])]
  rfl

/-- A sentence translates the same way at every environment. -/
theorem tr2_emb (e : ℕ → ℕ) {n : ℕ} (σ : Semisentence ℒₒᵣ n) :
    tr2 e (Rewriting.emb σ : Semiproposition ℒₒᵣ n) = tr2 Empty.elim σ := by
  rw [tr2_rew Empty.elim e lifts_var σ Rew.emb 0 (fun i => by simp [τt])
    (fun x => x.elim), bind_var_pair, bind_var_pair]

/-! ## The ordinary formulas come back normalized -/

theorem τt_toSemiterm {n : ℕ} : ∀ {t : Term} {τ : Semiterm ℒₒᵣ Empty n},
    toSemiterm n t = some τ → τt Empty.elim τ = normT t
  | .var i, τ, h => by
    simp only [toSemiterm] at h
    split at h
    · cases h; rfl
    · simp at h
  | .zero, τ, h => by
    simp only [toSemiterm, Option.some.injEq] at h
    subst h; rfl
  | .succ a, τ, h => by
    simp only [toSemiterm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨τa, ha, rfl⟩ := h
    simp [τt, funcT, normT, τt_toSemiterm ha]
  | .add a b, τ, h => by
    simp only [toSemiterm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨τa, ha, τb, hb, rfl⟩ := h
    simp [τt, funcT, normT, τt_toSemiterm ha, τt_toSemiterm hb]
  | .mul a b, τ, h => by
    simp only [toSemiterm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨τa, ha, τb, hb, rfl⟩ := h
    simp [τt, funcT, normT, τt_toSemiterm ha, τt_toSemiterm hb]
  | .cat _ _, _, h | .dec _, _, h | .len _, _, h | .quot _ _, _, h | .d _, _, h
  | .inst _ _, _, h | .beta _, _, h | .good _ _ _ _, _, h | .param _, _, h => by
    simp [toSemiterm] at h

/-- **Round trip**: an ordinary formula, read in Foundation and translated back, is its
normalization. -/
theorem tr2_toSemiformula : ∀ {f : Formula} {n : ℕ} {φ : Semisentence ℒₒᵣ n},
    toSemiformula n f = some φ → (tr2 Empty.elim φ).1 = normF f
  | .eq a b, n, φ, h => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨τa, ha, τb, hb, rfl⟩ := h
    simp [tr2, relT, normF, τt_toSemiterm ha, τt_toSemiterm hb]
  | .falsum, n, φ, h => by
    simp only [toSemiformula, Option.some.injEq] at h
    subst h; rfl
  | .imp p q, n, φ, h => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨φp, hp, φq, hq, rfl⟩ := h
    change (tr2 Empty.elim (Semiformula.or (∼φp) φq)).1 = _
    simp [tr2, tr2_neg, normF, tr2_toSemiformula hp, tr2_toSemiformula hq]
  | .all p, n, φ, h => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨φp, hp, rfl⟩ := h
    simp [tr2, normF, tr2_toSemiformula hp]
  | .lt _ _, _, _, h | .and _ _, _, _, h | .or _ _, _, _, h | .ex _, _, _, h
  | .param _, _, _, h => by simp [toSemiformula] at h

end CDEBot.Arith
