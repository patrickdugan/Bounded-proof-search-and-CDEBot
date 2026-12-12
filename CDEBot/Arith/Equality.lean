import CDEBot.Arith.Kalmar
import CDEBot.Lob.Syntax

/-!
# Quantifier and equality reasoning in the payload calculus (M19)

Derived rules of `HProv` used by the completeness argument:

* the quantifier rules in de Bruijn form: introduction (`hprov_all_of_inst`, `hprov_imp_all`),
  instantiation (`hprov_spec`) and congruence (`hprov_all_congr`), each through a fresh variable
  and the named-variable schemes `3` and `4` (`general_instantiate`, `subst_instantiate`);
* equality: symmetry, transitivity and congruence from schemes `5` and `6`;
* the **replacement theorem** for the normalization `normF`, which writes every `S a` as
  `a + S0`, the form in which Foundation's terms come back (`hprov_of_normF`, `hprov_normF`);
* universal closure (`closeAll`).
-/

namespace CDEBot.Arith

open CDEBot.Surface CDEBot.Claims

/-! ## Fresh variables -/

theorem Formula.frees_of_scope_le {f : Formula} {v : ℕ} (h : f.scope ≤ v) : f.frees v = false := by
  rw [Abstract.frees_eq]
  by_contra hc
  have := Abstract.lt_scope_of_anyVar f 0 v (by simpa using hc)
  omega

theorem Term.shift_zero_eq (t : Term) (d : ℕ) : t.shift 0 d = t := by
  unfold Term.shift
  rw [Lob.Term.bind_congr (σ' := .var) (π' := .param) t (fun i _ => by split <;> rfl)
    (fun _ => rfl), Lob.Term.bind_var_param]

@[simp] theorem Term.var_shift (q b d : ℕ) :
    (Term.var q).shift b d = if d ≤ q then .var (q + b) else .var q := rfl

/-- Mode `0` of `subst` on a term at depth `0`. -/
abbrev tsub (v : ℕ) (s A : Term) : Term := A.bind (Formula.substVar v s 0 0) .param

theorem tsub_fresh {v : ℕ} {s A : Term} (h : A.scope ≤ v) : tsub v s A = A := by
  unfold tsub
  rw [Lob.Term.bind_congr (σ' := .var) (π' := .param) A (fun i hi => ?_) (fun _ => rfl),
    Lob.Term.bind_var_param]
  have : i ≠ v := by omega
  simp [Formula.substVar, this]

theorem tsub_var (v : ℕ) (s : Term) : tsub v s (.var v) = s := by
  simp [Formula.substVar, Term.bind, Term.shift_zero_eq]

theorem tsub_tsub {v : ℕ} {s : Term} (hs : s.scope ≤ v) (w A : Term) :
    tsub v w (tsub v s A) = tsub v s A := by
  unfold tsub
  rw [Lob.Term.bind_bind]
  congr 1
  funext i
  by_cases hi : i = v
  · subst hi
    simp only [Formula.substVar, ↓reduceIte, Nat.zero_add, Term.shift_zero_eq]
    simp [tsub_fresh hs]
  · simp [Formula.substVar, hi, Term.bind]

theorem Formula.subst_eq0 (v : ℕ) (s A B : Term) :
    (Formula.eq A B).subst v s 0 = .eq (tsub v s A) (tsub v s B) := rfl

theorem Formula.ordinary_instantiate {f : Formula} {t : Term} (hf : f.ordinary = true)
    (ht : t.ordinary = true) : (f.instantiate t).ordinary = true :=
  Formula.ordinary_subst hf ht 0 1

/-- **Generalizing a fresh instance** gives back the universal formula. -/
theorem general_instantiate {X : Formula} {v : ℕ} (hX : X.scope ≤ v + 1) :
    (X.instantiate (.var v)).general v = .all X := by
  unfold Formula.general Formula.instantiate Formula.subst
  congr 1
  rw [Lob.Formula.bind_bind]
  conv_rhs => rw [← Lob.Formula.bind_var_param X 0]
  refine Lob.Formula.bind_congr X 0 (fun m i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Nat.add_zero, Nat.sub_zero] at hi ⊢
  rcases lt_trichotomy i m with h | rfl | h
  · simp [Formula.substVar, h, Term.bind]
  · simp [Formula.substVar, Term.bind, Nat.add_comm]
  · have h1 : ¬ i < m := by omega
    have h2 : i ≠ m := by omega
    have h4 : ¬ i - 1 < m := by omega
    have h5 : i - 1 ≠ m + v := by omega
    simp [Formula.substVar, h1, h2, show m < i by omega, Term.bind, h4, h5]
    omega

/-- **Substituting into a fresh instance** is instantiation. -/
theorem subst_instantiate {X : Formula} {v : ℕ} (hX : X.scope ≤ v + 1) (t : Term) :
    (X.instantiate (.var v)).subst v t 0 = X.instantiate t := by
  unfold Formula.instantiate Formula.subst
  rw [Lob.Formula.bind_bind]
  refine Lob.Formula.bind_congr X 0 (fun m i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Nat.add_zero, Nat.sub_zero] at hi ⊢
  rcases lt_trichotomy i m with h | rfl | h
  · simp [Formula.substVar, h, Term.bind]
  · simp [Formula.substVar, Term.bind, Nat.add_comm]
  · have h1 : ¬ i < m := by omega
    have h2 : i ≠ m := by omega
    have h4 : ¬ i - 1 < m := by omega
    have h5 : i - 1 ≠ m + v := by omega
    simp [Formula.substVar, h1, h2, show m < i by omega, Term.bind, h4, h5]

theorem scope_general_le {f : Formula} {v : ℕ} (h : f.scope ≤ v + 1) :
    (f.general v).scope ≤ v := by
  have : (f.subst v .zero 2).scope ≤ v + 1 := by
    unfold Formula.subst
    refine Formula.scope_bind_le f 0 (v + 1) (fun j i hi => ?_)
      (fun _ _ => by simp [Term.scope]) (fun _ _ => by simp [Formula.scope])
    simp only [Nat.zero_add, Formula.substVar]
    split_ifs <;> simp [Term.scope] <;> omega
  simp only [Formula.general, Formula.scope]
  omega

/-! ## Quantifier rules -/

/-- **`∀`-introduction** at a fresh variable. -/
theorem hprov_all_of_inst {X : Formula} {v : ℕ} (h : HProv (X.instantiate (.var v)))
    (hX : X.scope ≤ v + 1) : HProv (.all X) := by
  have := HProv.gen v h
  rwa [general_instantiate hX] at this

/-- **`∀`-instantiation.** -/
theorem hprov_spec {X : Formula} {t : Term} (hX : X.ordinary = true) (ht : t.ordinary = true) :
    HProv (.imp (.all X) (X.instantiate t)) := by
  have hXi : (X.instantiate (.var (X.scope + t.scope))).ordinary = true :=
    Formula.ordinary_instantiate hX rfl
  have h3 := HProv.ax (j := 3) (args := [.var (X.scope + t.scope),
    .fm (X.instantiate (.var (X.scope + t.scope))), .tm t])
    (by simp [SArg.ord, hXi, ht]) rfl
  rwa [general_instantiate (by omega), subst_instantiate (by omega)] at h3

/-- **`∀`-introduction under a hypothesis** in which the variable is fresh. -/
theorem hprov_imp_all {P X : Formula} {v : ℕ} (h : HProv (.imp P (X.instantiate (.var v))))
    (hP : P.scope ≤ v) (hX : X.scope ≤ v + 1) : HProv (.imp P (.all X)) := by
  have hg := HProv.gen v h
  have ho := h.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at ho
  have hs : scheme 4 [.var v, .fm P, .fm (X.instantiate (.var v))] = some (.imp
      ((Formula.imp P (X.instantiate (.var v))).general v)
      (.imp P ((X.instantiate (.var v)).general v))) := by
    simp [scheme, Formula.frees_of_scope_le hP]
  have := HProv.mp (HProv.ax (by simp [SArg.ord, ho.1, ho.2]) hs) hg
  rwa [general_instantiate hX] at this

/-- A tautological consequence of four derivable formulas. -/
theorem hprov_taut4 {a₁ a₂ a₃ a₄ b : Formula} (h₁ : HProv a₁) (h₂ : HProv a₂) (h₃ : HProv a₃)
    (h₄ : HProv a₄) (hb : b.ordinary = true)
    (ht : ∀ w : Formula → Bool, propVal w a₁ = true → propVal w a₂ = true →
      propVal w a₃ = true → propVal w a₄ = true → propVal w b = true) : HProv b :=
  hprov_of_tautCons (as := [a₁, a₂, a₃, a₄]) hb (by simp [h₁, h₂, h₃, h₄])
    fun w hw => ht w (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp))

theorem HProv.imp_trans {a b c : Formula} (h1 : HProv (.imp a b)) (h2 : HProv (.imp b c)) :
    HProv (.imp a c) := by
  have o1 := h1.ordinary
  have o2 := h2.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at o1 o2
  refine hprov_taut4 h1 h2 h1 h2 (by simp [Formula.ordinary, o1.1, o2.2]) fun w => ?_
  simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff,
    ne_eq]
  tauto

theorem HProv.mp_mid {a b c : Formula} (h1 : HProv (.imp a (.imp b c))) (h2 : HProv b) :
    HProv (.imp a c) := by
  have o1 := h1.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at o1
  refine hprov_taut4 h1 h2 h1 h2 (by simp [Formula.ordinary, o1.1, o1.2.2]) fun w => ?_
  simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff,
    ne_eq]
  tauto

theorem HProv.swap {a b c : Formula} (h : HProv (.imp a (.imp b c))) :
    HProv (.imp b (.imp a c)) := by
  have o := h.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at o
  refine hprov_taut4 h h h h (by simp [Formula.ordinary, o.1, o.2.1, o.2.2]) fun w => ?_
  simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff,
    ne_eq]
  tauto

/-- **`∀`-congruence.** -/
theorem hprov_all_congr {X Y : Formula} {v : ℕ}
    (h : HProv (.imp (X.instantiate (.var v)) (Y.instantiate (.var v))))
    (hX : X.scope ≤ v + 1) (hY : Y.scope ≤ v + 1) (hXo : X.ordinary = true) :
    HProv (.imp (.all X) (.all Y)) :=
  hprov_imp_all ((hprov_spec hXo (t := .var v) rfl).imp_trans h)
    (by simp only [Formula.scope]; omega) hY

/-! ## Equality -/

theorem hprov_refl {t : Term} (ht : t.ordinary = true) : HProv (.eq t t) :=
  HProv.ax (j := 5) (args := [.tm t]) (by simp [SArg.ord, ht]) rfl

theorem hprov_leibniz {v : ℕ} {h : Formula} {s t : Term} (hh : h.ordinary = true)
    (hs : s.ordinary = true) (ht : t.ordinary = true) :
    HProv (.imp (.eq s t) (.imp (h.subst v s 0) (h.subst v t 0))) :=
  HProv.ax (j := 6) (args := [.var v, .fm h, .tm s, .tm t]) (by simp [SArg.ord, hh, hs, ht]) rfl

/-- **Congruence** for a term with a hole `v`. -/
theorem hprov_congr {v : ℕ} {A s t : Term} (hA : A.ordinary = true) (hs : s.ordinary = true)
    (ht : t.ordinary = true) (hsv : s.scope ≤ v) :
    HProv (.imp (.eq s t) (.eq (tsub v s A) (tsub v t A))) := by
  have hsA : (tsub v s A).ordinary = true :=
    Term.ordinary_bind A hA fun i => by
      simp only [Formula.substVar]; split_ifs <;> first | rfl | exact Term.ordinary_shift hs _ _
  have h6 := hprov_leibniz (v := v) (h := .eq (tsub v s A) A) (s := s) (t := t)
    (by simp [Formula.ordinary, hsA, hA]) hs ht
  rw [Formula.subst_eq0, Formula.subst_eq0, tsub_tsub hsv, tsub_tsub hsv] at h6
  exact h6.mp_mid (hprov_refl hsA)

theorem hprov_eq_symm {s t : Term} (hs : s.ordinary = true) (ht : t.ordinary = true) :
    HProv (.imp (.eq s t) (.eq t s)) := by
  have h6 := hprov_leibniz (v := s.scope + t.scope) (h := .eq (.var (s.scope + t.scope)) s)
    (s := s) (t := t) (by simp [Formula.ordinary, Term.ordinary, hs]) hs ht
  rw [Formula.subst_eq0, Formula.subst_eq0, tsub_var, tsub_var,
    tsub_fresh (s := s) (A := s) (by omega), tsub_fresh (s := t) (A := s) (by omega)] at h6
  exact h6.mp_mid (hprov_refl hs)

theorem hprov_eq_trans {r s t : Term} (hr : r.ordinary = true) (hs : s.ordinary = true)
    (ht : t.ordinary = true) : HProv (.imp (.eq r s) (.imp (.eq s t) (.eq r t))) := by
  have h6 := hprov_leibniz (v := r.scope + s.scope + t.scope)
    (h := .eq r (.var (r.scope + s.scope + t.scope))) (s := s) (t := t)
    (by simp [Formula.ordinary, Term.ordinary, hr]) hs ht
  rw [Formula.subst_eq0, Formula.subst_eq0, tsub_var, tsub_var,
    tsub_fresh (s := s) (A := r) (by omega), tsub_fresh (s := t) (A := r) (by omega)] at h6
  exact h6.swap

theorem HProv.eq_symm {s t : Term} (h : HProv (.eq s t)) : HProv (.eq t s) := by
  have o := h.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at o
  exact HProv.mp (hprov_eq_symm o.1 o.2) h

theorem HProv.eq_trans {r s t : Term} (h1 : HProv (.eq r s)) (h2 : HProv (.eq s t)) :
    HProv (.eq r t) := by
  have o1 := h1.ordinary
  have o2 := h2.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at o1 o2
  exact HProv.mp (HProv.mp (hprov_eq_trans o1.1 o1.2 o2.2) h1) h2

theorem HProv.congr_succ {s t : Term} (h : HProv (.eq s t)) : HProv (.eq (.succ s) (.succ t)) := by
  have o := h.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at o
  have := hprov_congr (v := s.scope) (A := .succ (.var s.scope)) rfl o.1 o.2 le_rfl
  simp only [tsub, Term.bind] at this
  have e : ∀ w : Term, Formula.substVar s.scope w 0 0 s.scope = w := fun w => tsub_var _ w
  rw [e, e] at this
  exact HProv.mp this h

theorem HProv.congr_add {a a' b b' : Term} (ha : HProv (.eq a a')) (hb : HProv (.eq b b')) :
    HProv (.eq (.add a b) (.add a' b')) := by
  have oa := ha.ordinary
  have ob := hb.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at oa ob
  set v := a.scope + a'.scope + b.scope + b'.scope
  have h1 := hprov_congr (v := v) (A := .add (.var v) b) (by simp [Term.ordinary, ob.1]) oa.1 oa.2
    (by omega)
  have h2 := hprov_congr (v := v) (A := .add a' (.var v)) (by simp [Term.ordinary, oa.2]) ob.1
    ob.2 (by omega)
  simp only [tsub, Term.bind] at h1 h2
  have e : ∀ w : Term, Formula.substVar v w 0 0 v = w := fun w => tsub_var _ w
  rw [e, e] at h1 h2
  rw [show b.bind (Formula.substVar v a 0 0) .param = b from tsub_fresh (by omega),
    show b.bind (Formula.substVar v a' 0 0) .param = b from tsub_fresh (by omega)] at h1
  rw [show a'.bind (Formula.substVar v b 0 0) .param = a' from tsub_fresh (by omega),
    show a'.bind (Formula.substVar v b' 0 0) .param = a' from tsub_fresh (by omega)] at h2
  exact (HProv.mp h1 ha).eq_trans (HProv.mp h2 hb)

theorem HProv.congr_mul {a a' b b' : Term} (ha : HProv (.eq a a')) (hb : HProv (.eq b b')) :
    HProv (.eq (.mul a b) (.mul a' b')) := by
  have oa := ha.ordinary
  have ob := hb.ordinary
  simp only [Formula.ordinary, Bool.and_eq_true] at oa ob
  set v := a.scope + a'.scope + b.scope + b'.scope
  have h1 := hprov_congr (v := v) (A := .mul (.var v) b) (by simp [Term.ordinary, ob.1]) oa.1 oa.2
    (by omega)
  have h2 := hprov_congr (v := v) (A := .mul a' (.var v)) (by simp [Term.ordinary, oa.2]) ob.1
    ob.2 (by omega)
  simp only [tsub, Term.bind] at h1 h2
  have e : ∀ w : Term, Formula.substVar v w 0 0 v = w := fun w => tsub_var _ w
  rw [e, e] at h1 h2
  rw [show b.bind (Formula.substVar v a 0 0) .param = b from tsub_fresh (by omega),
    show b.bind (Formula.substVar v a' 0 0) .param = b from tsub_fresh (by omega)] at h1
  rw [show a'.bind (Formula.substVar v b 0 0) .param = a' from tsub_fresh (by omega),
    show a'.bind (Formula.substVar v b' 0 0) .param = a' from tsub_fresh (by omega)] at h2
  exact (HProv.mp h1 ha).eq_trans (HProv.mp h2 hb)

/-! ## The normalization `S a ↦ a + S0` -/

/-- Write every `S a` as `a + S0`. -/
def normT : Term → Term
  | .var i => .var i
  | .zero => .zero
  | .succ a => .add (normT a) (.succ .zero)
  | .add a b => .add (normT a) (normT b)
  | .mul a b => .mul (normT a) (normT b)
  | t => t

/-- `normT` on the terms of an ordinary formula. -/
def normF : Formula → Formula
  | .eq a b => .eq (normT a) (normT b)
  | .imp p q => .imp (normF p) (normF q)
  | .all p => .all (normF p)
  | f => f

theorem ordinary_normT : ∀ {t : Term}, t.ordinary = true → (normT t).ordinary = true
  | .var _, _ | .zero, _ => rfl
  | .succ a, h => by simp [normT, Term.ordinary, ordinary_normT (t := a) h]
  | .add a b, h | .mul a b, h => by
    simp only [Term.ordinary, Bool.and_eq_true] at h
    simp [normT, Term.ordinary, ordinary_normT h.1, ordinary_normT h.2]
  | .cat _ _, h | .dec _, h | .len _, h | .quot _ _, h | .d _, h | .inst _ _, h | .beta _, h
  | .good _ _ _ _, h | .param _, h => by simp [Term.ordinary] at h

theorem ordinary_normF : ∀ {f : Formula}, f.ordinary = true → (normF f).ordinary = true
  | .eq a b, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [normF, Formula.ordinary, ordinary_normT h.1, ordinary_normT h.2]
  | .falsum, _ => rfl
  | .imp p q, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [normF, Formula.ordinary, ordinary_normF h.1, ordinary_normF h.2]
  | .all p, h => by simpa [normF, Formula.ordinary] using ordinary_normF (f := p) h
  | .lt _ _, h | .and _ _, h | .or _ _, h | .ex _, h | .param _, h => by
    simp [Formula.ordinary] at h

theorem scope_normT : ∀ {t : Term}, t.ordinary = true → (normT t).scope = t.scope
  | .var _, _ | .zero, _ => rfl
  | .succ a, h => by simp [normT, Term.scope, scope_normT (t := a) h]
  | .add a b, h | .mul a b, h => by
    simp only [Term.ordinary, Bool.and_eq_true] at h
    simp [normT, Term.scope, scope_normT h.1, scope_normT h.2]
  | .cat _ _, h | .dec _, h | .len _, h | .quot _ _, h | .d _, h | .inst _ _, h | .beta _, h
  | .good _ _ _ _, h | .param _, h => by simp [Term.ordinary] at h

theorem scope_normF : ∀ {f : Formula}, f.ordinary = true → (normF f).scope = f.scope
  | .eq a b, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [normF, Formula.scope, scope_normT h.1, scope_normT h.2]
  | .falsum, _ => rfl
  | .imp p q, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [normF, Formula.scope, scope_normF h.1, scope_normF h.2]
  | .all p, h => by simp [normF, Formula.scope, scope_normF (f := p) h]
  | .lt _ _, h | .and _ _, h | .or _ _, h | .ex _, h | .param _, h => by
    simp [Formula.ordinary] at h

theorem normT_bind {σ π : ℕ → Term} (hσ : ∀ i, normT (σ i) = σ i) :
    ∀ {t : Term}, t.ordinary = true → normT (t.bind σ π) = (normT t).bind σ π
  | .var i, _ => hσ i
  | .zero, _ => rfl
  | .succ a, h => by simp [normT, Term.bind, normT_bind hσ (t := a) h]
  | .add a b, h | .mul a b, h => by
    simp only [Term.ordinary, Bool.and_eq_true] at h
    simp [normT, Term.bind, normT_bind hσ h.1, normT_bind hσ h.2]
  | .cat _ _, h | .dec _, h | .len _, h | .quot _ _, h | .d _, h | .inst _ _, h | .beta _, h
  | .good _ _ _ _, h | .param _, h => by simp [Term.ordinary] at h

theorem normF_bind {σ πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula}
    (hσ : ∀ m i, normT (σ m i) = σ m i) :
    ∀ {f : Formula} (n : ℕ), f.ordinary = true → normF (f.bind σ πt πf n) = (normF f).bind σ πt πf n
  | .eq a b, n, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [normF, Formula.bind, normT_bind (hσ n) h.1, normT_bind (hσ n) h.2]
  | .falsum, _, _ => rfl
  | .imp p q, n, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [normF, Formula.bind, normF_bind hσ n h.1, normF_bind hσ n h.2]
  | .all p, n, h => by simp [normF, Formula.bind, normF_bind hσ (n + 1) (f := p) h]
  | .lt _ _, _, h | .and _ _, _, h | .or _ _, _, h | .ex _, _, h | .param _, _, h => by
    simp [Formula.ordinary] at h

theorem normF_instantiate_var {f : Formula} (hf : f.ordinary = true) (v : ℕ) :
    normF (f.instantiate (.var v)) = (normF f).instantiate (.var v) :=
  normF_bind (fun m i => by
    simp only [Formula.substVar]; split_ifs <;> simp [normT, Term.shift, Term.bind]) 0 hf

theorem hprov_normT : ∀ {t : Term}, t.ordinary = true → HProv (.eq (normT t) t)
  | .var _, _ => hprov_refl rfl
  | .zero, _ => hprov_refl rfl
  | .succ a, h => by
    have ih := hprov_normT (t := a) h
    have ho := ordinary_normT (t := a) h
    have s10 := HProv.ax (j := 10) (args := [.tm (normT a), .tm .zero])
      (by simp [SArg.ord, ho, Term.ordinary]) rfl
    have s9 := HProv.ax (j := 9) (args := [.tm (normT a)]) (by simp [SArg.ord, ho]) rfl
    exact s10.eq_trans (s9.congr_succ.eq_trans ih.congr_succ)
  | .add a b, h => by
    simp only [Term.ordinary, Bool.and_eq_true] at h
    exact (hprov_normT h.1).congr_add (hprov_normT h.2)
  | .mul a b, h => by
    simp only [Term.ordinary, Bool.and_eq_true] at h
    exact (hprov_normT h.1).congr_mul (hprov_normT h.2)
  | .cat _ _, h | .dec _, h | .len _, h | .quot _ _, h | .d _, h | .inst _ _, h | .beta _, h
  | .good _ _ _ _, h | .param _, h => by simp [Term.ordinary] at h

/-- The number of nested connectives and quantifiers. -/
def fdepth : Formula → ℕ
  | .imp p q => max (fdepth p) (fdepth q) + 1
  | .all p => fdepth p + 1
  | _ => 0

theorem fdepth_bind {σ πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula} :
    ∀ {f : Formula} (n : ℕ), f.ordinary = true → fdepth (f.bind σ πt πf n) = fdepth f
  | .eq _ _, _, _ | .falsum, _, _ => rfl
  | .imp p q, n, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [Formula.bind, fdepth, fdepth_bind n h.1, fdepth_bind n h.2]
  | .all p, n, h => by simp [Formula.bind, fdepth, fdepth_bind (n + 1) (f := p) h]
  | .lt _ _, _, h | .and _ _, _, h | .or _ _, _, h | .ex _, _, h | .param _, _, h => by
    simp [Formula.ordinary] at h

theorem eq_iff_of_normT {a b : Term} (ha : a.ordinary = true) (hb : b.ordinary = true) :
    HProv (.imp (normF (.eq a b)) (.eq a b)) ∧ HProv (.imp (.eq a b) (normF (.eq a b))) := by
  have na := hprov_normT ha
  have nb := hprov_normT hb
  have oa := ordinary_normT ha
  have ob := ordinary_normT hb
  have t1 := hprov_eq_trans ha oa ob
  have t2 := hprov_eq_trans ha ob hb
  have t3 := hprov_eq_trans oa ha hb
  have t4 := hprov_eq_trans oa hb ob
  have sa := na.eq_symm
  have sb := nb.eq_symm
  simp only [normF]
  constructor
  · refine hprov_taut4 t1 t2 sa nb (by simp [Formula.ordinary, ha, hb, oa, ob]) fun w => ?_
    simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff,
      ne_eq]
    tauto
  · refine hprov_taut4 t3 t4 na sb (by simp [Formula.ordinary, ha, hb, oa, ob]) fun w => ?_
    simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.eq_false_iff,
      ne_eq]
    tauto

/-- **The replacement theorem** for `normF`. -/
theorem hprov_normF_iff : ∀ (k : ℕ) (A : Formula), fdepth A ≤ k → A.ordinary = true →
    HProv (.imp (normF A) A) ∧ HProv (.imp A (normF A))
  | _, .eq a b, _, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    exact eq_iff_of_normT h.1 h.2
  | _, .falsum, _, _ => ⟨hprov_of_taut rfl fun _ => rfl, hprov_of_taut rfl fun _ => rfl⟩
  | k, .imp p q, hd, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [fdepth] at hd; omega⟩
    have ip := hprov_normF_iff k p (by simp [fdepth] at hd; omega) h.1
    have iq := hprov_normF_iff k q (by simp [fdepth] at hd; omega) h.2
    have op := ordinary_normF h.1
    have oq := ordinary_normF h.2
    simp only [normF]
    constructor
    · refine hprov_taut4 ip.1 ip.2 iq.1 iq.2 (by simp [Formula.ordinary, h.1, h.2, op, oq])
        fun w => ?_
      simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.eq_false_iff, ne_eq]
      tauto
    · refine hprov_taut4 ip.1 ip.2 iq.1 iq.2 (by simp [Formula.ordinary, h.1, h.2, op, oq])
        fun w => ?_
      simp only [propVal, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.eq_false_iff, ne_eq]
      tauto
  | k, .all p, hd, h => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [fdepth] at hd; omega⟩
    simp only [Formula.ordinary] at h
    have hpi := Formula.ordinary_instantiate h (t := .var p.scope) rfl
    have ip := hprov_normF_iff k (p.instantiate (.var p.scope))
      (by have := fdepth_bind (σ := Formula.substVar 0 (.var p.scope) 1)
            (πt := fun _ j => .param j) (πf := fun _ j => .param j) 0 h
          change fdepth (Formula.bind _ _ _ 0 p) ≤ k
          rw [this]; simp [fdepth] at hd; omega) hpi
    rw [normF_instantiate_var h] at ip
    have op := ordinary_normF h
    have hs := scope_normF h
    simp only [normF]
    exact ⟨hprov_all_congr ip.1 (by omega) (by omega) op,
      hprov_all_congr ip.2 (by omega) (by omega) h⟩
  | _, .lt _ _, _, h | _, .and _ _, _, h | _, .or _ _, _, h | _, .ex _, _, h
  | _, .param _, _, h => by simp [Formula.ordinary] at h

theorem hprov_of_normF {A : Formula} (ho : A.ordinary = true) (h : HProv (normF A)) : HProv A :=
  HProv.mp (hprov_normF_iff _ A le_rfl ho).1 h

theorem hprov_normF {A : Formula} (h : HProv A) : HProv (normF A) :=
  HProv.mp (hprov_normF_iff _ A le_rfl h.ordinary).2 h

/-! ## Universal closure -/

/-- Generalize the free variables `k - 1, …, 0`. -/
def closeAll : ℕ → Formula → Formula
  | 0, f => f
  | k + 1, f => closeAll k (f.general k)

theorem HProv.closeAll : ∀ {k : ℕ} {f : Formula}, HProv f → HProv (closeAll k f)
  | 0, _, h => h
  | k + 1, f, h => HProv.closeAll (k := k) (f := f.general k) (HProv.gen k h)

theorem scope_closeAll : ∀ {k : ℕ} {f : Formula}, f.scope ≤ k → (closeAll k f).scope = 0
  | 0, _, h => by simpa [closeAll] using h
  | k + 1, _, h => scope_closeAll (k := k) (scope_general_le h)

theorem sat_of_sat_closeAll {M : Type*} [FFL.ORingStructure M]
    (o : Ops M) : ∀ (k : ℕ) (f : Formula) (ρ : ℕ → M), sat o ρ (closeAll k f) → sat o ρ f
  | 0, _, _, h => h
  | k + 1, f, ρ, h => by
    have := (sat_general o ρ k f).1 (sat_of_sat_closeAll o k _ ρ h) (ρ k)
    rwa [Function.update_eq_self] at this

end CDEBot.Arith
