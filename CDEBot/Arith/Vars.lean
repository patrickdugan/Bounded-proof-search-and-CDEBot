import CDEBot.Arith.Syntax
import CDEBot.Abstract.Semantics

/-!
# Occurrences of free variables

`Occ f k`: the free variable `k` occurs in `f`. The scope of a formula is attained
(`Formula.anyVar_of_scope`), occurrences move as expected under `bind` (`Formula.anyVar_bind`) and
its instances, and so one formula has at least the scope of another when it has all its
occurrences (`scope_le_of_occ`).

The graph translation and the lowering keep every occurrence (`occ_tr`, `occ_lower`), so neither
lowers the scope (`scope_le_tr`, `scope_le_lower`). The upper bounds then give equality of scopes.
-/

namespace CDEBot.Arith

open CDEBot.Surface CDEBot.Claims

/-! ## Scope is attained -/

theorem Term.anyVar_of_scope :
    ∀ (t : Term) (j : ℕ), t.scope = j + 1 → t.anyVar (· == j) = true := by
  intro t
  induction t with
  | var i => intro j h; simp only [Term.scope, Nat.add_right_cancel_iff] at h; simp [Term.anyVar, h]
  | zero | param _ => intro j h; simp [Term.scope] at h
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih => intro j h; exact ih j h
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    intro j h
    simp only [Term.scope] at h
    simp only [Term.anyVar, Bool.or_eq_true]
    by_cases ha : a.scope = j + 1
    · exact Or.inl (iha j ha)
    · exact Or.inr (ihb j (by omega))
  | good a b c e iha ihb ihc ihe =>
    intro j h
    simp only [Term.scope] at h
    simp only [Term.anyVar, Bool.or_eq_true]
    by_cases ha : a.scope = j + 1
    · exact Or.inl (Or.inl (Or.inl (iha j ha)))
    by_cases hb : b.scope = j + 1
    · exact Or.inl (Or.inl (Or.inr (ihb j hb)))
    by_cases hc : c.scope = j + 1
    · exact Or.inl (Or.inr (ihc j hc))
    exact Or.inr (ihe j (by omega))

theorem Formula.anyVar_of_scope : ∀ (f : Formula) (n k : ℕ), f.scope = n + k + 1 →
    f.anyVar (fun d q => q == d + k) n = true := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n k h
    simp only [Formula.scope] at h
    simp only [Formula.anyVar, Bool.or_eq_true]
    by_cases ha : a.scope = n + k + 1
    · exact Or.inl (Term.anyVar_of_scope a _ ha)
    · exact Or.inr (Term.anyVar_of_scope b _ (by omega))
  | falsum | param _ => intro n k h; simp [Formula.scope] at h
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n k h
    simp only [Formula.scope] at h
    simp only [Formula.anyVar, Bool.or_eq_true]
    by_cases hp : p.scope = n + k + 1
    · exact Or.inl (ihp n k hp)
    · exact Or.inr (ihq n k (by omega))
  | all p ih | ex p ih =>
    intro n k h
    simp only [Formula.scope] at h
    exact ih (n + 1) k (by omega)

/-! ## Occurrences under `bind` -/

theorem Formula.anyVar_add (P : ℕ → ℕ → Bool) : ∀ (f : Formula) (n m : ℕ),
    f.anyVar P (n + m) = f.anyVar (fun d => P (d + m)) n := by
  intro f
  induction f with
  | eq a b | lt a b => intro n m; rfl
  | falsum | param _ => intro n m; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n m; simp only [Formula.anyVar, ihp, ihq]
  | all p ih | ex p ih =>
    intro n m
    simp only [Formula.anyVar]
    rw [show n + m + 1 = n + 1 + m by omega, ih]

theorem Term.anyVar_bind {Q P : ℕ → Bool} {σ π : ℕ → Term} (hσ : ∀ q, Q q = true →
    (σ q).anyVar P = true) : ∀ t : Term, t.anyVar Q = true → (t.bind σ π).anyVar P = true := by
  intro t
  induction t with
  | var i => exact hσ i
  | zero | param _ => intro h; simp [Term.anyVar] at h
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih => exact ih
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    intro h
    simp only [Term.anyVar, Term.bind, Bool.or_eq_true] at h ⊢
    exact h.imp iha ihb
  | good a b c e iha ihb ihc ihe =>
    intro h
    simp only [Term.anyVar, Term.bind, Bool.or_eq_true] at h ⊢
    exact h.imp (Or.imp (Or.imp iha ihb) ihc) ihe

theorem Formula.anyVar_bind {Q P : ℕ → ℕ → Bool} {σ πt : ℕ → ℕ → Term}
    {πf : ℕ → ℕ → Formula} : ∀ (f : Formula) (m n : ℕ),
      (∀ d q, Q (m + d) q = true → (σ (n + d) q).anyVar (P (m + d)) = true) →
      f.anyVar Q m = true → (f.bind σ πt πf n).anyVar P m = true := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro m n hσ h
    have h0 : ∀ q, Q m q = true → (σ n q).anyVar (P m) = true := hσ 0
    simp only [Formula.anyVar, Formula.bind, Bool.or_eq_true] at h ⊢
    exact h.imp (Term.anyVar_bind h0 a) (Term.anyVar_bind h0 b)
  | falsum | param _ => intro m n _ h; simp [Formula.anyVar] at h
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro m n hσ h
    simp only [Formula.anyVar, Formula.bind, Bool.or_eq_true] at h ⊢
    exact h.imp (ihp m n hσ) (ihq m n hσ)
  | all p ih | ex p ih =>
    intro m n hσ h
    refine ih (m + 1) (n + 1) (fun d q hq => ?_) h
    have := hσ (d + 1) q (by rwa [show m + (d + 1) = m + 1 + d by omega])
    rwa [show n + (d + 1) = n + 1 + d by omega, show m + (d + 1) = m + 1 + d by omega] at this

/-! ## Occurrences at the top -/

/-- The free variable `k` occurs in `f`. -/
abbrev Occ (f : Formula) (k : ℕ) : Prop := f.anyVar (fun d q => q == d + k) 0 = true

theorem occAt_iff (f : Formula) (n k : ℕ) :
    f.anyVar (fun d q => q == d + k) n = true ↔ Occ f (n + k) := by
  have := Formula.anyVar_add (fun d q => q == d + k) f 0 n
  rw [Nat.zero_add] at this
  rw [this]
  have e : (fun d => fun q => q == d + n + k) = (fun d q => q == d + (n + k)) := by
    funext d q
    rw [Nat.add_assoc]
  rw [Occ, e]

theorem occ_all {p : Formula} {k : ℕ} : Occ (.all p) k ↔ Occ p (k + 1) := by
  rw [Occ, Formula.anyVar, occAt_iff, Nat.add_comm]

theorem occ_ex {p : Formula} {k : ℕ} : Occ (.ex p) k ↔ Occ p (k + 1) := by
  rw [Occ, Formula.anyVar, occAt_iff, Nat.add_comm]

theorem occ_existn (f : Formula) (k : ℕ) : ∀ m, Occ (Formula.existn m f) k ↔ Occ f (k + m) := by
  intro m
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [Formula.existn, ih, occ_ex, Nat.add_assoc]

theorem occ_atom {a b : Term} {k : ℕ} :
    Occ (.eq a b) k ↔ a.anyVar (· == k) = true ∨ b.anyVar (· == k) = true := by
  simp [Occ, Formula.anyVar]

theorem occ_atom_lt {a b : Term} {k : ℕ} :
    Occ (.lt a b) k ↔ a.anyVar (· == k) = true ∨ b.anyVar (· == k) = true := by
  simp [Occ, Formula.anyVar]

theorem occ_shift_ge {f : Formula} {k dep : ℕ} (b : ℕ) (hk : dep ≤ k) (h : Occ f k) :
    Occ (f.shift b dep) (k + b) := by
  refine Formula.anyVar_bind f 0 dep (fun d q hq => ?_) h
  simp only [Nat.zero_add, beq_iff_eq] at hq
  subst hq
  simp only [show dep + d ≤ d + k by omega, ↓reduceIte, Term.anyVar, beq_iff_eq]
  omega

theorem occ_instantiate {f : Formula} {k : ℕ} (t : Term) (h : Occ f (k + 1)) :
    Occ (f.instantiate t) k := by
  refine Formula.anyVar_bind f 0 0 (fun d q hq => ?_) h
  simp only [Nat.zero_add, beq_iff_eq] at hq
  subst hq
  have e : Formula.substVar 0 t 1 d (d + (k + 1)) = .var (d + k) := by
    simp only [Formula.substVar]
    split_ifs <;> first | omega | (simp only [Term.var.injEq]; omega) | simp_all
  rw [Nat.zero_add, e]
  simp [Term.anyVar]

theorem occ_imp_left {p q : Formula} {k : ℕ} (h : Occ p k) : Occ (.imp p q) k := by
  simp only [Occ, Formula.anyVar, Bool.or_eq_true] at h ⊢; exact Or.inl h

theorem occ_imp_right {p q : Formula} {k : ℕ} (h : Occ q k) : Occ (.imp p q) k := by
  simp only [Occ, Formula.anyVar, Bool.or_eq_true] at h ⊢; exact Or.inr h

theorem occ_and_left {p q : Formula} {k : ℕ} (h : Occ p k) : Occ (.and p q) k := by
  simp only [Occ, Formula.anyVar, Bool.or_eq_true] at h ⊢; exact Or.inl h

theorem occ_and_right {p q : Formula} {k : ℕ} (h : Occ q k) : Occ (.and p q) k := by
  simp only [Occ, Formula.anyVar, Bool.or_eq_true] at h ⊢; exact Or.inr h

theorem occ_foldr {α : Type*} (f : α → Formula → Formula) (core : Formula) {k : ℕ}
    (hf : ∀ p acc, Occ acc k → Occ (f p acc) k) :
    ∀ l : List α, (∃ p ∈ l, ∀ acc, Occ (f p acc) k) → Occ (l.foldr f core) k
  | [], ⟨_, hp, _⟩ => by simp at hp
  | p :: l, ⟨p', hp', hk⟩ => by
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact hk _
    · exact hf _ _ (occ_foldr f core hf l ⟨p', hp', hk⟩)

/-- One formula has at least the scope of another when it has all its occurrences. -/
theorem scope_le_of_occ {f g : Formula} (h : ∀ k, Occ f k → Occ g k) : f.scope ≤ g.scope := by
  rcases hf : f.scope with _ | k
  · exact Nat.zero_le _
  · have := Abstract.lt_scope_of_anyVar g 0 k (h k (Formula.anyVar_of_scope f 0 k (by omega)))
    omega

/-! ## Value graphs and the graph translation keep occurrences -/

theorem Term.anyVar_shift {t : Term} {k : ℕ} (b : ℕ) (h : t.anyVar (· == k) = true) :
    (t.shift b 0).anyVar (· == k + b) = true :=
  Term.anyVar_bind (fun q hq => by simp_all [Term.anyVar]) t h

/-- A value-graph node has the occurrences of its children in the term slots. -/
theorem occ_graphNode {children : List Formula} {core : Formula} {j : ℕ}
    (h : ∃ g ∈ children, Occ g (j + 1)) : Occ (graphNode children core) (j + 1) := by
  obtain ⟨g, hg, hk⟩ := h
  unfold graphNode
  rw [occ_existn]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  refine occ_foldr _ core (fun p acc h => by rcases p with ⟨g, i⟩; exact occ_and_right h) _
    ⟨(children[i], i), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi),
      fun acc => occ_and_left ?_⟩
  have h1 := occ_shift_ge (children.length + 1) (show 1 ≤ j + 1 by omega) hk
  exact occ_instantiate (k := j + 1 + children.length) _
    (by rwa [show j + 1 + children.length + 1 = j + 1 + (children.length + 1) by omega])

/-- **A value graph keeps the term's variables**, in the slots above the value. -/
theorem occ_graph (gs : List Formula) {j : ℕ} :
    ∀ t : Term, t.anyVar (· == j) = true → Occ (graph gs t) (j + 1) := by
  intro t
  induction t with
  | var i =>
    intro h
    simp only [Term.anyVar, beq_iff_eq] at h
    subst h
    simp [graph, Occ, Formula.anyVar, Term.anyVar]
  | zero | param _ => intro h; simp [Term.anyVar] at h
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih =>
    intro h
    exact occ_graphNode ⟨graph gs a, by simp, ih h⟩
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    intro h
    simp only [Term.anyVar, Bool.or_eq_true] at h
    rcases h with h | h
    · exact occ_graphNode ⟨graph gs a, by simp, iha h⟩
    · exact occ_graphNode ⟨graph gs b, by simp, ihb h⟩
  | good a b c e iha ihb ihc ihe =>
    intro h
    simp only [Term.anyVar, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact occ_graphNode ⟨graph gs a, by simp, iha h⟩
    · exact occ_graphNode ⟨graph gs b, by simp, ihb h⟩
    · exact occ_graphNode ⟨graph gs c, by simp, ihc h⟩
    · exact occ_graphNode ⟨graph gs e, by simp, ihe h⟩

/-- The graph of a side, placed in the translation of an atom, keeps its occurrences. -/
theorem occ_side (gs : List Formula) {a : Term} {k : ℕ} (w : ℕ) (h : a.anyVar (· == k) = true) :
    Occ (((graph gs a).shift 2 1).instantiate (.var w)) (k + 2) := by
  have h1 := occ_shift_ge 2 (show 1 ≤ k + 1 by omega) (occ_graph gs a h)
  exact occ_instantiate _ (by rwa [show k + 2 + 1 = k + 1 + 2 by omega])

/-- **The graph translation keeps every occurrence.** -/
theorem occ_tr (gs : List Formula) : ∀ (F : Formula) (k : ℕ), Occ F k → Occ (tr gs F) k := by
  intro F
  induction F with
  | eq a b | lt a b =>
    intro k h
    first | rw [occ_atom] at h | rw [occ_atom_lt] at h
    simp only [tr]
    rw [occ_existn]
    rcases h with h | h
    · exact occ_and_left (occ_side gs 1 h)
    · exact occ_and_right (occ_and_left (occ_side gs 0 h))
  | falsum | param _ => intro k h; simp [Occ, Formula.anyVar] at h
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro k h
    simp only [tr, Occ, Formula.anyVar, Bool.or_eq_true] at h ⊢
    exact h.imp (ihp k) (ihq k)
  | all p ih => intro k h; rw [tr, occ_all] at *; exact ih _ h
  | ex p ih => intro k h; rw [tr, occ_ex] at *; exact ih _ h

/-- The lowering keeps every occurrence. -/
theorem occ_lower : ∀ (F : Formula) (k : ℕ), Occ F k → Occ F.lower k := by
  intro F
  induction F with
  | eq a b => intro k h; exact h
  | lt a b =>
    intro k h
    rw [occ_atom_lt] at h
    simp only [Formula.lower, Formula.neg]
    refine occ_imp_left (occ_all.mpr (occ_imp_left ?_))
    rw [occ_atom]
    rcases h with h | h
    · exact Or.inl (by simpa [Term.anyVar] using Term.anyVar_shift 1 h)
    · exact Or.inr (Term.anyVar_shift 1 h)
  | falsum | param _ => intro k h; simp [Occ, Formula.anyVar] at h
  | imp p q ihp ihq =>
    intro k h
    simp only [Occ, Formula.anyVar, Bool.or_eq_true] at h
    rcases h with h | h
    · exact occ_imp_left (ihp k h)
    · exact occ_imp_right (ihq k h)
  | and p q ihp ihq =>
    intro k h
    simp only [Occ, Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.lower, Formula.lconj, Formula.neg]
    rcases h with h | h
    · exact occ_imp_left (occ_imp_left (ihp k h))
    · exact occ_imp_left (occ_imp_right (occ_imp_left (ihq k h)))
  | or p q ihp ihq =>
    intro k h
    simp only [Occ, Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.lower, Formula.neg]
    rcases h with h | h
    · exact occ_imp_left (occ_imp_left (ihp k h))
    · exact occ_imp_right (ihq k h)
  | all p ih => intro k h; rw [Formula.lower, occ_all] at *; exact ih _ h
  | ex p ih =>
    intro k h
    rw [occ_ex] at h
    simp only [Formula.lower, Formula.neg]
    exact occ_imp_left (occ_all.mpr (occ_imp_left (ih _ h)))

/-- The graph translation does not lower the scope. -/
theorem scope_le_tr (gs : List Formula) (F : Formula) : F.scope ≤ (tr gs F).scope :=
  scope_le_of_occ (occ_tr gs F)

/-- The lowering does not lower the scope. -/
theorem scope_le_lower (F : Formula) : F.scope ≤ F.lower.scope :=
  scope_le_of_occ (occ_lower F)

end CDEBot.Arith
