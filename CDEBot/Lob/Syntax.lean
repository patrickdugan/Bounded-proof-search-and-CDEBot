import CDEBot.Abstract.Combs

/-!
# Substitution and closed syntax

Syntactic facts for certificate schemes and bounded Löb:

* `Term.bind_bind`, `Formula.bind_bind`: composition of substitutions, at any two depths;
* `Term.bind_congr`, `Formula.bind_congr`: a substitution depends only on the variables in scope;
* closed terms and formulas are fixed by every substitution (`Formula.instantiate_closed`);
* `Term.noParam` and `Formula.noParam` agree with `tNoParam` and `fNoParam`;
* numerals and names are ground terms;
* free slots and template arguments of substitution instances (`Formula.scope_instantiate_le`,
  `Formula.scope_many_le`, `Formula.noParam_instantiate`, `Formula.noParam_many`).
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims CDEBot.Abstract

/-! ## Composition and congruence of substitutions -/

theorem Term.bind_bind (σ π σ' π' : ℕ → Term) : ∀ t : Term,
    (t.bind σ π).bind σ' π' = t.bind (fun i => (σ i).bind σ' π') (fun j => (π j).bind σ' π') := by
  intro t
  induction t <;> simp_all [Term.bind]

theorem Term.bind_congr {σ σ' π π' : ℕ → Term} : ∀ t : Term, (∀ i < t.scope, σ i = σ' i) →
    (∀ j, π j = π' j) → t.bind σ π = t.bind σ' π' := by
  intro t
  induction t with
  | var i => intro h _; exact h i (by simp [Term.scope])
  | zero => intro _ _; rfl
  | param j => intro _ h; exact h j
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    intro h hπ; simp only [Term.bind]; rw [ih (fun i hi => h i (by simpa [Term.scope])) hπ]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu | inst t u iht ihu =>
    intro h hπ
    simp only [Term.bind]
    rw [iht (fun i hi => h i (by simp [Term.scope]; omega)) hπ,
      ihu (fun i hi => h i (by simp [Term.scope]; omega)) hπ]
  | good a b c e iha ihb ihc ihe =>
    intro h hπ
    simp only [Term.bind]
    rw [iha (fun i hi => h i (by simp [Term.scope]; omega)) hπ,
      ihb (fun i hi => h i (by simp [Term.scope]; omega)) hπ,
      ihc (fun i hi => h i (by simp [Term.scope]; omega)) hπ,
      ihe (fun i hi => h i (by simp [Term.scope]; omega)) hπ]

theorem Term.bind_var_param : ∀ t : Term, t.bind .var .param = t := by
  intro t
  induction t <;> simp_all [Term.bind]

/-- A closed term is fixed by every substitution that keeps template arguments. -/
theorem Term.bind_closed {t : Term} (h : t.scope = 0) (σ : ℕ → Term) : t.bind σ .param = t := by
  rw [Term.bind_congr (σ' := .var) (π' := .param) t (fun i hi => by omega) (fun _ => rfl),
    Term.bind_var_param]

theorem Term.shift_closed {t : Term} (h : t.scope = 0) (b d : ℕ) : t.shift b d = t :=
  Term.bind_closed h _

theorem Formula.bind_bind (σ πt σ' πt' : ℕ → ℕ → Term) (πf πf' : ℕ → ℕ → Formula) :
    ∀ (f : Formula) (n n' : ℕ), (f.bind σ πt πf n).bind σ' πt' πf' n' =
      f.bind (fun m i => (σ m i).bind (σ' (m + n' - n)) (πt' (m + n' - n)))
        (fun m j => (πt m j).bind (σ' (m + n' - n)) (πt' (m + n' - n)))
        (fun m j => (πf m j).bind σ' πt' πf' (m + n' - n)) n := by
  intro f
  induction f with
  | eq a b =>
    intro n n'
    simp only [Formula.bind, Term.bind_bind, show n + n' - n = n' by omega]
  | lt a b =>
    intro n n'
    simp only [Formula.bind, Term.bind_bind, show n + n' - n = n' by omega]
  | falsum => intro n n'; rfl
  | imp p q ihp ihq => intro n n'; simp only [Formula.bind, ihp, ihq]
  | and p q ihp ihq => intro n n'; simp only [Formula.bind, ihp, ihq]
  | or p q ihp ihq => intro n n'; simp only [Formula.bind, ihp, ihq]
  | all p ih =>
    intro n n'
    simp only [Formula.bind, ih (n + 1) (n' + 1), ← Nat.add_assoc, Nat.add_sub_add_right]
  | ex p ih =>
    intro n n'
    simp only [Formula.bind, ih (n + 1) (n' + 1), ← Nat.add_assoc, Nat.add_sub_add_right]
  | param j => intro n n'; simp only [Formula.bind, show n + n' - n = n' by omega]

theorem Formula.bind_congr {σ σ' πt πt' : ℕ → ℕ → Term} {πf πf' : ℕ → ℕ → Formula} :
    ∀ (f : Formula) (n : ℕ), (∀ m i, n ≤ m → i < m - n + f.scope → σ m i = σ' m i) →
      (∀ m j, πt m j = πt' m j) → (∀ m j, πf m j = πf' m j) →
      f.bind σ πt πf n = f.bind σ' πt' πf' n := by
  intro f
  induction f with
  | eq a b =>
    intro n h ht _
    simp only [Formula.bind]
    rw [Term.bind_congr a (fun i hi => h n i le_rfl (by simp [Formula.scope]; omega)) (ht n),
      Term.bind_congr b (fun i hi => h n i le_rfl (by simp [Formula.scope]; omega)) (ht n)]
  | lt a b =>
    intro n h ht _
    simp only [Formula.bind]
    rw [Term.bind_congr a (fun i hi => h n i le_rfl (by simp [Formula.scope]; omega)) (ht n),
      Term.bind_congr b (fun i hi => h n i le_rfl (by simp [Formula.scope]; omega)) (ht n)]
  | falsum => intro _ _ _ _; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n h ht hf
    simp only [Formula.bind]
    rw [ihp n (fun m i hm hi => h m i hm (by simp [Formula.scope]; omega)) ht hf,
      ihq n (fun m i hm hi => h m i hm (by simp [Formula.scope]; omega)) ht hf]
  | all p ih | ex p ih =>
    intro n h ht hf
    simp only [Formula.bind]
    rw [ih (n + 1) (fun m i hm hi => h m i (by omega) (by simp [Formula.scope]; omega)) ht hf]
  | param j => intro n _ _ hf; exact hf n j

theorem Formula.bind_var_param : ∀ (f : Formula) (n : ℕ),
    f.bind (fun _ i => .var i) (fun _ j => .param j) (fun _ j => .param j) n = f := by
  intro f
  induction f <;> simp_all [Formula.bind, Term.bind_var_param]

/-- A substitution that is the identity below the depth fixes a closed formula. -/
theorem Formula.bind_closed {f : Formula} (h : f.scope = 0) {σ : ℕ → ℕ → Term} (n : ℕ)
    (hσ : ∀ m i, n ≤ m → i < m - n → σ m i = .var i) :
    f.bind σ (fun _ j => .param j) (fun _ j => .param j) n = f := by
  rw [Formula.bind_congr (σ' := fun _ i => .var i) (πt' := fun _ j => .param j)
    (πf' := fun _ j => .param j) f n (fun m i hm hi => hσ m i hm (by omega))
    (fun _ _ => rfl) (fun _ _ => rfl), Formula.bind_var_param]

@[simp] theorem Formula.instantiate_closed {f : Formula} (h : f.scope = 0) (t : Term) :
    f.instantiate t = f :=
  Formula.bind_closed h 0 fun m i _ hi => by
    simp [Formula.substVar, show i < m by omega]

theorem Formula.shift_closed {f : Formula} (h : f.scope = 0) (b d : ℕ) : f.shift b d = f :=
  Formula.bind_closed h d fun m i hm hi => by simp [show ¬ m ≤ i by omega]

/-! ## Template arguments -/

theorem Term.noParam_iff : ∀ t : Term, t.noParam = true ↔ tNoParam t := by
  intro t
  induction t <;> simp_all [Term.noParam, tNoParam, and_assoc]

theorem Formula.noParam_iff : ∀ f : Formula, f.noParam = true ↔ fNoParam f := by
  intro f
  induction f <;> simp_all [Formula.noParam, fNoParam, Term.noParam_iff]

/-! ## Numerals and names -/

@[simp] theorem Term.scope_num (n : ℕ) : (Term.num n).scope = 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Term.num]
    split
    · rfl
    · have := ih (n / 2) (by omega)
      split <;> simp [Term.scope, Term.two, this]

@[simp] theorem Term.noParam_num (n : ℕ) : (Term.num n).noParam = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Term.num]
    split
    · rfl
    · have := ih (n / 2) (by omega)
      split <;> simp [Term.noParam, Term.two, this]

@[simp] theorem Term.ground_num (n : ℕ) : (Term.num n).ground = true := by
  simp [Term.ground]

@[simp] theorem Term.num_shift (n b d : ℕ) : (Term.num n).shift b d = Term.num n :=
  Term.shift_closed (Term.scope_num n) b d

@[simp] theorem Term.num_bind (n : ℕ) (σ : ℕ → Term) : (Term.num n).bind σ .param = Term.num n :=
  Term.bind_closed (Term.scope_num n) σ

theorem Term.scope_chunk (c : Bytes) : (chunk c).scope = 0 := by
  unfold chunk
  split <;> simp [Term.scope]

theorem Term.noParam_chunk (c : Bytes) : (chunk c).noParam = true := by
  unfold chunk
  split <;> simp [Term.noParam]

theorem scope_foldl_name : ∀ (cs : List Bytes) (t : Term), t.scope = 0 →
    (cs.foldl (fun t c => Term.cat t (chunk c)) t).scope = 0
  | [], t, h => h
  | c :: cs, t, h => scope_foldl_name cs _ (by simp [Term.scope, h, Term.scope_chunk])

theorem noParam_foldl_name : ∀ (cs : List Bytes) (t : Term), t.noParam = true →
    (cs.foldl (fun t c => Term.cat t (chunk c)) t).noParam = true
  | [], t, h => h
  | c :: cs, t, h => noParam_foldl_name cs _ (by simp [Term.noParam, h, Term.noParam_chunk])

@[simp] theorem Term.scope_name (s : Bytes) : (name s).scope = 0 :=
  scope_foldl_name _ _ (Term.scope_num 1)

@[simp] theorem Term.noParam_name (s : Bytes) : (name s).noParam = true :=
  noParam_foldl_name _ _ (Term.noParam_num 1)

@[simp] theorem Term.ground_name (s : Bytes) : (name s).ground = true := by
  simp [Term.ground]

@[simp] theorem Term.name_shift (s : Bytes) (b d : ℕ) : (name s).shift b d = name s :=
  Term.shift_closed (Term.scope_name s) b d

@[simp] theorem Term.name_bind (s : Bytes) (σ : ℕ → Term) : (name s).bind σ .param = name s :=
  Term.bind_closed (Term.scope_name s) σ

/-! ## Free slots and template arguments under substitution -/

@[simp] theorem Term.shift_var (b d i : ℕ) :
    (Term.var i).shift b d = if d ≤ i then .var (i + b) else .var i := rfl

theorem Term.scope_bind_le {σ π : ℕ → Term} {B : ℕ} : ∀ t : Term,
    (∀ i < t.scope, (σ i).scope ≤ B) → (∀ j, (π j).scope ≤ B) → (t.bind σ π).scope ≤ B := by
  intro t
  induction t with
  | var i => intro h _; exact h i (by simp [Term.scope])
  | zero => intro _ _; simp [Term.bind, Term.scope]
  | param j => intro _ h; exact h j
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    intro h hπ
    simp only [Term.bind, Term.scope]
    exact ih (fun i hi => h i (by simpa [Term.scope])) hπ
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu | inst t u iht ihu =>
    intro h hπ
    simp only [Term.bind, Term.scope, max_le_iff]
    exact ⟨iht (fun i hi => h i (by simp [Term.scope]; omega)) hπ,
      ihu (fun i hi => h i (by simp [Term.scope]; omega)) hπ⟩
  | good a b c e iha ihb ihc ihe =>
    intro h hπ
    simp only [Term.bind, Term.scope, max_le_iff]
    exact ⟨⟨iha (fun i hi => h i (by simp [Term.scope]; omega)) hπ,
      ihb (fun i hi => h i (by simp [Term.scope]; omega)) hπ⟩,
      ⟨ihc (fun i hi => h i (by simp [Term.scope]; omega)) hπ,
      ihe (fun i hi => h i (by simp [Term.scope]; omega)) hπ⟩⟩

/-- The free slots of a substitution instance: a variable `i` met under `j` binders must be
replaced by a term with at most `j + B` free slots. -/
theorem Formula.scope_bind_le {σ πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula} :
    ∀ (f : Formula) (n B : ℕ), (∀ j i, i < j + f.scope → (σ (n + j) i).scope ≤ j + B) →
      (∀ j k, (πt (n + j) k).scope ≤ j + B) → (∀ j k, (πf (n + j) k).scope ≤ j + B) →
      (f.bind σ πt πf n).scope ≤ B := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n B h ht _
    simp only [Formula.bind, Formula.scope, max_le_iff]
    exact ⟨Term.scope_bind_le a
        (fun i hi => by simpa using h 0 i (by simp [Formula.scope]; omega))
        (fun k => by simpa using ht 0 k),
      Term.scope_bind_le b
        (fun i hi => by simpa using h 0 i (by simp [Formula.scope]; omega))
        (fun k => by simpa using ht 0 k)⟩
  | falsum => intros; simp [Formula.bind, Formula.scope]
  | param j => intro n B _ _ hf; simpa [Formula.bind] using hf 0 j
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n B h ht hf
    simp only [Formula.bind, Formula.scope, max_le_iff]
    exact ⟨ihp n B (fun j i hi => h j i (by simp [Formula.scope]; omega)) ht hf,
      ihq n B (fun j i hi => h j i (by simp [Formula.scope]; omega)) ht hf⟩
  | all p ih | ex p ih =>
    intro n B h ht hf
    simp only [Formula.bind, Formula.scope]
    have := ih (n + 1) (B + 1)
      (fun j i hi => by
        have := h (j + 1) i (by simp [Formula.scope]; omega)
        rwa [show n + (j + 1) = n + 1 + j by omega, show j + 1 + B = j + (B + 1) by omega]
          at this)
      (fun j k => by
        have := ht (j + 1) k
        rwa [show n + (j + 1) = n + 1 + j by omega, show j + 1 + B = j + (B + 1) by omega]
          at this)
      (fun j k => by
        have := hf (j + 1) k
        rwa [show n + (j + 1) = n + 1 + j by omega, show j + 1 + B = j + (B + 1) by omega]
          at this)
    omega

theorem Term.scope_shift_le (t : Term) (b d : ℕ) : (t.shift b d).scope ≤ t.scope + b := by
  unfold Term.shift
  refine Term.scope_bind_le t (fun i hi => ?_) (fun j => by simp [Term.scope])
  split <;> simp [Term.scope] <;> omega

theorem Formula.scope_instantiate_le {f : Formula} {t : Term} {B : ℕ} (hf : f.scope ≤ B + 1)
    (ht : t.scope = 0) : (f.instantiate t).scope ≤ B := by
  unfold Formula.instantiate Formula.subst
  refine Formula.scope_bind_le f 0 B (fun j i hi => ?_) (fun _ _ => by simp [Term.scope])
    (fun _ _ => by simp [Formula.scope])
  simp only [Nat.zero_add, Formula.substVar]
  split_ifs <;> simp_all [Term.scope, Term.shift_closed ht] <;> omega

theorem Formula.scope_many_le {f : Formula} {args : List Term} {B : ℕ}
    (hf : f.scope ≤ args.length) (ha : ∀ t ∈ args, t.scope ≤ B) : (f.many args).scope ≤ B := by
  unfold Formula.many
  refine Formula.scope_bind_le f 0 B (fun j i hi => ?_) (fun _ _ => by simp [Term.scope])
    (fun _ _ => by simp [Formula.scope])
  simp only [Nat.zero_add, Formula.manyVar]
  split_ifs with hij
  · simp [Term.scope]; omega
  · have hlt : i - j < args.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    have := Term.scope_shift_le args[i - j] j 0
    have := ha _ (List.getElem_mem hlt)
    simp only
    omega

theorem Term.noParam_bind {σ π : ℕ → Term} : ∀ t : Term, t.noParam = true →
    (∀ i, (σ i).noParam = true) → (t.bind σ π).noParam = true := by
  intro t
  induction t <;> simp_all [Term.bind, Term.noParam]

theorem Formula.noParam_bind {σ πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula} :
    ∀ (f : Formula) (n : ℕ), f.noParam = true → (∀ m i, (σ m i).noParam = true) →
      (f.bind σ πt πf n).noParam = true := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n hf hσ
    simp only [Formula.noParam, Bool.and_eq_true] at hf
    simp only [Formula.bind, Formula.noParam, Bool.and_eq_true]
    exact ⟨Term.noParam_bind a hf.1 (hσ n), Term.noParam_bind b hf.2 (hσ n)⟩
  | falsum => intros; rfl
  | param j => intro n hf; simp [Formula.noParam] at hf
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n hf hσ
    simp only [Formula.noParam, Bool.and_eq_true] at hf
    simp only [Formula.bind, Formula.noParam, Bool.and_eq_true]
    exact ⟨ihp n hf.1 hσ, ihq n hf.2 hσ⟩
  | all p ih | ex p ih => intro n hf hσ; exact ih (n + 1) hf hσ

theorem Term.noParam_shift {t : Term} (h : t.noParam = true) (b d : ℕ) :
    (t.shift b d).noParam = true :=
  Term.noParam_bind t h fun i => by split <;> rfl

theorem Formula.noParam_instantiate {f : Formula} {t : Term} (hf : f.noParam = true)
    (ht : t.noParam = true) : (f.instantiate t).noParam = true :=
  Formula.noParam_bind f 0 hf fun m i => by
    simp only [Formula.substVar]
    split_ifs <;> first | rfl | exact Term.noParam_shift ht _ _

theorem Formula.noParam_many {f : Formula} {args : List Term} (hf : f.noParam = true)
    (ha : ∀ t ∈ args, t.noParam = true) : (f.many args).noParam = true :=
  Formula.noParam_bind f 0 hf fun m i => by
    simp only [Formula.manyVar]
    split_ifs
    · rfl
    · split
      · rename_i t ht
        exact Term.noParam_shift (ha t (List.mem_of_getElem? ht)) _ _
      · rfl

@[simp] theorem Formula.scope_num_lt (j k : ℕ) :
    (Formula.lt (Term.num j) (Term.num k)).scope = 0 := by simp [Formula.scope]

@[simp] theorem Formula.noParam_num_lt (j k : ℕ) :
    (Formula.lt (Term.num j) (Term.num k)).noParam = true := by simp [Formula.noParam]

end CDEBot.Lob
