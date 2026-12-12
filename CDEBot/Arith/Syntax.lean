import CDEBot.Statements

/-!
# Ordinary syntax and free slots (M17b)

Syntactic facts about the surface formulas that the graph translation produces, used to show that
a translated formula is an ordinary Foundation sentence (`Claims.toSemiformula` succeeds on its
lowering):

* `Formula.ordTerms`: every term is ordinary (`0, S, +, ·` over variables) and there is no template
  argument; preserved by `bind` with ordinary replacements, by the lowering and by the graph
  translation (`ordTerms_tr`);
* free slots of substitution instances (`Formula.scope_bind_le` and its instances), of value graphs
  (`scope_graph`) and of graph translations (`scope_tr`);
* `toSemiformula_isSome`: an ordinary formula with free slots below `n` is a Foundation formula
  with `n` bound variables, and conversely (`ordinary_of_toSemiformula`).

`Arith` may not import `Lob`, so the free-slot lemmas of `Lob/Syntax.lean` are restated here.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims

/-! ## Ordinary terms throughout -/

/-- Every term of the formula is ordinary, and it has no template argument. Unlike
`Formula.ordinary`, the connectives `<, ∧, ∨, ∃` are allowed (the lowering removes them). -/
def _root_.CDEBot.Surface.Formula.ordTerms : Formula → Bool
  | .eq a b | .lt a b => a.ordinary && b.ordinary
  | .falsum => true
  | .imp p q | .and p q | .or p q => p.ordTerms && q.ordTerms
  | .all p | .ex p => p.ordTerms
  | .param _ => false

theorem Term.ordinary_bind {σ π : ℕ → Term} : ∀ t : Term, t.ordinary = true →
    (∀ i, (σ i).ordinary = true) → (t.bind σ π).ordinary = true := by
  intro t
  induction t <;> simp_all [Term.bind, Term.ordinary]

theorem Term.ordinary_of_bind {σ : ℕ → Term} : ∀ t : Term,
    (t.bind σ .param).ordinary = true → t.ordinary = true := by
  intro t
  induction t <;> simp_all [Term.bind, Term.ordinary]

theorem Term.ordinary_shift {t : Term} (h : t.ordinary = true) (b d : ℕ) :
    (t.shift b d).ordinary = true :=
  Term.ordinary_bind t h fun i => by split <;> rfl

theorem Term.ordinary_of_shift {t : Term} {b d : ℕ} (h : (t.shift b d).ordinary = true) :
    t.ordinary = true :=
  Term.ordinary_of_bind t h

@[simp] theorem Term.ordinary_num (n : ℕ) : (Term.num n).ordinary = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Term.num]
    split
    · rfl
    · have := ih (n / 2) (by omega)
      simp only [Term.ordinary, Term.two, this, Bool.and_true, Bool.true_and]
      split <;> rfl

@[simp] theorem Term.scope_num (n : ℕ) : (Term.num n).scope = 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Term.num]
    split
    · rfl
    · have := ih (n / 2) (by omega)
      split <;> simp [Term.scope, Term.two, this]

theorem Formula.ordTerms_bind {σ πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula} :
    ∀ (f : Formula) (n : ℕ), f.ordTerms = true → (∀ m i, (σ m i).ordinary = true) →
      (f.bind σ πt πf n).ordTerms = true := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n hf hσ
    simp only [Formula.ordTerms, Bool.and_eq_true] at hf
    simp only [Formula.bind, Formula.ordTerms, Bool.and_eq_true]
    exact ⟨Term.ordinary_bind a hf.1 (hσ n), Term.ordinary_bind b hf.2 (hσ n)⟩
  | falsum => intros; rfl
  | param j => intro n hf; simp [Formula.ordTerms] at hf
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n hf hσ
    simp only [Formula.ordTerms, Bool.and_eq_true] at hf
    simp only [Formula.bind, Formula.ordTerms, Bool.and_eq_true]
    exact ⟨ihp n hf.1 hσ, ihq n hf.2 hσ⟩
  | all p ih | ex p ih => intro n hf hσ; exact ih (n + 1) hf hσ

theorem Formula.ordTerms_shift {f : Formula} (h : f.ordTerms = true) (b d : ℕ) :
    (f.shift b d).ordTerms = true :=
  Formula.ordTerms_bind f d h fun _ _ => by split <;> rfl

theorem Formula.ordTerms_instantiate {f : Formula} {t : Term} (hf : f.ordTerms = true)
    (ht : t.ordinary = true) : (f.instantiate t).ordTerms = true :=
  Formula.ordTerms_bind f 0 hf fun m i => by
    simp only [Formula.substVar]
    split_ifs <;> first | rfl | exact Term.ordinary_shift ht _ _

theorem Formula.ordTerms_many {f : Formula} {args : List Term} (hf : f.ordTerms = true)
    (ha : ∀ t ∈ args, t.ordinary = true) : (f.many args).ordTerms = true :=
  Formula.ordTerms_bind f 0 hf fun m i => by
    simp only [Formula.manyVar]
    split_ifs
    · rfl
    · split
      · rename_i t ht
        exact Term.ordinary_shift (ha t (List.mem_of_getElem? ht)) _ _
      · rfl

@[simp] theorem Formula.ordTerms_existn (L : ℕ) (f : Formula) :
    (Formula.existn L f).ordTerms = f.ordTerms := by
  induction L generalizing f with
  | zero => rfl
  | succ L ih => simp only [Formula.existn, ih, Formula.ordTerms]

/-- The lowering of a formula with ordinary terms is an ordinary formula. -/
theorem Formula.ordinary_lower : ∀ f : Formula, f.ordTerms = true → f.lower.ordinary = true := by
  intro f
  induction f with
  | eq a b => intro h; simpa [Formula.lower, Formula.ordinary, Formula.ordTerms] using h
  | lt a b =>
    intro h
    simp only [Formula.ordTerms, Bool.and_eq_true] at h
    simp [Formula.lower, Formula.neg, Formula.ordinary, Term.ordinary,
      Term.ordinary_shift h.1, Term.ordinary_shift h.2]
  | falsum => intro; rfl
  | param j => intro h; simp [Formula.ordTerms] at h
  | imp p q ihp ihq =>
    intro h
    simp only [Formula.ordTerms, Bool.and_eq_true] at h
    simp [Formula.lower, Formula.ordinary, ihp h.1, ihq h.2]
  | and p q ihp ihq =>
    intro h
    simp only [Formula.ordTerms, Bool.and_eq_true] at h
    simp [Formula.lower, Formula.lconj, Formula.neg, Formula.ordinary, ihp h.1, ihq h.2]
  | or p q ihp ihq =>
    intro h
    simp only [Formula.ordTerms, Bool.and_eq_true] at h
    simp [Formula.lower, Formula.neg, Formula.ordinary, ihp h.1, ihq h.2]
  | all p ih => intro h; simpa [Formula.lower, Formula.ordinary] using ih h
  | ex p ih => intro h; simpa [Formula.lower, Formula.neg, Formula.ordinary] using ih h

/-- Conversely, a formula whose lowering is ordinary has ordinary terms. -/
theorem Formula.ordTerms_of_lower : ∀ f : Formula, f.lower.ordinary = true → f.ordTerms = true := by
  intro f
  induction f with
  | eq a b => intro h; simpa [Formula.lower, Formula.ordinary, Formula.ordTerms] using h
  | lt a b =>
    intro h
    simp only [Formula.lower, Formula.neg, Formula.ordinary, Term.ordinary, Bool.and_eq_true,
      Bool.and_true] at h
    simp [Formula.ordTerms, Term.ordinary_of_shift h.1, Term.ordinary_of_shift h.2]
  | falsum => intro; rfl
  | param j => intro h; simp [Formula.lower, Formula.ordinary] at h
  | imp p q ihp ihq =>
    intro h
    simp only [Formula.lower, Formula.ordinary, Bool.and_eq_true] at h
    simp [Formula.ordTerms, ihp h.1, ihq h.2]
  | and p q ihp ihq =>
    intro h
    simp only [Formula.lower, Formula.lconj, Formula.neg, Formula.ordinary, Bool.and_eq_true,
      Bool.and_true] at h
    simp [Formula.ordTerms, ihp h.1, ihq h.2]
  | or p q ihp ihq =>
    intro h
    simp only [Formula.lower, Formula.neg, Formula.ordinary, Bool.and_eq_true,
      Bool.and_true] at h
    simp [Formula.ordTerms, ihp h.1, ihq h.2]
  | all p ih => intro h; simpa [Formula.ordTerms] using ih (by simpa [Formula.lower,
      Formula.ordinary] using h)
  | ex p ih => intro h; simpa [Formula.ordTerms] using ih (by simpa [Formula.lower, Formula.neg,
      Formula.ordinary] using h)

/-! ## Free slots of substitution instances -/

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

theorem Formula.scope_shift_le (f : Formula) (b d : ℕ) : (f.shift b d).scope ≤ f.scope + b := by
  unfold Formula.shift
  refine Formula.scope_bind_le f d _ (fun j i hi => ?_) (fun _ _ => by simp [Term.scope])
    (fun _ _ => by simp [Formula.scope])
  split <;> simp [Term.scope] <;> omega

theorem Formula.scope_instantiate_le {f : Formula} {t : Term} {B : ℕ} (hf : f.scope ≤ B + 1)
    (ht : t.scope ≤ B) : (f.instantiate t).scope ≤ B := by
  unfold Formula.instantiate Formula.subst
  refine Formula.scope_bind_le f 0 B (fun j i hi => ?_) (fun _ _ => by simp [Term.scope])
    (fun _ _ => by simp [Formula.scope])
  simp only [Nat.zero_add, Formula.substVar]
  split_ifs <;> (try simp only [true_and, Nat.add_zero] at *) <;> first
    | (have := Term.scope_shift_le t j 0; omega)
    | (simp only [Term.scope]; omega)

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

@[simp] theorem Formula.scope_existn (L : ℕ) (f : Formula) :
    (Formula.existn L f).scope = f.scope - L := by
  induction L generalizing f with
  | zero => rfl
  | succ L ih => simp only [Formula.existn, ih, Formula.scope]; omega

theorem Formula.scope_lower_le : ∀ f : Formula, f.lower.scope ≤ f.scope := by
  intro f
  induction f with
  | eq a b => exact le_rfl
  | lt a b =>
    have ha := Term.scope_shift_le a 1 0
    have hb := Term.scope_shift_le b 1 0
    simp only [Formula.lower, Formula.neg, Formula.scope, Term.scope]
    omega
  | falsum | param _ => exact le_rfl
  | imp p q ihp ihq | or p q ihp ihq =>
    simp only [Formula.lower, Formula.neg, Formula.scope]; omega
  | and p q ihp ihq => simp only [Formula.lower, Formula.lconj, Formula.neg, Formula.scope]; omega
  | all p ih => simp only [Formula.lower, Formula.scope]; omega
  | ex p ih => simp only [Formula.lower, Formula.neg, Formula.scope]; omega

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

theorem Term.noParam_of_ordinary : ∀ {t : Term}, t.ordinary = true → t.noParam = true := by
  intro t h
  induction t <;> simp_all [Term.ordinary, Term.noParam]

/-! ## Value graphs and the graph translation -/

/-- The free slots and the ordinary terms of a value-graph node, from those of its children and
its core. -/
theorem scope_graphNode {children : List Formula} {core : Formula} {s : ℕ}
    (hc : ∀ g ∈ children, g.scope ≤ s + 1) (hcore : core.scope ≤ children.length + 1) :
    (graphNode children core).scope ≤ s + 1 := by
  unfold graphNode
  dsimp only
  rw [Formula.scope_existn]
  suffices h : ∀ l : List (Formula × ℕ), (∀ p ∈ l, p.1 ∈ children ∧ p.2 < children.length) →
      (l.foldr (fun p acc => .and ((p.1.shift (children.length + 1) 1).instantiate
        (.var (children.length - 1 - p.2))) acc) core).scope ≤ s + 1 + children.length by
    have := h children.zipIdx fun p hp => by
      obtain ⟨g, i⟩ := p
      have := List.mem_zipIdx hp
      simp only [Nat.zero_add] at this
      exact ⟨by simpa using this.2.2 ▸ List.getElem_mem this.2.1, this.2.1⟩
    omega
  intro l hl
  induction l with
  | nil => simp only [List.foldr_nil]; omega
  | cons p l ih =>
    obtain ⟨g, i⟩ := p
    simp only [List.foldr_cons, Formula.scope, max_le_iff]
    refine ⟨?_, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨hg, hi⟩ := hl (g, i) List.mem_cons_self
    have h1 := hc g hg
    have h2 := Formula.scope_shift_le g (children.length + 1) 1
    refine Formula.scope_instantiate_le (B := s + children.length + 1) ?_ ?_ |>.trans (by omega)
    · omega
    · simp [Term.scope]; omega

theorem ordTerms_graphNode {children : List Formula} {core : Formula}
    (hc : ∀ g ∈ children, g.ordTerms = true) (hcore : core.ordTerms = true) :
    (graphNode children core).ordTerms = true := by
  unfold graphNode
  dsimp only
  rw [Formula.ordTerms_existn]
  suffices h : ∀ l : List (Formula × ℕ), (∀ p ∈ l, p.1 ∈ children) →
      (l.foldr (fun p acc => .and ((p.1.shift (children.length + 1) 1).instantiate
        (.var (children.length - 1 - p.2))) acc) core).ordTerms = true by
    exact h children.zipIdx fun p hp => by
      obtain ⟨g, i⟩ := p
      have := List.mem_zipIdx hp
      simp only [Nat.zero_add] at this
      simpa using this.2.2 ▸ List.getElem_mem this.2.1
  intro l hl
  induction l with
  | nil => simpa using hcore
  | cons p l ih =>
    obtain ⟨g, i⟩ := p
    simp only [List.foldr_cons, Formula.ordTerms, Bool.and_eq_true]
    exact ⟨Formula.ordTerms_instantiate
      (Formula.ordTerms_shift (hc g (hl _ List.mem_cons_self)) _ _)
      rfl, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩

/-- Free slots of the registry entries, as `GroundSpec` bounds them. -/
def ScopeBound (gs : List Formula) : Prop := ∀ n < 8, (graphAt gs n).scope ≤ graphArity.getD n 0

theorem scope_registry {gs : List Formula} (h : ScopeBound gs) {n : ℕ} (hn : n < 8)
    {args : List Term} (hlen : args.length = graphArity.getD n 0) {B : ℕ}
    (ha : ∀ t ∈ args, t.scope ≤ B) : (registry gs n args).scope ≤ B :=
  Formula.scope_many_le (by have := h n hn; unfold graphAt at this; omega) ha

/-- A value graph has the term's free slots, moved up by one, and its value slot. -/
theorem scope_graph {gs : List Formula} (h : ScopeBound gs) :
    ∀ t : Term, (graph gs t).scope ≤ t.scope + 1 := by
  intro t
  induction t with
  | var i => simp [graph, Formula.scope, Term.scope]
  | zero => simp [graph, Formula.scope, Term.scope]
  | param _ => simp [graph, Formula.scope]
  | succ a ih =>
    refine scope_graphNode (s := a.scope) (by simpa using ih) ?_ |>.trans (by simp [Term.scope])
    simp [Formula.scope, Term.scope]
  | add a b iha ihb | mul a b iha ihb =>
    refine scope_graphNode (s := max a.scope b.scope) ?_ ?_ |>.trans (by simp [Term.scope])
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl) <;> omega
    · simp [Formula.scope, Term.scope]
  | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    refine scope_graphNode (s := max a.scope b.scope) ?_ ?_ |>.trans (by simp [Term.scope])
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl) <;> omega
    · refine scope_registry h (by decide) rfl ?_
      simp [Term.scope]
  | dec a ih | len a ih | d a ih | beta a ih =>
    refine scope_graphNode (s := a.scope) (by simpa using ih) ?_ |>.trans (by simp [Term.scope])
    refine scope_registry h (by decide) rfl ?_
    simp [Term.scope]
  | good a b c e iha ihb ihc ihe =>
    refine scope_graphNode (s := max (max a.scope b.scope) (max c.scope e.scope)) ?_ ?_
      |>.trans (by simp [Term.scope])
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl | rfl | rfl) <;> omega
    · refine scope_registry h (by decide) rfl ?_
      simp [Term.scope]

theorem ordTerms_registry {gs : List Formula} (h : ∀ n < 8, (graphAt gs n).ordTerms = true)
    {n : ℕ} (hn : n < 8) {args : List Term} (ha : ∀ t ∈ args, t.ordinary = true) :
    (registry gs n args).ordTerms = true :=
  Formula.ordTerms_many (h n hn) ha

theorem ordTerms_graph {gs : List Formula} (h : ∀ n < 8, (graphAt gs n).ordTerms = true) :
    ∀ t : Term, (graph gs t).ordTerms = true := by
  intro t
  induction t with
  | var i | zero => rfl
  | param _ => rfl
  | succ a ih => exact ordTerms_graphNode (by simpa using ih) rfl
  | add a b iha ihb | mul a b iha ihb =>
    refine ordTerms_graphNode ?_ rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl) <;> assumption
  | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    refine ordTerms_graphNode ?_ (ordTerms_registry h (by decide) (by simp [Term.ordinary]))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl) <;> assumption
  | dec a ih | len a ih | d a ih | beta a ih =>
    exact ordTerms_graphNode (by simpa using ih)
      (ordTerms_registry h (by decide) (by simp [Term.ordinary]))
  | good a b c e iha ihb ihc ihe =>
    refine ordTerms_graphNode ?_ (ordTerms_registry h (by decide) (by simp [Term.ordinary]))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl) <;> assumption

/-- The graph translation of an atom with sides `a, b` and relation `core`. -/
theorem scope_trAtom {gs : List Formula} (h : ScopeBound gs) (a b : Term) {core : Formula}
    (hcore : core.scope ≤ 2) :
    (Formula.existn 2 (.and (((graph gs a).shift 2 1).instantiate (.var 1))
      (.and (((graph gs b).shift 2 1).instantiate (.var 0)) core))).scope ≤
        max a.scope b.scope := by
  rw [Formula.scope_existn]
  have ha := scope_graph h a
  have hb := scope_graph h b
  have ha' := Formula.scope_shift_le (graph gs a) 2 1
  have hb' := Formula.scope_shift_le (graph gs b) 2 1
  have h1 := Formula.scope_instantiate_le (f := (graph gs a).shift 2 1) (t := .var 1)
    (B := max a.scope b.scope + 2) (by omega) (by simp [Term.scope])
  have h2 := Formula.scope_instantiate_le (f := (graph gs b).shift 2 1) (t := .var 0)
    (B := max a.scope b.scope + 2) (by omega) (by simp [Term.scope])
  simp only [Formula.scope]
  omega

/-- The graph translation adds no free slot. -/
theorem scope_tr {gs : List Formula} (h : ScopeBound gs) :
    ∀ f : Formula, (tr gs f).scope ≤ f.scope := by
  intro f
  induction f with
  | eq a b => exact scope_trAtom h a b (by simp [Formula.scope, Term.scope])
  | lt a b => exact scope_trAtom h a b (by simp [Formula.scope, Term.scope])
  | falsum | param _ => exact le_rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq => simp only [tr, Formula.scope]; omega
  | all p ih | ex p ih => simp only [tr, Formula.scope]; omega

theorem ordTerms_tr {gs : List Formula} (h : ∀ n < 8, (graphAt gs n).ordTerms = true) :
    ∀ f : Formula, f.noParam = true → (tr gs f).ordTerms = true := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro _
    simp only [tr, Formula.ordTerms_existn, Formula.ordTerms, Bool.and_eq_true]
    exact ⟨Formula.ordTerms_instantiate (Formula.ordTerms_shift (ordTerms_graph h a) _ _) rfl,
      Formula.ordTerms_instantiate (Formula.ordTerms_shift (ordTerms_graph h b) _ _) rfl,
      rfl, rfl⟩
  | falsum => intro; rfl
  | param _ => intro hf; simp [Formula.noParam] at hf
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro hf
    simp only [Formula.noParam, Bool.and_eq_true] at hf
    simp [tr, Formula.ordTerms, ihp hf.1, ihq hf.2]
  | all p ih | ex p ih => intro hf; exact ih hf

/-! ## Ordinary formulas as Foundation formulas -/

theorem toSemiterm_isSome {n : ℕ} : ∀ t : Term, t.ordinary = true → t.scope ≤ n →
    (toSemiterm n t).isSome = true
  | .var i, _, h => by
    simp [toSemiterm, show i < n by simp only [Term.scope] at h; omega]
  | .zero, _, _ => rfl
  | .succ a, ho, hs => by
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp
      (toSemiterm_isSome a ho (by simpa [Term.scope] using hs))
    simp [toSemiterm, hτ]
  | .add a b, ho, hs => by
    simp only [Term.ordinary, Bool.and_eq_true] at ho
    simp only [Term.scope, max_le_iff] at hs
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (toSemiterm_isSome a ho.1 hs.1)
    obtain ⟨τ', hτ'⟩ := Option.isSome_iff_exists.mp (toSemiterm_isSome b ho.2 hs.2)
    simp [toSemiterm, hτ, hτ']
  | .mul a b, ho, hs => by
    simp only [Term.ordinary, Bool.and_eq_true] at ho
    simp only [Term.scope, max_le_iff] at hs
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (toSemiterm_isSome a ho.1 hs.1)
    obtain ⟨τ', hτ'⟩ := Option.isSome_iff_exists.mp (toSemiterm_isSome b ho.2 hs.2)
    simp [toSemiterm, hτ, hτ']
  | .cat _ _, ho, _ | .dec _, ho, _ | .len _, ho, _ | .quot _ _, ho, _ | .d _, ho, _
  | .inst _ _, ho, _ | .beta _, ho, _ | .good _ _ _ _, ho, _ | .param _, ho, _ => by
    simp [Term.ordinary] at ho

theorem toSemiformula_isSome : ∀ (f : Formula) (n : ℕ), f.ordinary = true → f.scope ≤ n →
    (toSemiformula n f).isSome = true
  | .eq a b, n, ho, hs => by
    simp only [Formula.ordinary, Bool.and_eq_true] at ho
    simp only [Formula.scope, max_le_iff] at hs
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (toSemiterm_isSome a ho.1 hs.1)
    obtain ⟨τ', hτ'⟩ := Option.isSome_iff_exists.mp (toSemiterm_isSome b ho.2 hs.2)
    simp [toSemiformula, hτ, hτ']
  | .falsum, _, _, _ => rfl
  | .imp p q, n, ho, hs => by
    simp only [Formula.ordinary, Bool.and_eq_true] at ho
    simp only [Formula.scope, max_le_iff] at hs
    obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp (toSemiformula_isSome p n ho.1 hs.1)
    obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.mp (toSemiformula_isSome q n ho.2 hs.2)
    simp [toSemiformula, hφ, hψ]
  | .all p, n, ho, hs => by
    simp only [Formula.ordinary] at ho
    simp only [Formula.scope] at hs
    obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp (toSemiformula_isSome p (n + 1) ho (by omega))
    simp [toSemiformula, hφ]
  | .lt _ _, _, ho, _ | .and _ _, _, ho, _ | .or _ _, _, ho, _ | .ex _, _, ho, _
  | .param _, _, ho, _ => by simp [Formula.ordinary] at ho

theorem ordinary_of_toSemiterm {n : ℕ} : ∀ {t : Term} {τ}, toSemiterm n t = some τ →
    t.ordinary = true ∧ t.scope ≤ n
  | .var i, _, h => by
    simp only [toSemiterm] at h
    split at h
    · exact ⟨rfl, by simp only [Term.scope]; omega⟩
    · simp at h
  | .zero, _, _ => ⟨rfl, by simp [Term.scope]⟩
  | .succ a, _, h => by
    simp only [toSemiterm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨τ, hτ, -⟩ := h
    simpa [Term.ordinary, Term.scope] using ordinary_of_toSemiterm hτ
  | .add a b, _, h | .mul a b, _, h => by
    simp only [toSemiterm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨τ, hτ, τ', hτ', -⟩ := h
    have := ordinary_of_toSemiterm hτ
    have := ordinary_of_toSemiterm hτ'
    simp only [Term.ordinary, Term.scope, Bool.and_eq_true, max_le_iff]
    tauto
  | .cat _ _, _, h | .dec _, _, h | .len _, _, h | .quot _ _, _, h | .d _, _, h
  | .inst _ _, _, h | .beta _, _, h | .good _ _ _ _, _, h | .param _, _, h => by
    simp [toSemiterm] at h

theorem ordinary_of_toSemiformula : ∀ {f : Formula} {n : ℕ} {φ}, toSemiformula n f = some φ →
    f.ordinary = true ∧ f.scope ≤ n
  | .eq a b, _, _, h => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨τ, hτ, τ', hτ', -⟩ := h
    have := ordinary_of_toSemiterm hτ
    have := ordinary_of_toSemiterm hτ'
    simp only [Formula.ordinary, Formula.scope, Bool.and_eq_true, max_le_iff]
    tauto
  | .falsum, _, _, _ => ⟨rfl, by simp [Formula.scope]⟩
  | .imp p q, _, _, h => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨φ, hφ, ψ, hψ, -⟩ := h
    have := ordinary_of_toSemiformula hφ
    have := ordinary_of_toSemiformula hψ
    simp only [Formula.ordinary, Formula.scope, Bool.and_eq_true, max_le_iff]
    tauto
  | .all p, _, _, h => by
    simp only [toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨φ, hφ, -⟩ := h
    have := ordinary_of_toSemiformula hφ
    simp only [Formula.ordinary, Formula.scope]
    exact ⟨this.1, by omega⟩
  | .lt _ _, _, _, h | .and _ _, _, _, h | .or _ _, _, _, h | .ex _, _, _, h
  | .param _, _, _, h => by simp [toSemiformula] at h

/-- A formula with ordinary terms and free slots below `n` lowers to a Foundation formula with `n`
bound variables. -/
theorem toSemiformula_lower_isSome {f : Formula} {n : ℕ} (ho : f.ordTerms = true)
    (hs : f.scope ≤ n) : ∃ φ, toSemiformula n f.lower = some φ :=
  Option.isSome_iff_exists.mp
    (toSemiformula_isSome _ n (Formula.ordinary_lower f ho) ((Formula.scope_lower_le f).trans hs))

theorem ordTerms_of_toSemiformula_lower {f : Formula} {n : ℕ} {φ}
    (h : toSemiformula n f.lower = some φ) : f.ordTerms = true :=
  Formula.ordTerms_of_lower f (ordinary_of_toSemiformula h).1

end CDEBot.Arith
