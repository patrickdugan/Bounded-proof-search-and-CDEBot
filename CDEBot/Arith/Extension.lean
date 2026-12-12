import CDEBot.Arith.Graph

/-!
# The definitional extension by the ground symbols (M17b, Appendix B)

Let `gs` be a graph provider (`Claims.GraphProvider`). In every model `M` of PA its laws give:

* from totality, functions `provOps M gs` whose graphs are the registry entries
  (`realizes`);
* from the numeral law and single-valuedness, these functions take the standard values at
  numerals, so a ground term denotes the numeral of its standard value (`tval_ground`).

With the value-graph semantics of `Graph.lean`, soundness and completeness then give the two
frozen statements of M17b:

* `valueGraphUnique`: PA proves `∃!v D_S(v)` for every ground term `S`;
* `translation15`: PA proves the translation identity (15), `(F[S/x])° ↔ F°[n̄/x]` with
  `n = teval S`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims
open CDEBot.Interpreter FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Universal closures and the totality law -/

section Total

variable {M : Type*} [ORingStructure M] (o : Ops M)

theorem sat_foralln (ρ : ℕ → M) (k : ℕ) (f : Formula) :
    sat o ρ (foralln k f) ↔ ∀ σ : ℕ → M, (∀ j, σ (j + k) = ρ j) → sat o σ f := by
  induction k generalizing f with
  | zero => exact ⟨fun h σ hσ => by rwa [show σ = ρ from funext hσ], fun h => h ρ fun _ => rfl⟩
  | succ k ih =>
    rw [foralln, ih]
    simp only [sat]
    constructor
    · intro h σ hσ
      have := h (fun j => σ (j + 1)) (fun j => by rw [← hσ j]; exact congrArg σ (by omega)) (σ 0)
      convert this using 2
      funext i
      rcases i with _ | i <;> rfl
    · intro h σ hσ x
      exact h (cons x σ) fun j => by
        rw [← hσ j, show j + (k + 1) = j + k + 1 by omega, cons_succ]

theorem map_range_eq {α : Type*} (xs : List α) (f : ℕ → α)
    (h : ∀ (i : ℕ) (hi : i < xs.length), f i = xs[i]) : (List.range xs.length).map f = xs :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [h i h2]

/-- The assignment that reads `xs` under its last `xs.length` binders, outermost first. -/
def revAssign (xs : List M) : ℕ → M := fun j => if j < xs.length then xs.reverse.getD j 0 else 0

theorem revAssign_sub (xs : List M) {i : ℕ} (hi : i < xs.length) :
    revAssign xs (xs.length - 1 - i) = xs[i] := by
  unfold revAssign
  simp only [show xs.length - 1 - i < xs.length by omega, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
  simp only [Option.getD_some]
  congr 1
  omega

/-- **Totality in a model**: if the totality sentence of a graph `G` with `k` inputs holds, then
`G` defines a function of its inputs. -/
theorem existsUnique_of_total {G : Formula} {k : ℕ} (hG : G.scope ≤ k + 1)
    (h : sat o (fun _ => 0) (totalForm G k)) (xs : List M) (hxs : xs.length = k) :
    ∃! y, sat o (envM (xs ++ [y])) G := by
  subst hxs
  rw [totalForm, sat_foralln] at h
  have h := h (revAssign xs) fun j => by simp [revAssign]
  simp only [sat] at h
  obtain ⟨y, h1, h2⟩ := h
  have e1 : ((List.range xs.length).map (fun i => Term.var (xs.length - i)) ++ [Term.var 0]).map
      (tval o (cons y (revAssign xs))) = xs ++ [y] := by
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    refine map_range_eq xs _ fun i hi => ?_
    simp only [Function.comp_apply, tval]
    rw [cons_pos _ _ (by omega), show xs.length - i - 1 = xs.length - 1 - i by omega,
      revAssign_sub xs hi]
  have e2 : ∀ y', ((List.range xs.length).map (fun i => Term.var (xs.length + 1 - i)) ++
      [Term.var 0]).map (tval o (cons y' (cons y (revAssign xs)))) = xs ++ [y'] := by
    intro y'
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    refine map_range_eq xs _ fun i hi => ?_
    simp only [Function.comp_apply, tval]
    rw [cons_pos _ _ (by omega), cons_pos _ _ (by omega),
      show xs.length + 1 - i - 1 - 1 = xs.length - 1 - i by omega, revAssign_sub xs hi]
  rw [sat_many_env o _ _ _ (by simpa using hG), e1] at h1
  refine ⟨y, h1, fun y' hy' => ?_⟩
  have := h2 y'
  rw [sat_many_env o _ _ _ (by simpa using hG), e2] at this
  simpa [sat, tval] using this hy'

end Total

/-! ## The functions defined by a graph provider -/

section Provider

variable (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {gs : List Formula}

/-- The value of registry entry `n` at the inputs `xs`: the value its graph defines. -/
noncomputable def provOp (gs : List Formula) (n : ℕ) (xs : List M) : M :=
  Classical.epsilon fun v => sat (Ops.zero M) (envM (xs ++ [v])) (graphAt gs n)

/-- The ground symbols read by the functions the registry defines. -/
noncomputable def provOps (gs : List Formula) : Ops M where
  cat a b := provOp M gs 0 [a, b]
  dec a := provOp M gs 1 [a]
  len a := provOp M gs 2 [a]
  quot a b := provOp M gs 3 [a, b]
  d a := provOp M gs 4 [a]
  inst a b := provOp M gs 5 [a, b]
  beta a := provOp M gs 6 [a]
  good a b c e := provOp M gs 7 [a, b, c, e]

variable {M}

theorem ordTerms_of_provider (hP : GraphProvider gs) {n : ℕ} (hn : n < 8) :
    (graphAt gs n).ordTerms = true := by
  obtain ⟨σ, h⟩ := hP.ordinary n hn
  exact ordTerms_of_toSemiformula_lower h

theorem arity_eq {n : ℕ} (hn : n < 8) : graphArity.getD n 0 = graphInputs n + 1 := by
  unfold graphInputs
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- Registry entry `n` holds exactly at the value `provOp` picks. -/
theorem provOp_spec (hP : GraphProvider gs) {n : ℕ} (hn : n < 8) (xs : List M)
    (hxs : xs.length = graphInputs n) (o : Ops M) (v : M) :
    sat o (envM (xs ++ [v])) (graphAt gs n) ↔ v = provOp M gs n xs := by
  rw [sat_ops_congr o (Ops.zero M) _ _ (ordTerms_of_provider hP hn)]
  have hscope : (graphAt gs n).scope ≤ graphInputs n + 1 := arity_eq hn ▸ hP.spec.1 n hn
  obtain ⟨y, hy, huniq⟩ := existsUnique_of_total (Ops.zero M) hscope
    (sat_of_paThm (hP.total n hn) M (Ops.zero M) _) xs hxs
  have hε : sat (Ops.zero M) (envM (xs ++ [provOp M gs n xs])) (graphAt gs n) :=
    Classical.epsilon_spec (p := fun v => sat (Ops.zero M) (envM (xs ++ [v])) (graphAt gs n))
      ⟨y, hy⟩
  constructor
  · intro hv
    rw [huniq v hv, huniq _ hε]
  · rintro rfl
    exact hε

/-- **The registry defines the functions `provOps`** in every model of PA. -/
theorem realizes (hP : GraphProvider gs) : Realizes (provOps M gs) gs where
  scope := hP.spec.1
  cat a b v := provOp_spec hP (n := 0) (by decide) [a, b] rfl _ v
  dec a v := provOp_spec hP (n := 1) (by decide) [a] rfl _ v
  len a v := provOp_spec hP (n := 2) (by decide) [a] rfl _ v
  quot a b v := provOp_spec hP (n := 3) (by decide) [a, b] rfl _ v
  d a v := provOp_spec hP (n := 4) (by decide) [a] rfl _ v
  inst a b v := provOp_spec hP (n := 5) (by decide) [a, b] rfl _ v
  beta a v := provOp_spec hP (n := 6) (by decide) [a] rfl _ v
  good a b c e v := provOp_spec hP (n := 7) (by decide) [a, b, c, e] rfl _ v

/-- **The numeral law in a model**: a registry entry holds at the casts of a true instance. -/
theorem provOp_cast (hP : GraphProvider gs) {n : ℕ} (hn : n < 8) (as : List ℕ) (v : ℕ)
    (hlen : as.length = graphInputs n) (h : (graphAt gs n).Holds (env (as ++ [v]))) :
    provOp M gs n (as.map (fun m : ℕ => (m : M))) = (v : M) := by
  have hl : (as ++ [v]).length = graphArity.getD n 0 := by
    rw [arity_eq hn, List.length_append, hlen]
    rfl
  have hsat := sat_of_paThm (hP.numerals n hn (as ++ [v]) hl h) M (Ops.zero M) (fun _ => 0)
  rw [sat_many_env _ _ _ _ (by rw [List.length_map, hl]; exact hP.spec.1 n hn)] at hsat
  simp only [List.map_map, List.map_append, List.map_cons, List.map_nil] at hsat
  have e : (tval (Ops.zero M) (fun _ => 0) ∘ Term.num) = fun m : ℕ => (m : M) := by
    funext m
    simp
  rw [e] at hsat
  exact ((provOp_spec hP hn _ (by simpa using hlen) (Ops.zero M) _).mp (by simpa using hsat)).symm

/-- **A ground term denotes the numeral of its standard value.** -/
theorem tval_ground (hP : GraphProvider gs) :
    ∀ S : Term, S.scope = 0 → S.noParam = true → ∀ ρ : ℕ → M,
      tval (provOps M gs) ρ S = (teval S : M) := by
  have spec := hP.spec
  intro S
  induction S with
  | var i => intro h; simp [Term.scope] at h
  | param _ => intro _ h; simp [Term.noParam] at h
  | zero => intros; simp [tval, teval, Term.value]
  | succ a ih =>
    intro hs hp ρ
    simp only [Term.scope] at hs
    simp only [tval, teval, Term.value, ih hs hp ρ]
    push_cast
    rfl
  | add a b iha ihb | mul a b iha ihb =>
    intro hs hp ρ
    simp only [Term.scope, Nat.max_eq_zero_iff] at hs
    simp only [Term.noParam, Bool.and_eq_true] at hp
    simp only [tval, teval, Term.value, iha hs.1 hp.1 ρ, ihb hs.2 hp.2 ρ]
    push_cast
    rfl
  | cat a b iha ihb =>
    intro hs hp ρ
    simp only [Term.scope, Nat.max_eq_zero_iff] at hs
    simp only [Term.noParam, Bool.and_eq_true] at hp
    simp only [tval]
    rw [iha hs.1 hp.1 ρ, ihb hs.2 hp.2 ρ]
    exact provOp_cast (M := M) hP (n := 0) (by decide) [teval a, teval b] _ rfl
      ((spec.2.1 _ _ _).mpr rfl)
  | dec a ih =>
    intro hs hp ρ
    simp only [Term.scope] at hs
    simp only [tval]
    rw [ih hs hp ρ]
    exact provOp_cast (M := M) hP (n := 1) (by decide) [teval a] _ rfl ((spec.2.2.1 _ _).mpr rfl)
  | len a ih =>
    intro hs hp ρ
    simp only [Term.scope] at hs
    simp only [tval]
    rw [ih hs hp ρ]
    exact provOp_cast (M := M) hP (n := 2) (by decide) [teval a] _ rfl ((spec.2.2.2.1 _ _).mpr rfl)
  | quot a b iha ihb =>
    intro hs hp ρ
    simp only [Term.scope, Nat.max_eq_zero_iff] at hs
    simp only [Term.noParam, Bool.and_eq_true] at hp
    simp only [tval]
    rw [iha hs.1 hp.1 ρ, ihb hs.2 hp.2 ρ]
    exact provOp_cast (M := M) hP (n := 3) (by decide) [teval a, teval b] _ rfl
      ((spec.2.2.2.2.1 _ _ _).mpr rfl)
  | d a ih =>
    intro hs hp ρ
    simp only [Term.scope] at hs
    simp only [tval]
    rw [ih hs hp ρ]
    exact provOp_cast (M := M) hP (n := 4) (by decide) [teval a] _ rfl
      ((spec.2.2.2.2.2.1 _ _).mpr rfl)
  | inst a b iha ihb =>
    intro hs hp ρ
    simp only [Term.scope, Nat.max_eq_zero_iff] at hs
    simp only [Term.noParam, Bool.and_eq_true] at hp
    simp only [tval]
    rw [iha hs.1 hp.1 ρ, ihb hs.2 hp.2 ρ]
    exact provOp_cast (M := M) hP (n := 5) (by decide) [teval a, teval b] _ rfl
      ((spec.2.2.2.2.2.2.1 _ _ _).mpr rfl)
  | beta a ih =>
    intro hs hp ρ
    simp only [Term.scope] at hs
    simp only [tval]
    rw [ih hs hp ρ]
    exact provOp_cast (M := M) hP (n := 6) (by decide) [teval a] _ rfl
      ((spec.2.2.2.2.2.2.2.1 _ _).mpr rfl)
  | good a b c e iha ihb ihc ihe =>
    intro hs hp ρ
    simp only [Term.scope, Nat.max_eq_zero_iff] at hs
    simp only [Term.noParam, Bool.and_eq_true] at hp
    simp only [tval]
    rw [iha hs.1.1 hp.1.1.1 ρ, ihb hs.1.2 hp.1.1.2 ρ,
      ihc hs.2.1 hp.1.2 ρ, ihe hs.2.2 hp.2 ρ]
    exact provOp_cast (M := M) hP (n := 7) (by decide) [teval a, teval b, teval c, teval e] _ rfl
      ((spec.2.2.2.2.2.2.2.2 _ _ _ _ _).mpr rfl)

end Provider

/-! ## The two statements of M17b -/

theorem ground_iff {S : Term} : S.ground = true ↔ S.scope = 0 ∧ S.noParam = true := by
  simp [Term.ground]

/-- **PA proves `∃!v D_S(v)`** for the value graph of every ground term (M17b). -/
@[headline] theorem valueGraphUnique : ValueGraphUnique := by
  intro gs hP S hS
  obtain ⟨hsc, hnp⟩ := ground_iff.mp hS
  have hord : ∀ n < 8, (graphAt gs n).ordTerms = true := fun n hn => ordTerms_of_provider hP hn
  have hgo := ordTerms_graph hord S
  have hfo : (Formula.ex (.and (graph gs S) (.all (.imp (graph gs S)
      (.eq (.var 0) (.var 1)))))).ordTerms = true := by
    simp [Formula.ordTerms, hgo, Term.ordinary]
  refine paThm_of_sat hfo ?_ fun M _ _ => ?_
  · have := scope_graph hP.spec.1 S
    simp only [Formula.scope, Term.scope]
    omega
  · rw [sat_ops_congr _ (provOps M gs) _ _ hfo]
    have hR : Realizes (provOps M gs) gs := realizes hP
    simp only [sat, sat_graph hR S hnp, tval, cons_zero, cons_succ]
    exact ⟨_, rfl, fun x' hx' => by rw [hx', tval_of_scope_zero _ hsc]⟩

/-- **The translation identity (15)** (M17b): `PA ⊢ (F[S/x])° ↔ F°[n̄/x]` for a formula `F` in
the slot `x` and a ground term `S` with value `n`. -/
@[headline] theorem translation15 : Translation15 := by
  intro gs hP F S hF hFp hS
  obtain ⟨hsc, hnp⟩ := ground_iff.mp hS
  have hord : ∀ n < 8, (graphAt gs n).ordTerms = true := fun n hn => ordTerms_of_provider hP hn
  have hsb : ScopeBound gs := hP.spec.1
  have hIp : (F.instantiate S).noParam = true := Formula.noParam_instantiate hFp hnp
  have hA := ordTerms_tr hord _ hIp
  have hB := Formula.ordTerms_instantiate (ordTerms_tr hord F hFp) (Term.ordinary_num (teval S))
  have hAs : (tr gs (F.instantiate S)).scope ≤ 0 :=
    (scope_tr hsb _).trans (Formula.scope_instantiate_le (B := 0) hF (by omega))
  have hBs : ((tr gs F).instantiate (Term.num (teval S))).scope ≤ 0 :=
    Formula.scope_instantiate_le ((scope_tr hsb F).trans hF) (by simp)
  have hio : (iff (tr gs (F.instantiate S)) ((tr gs F).instantiate (Term.num (teval S)))).ordTerms
      = true := by
    simp [iff, Formula.ordTerms, hA, hB]
  refine paThm_of_sat hio (by simp only [iff, Formula.scope]; omega) fun M _ _ => ?_
  rw [sat_ops_congr _ (provOps M gs) _ _ hio]
  have hR : Realizes (provOps M gs) gs := realizes hP
  have key : sat (provOps M gs) (fun _ => 0) (tr gs (F.instantiate S)) ↔
      sat (provOps M gs) (fun _ => 0) ((tr gs F).instantiate (Term.num (teval S))) := by
    rw [sat_tr hR _ hIp, sat_instantiate, sat_instantiate, sat_tr hR F hFp, tval_num,
      tval_ground hP S hsc hnp]
  simp only [iff, sat]
  exact ⟨key.mp, key.mpr⟩

end CDEBot.Arith
