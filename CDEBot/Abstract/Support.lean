import CDEBot.Statements
import CDEBot.Meta.Headline

/-!
# Leaf support and conservative support (M7)

Propositions 11 and 13 of the paper, for the syntax functors `T_G` and `T^?_G`:

* `leafSupport` (Proposition 11): `supp` is finite and inhabited, it is the unique fold with
  singleton leaves and binary unions, and it is a monad morphism (equation (2));
* the monad laws of `H`, the monad morphism `α` and the lax naturality of the concretization
  (Proposition 13 without its source clause, which is in `CDEBot.Abstract.Returns`).
-/

namespace CDEBot.Abstract

open CDEBot.Claims CDEBot.Guest

/-! ## Leaf support -/

theorem supp_finite {G X : Type} (T : Tree G X) : (Tree.supp T).Finite := by
  induction T with
  | leaf a => exact Set.finite_singleton a
  | node d b U V hU hV => exact hU.union hV

theorem supp_nonempty {G X : Type} (T : Tree G X) : (Tree.supp T).Nonempty := by
  induction T with
  | leaf a => exact Set.singleton_nonempty a
  | node d b U V hU _ => exact hU.mono Set.subset_union_left

theorem supp_graft {G X Y : Type} (T : Tree G X) (f : X → Tree G Y) :
    Tree.supp (Tree.graft T f) = ⋃ x ∈ Tree.supp T, Tree.supp (f x) := by
  induction T with
  | leaf a => simp [Tree.graft, Tree.supp]
  | node d b U V hU hV =>
    change Tree.supp (Tree.graft U f) ∪ Tree.supp (Tree.graft V f) =
      ⋃ x ∈ Tree.supp U ∪ Tree.supp V, _
    rw [hU, hV, Set.biUnion_union]

/-- The support of a tree is the set of its leaf labels. -/
theorem supp_eq_leaves {G X : Type} (T : Tree G X) : Tree.supp T = {a | a ∈ T.leaves} := by
  induction T with
  | leaf a => ext; simp [Tree.supp, Tree.leaves]
  | node d b U V hU hV => ext; simp [Tree.supp, Tree.leaves, hU, hV]

/-- **Proposition 11 (leaf support).** -/
@[headline] theorem leafSupport : LeafSupport := by
  intro G X Y
  refine ⟨fun T => ⟨supp_finite T, supp_nonempty T⟩, fun φ hl hn => ?_, fun a => rfl, supp_graft⟩
  funext T
  induction T with
  | leaf a => exact hl a
  | node d b U V hU hV => rw [hn, hU, hV]; rfl

/-! ## The monad `H` -/

section HSet

variable {X Y Z : Type}

open Classical in
theorem bind_known_of_forall {U : Set X} {f : X → HSet Y} (h : ∀ x ∈ U, ∃ V, f x = .known V) :
    (HSet.known U).bind f = .known {y | ∃ x ∈ U, ∃ V, f x = .known V ∧ y ∈ V} := by
  simp only [HSet.bind]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

open Classical in
theorem bind_known_of_not {U : Set X} {f : X → HSet Y} (h : ¬∀ x ∈ U, ∃ V, f x = .known V) :
    (HSet.known U).bind f = .top := by
  simp only [HSet.bind]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

@[simp] theorem bind_top (f : X → HSet Y) : HSet.top.bind f = .top := rfl

theorem bind_eq_known_iff {u : HSet X} {f : X → HSet Y} {W : Set Y} :
    u.bind f = .known W ↔ ∃ U, u = .known U ∧ (∀ x ∈ U, ∃ V, f x = .known V) ∧
      W = {y | ∃ x ∈ U, ∃ V, f x = .known V ∧ y ∈ V} := by
  cases u with
  | top => simp
  | known U =>
    by_cases h : ∀ x ∈ U, ∃ V, f x = .known V
    · rw [bind_known_of_forall h]
      simp only [HSet.known.injEq, exists_eq_left']
      exact ⟨fun e => ⟨h, e.symm⟩, fun e => e.2.symm⟩
    · rw [bind_known_of_not h]
      simp [h]

theorem pure_bind (a : X) (f : X → HSet Y) : (HSet.pure a).bind f = f a := by
  cases h : f a with
  | top =>
    exact bind_known_of_not fun hall => by
      obtain ⟨V, hV⟩ := hall a rfl
      rw [h] at hV
      cases hV
  | known V =>
    rw [HSet.pure, bind_known_of_forall (by rintro x rfl; exact ⟨V, h⟩)]
    congr 1
    ext y
    simp [h]

theorem bind_pure (u : HSet X) : u.bind HSet.pure = u := by
  cases u with
  | top => rfl
  | known U =>
    rw [bind_known_of_forall (f := HSet.pure) fun x _ => ⟨{x}, rfl⟩]
    congr 1
    ext y
    simp [HSet.pure]

theorem bind_assoc (u : HSet X) (f : X → HSet Y) (g : Y → HSet Z) :
    (u.bind f).bind g = u.bind fun x => (f x).bind g := by
  cases u with
  | top => rfl
  | known U =>
    by_cases hf : ∀ x ∈ U, ∃ V, f x = .known V
    · rw [bind_known_of_forall hf]
      by_cases hg : ∀ x ∈ U, ∃ W, (f x).bind g = .known W
      · have hg' : ∀ y ∈ {y | ∃ x ∈ U, ∃ V, f x = .known V ∧ y ∈ V}, ∃ W, g y = .known W := by
          rintro y ⟨x, hx, V, hV, hy⟩
          obtain ⟨W, hW⟩ := hg x hx
          rw [hV] at hW
          obtain ⟨V', hV', hall, -⟩ := bind_eq_known_iff.1 hW
          cases hV'
          exact hall y hy
        rw [bind_known_of_forall hg', bind_known_of_forall hg]
        congr 1
        ext z
        constructor
        · rintro ⟨y, ⟨x, hx, V, hV, hy⟩, W, hW, hz⟩
          obtain ⟨W', hW'⟩ := hg x hx
          refine ⟨x, hx, W', hW', ?_⟩
          rw [hV] at hW'
          obtain ⟨V', hV', -, rfl⟩ := bind_eq_known_iff.1 hW'
          cases hV'
          exact ⟨y, hy, W, hW, hz⟩
        · rintro ⟨x, hx, W', hW', hz⟩
          obtain ⟨V, hV⟩ := hf x hx
          rw [hV] at hW'
          obtain ⟨V', hV', -, rfl⟩ := bind_eq_known_iff.1 hW'
          cases hV'
          obtain ⟨y, hy, W, hW, hz⟩ := hz
          exact ⟨y, ⟨x, hx, V, hV, hy⟩, W, hW, hz⟩
      · rw [bind_known_of_not hg]
        apply bind_known_of_not
        intro hall
        apply hg
        intro x hx
        obtain ⟨V, hV⟩ := hf x hx
        rw [hV]
        have hV' : ∀ y ∈ V, ∃ W, g y = .known W := fun y hy => hall y ⟨x, hx, V, hV, hy⟩
        exact ⟨_, bind_known_of_forall hV'⟩
    · rw [bind_known_of_not hf, bind_top]
      symm
      apply bind_known_of_not
      intro hall
      apply hf
      intro x hx
      obtain ⟨W, hW⟩ := hall x hx
      obtain ⟨V, hV, -⟩ := bind_eq_known_iff.1 hW
      exact ⟨V, hV⟩

theorem join_bind (u v : HSet X) (f : X → HSet Y) :
    (u.join v).bind f = (u.bind f).join (v.bind f) := by
  cases u with
  | top => cases v <;> simp [HSet.join]
  | known U =>
    cases v with
    | top =>
      simp only [HSet.join, bind_top]
      cases (HSet.known U).bind f <;> rfl
    | known V =>
      simp only [HSet.join]
      by_cases hU : ∀ x ∈ U, ∃ W, f x = .known W
      · by_cases hV : ∀ x ∈ V, ∃ W, f x = .known W
        · have hUV : ∀ x ∈ U ∪ V, ∃ W, f x = .known W := by
            rintro x (hx | hx)
            · exact hU x hx
            · exact hV x hx
          rw [bind_known_of_forall hU, bind_known_of_forall hV, bind_known_of_forall hUV]
          change HSet.known _ = HSet.known _
          congr 1
          ext y
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, hx | hx, W, hW, hy⟩
            · exact Or.inl ⟨x, hx, W, hW, hy⟩
            · exact Or.inr ⟨x, hx, W, hW, hy⟩
          · rintro (⟨x, hx, W, hW, hy⟩ | ⟨x, hx, W, hW, hy⟩)
            · exact ⟨x, Or.inl hx, W, hW, hy⟩
            · exact ⟨x, Or.inr hx, W, hW, hy⟩
        · rw [bind_known_of_not hV, bind_known_of_not fun h => hV fun x hx => h x (Or.inr hx)]
          cases (HSet.known U).bind f <;> rfl
      · rw [bind_known_of_not hU, bind_known_of_not fun h => hU fun x hx => h x (Or.inl hx)]

end HSet

/-! ## The monad morphism `α` -/

theorem alpha_graft {G X Y : Type} (T : OTree G X) (f : X → OTree G Y) :
    alpha (T.graft f) = (alpha T).bind (alpha ∘ f) := by
  induction T with
  | leaf a => simp [OTree.graft, alpha, pure_bind]
  | unknown => rfl
  | node d b U V hU hV => simp only [OTree.graft, alpha, hU, hV, join_bind]

theorem alpha_finite {G X : Type} (T : OTree G X) : (alpha T).Finite := by
  induction T with
  | leaf a => exact ⟨Set.finite_singleton a, Set.singleton_nonempty a⟩
  | unknown => trivial
  | node d b U V hU hV =>
    simp only [alpha]
    cases hu : alpha U with
    | top => trivial
    | known A =>
      cases hv : alpha V with
      | top => trivial
      | known B =>
        rw [hu] at hU
        rw [hv] at hV
        exact ⟨hU.1.union hV.1, hU.2.mono Set.subset_union_left⟩

/-- On a recognized tree `α` is the leaf support. -/
theorem alpha_ofTree {G X : Type} (T : Tree G X) :
    alpha (OTree.ofTree T) = .known {a | a ∈ T.leaves} := by
  induction T with
  | leaf a => simp [OTree.ofTree, alpha, HSet.pure, Tree.leaves]
  | node d b U V hU hV =>
    simp only [OTree.ofTree, alpha, hU, hV, HSet.join, Tree.leaves, List.mem_append]
    rfl

/-- Lax naturality of the concretization (Section 4.2). -/
theorem image_conc_subset {X Y : Type} (h : X → Y) (u : HSet X) :
    h '' u.conc ⊆ (u.map h).conc := by
  cases u with
  | top => exact Set.subset_univ _
  | known U => exact subset_rfl

end CDEBot.Abstract
