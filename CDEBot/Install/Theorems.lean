import CDEBot.Install.ContextualReturn
import CDEBot.Install.LadderExchange
import CDEBot.Install.SharedReturn
import CDEBot.Lob.Theorem2
import CDEBot.Lob.Sections

/-!
# The unconditional theorems over PA

The concrete installation supplies the two bounded premises, the certificate laws and the
standard-model equations required by the abstract results.
-/

namespace CDEBot.Install

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

variable {m : List Bytes} {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}

/-- **Theorem 2** for the concrete PA installation on every installed menu. -/
@[headline] theorem theorem2_pa : Theorem2PA := by
  intro m hm
  have hc := concreteInstallation_of hm (lemma16_dC hm) (lemma25_dC hm)
  exact ⟨dC m, hc, Lob.theorem2 _ _ hc.laws hc.closed hc.contextual hc.lemma16 hc.lemma25⟩

/-- A recognized opponent coordinates with the concrete closed ladder beyond a cutoff. -/
theorem closed_tail_dC (hm : Installed.menugood m = true) (hT : Recognized m p i T) :
    ∃ K, ∀ k, K < k →
      Coordinates (dC m).closedI m (ladder k m) (opponent p (act m i) T k) (act m i) := by
  obtain ⟨K, hK⟩ := Lob.theorem2_2 (dC m) m (certLaws_dC m) hm [(p, i, T)] (by
    simpa using And.intro hT (lemma16_dC hm p i T hT))
  exact ⟨K, fun k hk => hK k hk (p, i, T) (by simp)⟩

/-- A common first eligible action yields one cutoff for both exact searches and their returns. -/
@[headline] theorem firstEligible_tail_dC (hm : Installed.menugood m = true)
    (h : Lob.FirstEligible m p i T) :
    ∃ K c C : ℕ, 0 < c ∧ ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      Coordinates (dC m).closedI m x.1 x.2 (act m i) ∧
      ∃ w₁ w₂,
        search (dC m).closedI x k (queryJ (dC m).ret x (Installed.aid (act m i))) = some w₁ ∧
        search (dC m).closedI x.swap k (queryY (dC m).ret x.swap (Installed.aid (act m i))) =
          some w₂ ∧
        ell k ≤ c * w₁.length ∧ w₁.length ≤ C * ell k ∧
        ell k ≤ c * w₂.length ∧ w₂.length ≤ C * ell k := by
  obtain ⟨K, c, C, hc, hWords⟩ :=
    Lob.shortest_template_words (certLaws_dC m) (firstEligible_closedPremise hm h)
  refine ⟨K, c, C, hc, fun k hk => ?_⟩
  obtain ⟨w₁, w₂, hw₁, hw₂, hLen⟩ := hWords k hk
  exact ⟨Lob.coordinates_firstEligible hm (Abstract.rejectsShort_closed _ _ _ _) h (k := k)
    (Option.isSome_iff_exists.mpr ⟨w₁, hw₁⟩) (Option.isSome_iff_exists.mpr ⟨w₂, hw₂⟩),
    w₁, w₂, hw₁, hw₂, hLen⟩

/-- The maximum of individual cutoffs serves any fixed finite family of matching benchmarks. -/
theorem firstEligible_family_tail (hm : Installed.menugood m = true)
    (S : List (Bytes × ℕ × Tree Bytes Bytes))
    (h : ∀ c ∈ S, Lob.FirstEligible m c.1 c.2.1 c.2.2) :
    ∃ K, ∀ k, K < k → ∀ c ∈ S, Coordinates (dShared m).closedI m
      (ladder k m) (opponent c.1 (act m c.2.1) c.2.2 k) (act m c.2.1) := by
  apply Lob.common_cutoff
  intro c hc
  obtain ⟨K, _, _, _, hK⟩ := firstEligible_tail_shared hm (h c hc)
  exact ⟨K, fun k hk => (hK k hk).1⟩

/-- **Theorem 18** for a recognized opponent of the concrete closed ladder. -/
@[headline] theorem theorem18_dC (hm : Installed.menugood m = true) (hT : Recognized m p i T) :
    ∃ K a b : ℕ, ∃ gen : ℕ → Bytes × Bytes, ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      (dC m).closedI.decode x (gen k).1 = some (queryJ (dC m).ret x (Installed.aid (act m i))) ∧
      (dC m).closedI.decode x.swap (gen k).2 =
        some (queryY (dC m).ret x.swap (Installed.aid (act m i))) ∧
      (gen k).1.length ≤ a + b * ell k ∧ (gen k).2.length ≤ a + b * ell k :=
  Lob.theorem18 _ m p i T (certLaws_dC m) hm hT (lemma16_dC hm p i T hT)

/-- **Corollary 19** for a recognized opponent of the concrete closed ladder. -/
@[headline] theorem corollary19_dC (hm : Installed.menugood m = true) (hT : Recognized m p i T) :
    ∃ K c C : ℕ, 0 < c ∧ ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      ∃ w₁ w₂,
        search (dC m).closedI x k (queryJ (dC m).ret x (Installed.aid (act m i))) = some w₁ ∧
        search (dC m).closedI x.swap k (queryY (dC m).ret x.swap (Installed.aid (act m i))) =
          some w₂ ∧
        ell k ≤ c * w₁.length ∧ w₁.length ≤ C * ell k ∧
        ell k ≤ c * w₂.length ∧ w₂.length ≤ C * ell k :=
  Lob.corollary19 _ m p i T (certLaws_dC m) hm hT (lemma16_dC hm p i T hT)

/-- **Corollary 20**. One cutoff serves every pair of orders of the installed menu with the
same first action. -/
@[headline] theorem corollary20_dC (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length) :
    ∃ K, ∀ k, K < k → ∀ m₁ m₂ a, m₁.Perm m → m₂.Perm m →
      m₁.head? = some a → m₂.head? = some a →
      Coordinates (dC m).closedI m (ladder k m₁) (ladder k m₂) a :=
  Lob.corollary20 _ m (certLaws_dC m) hm hm2 (ladderExchange_dC hm hm2)

/-- Both joint searches of two ladders with the same first action have logarithmic
shortest words on a common tail. Each word has the literal end for its orientation. -/
@[headline] theorem ladder_pair_shortest (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length)
    {l r : List Bytes} {a : Bytes} (hl : l.Perm m) (hr : r.Perm m)
    (ha : l.head? = some a) (hb : r.head? = some a) :
    ∃ K C : ℕ, ∀ k, K < k →
      let d := dShared m
      let x : Frame := (ladder k l, ladder k r)
      Coordinates d.closedI m x.1 x.2 a ∧
      ∃ w v,
        search d.closedI x k (queryJ d.ret x (Installed.aid a)) = some w ∧
        search d.closedI x.swap k (queryJ d.ret x.swap (Installed.aid a)) = some v ∧
        ell k ≤ w.length ∧ w.length ≤ C * ell k ∧
        ell k ≤ v.length ∧ v.length ≤ C * ell k := by
  have hP := ladderExchange_shared hm hm2
  have hL := hP l r a hl hr ha hb
  have hR := hP r l a hr hl hb ha
  obtain ⟨K₁, C₁, h₁⟩ := Lob.shortest_joint_words (certLaws_dShared m) (fun _ => rfl) hL
  obtain ⟨K₂, C₂, h₂⟩ := Lob.shortest_joint_words (certLaws_dShared m) (fun _ => rfl) hR
  refine ⟨max K₁ K₂, max C₁ C₂, fun k hk => ?_⟩
  obtain ⟨w, hw, hw₁, hw₂⟩ := h₁ k ((le_max_left _ _).trans_lt hk)
  obtain ⟨v, hv, hv₁, hv₂⟩ := h₂ k ((le_max_right _ _).trans_lt hk)
  have hReject := Abstract.rejectsShort_closed (dShared m).vf (dShared m).gs (dShared m).ret false
  have hWL := Lob.returnSet_ladder_perm hm hm2 hReject hl hr ha (k := k)
    (Option.isSome_iff_exists.mpr ⟨w, hw⟩)
  have hVR := Lob.returnSet_ladder_perm hm hm2 hReject hr hl hb (k := k)
    (Option.isSome_iff_exists.mpr ⟨v, hv⟩)
  exact ⟨Prod.ext hWL hVR, w, v, hw, hv, hw₁, hw₂.trans
    (Nat.mul_le_mul_right _ (le_max_left _ _)), hv₁, hv₂.trans
    (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

/-- **Theorem 21**. The concrete closed checker has finite support, with its verified listing. -/
@[headline] theorem theorem21_dC (hm : Installed.menugood m = true) :
    (∀ k, 0 < k → (exceptions (dC m).closedI m k).Finite ∧
      (exceptions (dC m).closedI m k).ncard ≤ wordCount k) ∧
    (∀ k t a, (t, a) ∈ listing (dC m).closedI m k ↔
      t ∈ exceptions (dC m).closedI m k ∧
        a = ladderMap (dC m).closedI m k (ladder k m, t)) ∧
    (∀ x, (dC m).closedI.decode x [] = none) ∧ exceptions (dC m).closedI m 0 = ∅ :=
  Abstract.finiteSupport m false (dC m).vf (dC m).ret (dC m).gs (standardModel_closed hm)

private theorem atBudget_combTail (k j : ℕ) (a b : Bytes) (u : List Bool) :
    atBudget k (combTail j a b u) = combTail k a b u := by
  induction u with
  | nil => rfl
  | cons bit u ih => simp [combTail, atBudget, ih]

private theorem comb_recognized (hm : Installed.menugood m = true) (hi : 1 ≤ i)
    (hil : i < m.length) (hp : validid p m = true) (u : List Bool) :
    Recognized m p i (combTail 0 (act m i) (dflt m) u) := by
  have hd : dflt m ∈ m.drop i := by
    have hn : m.drop i ≠ [] := by
      intro he
      have := congrArg List.length he
      simp only [List.length_drop, List.length_nil] at this
      omega
    rw [Lob.dflt_eq_getLast hm, ← List.getLast_drop hn]
    exact List.getLast_mem hn
  refine ⟨hi, hil, printed_comb hp (fun _ => Installed.ident_of_menugood hm)
    (Abstract.act_mem hi hil.le) (List.mem_of_mem_drop hd) 0 u, fun a ha => ?_⟩
  rw [leaves_combTail _ _ _ _ _ ha]
  exact hd

private theorem closed_comb_tail (hm : Installed.menugood m = true) (hi : 1 ≤ i)
    (hil : i < m.length) (hp : validid p m = true) (u : List Bool) :
    ∃ K, ∀ k, K < k →
      Coordinates (dC m).closedI m (ladder k m) (combText p k (act m i) (dflt m) u)
        (act m i) := by
  obtain ⟨K, hK⟩ := closed_tail_dC hm (comb_recognized hm hi hil hp u)
  exact ⟨K, fun k hk => by
    simpa only [opponent, atBudget_combTail, combText, comb] using hK k hk⟩

/-- **Theorem 22**. Some comb fails at every positive budget, with the counting bound, while
each fixed comb eventually coordinates at its root action. -/
@[headline] theorem theorem22_dC (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length)
    (hi : 1 ≤ i) (hil : i < m.length) (hp : validid p m = true) :
    (∀ k, 0 < k → ∃ u ∈ bitStrings (7 * (k + 1)),
      Coordinates (dC m).closedI m (ladder k m) (combText p k (act m i) (dflt m) u) (dflt m)) ∧
    (¬ ∃ K, ∀ k, K < k → ∀ u,
      Coordinates (dC m).closedI m (ladder k m) (combText p k (act m i) (dflt m) u) (act m i)) ∧
    (∀ k n, 0 < k → 2 ^ n - wordCount k ≤
      {u : List Bool | u.length = n ∧
        Coordinates (dC m).closedI m (ladder k m) (combText p k (act m i) (dflt m) u)
          (dflt m)}.ncard) ∧
    (∀ u, ∃ K, ∀ k, K < k →
      Coordinates (dC m).closedI m (ladder k m) (combText p k (act m i) (dflt m) u) (act m i)) := by
  obtain ⟨hf, hn, hc⟩ := Abstract.sharpOrder m (dC m).vf (dC m).ret (dC m).gs
    (standardModel_closed hm) hm2 i p hi hil hp
  exact ⟨hf, hn, hc, closed_comb_tail hm hi hil hp⟩

/-- **Corollary 23**. A certified upper cutoff bounds the finite search for the least one. -/
def leastCutoffWithin (I : Installation) (m : List Bytes) (B : ℕ → Bytes) (a : Bytes)
    (U : ℕ) : ℕ :=
  (((List.range U).map (· + 1)).filter fun k => ladderMap I m k (ladder k m, B k) != a).foldr max 0

private theorem coordinates_iff_ladderMap (hm : Installed.menugood m = true)
    {a t : Bytes} {k : ℕ} (ha : a ∈ m.dropLast) :
    Coordinates (dC m).closedI m (ladder k m) t a ↔
      ladderMap (dC m).closedI m k (ladder k m, t) = a := by
  have hL := Abstract.actionAdequacy (dC m).closedI m hm (Abstract.rejectsShort_closed _ _ _ _) k t
  constructor
  · intro h
    have he := congrArg Prod.fst h
    change returnSet (dC m).closedI m (ladder k m, t) = {a} at he
    rw [hL] at he
    exact Set.singleton_injective he
  · intro h
    rw [h] at hL
    have hret : a ∈ returnSet (dC m).closedI m (ladder k m, t) := hL.symm ▸ Set.mem_singleton a
    have hpartner := Abstract.theorem2_1 m (dC m).vf (dC m).ret (dC m).gs _
      List.mem_cons_self (standardModel_closed hm) k t a ha hret
    refine Prod.ext hL ?_
    ext b
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hb
      exact Installed.aid_injOn hm hb.1 hpartner.1
        (retCodes_subsingleton _ _ _ hb.2 hpartner.2)
    · rintro rfl
      exact hpartner

/-- The executable search agrees with the least-cutoff formula at nondefault actions. -/
theorem leastCutoffWithin_eq_kmin (hm : Installed.menugood m = true)
    (B : ℕ → Bytes) {a : Bytes} (ha : a ∈ m.dropLast) (U : ℕ) :
    leastCutoffWithin (dC m).closedI m B a U = kmin (dC m).closedI m B a U := by
  unfold leastCutoffWithin kmin
  apply congrArg (List.foldr max 0)
  apply List.filter_congr
  intro k _
  simp [bne, Bool.beq_eq_decide_eq, coordinates_iff_ladderMap hm ha]

/-- **Corollary 23**. A certified upper cutoff bounds the executable search for the least one. -/
@[headline] theorem corollary23_dC (hm : Installed.menugood m = true) (hT : Recognized m p i T) :
    ∃ U, IsLeast {K | ∀ k, K < k →
      Coordinates (dC m).closedI m (ladder k m) (opponent p (act m i) T k) (act m i)}
      (leastCutoffWithin (dC m).closedI m (opponent p (act m i) T) (act m i) U) := by
  obtain ⟨U, hU⟩ := closed_tail_dC hm hT
  refine ⟨U, ?_⟩
  rw [leastCutoffWithin_eq_kmin hm _ (Abstract.act_mem_dropLast hT.pos hT.lt)]
  exact Abstract.kmin_isLeast _ _ _ _ U hU

/-- **Corollary 23**, the least cutoffs of the combs are unbounded. -/
@[headline] theorem comb_least_cutoffs_unbounded_dC (hm : Installed.menugood m = true)
    (hi : 1 ≤ i) (hil : i < m.length) (hp : validid p m = true) (K : ℕ) :
    ∃ u : List Bool, ∃ j, K < j ∧ IsLeast {J | ∀ k, J < k →
      Coordinates (dC m).closedI m (ladder k m) (combText p k (act m i) (dflt m) u)
        (act m i)} j := by
  have hs := standardModel_closed hm
  obtain ⟨u, -, hfail⟩ := Abstract.exists_comb_default hs hi hil hp (k := K + 1) (by omega)
  obtain ⟨U, hU⟩ := closed_comb_tail hm hi hil hp u
  have h := Abstract.kmin_isLeast (dC m).closedI m (fun k => combText p k (act m i) (dflt m) u)
    (act m i) U hU
  refine ⟨u, _, ?_, h⟩
  by_contra! hle
  exact Abstract.not_coordinates_act hm hi hil hfail (h.1 (K + 1) (by omega))

/-- **Theorem 27**. Fixed words per priority work for all recognized sources on one tail. -/
@[headline] theorem theorem27_dC (hm : Installed.menugood m = true) :
    ∃ K : ℕ, ∃ pw : ℕ → Bytes, ∀ k, K < k →
      (∀ i t, 1 ≤ i → i < m.length → good m i k t = true →
        let x := (ladder k m, t)
        (dC m).contextualI.decode x (b!"dadb@" ++ pw i) =
          some (queryJ (dC m).retLoc x (Installed.aid (act m i))) ∧
        (dC m).contextualI.decode x.swap (b!"pdsdb@" ++ pw i) =
          some (queryY (dC m).retLoc x.swap (Installed.aid (act m i))) ∧
        Coordinates (dC m).contextualI m (ladder k m) t (act m i)) ∧
      (2 ≤ m.length → (exceptions (dC m).contextualI m k).Infinite) :=
  Lob.theorem27 _ m (certLaws_dC m) hm (lemma25_dC hm)

/-- **Proposition 29**. At one frame there is a monotone bound for translating contextual
certificates to closed certificates of the same end. On the contextual tail no uniform bound
serves the joint queries of even one priority. -/
@[headline] theorem proposition29_dC (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length) :
    (∀ x w H, (dC m).closedI.decode x w = some H →
      (dC m).contextualI.decode x (64 :: w) = some H ∧ (64 :: w).length = w.length + 1) ∧
    (∀ x, ∃ ρ : ℕ → ℕ, Monotone ρ ∧
      ∀ c H, (dC m).contextualI.decode x c = some H →
        ∃ e, (dC m).closedI.decode x e = some H ∧ e.length ≤ ρ c.length) ∧
    (∃ K, ∀ k, K < k → ∀ i, 1 ≤ i → i < m.length →
      ¬ ∃ ρ : ℕ → ℕ, ∀ t c, good m i k t = true →
        (dC m).contextualI.decode (ladder k m, t) c =
          some (queryJ (dC m).retLoc (ladder k m, t) (Installed.aid (act m i))) →
        ∃ e, (dC m).closedI.decode (ladder k m, t) e =
          some (queryJ (dC m).retLoc (ladder k m, t) (Installed.aid (act m i))) ∧
          e.length ≤ ρ c.length) :=
  ⟨Lob.proposition29.1 _, Lob.proposition29.2.1 _ (certLaws_dC m),
    Lob.proposition29.2.2 _ m (certLaws_dC m) hm hm2 (lemma25_dC hm)⟩

end CDEBot.Install
