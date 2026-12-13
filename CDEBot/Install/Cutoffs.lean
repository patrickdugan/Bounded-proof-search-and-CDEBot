import CDEBot.Install.SharedReturn

/-!
# Tail proofs, common cutoffs, and shortest words

The matching first actions in Proposition 3.5 yield tail proofs of the literal joint goal
for a ladder and benchmark or for two ladders. The same half-budget premises give two
further conclusions.

* `firstEligible_family_tail`: the largest of the individual cutoffs serves a fixed finite family
  of benchmarks whose root action is the ladder's first eligible action;
* `ladder_pair_shortest`: two ladders with the same first action `a` both return `a` above a
  common cutoff, and each joint search finds a shortest word of length between `ℓ(k)` and
  `C ℓ(k)`.
-/

namespace CDEBot.Install

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

variable {m : List Bytes} {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes}

/-- The joint target of a ladder and a benchmark with matching first actions is provable in PA
on a tail. -/
@[headline] theorem firstEligible_joint_tail (hm : Installed.menugood m = true)
    (h : Lob.FirstEligible m p i T) :
    let d := dShared m
    ∃ P K, Uniform P (fun k =>
      queryJ d.ret (templateFrame m p (act m i) T k) (Installed.aid (act m i))) ∧
      d.Thm (tailForm K P) :=
  Lob.joint_tail (certLaws_dShared m) (firstEligible_sharedPremise hm h)

/-- The joint target of two ladders with the same first action is provable in PA on a tail. -/
@[headline] theorem ladder_pair_joint_tail (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length)
    {l r : List Bytes} {a : Bytes} (hl : l.Perm m) (hr : r.Perm m)
    (ha : l.head? = some a) (hb : r.head? = some a) :
    let d := dShared m
    ∃ P K, Uniform P (fun k => queryJ d.ret (ladder k l, ladder k r) (Installed.aid a)) ∧
      d.Thm (tailForm K P) :=
  Lob.joint_tail (certLaws_dShared m) (ladderExchange_shared hm hm2 l r a hl hr ha hb)

/-- The maximum of individual cutoffs serves any fixed finite family of matching benchmarks. -/
@[headline] theorem firstEligible_family_tail (hm : Installed.menugood m = true)
    (S : List (Bytes × ℕ × Tree Bytes Bytes))
    (h : ∀ c ∈ S, Lob.FirstEligible m c.1 c.2.1 c.2.2) :
    ∃ K, ∀ k, K < k → ∀ c ∈ S, Coordinates (dShared m).closedI m
      (ladder k m) (opponent c.1 (act m c.2.1) c.2.2 k) (act m c.2.1) := by
  apply Lob.common_cutoff
  intro c hc
  obtain ⟨K, _, _, _, hK⟩ := firstEligible_tail_shared hm (h c hc)
  exact ⟨K, fun k hk => (hK k hk).1⟩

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

end CDEBot.Install
