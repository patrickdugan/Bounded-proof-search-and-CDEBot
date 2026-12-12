import CDEBot.Abstract.Protection
import CDEBot.Abstract.Returns
import CDEBot.Abstract.Names

/-!
# Effective finite support (M11)

For a single-end installation the ladder's scan accepts at most one partner per word: an accepted
word decodes to the joint query `J_a(s_k, t)`, and the return formula `R` mentions the partner
and the action slots (it is not constant in them, by the return specification (14) read in ℕ),
so the query determines `(t, a)` and the partial inverse `unquery` reads it back.

* `formulaSlot_many`: the slot reader returns the argument substituted for a free slot that
  occurs, and nothing otherwise;
* `frees_one`, `frees_two`: a return formula that witnesses a return mentions slots `1` and `2`;
* `mem_listing_iff`: the table algorithm (9) lists exactly the exceptions with their actions;
* `finiteSupport` (Theorem 21).
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Interpreter
  CDEBot.Claims

/-! ## Reading a slot back -/

theorem bind_of_evalWord (σ π : ℕ → Term) :
    ∀ {t : Term} {n : ℕ}, t.evalWord = some n → t.bind σ π = t
  | .zero, _, _ => rfl
  | .succ t, n, h => by
    simp only [Term.evalWord, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, -⟩ := h
    simp [Term.bind, bind_of_evalWord σ π ha]
  | .add t u, n, h | .mul t u, n, h | .quot t u, n, h | .cat t u, n, h => by
    simp only [Term.evalWord, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    simp [Term.bind, bind_of_evalWord σ π ha, bind_of_evalWord σ π hb]
  | .dec t, n, h | .len t, n, h => by
    simp only [Term.evalWord, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, -⟩ := h
    simp [Term.bind, bind_of_evalWord σ π ha]
  | .var _, _, h | .d _, _, h | .inst _ _, _, h | .beta _, _, h | .good _ _ _ _, _, h
  | .param _, _, h => by simp [Term.evalWord] at h

theorem shift_of_evalWord {t : Term} {n : ℕ} (h : t.evalWord = some n) (b d : ℕ) :
    t.shift b d = t :=
  bind_of_evalWord _ _ h

theorem ite_orElse (A B : Bool) (u : Term) :
    ((if A then some u else none) <|> (if B then some u else none)) =
      if (A || B) then some u else none := by
  cases A <;> cases B <;> rfl

variable {args : List Term} {j : ℕ} {u : Term}

theorem termSlot_bind (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u) (n : ℕ)
    (π : ℕ → Term) : ∀ t : Term,
      termSlot j n t (t.bind (Formula.manyVar args n) π) =
        if t.anyVar (fun q => q == j + n) then some u else none
  | .var i => by
    simp only [Term.bind, Term.anyVar, termSlot]
    by_cases hi : i = n + j
    · subst hi
      have e : Formula.manyVar args n (n + j) = u := by simp [Formula.manyVar, hj, hu]
      have e2 : ((n + j) == j + n) = true := by simp [Nat.add_comm]
      simp only [e, e2, ↓reduceIte]
    · have : ¬ (i = j + n) := by omega
      simp [hi, this]
  | .zero | .param _ => by simp [Term.anyVar, termSlot]
  | .succ a | .dec a | .len a | .d a | .beta a => by
    simp only [Term.bind, Term.anyVar, termSlot]
    exact termSlot_bind hu hj n π a
  | .add a b | .mul a b | .cat a b | .quot a b | .inst a b => by
    simp only [Term.bind, Term.anyVar, termSlot, termSlot_bind hu hj n π a,
      termSlot_bind hu hj n π b]
    exact ite_orElse _ _ u
  | .good a b c e => by
    simp only [Term.bind, Term.anyVar, termSlot, termSlot_bind hu hj n π a,
      termSlot_bind hu hj n π b, termSlot_bind hu hj n π c, termSlot_bind hu hj n π e]
    rw [ite_orElse, ite_orElse, ite_orElse]
    simp only [Bool.or_assoc]

theorem formulaSlot_bind (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u)
    (πt : ℕ → ℕ → Term) (πf : ℕ → ℕ → Formula) : ∀ (f : Formula) (n : ℕ),
      formulaSlot j n f (f.bind (Formula.manyVar args) πt πf n) =
        if f.anyVar (fun n q => q == j + n) n then some u else none
  | .eq a b, n | .lt a b, n => by
    simp only [Formula.bind, Formula.anyVar, formulaSlot, termSlot_bind hu hj]
    exact ite_orElse _ _ u
  | .falsum, n | .param _, n => by simp [Formula.anyVar, formulaSlot]
  | .imp p q, n | .and p q, n | .or p q, n => by
    simp only [Formula.bind, Formula.anyVar, formulaSlot, formulaSlot_bind hu hj πt πf p,
      formulaSlot_bind hu hj πt πf q]
    exact ite_orElse _ _ u
  | .all p, n | .ex p, n => by
    simp only [Formula.bind, Formula.anyVar, formulaSlot]
    exact formulaSlot_bind hu hj πt πf p (n + 1)

/-- The slot reader on a substitution instance returns the argument of a free slot that occurs. -/
theorem formulaSlot_many (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u) (f : Formula) :
    formulaSlot j 0 f (f.many args) = if f.frees j then some u else none :=
  formulaSlot_bind hu hj _ _ f 0

theorem formulaSlot_queryX_one {R : Formula} (h : R.frees 1 = true) (x : Frame) (a : ℕ) :
    formulaSlot 1 0 R (queryX R x a) = some (name x.2) := by
  rw [queryX, formulaSlot_many (fun n => shift_of_evalWord (evalWord_name _) n 0) rfl, h]
  rfl

theorem formulaSlot_queryX_two {R : Formula} (h : R.frees 2 = true) (x : Frame) (a : ℕ) :
    formulaSlot 2 0 R (queryX R x a) = some (Term.num a) := by
  rw [queryX, formulaSlot_many (fun n => shift_of_evalWord (Term.evalWord_num _) n 0) rfl, h]
  rfl

/-- With slots `1` and `2` occurring in `R`, the joint query determines the partner and the
action identifier. -/
theorem queryJ_inj {R : Formula} (h1 : R.frees 1 = true) (h2 : R.frees 2 = true) {s t t' : Bytes}
    {a a' : ℕ} (h : queryJ R (s, t) a = queryJ R (s, t') a') : t = t' ∧ a = a' := by
  simp only [queryJ, Formula.and.injEq] at h
  have e1 := formulaSlot_queryX_one h1 (s, t) a
  have e2 := formulaSlot_queryX_two h2 (s, t) a
  rw [h.1, formulaSlot_queryX_one h1, Option.some.injEq] at e1
  rw [h.1, formulaSlot_queryX_two h2, Option.some.injEq] at e2
  refine ⟨(name_injective e1).symm, ?_⟩
  have := congrArg Term.numer e2
  simp only [Term.numer_num, Option.some.injEq] at this
  exact this.symm

/-! ## The return formula mentions its slots -/

theorem env_update_one (x y z v : ℕ) : Function.update (env [x, y, z]) 1 v = env [x, v, z] := by
  funext i
  rcases i with _ | _ | _ | i <;> simp [env, Function.update]

theorem env_update_two (x y z v : ℕ) : Function.update (env [x, y, z]) 2 v = env [x, y, v] := by
  funext i
  rcases i with _ | _ | _ | i <;> simp [env, Function.update]

theorem decodeWord_zero : decodeWord 0 = none := by
  rw [decodeWord]
  simp

variable {I : Installation} {m : List Bytes}

theorem holds_of_returns (hR : ReturnSpec I m) {x : Frame} {a : ℕ} (h : Returns I m x a) :
    I.ret.Holds (env [wordnum x.1, wordnum x.2, a]) :=
  (hR.2 _ _ _).2 ⟨x.1, x.2, decodeWord_wordnum _, decodeWord_wordnum _, h⟩

/-- A return formula that witnesses a return mentions the partner slot `1`. -/
theorem frees_one (hR : ReturnSpec I m) {x : Frame} {a : ℕ} (h : Returns I m x a) :
    I.ret.frees 1 = true := by
  by_contra hf
  have := (holds_update_of_not_frees (Bool.eq_false_iff.2 hf) _ 0).2 (holds_of_returns hR h)
  rw [env_update_one] at this
  obtain ⟨_, _, _, ht, _⟩ := (hR.2 _ _ _).1 this
  rw [decodeWord_zero] at ht
  cases ht

/-- A return formula that witnesses a return mentions the action slot `2`. -/
theorem frees_two (hR : ReturnSpec I m) {x : Frame} {a : ℕ} (h : Returns I m x a) :
    I.ret.frees 2 = true := by
  by_contra hf
  have := (holds_update_of_not_frees (Bool.eq_false_iff.2 hf) _ 0).2 (holds_of_returns hR h)
  rw [env_update_two] at this
  obtain ⟨_, _, _, _, z, hz⟩ := (hR.2 _ _ _).1 this
  exact absurd hz.2.2.1 (by omega)

/-! ## The partial inverse of the joint query -/

theorem unquery_queryJ (hm : Installed.menugood m = true) {R : Formula} (h1 : R.frees 1 = true)
    (h2 : R.frees 2 = true) {s t a : Bytes} (ha : a ∈ m.dropLast) :
    unquery R m s (queryJ R (s, t) (Installed.aid a)) = some (t, a) := by
  have hf : m.dropLast.find? (fun b => queryJ R (s, t) (Installed.aid b) ==
      queryJ R (s, t) (Installed.aid a)) = some a := by
    cases hb : m.dropLast.find? (fun b => queryJ R (s, t) (Installed.aid b) ==
        queryJ R (s, t) (Installed.aid a)) with
    | none =>
      exact absurd (List.find?_eq_none.1 hb a ha) (by simp)
    | some b =>
      have hbm := List.mem_of_find?_eq_some hb
      have hq := List.find?_some hb
      simp only [beq_iff_eq] at hq
      rw [Installed.aid_injOn hm (List.mem_of_mem_dropLast hbm) (List.mem_of_mem_dropLast ha)
        (queryJ_inj h1 h2 hq).2]
  simp only [unquery, queryJ] at hf ⊢
  rw [formulaSlot_queryX_one h1]
  simp only [Option.bind_eq_bind, Option.bind_some, unname_name, hf, Option.pure_def]

theorem unquery_spec {R : Formula} {s t a : Bytes} {F : Formula}
    (h : unquery R m s F = some (t, a)) :
    a ∈ m.dropLast ∧ queryJ R (s, t) (Installed.aid a) = F := by
  match F, h with
  | .and X Y, h =>
    simp only [unquery, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨T, -, t', -, a', hf, rfl, rfl⟩ := h
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-! ## The ladder map at the closed checker -/

theorem ladderMap_ne_dflt_iff (hm : Installed.menugood m = true) {k : ℕ} {x : Frame} :
    ladderMap I m k x ≠ dflt m ↔ ladderMap I m k x ∈ m.dropLast := by
  rw [ladderMap_eq]
  cases hf : List.find? (fun a => decide (a ∈ ret m x.2) &&
      (search I x k (queryJ I.ret x (Installed.aid a))).isSome) m.dropLast with
  | none => simp [not_mem_dropLast_dflt hm]
  | some b =>
    have hb := List.mem_of_find?_eq_some hf
    simp only [Option.getD_some, hb, iff_true]
    rintro rfl
    exact not_mem_dropLast_dflt hm hb

theorem search_mem {x : Frame} {k : ℕ} {H : Formula} {w : Bytes}
    (h : search I x k H = some w) : w ∈ searchWords k :=
  List.mem_of_find?_eq_some h

theorem search_of_mem {x : Frame} {k : ℕ} {H : Formula} {w : Bytes} (hw : w ∈ searchWords k)
    (h : I.decode x w = some H) : (search I x k H).isSome := by
  unfold search
  rw [← searchWords]
  cases hf : (searchWords k).find? fun w => I.decode x w = some H with
  | none => exact absurd (List.find?_eq_none.1 hf w hw) (by simpa using h)
  | some _ => rfl

/-- An accepted scan for the joint query of a nondefault action fixes the ladder's action, for a
sound installation with the return specification. -/
theorem ladderMap_of_accept (hm : Installed.menugood m = true) (hs : Sound I)
    (hR : ReturnSpec I m) {k : ℕ} {x : Frame} {a : Bytes} {w : Bytes} (ha : a ∈ m.dropLast)
    (hw : w ∈ searchWords k) (hd : I.decode x w = some (queryJ I.ret x (Installed.aid a))) :
    ladderMap I m k x = a := by
  have ham := List.mem_of_mem_dropLast ha
  obtain ⟨hx, hx'⟩ := returns_of_joint hR (hs _ _ _ hd)
  have hret : a ∈ ret m x.2 := by
    have := retSoundness I m hm x.2 x.1 ⟨ham, hx'⟩
    exact this
  rw [ladderMap_eq]
  cases hf : List.find? (fun a => decide (a ∈ ret m x.2) &&
      (search I x k (queryJ I.ret x (Installed.aid a))).isSome) m.dropLast with
  | none =>
    have := List.find?_eq_none.1 hf a ha
    simp [hret, search_of_mem hw hd] at this
  | some b =>
    have hbm := List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hb
    obtain ⟨-, w', hw'⟩ := hb
    obtain ⟨hy, -⟩ := returns_of_joint hR (hs _ _ _ (search_spec hw'))
    obtain ⟨z, hz⟩ := hy
    obtain ⟨z', hz'⟩ := hx
    exact Installed.aid_injOn hm (List.mem_of_mem_dropLast hbm) ham (trace_unique hz hz').2

theorem mem_searchWords_zero {w : Bytes} (h : w ∈ searchWords 0) : w = [] := by
  have e : searchWords 0 = [[]] := rfl
  rw [e, List.mem_singleton] at h
  exact h

theorem length_searchWords_le (k : ℕ) (hk : 0 < k) : (searchWords k).length ≤ wordCount k := by
  unfold searchWords
  refine (List.length_filterMap_le _ _).trans ?_
  simp [Words.searchSize, show k ≠ 0 by omega]

theorem mem_listing_iff {k : ℕ} {t a : Bytes} :
    (t, a) ∈ listing I m k ↔ ∃ w ∈ searchWords k, w ≠ [] ∧ ∃ F,
      I.decode (ladder k m, []) w = some F ∧ unquery I.ret m (ladder k m) F = some (t, a) := by
  simp only [listing, List.mem_dedup, List.mem_filterMap]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  by_cases hw : w = []
  · simp [hw]
  · simp only [hw, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Option.bind_eq_some_iff]

/-- **Theorem 21** (effective finite support). -/
@[headline] theorem finiteSupport : FiniteSupport := by
  intro m pad vf R gs hs
  set I := Installation.closed vf gs R pad with hI
  have hm := hs.menu
  have hsound : Sound I := (checkerSoundness pad vf R gs hs.ground hs.verifier).1
  have hshort : RejectsShort I := rejectsShort_closed vf gs R pad
  have hframe : ∀ x y w, I.decode x w = I.decode y w := fun _ _ _ => rfl
  -- the listing characterizes the exceptions
  have hlist : ∀ k t a, (t, a) ∈ listing I m k ↔
      t ∈ exceptions I m k ∧ a = ladderMap I m k (ladder k m, t) := by
    intro k t a
    rw [mem_listing_iff]
    constructor
    · rintro ⟨w, hw, -, F, hd, hu⟩
      obtain ⟨ha, hF⟩ := unquery_spec hu
      rw [← hF, hframe _ (ladder k m, t)] at hd
      have := ladderMap_of_accept hm hsound hs.ret ha hw hd
      refine ⟨?_, this.symm⟩
      change ladderMap I m k (ladder k m, t) ≠ dflt m
      rw [this]
      rintro rfl
      exact not_mem_dropLast_dflt hm ha
    · rintro ⟨ht, rfl⟩
      have ha := (ladderMap_ne_dflt_iff hm).1 ht
      obtain ⟨-, w, hw⟩ := ladderMap_accepts hm ha rfl
      have hd := search_spec hw
      have hne : w ≠ [] := by
        rintro rfl
        rw [hshort _ [] (by simp)] at hd
        cases hd
      obtain ⟨hx, -⟩ := returns_of_joint hs.ret (hsound _ _ _ hd)
      refine ⟨w, search_mem hw, hne, _, (hframe _ _ _).trans hd, ?_⟩
      exact unquery_queryJ hm (frees_one hs.ret hx) (frees_two hs.ret hx) ha
  refine ⟨fun k hk => ?_, hlist, fun x => hshort x [] (by simp), ?_⟩
  · have hsub : exceptions I m k ⊆ ((listing I m k).map Prod.fst).toFinset := by
      intro t ht
      simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
      exact ⟨_, (hlist k t _).2 ⟨ht, rfl⟩, rfl⟩
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    refine ((List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)).trans ?_
    exact length_searchWords_le k hk
  · ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ht
    have ha := (ladderMap_ne_dflt_iff hm).1 ht
    obtain ⟨-, w, hw⟩ := ladderMap_accepts hm ha rfl
    have hd := search_spec hw
    rw [mem_searchWords_zero (search_mem hw), hshort _ [] (by simp)] at hd
    cases hd

end CDEBot.Abstract
