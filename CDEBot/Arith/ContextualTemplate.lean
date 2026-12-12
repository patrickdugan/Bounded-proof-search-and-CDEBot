import CDEBot.Arith.JointTemplate

/-!
# The contextual template with budget and source slots (M22b)

The ladder name is shifted under the universal source binder. Substituting a budget numeral
leaves the source variable bound and produces the exact instance required by `ContextualGoal`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface CDEBot.Lob

private theorem shift_subst_one (t : Term) (n k : ℕ) :
    (t.shift n 0).bind (Formula.substVar 0 (Term.num k) 1 (n + 1)) .param =
      (t.bind (Formula.substVar 0 (Term.num k) 1 1) .param).shift n 0 := by
  unfold Term.shift
  rw [Term.bind_bind, Term.bind_bind]
  apply Term.bind_congr
  · intro i _
    simp only [Nat.zero_le, ↓reduceIte]
    rcases i with _ | _ | i
    · simp [Formula.substVar, Term.bind]
    · simp only [Term.bind, Nat.add_comm 1 n]
      simp [Formula.substVar, Term.shift_closed (Term.scope_num _),
        Term.bind_closed (Term.scope_num _), Nat.add_comm]
    · have h : n + 1 < i + 1 + 1 + n := by omega
      have e : i + 1 + 1 + n - 1 = i + 1 + n := by omega
      simp [Formula.substVar, Term.bind, h, ne_of_gt h, e]
  · intro _; rfl

private theorem many_subst_one (R : Formula) (args : List Term) (hR : R.scope ≤ args.length)
    (k : ℕ) :
    (R.many args).bind (Formula.substVar 0 (Term.num k) 1)
        (fun _ => .param) (fun _ => .param) 1 =
      R.many (args.map (fun t => t.bind (Formula.substVar 0 (Term.num k) 1 1) .param)) := by
  unfold Formula.many
  rw [Formula.bind_bind]
  refine Formula.bind_congr R 0 (fun n i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Nat.sub_zero]
  by_cases hn : i < n
  · simp [Formula.manyVar, hn, Formula.substVar, Term.bind, show i < n + 1 by omega]
  · have hi' : i - n < args.length := by omega
    simp [Formula.manyVar, hn, List.getElem?_map, List.getElem?_eq_getElem hi', shift_subst_one]

private theorem ladder_shift_subst (m : List Bytes) (k : ℕ) :
    ((ladderName m).shift 1 0).bind (Formula.substVar 0 (Term.num k) 1 1) .param =
      name (Guest.ladder k m) := by
  rw [← ladderName_subst]
  unfold Term.shift Term.subst
  rw [Term.bind_bind]
  apply Term.bind_congr
  · intro i hi
    have h := (ladderName_shape m).2
    obtain rfl : i = 0 := by omega
    simp [Formula.substVar, Term.bind, Term.shift_closed (Term.scope_num _)]
  · intro _; rfl

/-- The body of the contextual goal with slots for the source and the budget. -/
noncomputable def contextualBody (R : Formula) (m : List Bytes) (i : ℕ) : Formula :=
  let u := (ladderName m).shift 1 0
  let a := Term.num (Installed.aid (act m i))
  .imp (.eq (.good (Term.num (Installed.menucode m)) (Term.num i) (.var 1) (.var 0))
    (Term.num 1)) (.and (R.many [u, .var 0, a]) (R.many [.var 0, u, a]))

/-- The contextual goal before filling the budget slot. -/
noncomputable def contextualTemplate (d : LobData) (m : List Bytes) (i : ℕ) : Formula :=
  .all (contextualBody d.retLoc m i)

/-- The contextual template specializes literally to the goal with the binder for the source. -/
theorem contextualTemplate_uniform (d : LobData) (m : List Bytes) (i : ℕ)
    (hR : d.retLoc.scope ≤ 3) : ContextualGoal d m i (contextualTemplate d m i) := by
  let u := (ladderName m).shift 1 0
  let a := Term.num (Installed.aid (act m i))
  have hu : u.scope ≤ 2 := (Lob.Term.scope_shift_le _ _ _).trans
    (Nat.add_le_add_right (ladderName_shape m).2 1)
  have hx : (d.retLoc.many [u, .var 0, a]).scope ≤ 2 :=
    Lob.Formula.scope_many_le hR (by simp [hu, Term.scope, a, Term.scope_num])
  have hy : (d.retLoc.many [.var 0, u, a]).scope ≤ 2 :=
    Lob.Formula.scope_many_le hR (by simp [hu, Term.scope, a, Term.scope_num])
  refine ⟨?_, ?_⟩
  · simpa [contextualTemplate, contextualBody, Formula.scope, u, a, Term.scope, Term.scope_num,
      max_le_iff]
      using And.intro hx hy
  · intro k
    have hnum (n : ℕ) : (Term.num n).bind (Formula.substVar 0 (Term.num k) 1 1) .param =
        Term.num n := Term.bind_closed (Term.scope_num _) _
    have hk : Formula.substVar 0 (Term.num k) 1 1 1 = Term.num k := by
      simp [Formula.substVar, Term.shift_closed (Term.scope_num _)]
    have hz₀ : Formula.substVar 0 (Term.num k) 1 1 0 = Term.var 0 := rfl
    have hz : (Term.var 0).bind (Formula.substVar 0 (Term.num k) 1 1) .param = .var 0 := rfl
    unfold contextualTemplate contextualBody Formula.instantiate Formula.subst
    simp only [Formula.bind, Nat.zero_add, Term.bind, hnum, hk, hz₀]
    rw [many_subst_one _ _ hR, many_subst_one _ _ hR]
    simp only [List.map_cons, List.map_nil, ladder_shift_subst, hz, hnum]

/-- The contextual template inherits the installed return formula's freedom from parameters. -/
theorem contextualTemplate_noParam (d : LobData) (m : List Bytes) (i : ℕ)
    (hR : d.retLoc.noParam = true) : (contextualTemplate d m i).noParam = true := by
  let u := (ladderName m).shift 1 0
  let a := Term.num (Installed.aid (act m i))
  have hu : u.noParam = true := Lob.Term.noParam_shift (ladderName_shape m).1 1 0
  have hx : (d.retLoc.many [u, .var 0, a]).noParam = true :=
    Lob.Formula.noParam_many hR (by simp [hu, Term.noParam, a])
  have hy : (d.retLoc.many [.var 0, u, a]).noParam = true :=
    Lob.Formula.noParam_many hR (by simp [hu, Term.noParam, a])
  simp only [contextualTemplate, contextualBody, Formula.noParam, Term.noParam, Term.noParam_num,
    Bool.true_and, u, a, hx, hy]

end CDEBot.Arith
