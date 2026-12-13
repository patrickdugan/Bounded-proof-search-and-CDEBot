import CDEBot.Arith.OpponentName
import CDEBot.Arith.Return
import CDEBot.Lob.Logarithmic

/-!
# Literal joint goals at each budget

Instantiating the budget through the two term contexts yields the exact closed goal code at
the corresponding frame. The substitution also works under the binders of the return formula.
-/

namespace CDEBot.Arith

open CDEBot.Abstract (Block tmpl nameFrom ladderBlocks opponentBlocks)
open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Interpreter
open CDEBot.Surface CDEBot.Lob

private theorem shift_subst_budget (a : Term) (k n : ℕ) :
    (a.shift n 0).bind (Formula.substVar 0 (Term.num k) 1 n) .param =
      (Term.subst 0 (Term.num k) 1 a).shift n 0 := by
  unfold Term.shift Term.subst
  rw [Term.bind_bind, Term.bind_bind]
  apply Term.bind_congr
  · intro i _
    simp only [Nat.zero_le, ↓reduceIte, Term.bind]
    rcases i with _ | i
    · simp [Formula.substVar, Term.shift_closed (Term.scope_num _),
        Term.bind_closed (Term.scope_num _)]
    · have h₂ : n < i + 1 + n := by omega
      have e : i + 1 + n - 1 = i + n := by omega
      simp [Formula.substVar, h₂, e, Term.bind]
  · intro _; rfl

/-- Instantiating the budget after filling the formula's free slots substitutes it in each
of the supplied terms. -/
theorem instantiate_many_budget (R : Formula) (args : List Term) (hR : R.scope ≤ args.length)
    (k : ℕ) : (R.many args).instantiate (Term.num k) =
      R.many (args.map (Term.subst 0 (Term.num k) 1)) := by
  unfold Formula.instantiate Formula.subst Formula.many
  rw [Formula.bind_bind]
  refine Formula.bind_congr R 0 (fun n i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Nat.sub_zero, Nat.add_zero]
  by_cases hn : i < n
  · simp [Formula.manyVar, hn, Formula.substVar, Term.bind]
  · have hi' : i - n < args.length := by omega
    simp [Formula.manyVar, hn, List.getElem?_map, List.getElem?_eq_getElem hi', shift_subst_budget]

private theorem chunk_scope (w : Bytes) : (chunk w).scope = 0 := by
  unfold chunk
  split <;> simp [Term.scope, Term.scope_num]

private theorem nameFrom_closed (cs : List Bytes) (t : Term) (ht : t.scope = 0) :
    (nameFrom t cs).scope = 0 := by
  induction cs generalizing t with
  | nil => exact ht
  | cons c cs ih => exact ih _ (by simp [Term.scope, ht, chunk_scope])

private theorem tmpl_closed (bs : List Block) (pend : Bytes) (t : Term) (ht : t.scope = 0) :
    (tmpl t pend bs).scope = 0 := by
  induction bs generalizing t pend with
  | nil => exact nameFrom_closed _ _ ht
  | cons b bs ih =>
    cases b with
    | «lit» w => exact ih _ _ ht
    | hole u v => exact ih _ _ (by simp [Term.scope, nameFrom_closed _ _ ht])

/-- Specializing the free budget slot agrees with plugging its numeral into the name template. -/
theorem plug_budget_subst (t : Term) (ht : t.scope = 0) (k : ℕ) :
    Term.subst 0 (Term.num k) 1 (t.plug [.inl (.var 0)]) = t.plug [.inl (Term.num k)] := by
  unfold Term.plug Term.subst
  rw [Term.bind_bind]
  apply Term.bind_congr
  · intro i hi
    rw [ht] at hi
    exact (Nat.not_lt_zero i hi).elim
  · intro j
    cases j with
    | zero => simp [Term.shift, Formula.substVar, Term.bind, Term.bind_closed (Term.scope_num _)]
    | succ j => rfl

/-- Specializing a well-formed decimal template gives the literal source name. -/
theorem tmpl_subst (bs : List Block) (k : ℕ) (h : ∀ b ∈ bs, b.Ok) :
    Term.subst 0 (Term.num k) 1 ((tmpl (Term.num 1) [] bs).plug [.inl (.var 0)]) =
      name (bs.flatMap (Block.inst k)) := by
  rw [plug_budget_subst _ (tmpl_closed _ _ _ (Term.scope_num _))]
  exact (Abstract.name_flatMap bs h k).symm

@[headline] theorem ladderName_subst (m : List Bytes) (k : ℕ) :
    Term.subst 0 (Term.num k) 1 (ladderName m) = name (ladder k m) := by
  rw [Abstract.ladder_eq]
  exact tmpl_subst _ _ (Abstract.ladderBlocks_ok m)

@[headline] theorem opponentName_subst (p a : Bytes) (T : Tree Bytes Bytes) (k : ℕ) :
    Term.subst 0 (Term.num k) 1 (opponentName p a T) = name (opponent p a T k) := by
  rw [Abstract.opponent_eq]
  exact tmpl_subst _ _ (Abstract.opponentBlocks_ok p a T)

/-- The joint query with the budget left free in the two source names. -/
def jointTemplate (R : Formula) (U W : Term) (a : ℕ) : Formula :=
  .and (R.many [U, W, Term.num a]) (R.many [W, U, Term.num a])

theorem jointTemplate_instance_of_names {R : Formula} (hR : R.scope ≤ 3) {U W : Term} {x : Frame}
    (k a : ℕ) (hU : Term.subst 0 (Term.num k) 1 U = name x.1)
    (hW : Term.subst 0 (Term.num k) 1 W = name x.2) :
    (jointTemplate R U W a).instantiate (Term.num k) = queryJ R x a := by
  have hNum : Term.subst 0 (Term.num k) 1 (Term.num a) = Term.num a :=
    Term.bind_closed (Term.scope_num _) _
  change Formula.and ((R.many [U, W, Term.num a]).instantiate (Term.num k))
    ((R.many [W, U, Term.num a]).instantiate (Term.num k)) = _
  rw [instantiate_many_budget _ _ hR, instantiate_many_budget _ _ hR]
  simp [queryJ, queryY, queryX, Frame.swap, hU, hW, hNum]

theorem jointTemplate_uniform {R : Formula} (hR : R.scope ≤ 3) {U W : Term} {x : ℕ → Frame}
    (hU : U.scope ≤ 1) (hW : W.scope ≤ 1) (a : ℕ)
    (hU' : ∀ k, Term.subst 0 (Term.num k) 1 U = name (x k).1)
    (hW' : ∀ k, Term.subst 0 (Term.num k) 1 W = name (x k).2) :
    Uniform (jointTemplate R U W a) (fun k => queryJ R (x k) a) := by
  have hs (u w : Term) (hu : u.scope ≤ 1) (hw : w.scope ≤ 1) :
      (R.many [u, w, Term.num a]).scope ≤ 1 := by
    apply Lob.Formula.scope_many_le (by exact hR)
    simp [hu, hw, Term.scope_num]
  refine ⟨Nat.max_le.mpr ⟨hs U W hU hW, hs W U hW hU⟩, ?_⟩
  exact fun k => jointTemplate_instance_of_names hR k a (hU' k) (hW' k)

/-- The chosen joint formula has the exact closed instances for the ladder and printed tree. -/
@[headline] theorem opponentJoint_uniform {R : Formula} (hR : R.scope ≤ 3) (m : List Bytes)
    (p a : Bytes) (T : Tree Bytes Bytes) :
    Uniform (jointTemplate R (ladderName m) (opponentName p a T) (Installed.aid a))
      (fun k => queryJ R (templateFrame m p a T k) (Installed.aid a)) :=
  jointTemplate_uniform hR (ladderName_shape m).2 (opponentName_shape p a T).2 _
    (ladderName_subst m) (opponentName_subst p a T)

/-- The same joint formula specializes to the two fixed ladder orders. -/
@[headline]
theorem ladderJoint_uniform {R : Formula} (hR : R.scope ≤ 3) (l r : List Bytes) (a : Bytes) :
    Uniform (jointTemplate R (ladderName l) (ladderName r) (Installed.aid a))
      (fun k => queryJ R (ladder k l, ladder k r) (Installed.aid a)) :=
  jointTemplate_uniform hR (ladderName_shape l).2 (ladderName_shape r).2 _
    (ladderName_subst l) (ladderName_subst r)

end CDEBot.Arith
