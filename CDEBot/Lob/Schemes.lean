import CDEBot.Lob.HalfBudget

/-!
# Certificate schemes in ℕ (M20b, M20e)

Syntactic facts about the certificate schemes of Proposition 33, used by the proof of
`CertLaws.uniform` inside PA:

* `typed_wf`: the end of a scheme has no template arguments and at most one free slot, the budget
  slot;
* `spec_end`: **the end of a specialization node.** The child of `spec S` decodes to the instance
  `(∀H)(k̄) = ∀H'` of its end, and `H'(k̄)` is `(H(x/x))(k̄)`, the instance of the end the scheme
  printer writes for `spec S`;
* the facts the induction on schemes of M20e uses, at a generic verifier formula `vf`: the
  inversion of `typed` at modus ponens and specialization (`typed_mp_inv`, `typed_spec_inv`), the
  number of input words each constructor prints (`lam_m_mp`, `lam_m_spec`, `lam_m_hole`,
  `lam_m_qhole`), `maxCmp_le_cutoff`, and the well-formedness of the internal statement
  (`internal_noParam`, `internal_scope`).
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

/-! ## Moving the depth of a substitution -/

/-- A substitution started at depth `n + k` is the substitution with the depths moved by `k`,
started at depth `n`. -/
theorem Formula.bind_add_depth (σ πt : ℕ → ℕ → Term) (πf : ℕ → ℕ → Formula) (k : ℕ) :
    ∀ (f : Formula) (n : ℕ), f.bind σ πt πf (n + k) =
      f.bind (fun m => σ (m + k)) (fun m => πt (m + k)) (fun m => πf (m + k)) n := by
  intro f
  induction f with
  | eq a b => intro n; rfl
  | lt a b => intro n; rfl
  | falsum => intro n; rfl
  | imp p q ihp ihq => intro n; simp only [Formula.bind, ihp n, ihq n]
  | and p q ihp ihq => intro n; simp only [Formula.bind, ihp n, ihq n]
  | or p q ihp ihq => intro n; simp only [Formula.bind, ihp n, ihq n]
  | all p ih => intro n; simp only [Formula.bind, Nat.add_right_comm n k 1, ih (n + 1)]
  | ex p ih => intro n; simp only [Formula.bind, Nat.add_right_comm n k 1, ih (n + 1)]
  | param j => intro n; rfl

/-! ## The end of a specialization node -/

/-- The body of the instance `(∀H)(t)`. -/
def specBody (H : Formula) (t : Term) : Formula :=
  H.bind (Formula.substVar 0 t 1) (fun _ j => .param j) (fun _ j => .param j) 1

/-- **The end of a specialization node**: `(∀H)(t) = ∀H'` with `H'(t) = (H(x/x))(t)`, for a
closed `t` and a body `H` with at most two free slots. -/
theorem spec_end {H : Formula} (hH : H.scope ≤ 2) {t : Term} (ht : t.scope = 0) :
    (Formula.all H).instantiate t = .all (specBody H t) ∧
      (specBody H t).instantiate t = (H.instantiate (.var 0)).instantiate t := by
  refine ⟨rfl, ?_⟩
  unfold specBody Formula.instantiate Formula.subst
  rw [Formula.bind_bind, Formula.bind_bind, show (1 : ℕ) = 0 + 1 from rfl,
    Formula.bind_add_depth]
  refine Formula.bind_congr H 0 (fun m i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  have hi2 : i < m + 2 := by omega
  simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
  rcases Nat.lt_trichotomy i m with h | rfl | h
  · simp [Formula.substVar, Term.bind, h, Nat.lt_succ_of_lt h]
  · simp [Formula.substVar, Term.bind, Term.shift]
  · obtain rfl : i = m + 1 := by omega
    simp [Formula.substVar, Term.bind, Term.shift_closed ht, Term.bind_closed ht]

/-! ## Well-formed ends -/

/-- **The end of a scheme** has no template arguments and at most one free slot. -/
theorem typed_wf {vf : Formula} {gs : List Formula} {φ : Formula} {D : ℕ}
    (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2) (hφ : φ.noParam = true) (hφs : φ.scope ≤ 1) :
    ∀ (S : Scheme) {χ : Formula}, S.typed vf gs φ D = some χ → χ.noParam = true ∧ χ.scope ≤ 1
  | .word e, χ, h => by
    have := end_of_decode (show decode e vf gs false = some χ from h)
    exact ⟨this.1, by omega⟩
  | .hole, χ, h => by
    simp only [Scheme.typed, Option.some.injEq] at h
    exact h ▸ ⟨hφ, hφs⟩
  | .qhole, χ, h => by
    simp only [Scheme.typed, Option.some.injEq] at h
    exact h ▸ ⟨boxDiv_noParam hvf _ _, boxDiv_scope hvs _ _⟩
  | .cmp j, χ, h => by
    simp only [Scheme.typed, Option.some.injEq] at h
    exact h ▸ ⟨noParam_lt_var j, by rw [scope_lt_var]⟩
  | .mp S T, χ, h => by
    unfold Scheme.typed at h
    split at h
    · rename_i H F H' hS _
      split_ifs at h
      simp only [Option.some.injEq] at h
      subst h
      have := typed_wf hvf hvs hφ hφs S hS
      simp only [Formula.noParam, Bool.and_eq_true, Formula.scope] at this
      exact ⟨this.1.2, by omega⟩
    · exact absurd h (by simp)
  | .spec S, χ, h => by
    unfold Scheme.typed at h
    split at h
    · rename_i H hS
      simp only [Option.some.injEq] at h
      subst h
      have := typed_wf hvf hvs hφ hφs S hS
      simp only [Formula.noParam, Formula.scope] at this
      refine ⟨Formula.noParam_instantiate this.1 rfl, ?_⟩
      unfold Formula.instantiate Formula.subst
      refine Formula.scope_bind_le H 0 1 (fun j i hi => ?_) (fun _ _ => by simp [Term.scope])
        (fun _ _ => by simp [Formula.scope])
      simp only [Nat.zero_add, Formula.substVar]
      split_ifs <;> simp_all [Term.scope, Term.shift, Term.bind] <;> omega
    · exact absurd h (by simp)

/-! ## The induction on schemes (M20e)

All facts below hold at a generic verifier formula `vf`, so that the internal induction never
computes with the code of the installed verifier. -/

/-- **Inversion at modus ponens**: the children of a typed node `mp S T` with end `χ` have the
ends `H → χ` and `H`. -/
theorem typed_mp_inv {vf : Formula} {gs : List Formula} {φ : Formula} {D : ℕ} {S T : Scheme}
    {χ : Formula} (h : (Scheme.mp S T).typed vf gs φ D = some χ) :
    ∃ H, S.typed vf gs φ D = some (.imp H χ) ∧ T.typed vf gs φ D = some H := by
  unfold Scheme.typed at h
  split at h
  · rename_i H F H' hS hT
    split_ifs at h with hH
    simp only [Option.some.injEq] at h
    subst hH h
    exact ⟨_, hS, hT⟩
  · exact absurd h (by simp)

/-- **Inversion at specialization**: the child of a typed node `spec S` with end `χ` has an end
`∀H`, and `χ` is `H(x/x)`. -/
theorem typed_spec_inv {vf : Formula} {gs : List Formula} {φ : Formula} {D : ℕ} {S : Scheme}
    {χ : Formula} (h : (Scheme.spec S).typed vf gs φ D = some χ) :
    ∃ H, S.typed vf gs φ D = some (.all H) ∧ χ = H.instantiate (.var 0) := by
  unfold Scheme.typed at h
  split at h
  · rename_i H hS
    simp only [Option.some.injEq] at h
    exact ⟨H, hS, h.symm⟩
  · exact absurd h (by simp)

/-- The input count of a modus ponens node is the sum over its children: its end field prints no
input word. -/
theorem lam_m_mp (vf : Formula) (gs : List Formula) (φ : Formula) (D : ℕ) (S T : Scheme) :
    ((Scheme.mp S T).printer vf gs φ D).lam.m =
      (S.printer vf gs φ D).lam.m + (T.printer vf gs φ D).lam.m := by
  simp [Scheme.printer, Printer.lam, formulaPrinter_m]

/-- The input count of a specialization node is that of its child. -/
theorem lam_m_spec (vf : Formula) (gs : List Formula) (φ : Formula) (D : ℕ) (S : Scheme) :
    ((Scheme.spec S).printer vf gs φ D).lam.m = (S.printer vf gs φ D).lam.m := by
  simp [Scheme.printer, Printer.lam, formulaPrinter_m]

/-- The input prints the input word once. -/
theorem lam_m_hole (vf : Formula) (gs : List Formula) (φ : Formula) (D : ℕ) :
    (Scheme.hole.printer vf gs φ D).lam.m = 1 :=
  rfl

/-- The bounded quotation of the input prints the input word once. -/
theorem lam_m_qhole (vf : Formula) (gs : List Formula) (φ : Formula) (D : ℕ) :
    (Scheme.qhole.printer vf gs φ D).lam.m = 1 := by
  simp [Scheme.printer, Printer.lam, formulaPrinter_m]

/-- The cutoff of a scheme lies beyond its comparison bounds. -/
theorem maxCmp_le_cutoff (vf : Formula) (gs : List Formula) (φ : Formula) (D D' : ℕ)
    (S : Scheme) : S.maxCmp ≤ S.cutoff vf gs φ D D' :=
  le_max_left _ _

/-- The internal statement of a scheme has no template arguments. -/
theorem internal_noParam {vf : Formula} (hvf : vf.noParam = true) (gs : List Formula)
    (φ : Formula) (D : ℕ) (χ : Formula) (D' : ℕ) (S : Scheme) :
    (S.internal vf gs φ D χ D').noParam = true := by
  unfold Scheme.internal
  split_ifs
  · exact boxDiv_noParam hvf χ D'
  · simp only [Formula.noParam, Bool.and_eq_true]
    exact ⟨boxDiv_noParam hvf φ D, boxDiv_noParam hvf χ D'⟩

/-- The internal statement of a scheme has at most one free slot, the budget slot. -/
theorem internal_scope {vf : Formula} (hvs : vf.scope ≤ 2) (gs : List Formula) (φ : Formula)
    (D : ℕ) (χ : Formula) (D' : ℕ) (S : Scheme) : (S.internal vf gs φ D χ D').scope ≤ 1 := by
  unfold Scheme.internal
  split_ifs
  · exact boxDiv_scope hvs χ D'
  · simp only [Formula.scope, max_le_iff]
    exact ⟨boxDiv_scope hvs φ D, boxDiv_scope hvs χ D'⟩

end CDEBot.Lob
