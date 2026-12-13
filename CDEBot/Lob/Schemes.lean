import CDEBot.Lob.HalfBudget

/-!
# Certificate schemes in ℕ

The proof of uniform acceptance in PA uses these syntactic facts about certificate schemes.

* `typed_wf`: the end of a scheme has no template arguments and at most one free slot, the budget
  slot;
* `spec_end`: **the end of a specialization node.** The child of `spec S` decodes to the instance
  `(∀H)(k̄) = ∀H'` of its end, and `H'(k̄)` is `(H(x/x))(k̄)`, the instance of the end the scheme
  printer writes for `spec S`;
* the facts used by induction on schemes for a generic verifier formula `vf`: the
  inversion of `typed` at modus ponens and specialization (`typed_mp_inv`, `typed_spec_inv`), the
  number of input words each constructor prints (`lam_m_mp`, `lam_m_spec`, `lam_m_hole`,
  `lam_m_qhole`), `maxCmp_le_cutoff`, and the well-formedness of the internal statement
  (`internal_noParam`, `internal_scope`).
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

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

/-! ## The induction on schemes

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
