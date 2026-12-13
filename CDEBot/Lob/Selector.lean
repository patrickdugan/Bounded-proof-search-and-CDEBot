import CDEBot.Statements.Guest.Selector
import CDEBot.Lob.Logarithmic

/-!
# Rule words in the selector's shortlex search
-/

namespace CDEBot.Guest.Selector

open Bytes Surface Interpreter Claims
open Surface.Wire
open Lob (hexField_xfield xfield_printable mem_searchWords)

@[simp] theorem Action.ofByte_byte (a : Action) : Action.ofByte a.byte = some a := by
  cases a <;> decide

private theorem guardTerm_noParam {t : Term} (h : guardTerm t = true) : t.noParam = true := by
  induction t <;> simp_all [guardTerm, Term.noParam, Bool.and_eq_true]

theorem guardShape_noParam {g : Formula} (h : guardShape g = true) : g.noParam = true := by
  induction g <;> simp_all [guardShape, Formula.noParam, Bool.and_eq_true, guardTerm_noParam]

@[simp] theorem Rule.fields_encode (q : Rule) :
    Rule.fields q.encode = some (q.action, q.guard.encode, q.proof) := by
  let p := 1 + (xfield q.guard.encode).length
  have hh : q.encode.head? = some q.action.byte := rfl
  have h₁ : q.encode.drop 1 = xfield q.guard.encode ++ xfield q.proof := rfl
  have h₂ : q.encode.drop p = xfield q.proof ++ [] := by
    rw [show p = (xfield q.guard.encode).length + 1 by omega]
    simp only [Rule.encode, List.drop_succ_cons, List.append_nil]
    exact List.drop_left
  have hFirst : hexField q.encode 1 = some (p, q.guard.encode) := by
    simpa only [p, Lob.length_xfield] using hexField_xfield h₁
  have hSecond : hexField q.encode p = some (p + (xfield q.proof).length, q.proof) := by
    simpa only [Lob.length_xfield] using hexField_xfield h₂
  have hLen : p + (xfield q.proof).length = q.encode.length := by
    simp only [p, Rule.encode, List.length_cons, List.length_append]
    omega
  simp only [Rule.fields, hh, Option.bind_eq_bind, Option.bind_some, Action.ofByte_byte, hFirst,
    hSecond, hLen, ↓reduceIte]

@[simp, headline] theorem Rule.decode_encode (q : Rule) (h : guardShape q.guard = true) :
    Rule.decode q.encode = some q := by
  have hp := (Lob.Formula.noParam_iff _).mp (guardShape_noParam h)
  simp only [Rule.decode, Rule.fields_encode, Option.bind_eq_bind, Option.bind_some,
    Abstract.readFormulaAll_encode hp, h, ↓reduceIte]

theorem Rule.encode_printable (q : Rule) : ∀ b ∈ q.encode, b ∈ Words.alphabet := by
  simp only [Rule.encode, List.forall_mem_cons, List.forall_mem_append]
  refine ⟨?_, xfield_printable _, xfield_printable _⟩
  cases q.action <;> decide

/-- A true individual goal identifies the corresponding extended execution. -/
theorem Language.returns_of_true {L : Language} (hR : L.ReturnSpec) {x : Frame} {a : ℕ}
    (h : (queryX L.ret x a).True') : L.Returns x a := by
  unfold Formula.True' queryX at h
  rw [Abstract.holds_many_env _ _ _ (by simpa using hR.1)] at h
  simp only [List.map_cons, Abstract.value_name, Abstract.value_num, List.map_nil] at h
  exact (hR.2 x a).mp h

/-- A checked joint certificate yields both returns under the extended interpretation. -/
theorem Language.returns_of_certificate {L : Language} (hR : L.ReturnSpec)
    (hs : Sound L.installation) {x : Frame} {a : ℕ} {w : Bytes}
    (hw : L.installation.decode x w = some (queryJ L.ret x a)) :
    L.Returns x a ∧ L.Returns x.swap a := by
  have h := hs x w _ hw
  exact ⟨Language.returns_of_true hR h.1, Language.returns_of_true hR h.2⟩

/-- The defection test of CUPOD exhausts at every budget against an unconditional cooperator. -/
theorem Language.no_defection_hit_of_cooperator {L : Language} (hR : L.ReturnSpec)
    (hs : Sound L.installation) {cooperator cupod : Bytes} (k : ℕ)
    (hc : L.Returns (cooperator, cupod) Action.coop.id) :
    search L.installation (cupod, cooperator) k
      (queryY L.ret (cupod, cooperator) Action.defect.id) = none := by
  cases h : search L.installation (cupod, cooperator) k
      (queryY L.ret (cupod, cooperator) Action.defect.id) with
  | none => rfl
  | some w =>
    have hd := hs _ w _ (Abstract.search_spec h)
    exact False.elim (by
      have hd' : L.Returns (cooperator, cupod) Action.defect.id :=
        Language.returns_of_true hR hd
      exact (by decide : Action.coop.id ≠ Action.defect.id) (Language.returns_unique hc hd'))

end CDEBot.Guest.Selector
