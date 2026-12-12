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

@[simp] theorem Rule.decode_encode (q : Rule) (h : guardShape q.guard = true) :
    Rule.decode q.encode = some q := by
  have hp := (Lob.Formula.noParam_iff _).mp (guardShape_noParam h)
  simp only [Rule.decode, Rule.fields_encode, Option.bind_eq_bind, Option.bind_some,
    Abstract.readFormulaAll_encode hp, h, ↓reduceIte]

theorem Rule.encode_printable (q : Rule) : ∀ b ∈ q.encode, b ∈ Words.alphabet := by
  simp only [Rule.encode, List.forall_mem_cons, List.forall_mem_append]
  refine ⟨?_, xfield_printable _, xfield_printable _⟩
  cases q.action <;> decide

/-- A rule that fits the budget and applies supplies a live rank in the selector's search. -/
theorem Language.ruleAt_of_applies {L : Language} {x : Frame} {k : ℕ} {q : Rule}
    (hLen : q.encode.length ≤ k) (ha : L.applies x k q = true) :
    ∃ rank < Words.searchSize 100 k, L.ruleAt x k rank = some q := by
  have hp : 0 < q.encode.length := by simp [Rule.encode]
  have hs : guardShape q.guard = true := by
    simp only [Language.applies, Language.valid, Bool.and_eq_true] at ha
    exact ha.1.1.1
  have hm := mem_searchWords (hp.trans_le hLen) q.encode_printable hp hLen
  simp only [searchWords, List.mem_filterMap, List.mem_range] at hm
  obtain ⟨rank, hRank, hWord⟩ := hm
  exact ⟨rank, hRank, by simp [Language.ruleAt, hWord, Rule.decode_encode q hs, ha]⟩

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

/-- Closed checker soundness and determinism rule out a double hit in the standard model. -/
theorem Language.no_double_hit {L : Language} (hR : L.ReturnSpec) (hs : Sound L.installation)
    (x : Frame) (k : ℕ) (hc : L.jointHit x k .coop = true) (hd : L.jointHit x k .defect = true) :
    False := by
  unfold Language.jointHit at hc hd
  obtain ⟨wc, hwc⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨wd, hwd⟩ := Option.isSome_iff_exists.mp hd
  have hrC := (Language.returns_of_certificate hR hs (Abstract.search_spec hwc)).1
  have hrD := (Language.returns_of_certificate hR hs (Abstract.search_spec hwd)).1
  exact (by decide : Action.coop.id ≠ Action.defect.id) (Language.returns_unique hrC hrD)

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

/-- Once the PA half-budget premise is established for an encounter, lifting supplies its
two returns in the standard model on a common tail. -/
theorem Language.returns_on_tail {L : Language} {d : LobData} (hI : d.closedI = L.installation)
    (hRet : d.ret = L.ret) (hd : CertLaws d) (hR : L.ReturnSpec) (hs : Sound L.installation)
    {t : ℕ → Bytes} (a : Action) (hp : Premise8 d d.ret (fun k => (source k, t k)) a.label) :
    ∃ K, ∀ k > K, L.Returns (source k, t k) a.id ∧ L.Returns (t k, source k) a.id := by
  obtain ⟨K, _, _, gen, hgen⟩ := Lob.premise_words hd hp
  refine ⟨K, fun k hk => ?_⟩
  have hw := (hgen k hk).1
  change d.closedI.decode (source k, t k) (gen k).1 = some (queryJ d.ret (source k, t k) a.id) at hw
  rw [hI, hRet] at hw
  exact Language.returns_of_certificate hR hs hw

end CDEBot.Guest.Selector
