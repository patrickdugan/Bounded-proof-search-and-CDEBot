import CDEBot.Arith.Scan
import CDEBot.Arith.MachineComplete
import CDEBot.Lob.Certs

/-!
# Encodings of tagged terms and the term reader of the checker

* `termOfTag_enc`: the term that `Machine.termOfTag` builds from a tag of arity less than five
  and that many arguments is encoded as the tag byte followed by the encodings of the arguments.
  The reader program of `Arith/ReadProg.lean` uses this at the nodes of a term.
* `readTermAll_eq_some_iff`: the term reader of the checker, without declarations or template
  arguments, returns `t` on a word exactly when the word is the encoding of `t` and `t` has no
  template argument. The checker program of `Arith/CertProg.lean` uses this at the encodings
  of numerals.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire

namespace Scan

/-! ## Terms built from a tag -/

theorem termOfTag_enc {x : ℕ} (hx : Machine.tArity x < 5) {cs : List Term}
    (hl : cs.length = Machine.tArity x) :
    (Machine.termOfTag x cs).encode = UInt8.ofNat x :: (cs.map Term.encode).flatten := by
  rcases Machine.tArity_lt hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, cs⟩⟩⟩⟩⟩ <;>
  simp [Machine.tArity] at hl <;>
  simp [Machine.termOfTag, Term.encode]

/-! ## The term reader of the checker -/

/-- A word reads as a term exactly when it is the encoding of a term without template
arguments. -/
theorem readTermAll_eq_some_iff {w : Bytes} {t : Term} :
    readTermAll w = some t ↔ w = t.encode ∧ t.noParam = true := by
  constructor
  · intro h
    unfold readTermAll at h
    split at h
    · rename_i q t' hr
      split_ifs at h with hq
      obtain rfl := Option.some.inj h
      have h1 := readTerm_exact w _ _ _ _ _ hr
      have h2 := Abstract.readTerm_spec w _ _ _ _ _ hr
      subst hq
      refine ⟨by simpa using h1, (Lob.Term.noParam_iff _).2 h2.1⟩
    · simp at h
  · rintro ⟨rfl, ht⟩
    exact Lob.readTermAll_encode ht

end Scan

end CDEBot.Arith
