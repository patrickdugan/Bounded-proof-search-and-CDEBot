import CDEBot.Lob.Certs
import CDEBot.Arith.Verifier

open CDEBot CDEBot.Surface CDEBot.Claims
namespace CDEFinal

/-- Transport an actual tag-zero success, with no assumption about the payload
    except what the decoder checked. Proof by opening just the outer record. -/
theorem transportBase {w : Bytes} {e : Formula} (tag : w[0]? = some 48)
    (ok : decode w .falsum [] false = some e) (vf : Formula) (gs : List Formula)
    (same : tr gs e = tr [] e) : decode w vf gs false = some e := by
  have h := Abstract.cert_of_decode ok
  apply Lob.decode_of_cert
  rw [Abstract.cert_succ] at h ⊢
  simp only [tag, Option.bind_some, UInt8.reduceLT, false_or,
    ↓reduceIte, Bool.false_and, Bool.false_eq_true, Abstract.certBody,
    Abstract.body48] at h ⊢
  simp only [Option.bind_eq_some_iff] at h ⊢
  obtain ⟨field, hfield, f, hf, rest⟩ := h
  refine ⟨field, hfield, f, hf, ?_⟩
  by_cases hs : f.scope ≠ 0
  · simp [hs] at rest
  simp only [hs, ↓reduceIte, Option.bind_eq_some_iff] at rest ⊢
  obtain ⟨pl, hpl, hend⟩ := rest
  refine ⟨pl, hpl, ?_⟩
  split at hend
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj hend)
    rw [same]
    simp_all
  · contradiction

/-- Evidence for ordinary proof trees. Leaves require actual decoder acceptance,
    not only correct syntax. No quotation node or extra proof rule. -/
inductive Plain : Bytes → Formula → Prop
  | base {w e} : w[0]? = some 48 → decode w .falsum [] false = some e →
      (∀ gs, tr gs e = tr [] e) → Plain w e
  | mp {u v h f} : f.scope = 0 → f.noParam = true →
      Plain u (.imp h f) → Plain v h → Plain (mpWord f u v) f
  | spec {u h f t} : f.scope = 0 → f.noParam = true → t.ground = true →
      Plain u (.all h) → h.instantiate t = f → Plain (specWord f t u) f

theorem Plain.accept {w e} (p : Plain w e) (vf : Formula) (gs : List Formula) :
    decode w vf gs false = some e := by
  induction p with
  | base tag ok same => exact transportBase tag ok vf gs (same gs)
  | mp hs hp _ _ ih ik => exact Lob.decode_mpWord hs hp ih ik
  | spec hs hp ht _ he ih => exact Lob.decode_specWord hs hp ht ih he


open CDEBot.Arith

/-- In particular a tag-zero replay suffices for an ordinary end whose
    translation is registry independent. This uses no materialized verifier. -/
theorem Plain.erase {gs : List Formula} (provider : GraphProvider gs) {w e}
    (p : Plain w e) : paThm (tr gs e) :=
  Verifier.decode_paThm provider (p.accept (Verifier.verifier false gs) gs)

#audit_axioms transportBase
#audit_axioms Plain.accept
#audit_axioms Plain.erase
end CDEFinal
