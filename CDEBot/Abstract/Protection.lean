import CDEBot.Abstract.Checker
import CDEBot.Abstract.Ladder
import CDEBot.Abstract.Returns
import Mathlib.Data.List.Find

/-!
# Protection (M10)

Checker soundness turns accepted joint evidence into returns: a decoded end `J_a(x)` is true in ℕ,
and the return specification (14) reads its two conjuncts as returns of `a` at `x` and at `τx`.

* `traces_of_joint` (the trace-existence half of Proposition 15): joint evidence
  `∂^D(x, w) = J_a(x)` gives first-return traces at `(x, a)` and `(τx, a)`; the traces are unique
  (`trace_unique`). The computable operator on codes, the `Nat.Partrec` half of the frozen
  statement `Protection`, is milestone M10b.
* `theorem2_1` (Theorem 2(1)): a nondefault return by `L_k` against `q` comes from an accepted
  scan for the joint query, so `q` returns the same action against `L_k`.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Interpreter
  CDEBot.Claims

variable {I : Installation} {m : List Bytes}

theorem ret_principal {vf : Formula} {gs : List Formula} {R : Formula}
    (hI : I ∈ principal vf gs R) : I.ret = R := by
  simp only [principal, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl <;> rfl

/-- A true query `X_a(x)` is a return of `a` at `x`, by the return specification (14). -/
theorem returns_of_true (hR : ReturnSpec I m) {x : Frame} {a : ℕ}
    (h : (queryX I.ret x a).True') : Returns I m x a := by
  unfold Formula.True' queryX at h
  rw [holds_many_env _ _ _ (by simpa using hR.1)] at h
  simp only [List.map_cons, value_name, value_num, List.map_nil] at h
  obtain ⟨sb, tb, hs, ht, hr⟩ := (hR.2 _ _ _).1 h
  rw [decodeWord_wordnum] at hs ht
  cases hs
  cases ht
  exact hr

/-- A true joint query `J_a(x)` gives returns of `a` at `x` and at `τx`. -/
theorem returns_of_joint (hR : ReturnSpec I m) {x : Frame} {a : ℕ}
    (h : (queryJ I.ret x a).True') : Returns I m x a ∧ Returns I m x.swap a :=
  ⟨returns_of_true hR h.1, returns_of_true hR h.2⟩

/-- **Proposition 15, the traces.** For both principal checkers, joint evidence
`∂^D(x, w) = J_a(x)` determines first-return traces at `(x, a)` and at `(τx, a)`. -/
theorem traces_of_joint {vf R : Formula} {gs : List Formula} (hI : I ∈ principal vf gs R)
    (hs : StandardModel m false vf gs I) {x : Frame} {a : ℕ} {w : Bytes}
    (hw : I.decode x w = some (queryJ R x a)) :
    ∃ z z', Trace I m x z a ∧ Trace I m x.swap z' a := by
  have hJ := sound_principal hI hs.ground hs.verifier x w _ hw
  rw [← ret_principal hI] at hJ
  obtain ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ := returns_of_joint hs.ret hJ
  exact ⟨z, z', hz, hz'⟩

theorem search_spec {x : Frame} {k : ℕ} {H : Formula} {w : Bytes}
    (h : search I x k H = some w) : I.decode x w = some H := by
  unfold search at h
  simpa using List.find?_some h

/-- A successful actual joint search already certifies a return label for the partner. -/
theorem label_of_joint_search {vf R : Formula} {gs : List Formula}
    (hI : I ∈ principal vf gs R) (hs : StandardModel m false vf gs I)
    {k : ℕ} {x : Frame} {a w : Bytes} (ha : a ∈ m)
    (hw : search I x k (queryJ I.ret x (Installed.aid a)) = some w) :
    a ∈ ret m x.2 := by
  rw [ret_principal hI] at hw
  have hJ := sound_principal hI hs.ground hs.verifier x w _ (search_spec hw)
  rw [← ret_principal hI] at hJ
  exact retSoundness I m hs.menu x.2 x.1 ⟨ha, (returns_of_joint hs.ret hJ).2⟩

/-- In actual play the label check preserves the first successful joint search. -/
@[headline] theorem ladderMap_first_joint {vf R : Formula} {gs : List Formula}
    (hI : I ∈ principal vf gs R) (hs : StandardModel m false vf gs I) (k : ℕ) (x : Frame) :
    ladderMap I m k x =
      (m.dropLast.find? fun a => (search I x k (queryJ I.ret x (Installed.aid a))).isSome
        ).getD (dflt m) := by
  rw [ladderMap_eq]
  congr 1
  apply List.find?_congr
  intro a ha
  cases hw : search I x k (queryJ I.ret x (Installed.aid a)) with
  | none => simp
  | some w =>
    simp [label_of_joint_search hI hs (List.mem_of_mem_dropLast ha) hw]

theorem not_mem_dropLast_dflt (hm : Installed.menugood m = true) : dflt m ∉ m.dropLast := by
  have hne := Installed.ne_nil_of_menugood hm
  have hnd := Installed.nodup_of_menugood hm
  rw [dflt, List.getLast?_eq_some_getLast hne, Option.getD_some]
  intro h
  rw [← List.dropLast_append_getLast hne] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl

/-- A nondefault action of the ladder map at `x` comes with an accepted scan for its joint query
and lies in `Ret(t)`. -/
theorem ladderMap_accepts (hm : Installed.menugood m = true) {k : ℕ} {x : Frame} {a : Bytes}
    (ha : a ∈ m.dropLast) (h : ladderMap I m k x = a) :
    a ∈ ret m x.2 ∧ ∃ w, search I x k (queryJ I.ret x (Installed.aid a)) = some w := by
  rw [ladderMap_eq] at h
  cases hf : List.find? (fun a => decide (a ∈ ret m x.2) &&
      (search I x k (queryJ I.ret x (Installed.aid a))).isSome) m.dropLast with
  | none =>
    rw [hf, Option.getD_none] at h
    exact absurd (h ▸ ha) (not_mem_dropLast_dflt hm)
  | some b =>
    rw [hf, Option.getD_some] at h
    subst h
    have hb := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hb
    exact hb

/-- **Theorem 2(1)** (protection). A return `a_h`, `h < r`, by `L_k` against `q` entails a
return `a_h` by `q` against `L_k`. -/
@[headline] theorem theorem2_1 : Theorem2_1 := by
  intro m vf R gs I hI hs k q a ha hret
  rw [actionAdequacy I m hs.menu (rejectsShort_principal hI)] at hret
  obtain ⟨-, w, hw⟩ := ladderMap_accepts hs.menu ha hret.symm
  have hJ := sound_principal hI hs.ground hs.verifier _ w _ (search_spec hw)
  exact ⟨List.mem_of_mem_dropLast ha, (returns_of_joint hs.ret hJ).2⟩

end CDEBot.Abstract
