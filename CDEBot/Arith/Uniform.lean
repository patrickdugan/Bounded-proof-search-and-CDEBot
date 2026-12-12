import CDEBot.Arith.SchemeModel

/-!
# Uniform acceptance of certificate schemes in PA (M20e)

PA proves, uniformly in the budget `k` and the input word, that a well-typed certificate scheme
is accepted (Proposition 33, PA-uniform form): `⊢ ∀k > K (□*_{⌊k/D⌋} φ(k) → □*_{⌊k/D'⌋} χ(k))`
at the cutoff `K` of the scheme, without the antecedent when the scheme does not use its input.

The proof is semantic, as for erasure in M20c. The tail form is true in every model of PA, by
the induction on schemes of `SchemeModel`, which holds in every model of `IΣ₁`. Completeness
(`paThm_tr_of_sat`) then makes it a theorem of PA.

* `VerifierIff`: what the proof needs of a verifier formula. It is kept generic, so the code of
  `V` is never computed; `verifierIff` supplies it for `V` itself;
* `sat_boxDiv_iff`: the box `□*_{⌊x/D⌋} F(x)` in a model of PA, read through the checker
  program;
* `uniform_model`: the truth of the tail form in every model of PA;
* **`uniform_paThm`** and **`certLaws_uniform`**: the theorem of PA, and the field `uniform` of
  `CertLaws` for an installation over PA with verifier `V`, a graph provider as registry and
  concrete ground symbols.
-/

namespace CDEBot.Arith.Verifier

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrProg (gsCode)

/-- **What uniform acceptance needs of a verifier formula** in a model of PA: no template
arguments, two free slots, and truth exactly at the pairs the checker program accepts under its
code. -/
structure VerifierIff (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (gs : List Formula)
    (vf : Formula) : Prop where
  noParam : vf.noParam = true
  scope : vf.scope ≤ 2
  iff : ∀ ρ : ℕ → M, sat (provOps M gs) ρ vf ↔
    (CertProg.checkCP false (gsCode gs)).eval ![((wordnum vf.encode : ℕ) : M), ρ 0, ρ 1] = 1

/-- The verifier `V` itself. -/
theorem verifierIff {gs : List Formula} (hP : GraphProvider gs) (M : Type) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : VerifierIff M gs (verifier false gs) :=
  ⟨verifier_noParam false gs, verifier_scope false gs, sat_verifier_iff hP false⟩

/-- **The box in a model of PA**: `□*_{⌊x/D⌋} F(x)` holds at `x` exactly when the checker
program accepts some word of length at most `⌊x/D⌋` with the end `F(x̄)`. -/
theorem sat_boxDiv_iff {gs : List Formula} (hP : GraphProvider gs) (hC : ConcreteOps gs)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {vf : Formula} (hV : VerifierIff M gs vf)
    {F : Formula} (hF : F.noParam = true) (D : ℕ) (x : M) (ρ : ℕ → M) :
    sat (provOps M gs) (cons x ρ) (boxDiv vf F D) ↔
      ∃ z, TrialC.wlen z ≤ x / (D : M) ∧
        (CertProg.checkCP false (gsCode gs)).eval
          ![((wordnum vf.encode : ℕ) : M), z, CertProg.atM F x] = 1 := by
  have hs : vf.scope ≤
      [Term.var 0, Term.inst (Term.num (wordnum F.encode)) (Term.var 1)].length := by
    simpa using hV.scope
  simp only [Claims.boxDiv, sat, tval, cons_zero, cons_succ, tval_num]
  refine exists_congr fun z => and_congr ?_ ?_
  · rw [provOps_len hP hC, provOps_quot hP hC]
    exact lt_succ_iff_le
  · rw [sat_many_env _ _ _ _ hs, hV.iff]
    simp only [envM, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, tval,
      cons_zero, cons_succ, tval_num, provOps_inst hP hC, CertProg.instM_cast_atM hF]

/-- **Uniform acceptance in a model of PA**: the tail form of the internal statement of a
well-typed scheme is true in every model of PA. -/
theorem uniform_model {gs : List Formula} (hP : GraphProvider gs) (hC : ConcreteOps gs)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {vf : Formula} (hV : VerifierIff M gs vf)
    {φ χ : Formula} {D D' : ℕ} (S : Scheme) (hφs : φ.scope ≤ 1) (hφ : φ.noParam = true)
    (hD : 1 ≤ D) (hD' : 1 ≤ D') (hm : (S.printer vf gs φ D).lam.m * D' < D)
    (hty : S.typed vf gs φ D = some χ) :
    sat (provOps M gs) (fun _ => 0)
      (tailForm (S.cutoff vf gs φ D D') (S.internal vf gs φ D χ D')) := by
  have hχ := (Lob.typed_wf hV.noParam hV.scope hφ hφs S hty).1
  simp only [tailForm, sat, tval, tval_num, cons_zero]
  intro x hx
  by_cases hm0 : (S.printer vf gs φ D).lam.m = 0
  · rw [Claims.Scheme.internal, ite_eq_left hm0, sat_boxDiv_iff hP hC hV hχ]
    obtain ⟨hl, hc⟩ := CertProg.scheme_accept hV.noParam hV.scope hφ hφs hD hD' S hm hty
      TrialC.isWord_one hx fun h => absurd hm0 h
    exact ⟨_, hl, hc⟩
  · rw [Claims.Scheme.internal, ite_eq_right hm0]
    simp only [sat]
    rw [sat_boxDiv_iff hP hC hV hφ, sat_boxDiv_iff hP hC hV hχ]
    rintro ⟨w, hwl, hacc⟩
    obtain ⟨hw, hent⟩ := CertProg.input_leaf hacc
    obtain ⟨hl, hc⟩ := CertProg.scheme_accept hV.noParam hV.scope hφ hφs hD hD' S hm hty hw hx
      fun _ => ⟨hent, hwl⟩
    exact ⟨_, hl, hc⟩

/-- **Uniform acceptance in PA** (Proposition 33, PA-uniform form) for the verifier `V` and a
graph provider with concrete ground symbols. -/
@[headline] theorem uniform_paThm {gs : List Formula} (hP : GraphProvider gs)
    (hC : ConcreteOps gs) {φ χ : Formula} {D D' : ℕ} (S : Scheme) (hφs : φ.scope ≤ 1)
    (hφ : φ.noParam = true) (hD : 1 ≤ D) (hD' : 1 ≤ D')
    (hm : (S.printer (verifier false gs) gs φ D).lam.m * D' < D)
    (hty : S.typed (verifier false gs) gs φ D = some χ) :
    paThm (tr gs (tailForm (S.cutoff (verifier false gs) gs φ D D')
      (S.internal (verifier false gs) gs φ D χ D'))) :=
  paThm_tr_of_sat hP
    (Lob.tailForm_noParam (Lob.internal_noParam (verifier_noParam false gs) _ _ _ _ _ S) _)
    (Lob.tailForm_scope (Lob.internal_scope (verifier_scope false gs) _ _ _ _ _ S) _)
    fun M _ _ => uniform_model hP hC (verifierIff hP M) S hφs hφ hD hD' hm hty

/-- **The field `uniform` of `CertLaws`** for an installation over PA with verifier `V`, a graph
provider as registry and concrete ground symbols. -/
theorem certLaws_uniform {d : LobData} (hpa : d.prov = paProv) (hP : GraphProvider d.gs)
    (hC : ConcreteOps d.gs) (hv : d.vf = verifier false d.gs) :
    ∀ {φ χ : Formula} {D D' : ℕ} (S : Scheme), φ.scope ≤ 1 → φ.noParam = true →
      1 ≤ D → 1 ≤ D' → (S.printer d.vf d.gs φ D).lam.m * D' < D →
      S.typed d.vf d.gs φ D = some χ →
      d.Thm (tailForm (S.cutoff d.vf d.gs φ D D') (S.internal d.vf d.gs φ D χ D')) := by
  intro φ χ D D' S hφs hφ hD hD' hm hty
  rw [hv] at hm hty ⊢
  exact (thm_iff hpa).mpr (uniform_paThm hP hC S hφs hφ hD hD' hm hty)

end CDEBot.Arith.Verifier
