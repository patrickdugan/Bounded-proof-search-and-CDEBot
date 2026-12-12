import CDEBot.Arith.CertProg
import CDEBot.Arith.Diag
import CDEBot.Arith.OfFoundation
import CDEBot.Arith.Logic
import CDEBot.Arith.Hilbert
import CDEBot.Abstract.Checker

/-!
# The verifier and erasure (M20c)

`verG pad gs` says of `(u, w, f)` that the checker program `checkCP pad (gsCode gs)` returns `1`:
its graph, a Σ₁ formula of Foundation, read as a surface formula. The verifier is its fixed point,
`verifier pad gs = fixpt (verG pad gs)`: `V` for `pad = false` and `V†` for `pad = true`.

* In ℕ the fixed point reads `V(w, f) ↔ checkC pad gs ⌜V⌝ w f` for every registry
  (`verifierSpec`), since `checkCP_nat` computes the checker.
* In PA it is the diagonal lemma at the fixed point (`verifier_paThm`), over every graph provider.
* In every model of PA, `V` holds at the casts of a pair the checker accepts (`sat_verifier`):
  the graph of the checker is Σ₁, so it goes up from ℕ.

The verifier is irreducible, and the facts about the checker formula are proved at an arbitrary
code `c` (`holds_verG`, `sat_verG`): a definitional unfolding of `⌜V⌝` would compute the encoding
of the whole graph of the checker.

**Erasure** (Proposition 32). In every model of PA the end of every accepted closed node is true
(`certM_true`), by induction on the certificate as in `Abstract.cert_true`, for every verifier
formula that holds at the pairs the checker accepts (`VerifierSat`). A payload node is true by
soundness of the payload calculus in PA. A quotation node is true by `sat_verifier` at the slice
of its child, which decodes on its own (`Abstract.decode_slice`). The comparison and bounded
quotation nodes are true since a term denotes, at the casts of an assignment, the cast of its value
(`tval_cast`). Completeness then gives `PA ⊢ F°` for the end `F` of every accepted closed word
(`decode_paThm`): the field `erasure` of `CertLaws` for every installation over PA with verifier
`V` (`certLaws_erasure`).

## Main results

* `Verifier.verifierSpec_closed`, `Verifier.verifierSpec_padded`: (16) in ℕ, `VerifierSpec false
  gs V` and `VerifierSpec true gs V†`;
* `Verifier.verifier_paThm`: (16) in PA;
* `Verifier.decode_paThm`, `Verifier.certLaws_erasure`: erasure;
* `Verifier.certLaws_wf_vf`: the verifier part of the field `wf` of `CertLaws`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
open CDEBot.Interpreter FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (b2n)
open TrProg (gsCode)

namespace Verifier

/-! ## The verifier -/

/-- `G(u, w, f)`: the checker program, on the verifier code `u`, accepts `w` with end `f`. -/
noncomputable def verG (pad : Bool) (gs : List Formula) : Formula :=
  (graphOf (CertProg.checkCP pad (gsCode gs)).graph).many [.var 0, .var 1, .var 2, Term.num 1]

/-- **The verifier** by diagonalization: `V` for `pad = false`, `V†` for `pad = true`.
Irreducible: its encoding is large, and a definitional unfolding would compute it. -/
@[irreducible] noncomputable def verifier (pad : Bool) (gs : List Formula) : Formula :=
  fixpt (verG pad gs)

theorem verifier_def (pad : Bool) (gs : List Formula) : verifier pad gs = fixpt (verG pad gs) := by
  unfold verifier
  rfl

theorem verG_props (pad : Bool) (gs : List Formula) :
    (verG pad gs).ordTerms = true ∧ (verG pad gs).noParam = true ∧ (verG pad gs).scope ≤ 3 := by
  obtain ⟨h1, h2, h3⟩ := graphOf_props (CertProg.checkCP pad (gsCode gs)).graph
  have hn : ∀ t ∈ [Term.var 0, .var 1, .var 2, Term.num 1], t.ordinary = true ∧ t.scope ≤ 3 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [Term.ordinary, Term.scope, Term.ordinary_num]
  exact ⟨Formula.ordTerms_many h1 fun t ht => (hn t ht).1,
    Formula.noParam_many h2 fun t ht => Term.noParam_of_ordinary (hn t ht).1,
    Formula.scope_many_le (by simpa using h3) fun t ht => (hn t ht).2⟩

theorem verifier_noParam (pad : Bool) (gs : List Formula) :
    (verifier pad gs).noParam = true := by
  rw [verifier_def]
  exact fixpt_noParam (verG_props pad gs).2.1

theorem verifier_scope (pad : Bool) (gs : List Formula) : (verifier pad gs).scope ≤ 2 := by
  rw [verifier_def]
  exact fixpt_scope (verG_props pad gs).2.2

/-- Evaluation at two pointwise equal vectors. -/
theorem evalb_congr {M : Type*} [ORingStructure M] {n : ℕ} (φ : Semisentence ℒₒᵣ n)
    {v v' : Fin n → M} (h : ∀ i, v i = v' i) :
    Semiformula.Evalb v φ ↔ Semiformula.Evalb v' φ := by
  rw [funext h]

/-- The checker program at any vector of codes. -/
theorem checkCP_eval (pad : Bool) (gs : List Formula) (v : Fin 3 → ℕ) :
    (CertProg.checkCP pad (gsCode gs)).eval v = b2n (checkC pad gs (v 0) (v 1) (v 2)) := by
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => i.elim0) i
  conv_lhs => rw [hv]
  exact CertProg.checkCP_nat pad gs _ _ _

/-! ## The verifier equation in ℕ -/

/-- The checker formula in ℕ at a code `c`. -/
theorem holds_verG (pad : Bool) (gs : List Formula) (c w f : ℕ) :
    (verG pad gs).Holds (Env.cons c (env [w, f])) ↔ checkC pad gs c w f = true := by
  have hs := (graphOf_props (CertProg.checkCP pad (gsCode gs)).graph).2.2
  rw [verG, Abstract.holds_many_env _ _ _ (by simpa using hs),
    holds_iff_sat (Ops.zero ℕ) _ _ (graphOf_props _).1, sat_graphOf, Fn.graph_iff, checkCP_eval]
  simp only [env, List.map_cons, List.map_nil, Term.value, Abstract.value_num,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.isValue, List.getD_cons_zero, List.getD_cons_succ, Abstract.cons_zero, Abstract.cons_succ]
  cases checkC pad gs c w f <;> simp [b2n]

/-- **(16) in ℕ**: `V(w, f) ↔ C(⌜V⌝, w, f)` for every registry. -/
@[headline] theorem verifierSpec (pad : Bool) (gs : List Formula) :
    VerifierSpec pad gs (verifier pad gs) := by
  refine ⟨verifier_scope pad gs, fun w f => ?_⟩
  have hu : Function.update (Env.cons (wordnum (diagH (verG pad gs)).encode) (env [w, f])) 0
      ((Term.d (.var 0)).value (Env.cons (wordnum (diagH (verG pad gs)).encode) (env [w, f]))) =
      Env.cons (wordnum (verifier pad gs).encode) (env [w, f]) := by
    funext i
    rcases i with _ | i
    · simp [Term.value, instcode_diagH (verG_props pad gs).2.1, verifier_def]
    · simp
  have key : (verifier pad gs).Holds (env [w, f]) ↔
      (verG pad gs).Holds (Env.cons (wordnum (verifier pad gs).encode) (env [w, f])) := by
    conv_lhs => rw [verifier_def]
    refine (Abstract.holds_instantiate (env [w, f]) _ (diagH (verG pad gs))).trans ?_
    rw [Abstract.value_num]
    refine (Abstract.holds_subst0 _ 0 _ (verG pad gs)).trans ?_
    rw [hu]
  rw [key, holds_verG]

/-- **(16) in ℕ, closed mode**: `VerifierSpec false gs V`. -/
theorem verifierSpec_closed (gs : List Formula) : VerifierSpec false gs (verifier false gs) :=
  verifierSpec false gs

/-- **(16) in ℕ, padded mode**: `VerifierSpec true gs V†`. -/
theorem verifierSpec_padded (gs : List Formula) : VerifierSpec true gs (verifier true gs) :=
  verifierSpec true gs

/-- **(16) in PA**: `PA ⊢ ∀w ∀f (V(w, f) ↔ C(⌜V⌝, w, f))`, the checker read through its graph. -/
@[headline] theorem verifier_paThm {gs : List Formula} (hP : GraphProvider gs) (pad : Bool) :
    paThm (tr gs (foralln 2 (iff (verifier pad gs)
      ((verG pad gs).instantiate (Term.num (wordnum (verifier pad gs).encode)))))) := by
  rw [verifier_def]
  exact fixpt_paThm hP 2 (verG_props pad gs).2.2 (verG_props pad gs).2.1

/-! ## Accepted ends -/

theorem noParam_of_fNoParam : ∀ {F : Formula}, Abstract.fNoParam F → F.noParam = true := by
  have ht : ∀ {t : Term}, Abstract.tNoParam t → t.noParam = true := by
    intro t
    induction t <;> simp_all [Term.noParam, Abstract.tNoParam]
  intro F
  induction F <;> simp_all [Formula.noParam, Abstract.fNoParam]

/-- The checker accepts the code of a child whose slice decodes to its end. -/
theorem checkC_of_decode {pad : Bool} {gs : List Formula} {vf : Formula}
    (hvp : Abstract.fNoParam vf) (hvs : vf.scope ≤ 2) {u : Bytes} {F₀ : Formula}
    (hd : decode u vf gs pad = some F₀) {f : ℕ} (hf : decodeWord f = some F₀.encode) :
    checkC pad gs (wordnum vf.encode) (wordnum u) f = true := by
  unfold checkC
  simp only [decodeWord_wordnum, hf, Abstract.readFormulaAll_encode hvp, hvs, ↓reduceIte, hd,
    beq_self_eq_true]

/-- **An end of an accepted node is a sentence without template arguments.** -/
theorem cert_end {w : Bytes} {vf : Formula} {gs : List Formula} {pad : Bool} {fuel p q : ℕ}
    {e : Formula} (h : cert w vf gs pad fuel p = some (q, e)) :
    Abstract.fNoParam e ∧ e.scope = 0 := by
  cases fuel with
  | zero => simp [cert] at h
  | succ f =>
    rw [Abstract.cert_succ] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨tag, -, h⟩ := h
    by_cases htg : tag < 48 ∨ 53 < tag
    · simp [htg] at h
    simp only [htg, ↓reduceIte, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, raw⟩, -, fend, hfend, h⟩ := h
    by_cases hsc : fend.scope ≠ 0
    · simp [hsc] at h
    simp only [hsc, ↓reduceIte] at h
    have hb : Abstract.RecBound w (cert w vf gs pad f) := fun x y e hc => by
      have := Abstract.cert_transport w vf gs pad f x y e hc
      exact ⟨by omega, this.2.1⟩
    have key : ∀ p2, Abstract.certBody w vf gs (cert w vf gs pad f) tag fend p2 = some (q, e) →
        Abstract.fNoParam e ∧ e.scope = 0 := by
      intro p2 hp2
      obtain ⟨rfl, -⟩ := Abstract.certBody_transport hb hp2
      exact ⟨(Abstract.readFormulaAll_spec hfend).1, not_not.mp hsc⟩
    by_cases hpad : (pad && isConj fend) = true
    · simp only [hpad, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨p2, -, h⟩ := h
      exact key _ h
    · simp only [hpad, Bool.false_eq_true, ↓reduceIte] at h
      exact key _ h

/-! ## The verifier in a model of PA -/

section Model

variable {gs : List Formula} (hP : GraphProvider gs) {M : Type*} [ORingStructure M]
  [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
include hP

omit hP in
/-- The checker formula in a model of PA at the cast of a code `c` and of a pair the checker
accepts: the graph of the checker is Σ₁, so it goes up from ℕ. -/
theorem sat_verG (pad : Bool) (c : ℕ) (ρ : ℕ → M) (a b : ℕ) (ha : ρ 0 = a) (hb : ρ 1 = b)
    (h : checkC pad gs c a b = true) : sat (provOps M gs) (cons (c : M) ρ) (verG pad gs) := by
  have hs := (graphOf_props (CertProg.checkCP pad (gsCode gs)).graph).2.2
  rw [verG, sat_many_env _ _ _ _ (by simpa using hs), sat_graphOf]
  have hN := (Fn.graph_iff (V := ℕ) (CertProg.checkCP pad (gsCode gs)) (1 :> ![c, a, b])).mpr (by
    rw [checkCP_eval]
    simp [h, b2n])
  have hM := sigmaOne_upward_absolute M _ _ hN
  exact (evalb_congr (M := M) _ (by simp [Fin.forall_fin_succ, envM, tval, ha, hb])).mpr hM

/-- **The verifier holds at an accepted pair**, in every model of PA. -/
theorem sat_verifier (pad : Bool) (ρ : ℕ → M) (a b : ℕ) (ha : ρ 0 = a) (hb : ρ 1 = b)
    (h : checkC pad gs (wordnum (verifier pad gs).encode) a b = true) :
    sat (provOps M gs) ρ (verifier pad gs) := by
  rw [verifier_def, sat_fixpt hP (verG_props pad gs).2.1 M ρ, ← verifier_def, sat_instantiate,
    tval_num]
  exact sat_verG pad _ ρ a b ha hb h

/-- **A term at the casts of an assignment** denotes the cast of its value. -/
theorem tval_cast (σ : ℕ → ℕ) (ρ : ℕ → M) (hρ : ∀ i, ρ i = σ i) :
    ∀ S : Term, tval (provOps M gs) ρ S = (S.value σ : M) := by
  have spec := hP.spec
  intro S
  induction S with
  | var i => exact hρ i
  | param _ => simp [tval, Term.value]
  | zero => simp [tval, Term.value]
  | succ a ih =>
    simp only [tval, Term.value, ih]
    push_cast
    rfl
  | add a b iha ihb | mul a b iha ihb =>
    simp only [tval, Term.value, iha, ihb]
    push_cast
    rfl
  | cat a b iha ihb =>
    simp only [tval]
    rw [iha, ihb]
    exact provOp_cast (M := M) hP (n := 0) (by decide) [a.value σ, b.value σ] _ rfl
      ((spec.2.1 _ _ _).mpr rfl)
  | dec a ih =>
    simp only [tval]
    rw [ih]
    exact provOp_cast (M := M) hP (n := 1) (by decide) [a.value σ] _ rfl ((spec.2.2.1 _ _).mpr rfl)
  | len a ih =>
    simp only [tval]
    rw [ih]
    exact provOp_cast (M := M) hP (n := 2) (by decide) [a.value σ] _ rfl
      ((spec.2.2.2.1 _ _).mpr rfl)
  | quot a b iha ihb =>
    simp only [tval]
    rw [iha, ihb]
    exact provOp_cast (M := M) hP (n := 3) (by decide) [a.value σ, b.value σ] _ rfl
      ((spec.2.2.2.2.1 _ _ _).mpr rfl)
  | d a ih =>
    simp only [tval]
    rw [ih]
    exact provOp_cast (M := M) hP (n := 4) (by decide) [a.value σ] _ rfl
      ((spec.2.2.2.2.2.1 _ _).mpr rfl)
  | inst a b iha ihb =>
    simp only [tval]
    rw [iha, ihb]
    exact provOp_cast (M := M) hP (n := 5) (by decide) [a.value σ, b.value σ] _ rfl
      ((spec.2.2.2.2.2.2.1 _ _ _).mpr rfl)
  | beta a ih =>
    simp only [tval]
    rw [ih]
    exact provOp_cast (M := M) hP (n := 6) (by decide) [a.value σ] _ rfl
      ((spec.2.2.2.2.2.2.2.1 _ _).mpr rfl)
  | good a b c e iha ihb ihc ihe =>
    simp only [tval]
    rw [iha, ihb, ihc, ihe]
    exact provOp_cast (M := M) hP (n := 7) (by decide)
      [a.value σ, b.value σ, c.value σ, e.value σ] _ rfl
      ((spec.2.2.2.2.2.2.2.2 _ _ _ _ _).mpr rfl)

/-- The recursive call returns ends true in `M` whose slices decode to them. -/
def RecSat (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (gs : List Formula) (vf : Formula)
    (w : Bytes) (rec : ℕ → Option (ℕ × Formula)) : Prop :=
  ∀ x y e, rec x = some (y, e) → sat (provOps M gs) (fun _ => 0) e ∧
    decode (slice w x y) vf gs false = some e ∧ x < y ∧ y ≤ w.length

/-- What the truth of accepted ends needs of a verifier formula: no template arguments, two free
slots, and truth at the pairs the checker accepts. -/
structure VerifierSat (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (gs : List Formula)
    (vf : Formula) : Prop where
  noParam : Abstract.fNoParam vf
  scope : vf.scope ≤ 2
  sat : ∀ (ρ : ℕ → M) (a b : ℕ), ρ 0 = a → ρ 1 = b →
    checkC false gs (wordnum vf.encode) a b = true → sat (provOps M gs) ρ vf

theorem certBodyM_true {vf : Formula} (hV : VerifierSat M gs vf) {w : Bytes}
    {rec : ℕ → Option (ℕ × Formula)} (hr : RecSat M gs vf w rec)
    {tag : UInt8} {fend e : Formula} (hfp : Abstract.fNoParam fend) (hs : fend.scope = 0)
    {p q : ℕ} (h : Abstract.certBody w vf gs rec tag fend p = some (q, e)) :
    sat (provOps M gs) (fun _ => 0) e := by
  have hvp := hV.noParam
  have hvs := hV.scope
  have h0 : ∀ i, (fun _ => (0 : M)) i = ((fun _ => 0 : ℕ → ℕ) i : M) := fun _ => by simp
  unfold Abstract.certBody at h
  by_cases h48 : tag = 48
  · simp only [h48, ↓reduceIte, Abstract.body48, Option.bind_eq_some_iff] at h
    obtain ⟨⟨y1, pl⟩, -, h⟩ := h
    split_ifs at h with hpl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hsc : (tr gs fend).lower.scope = 0 := Nat.le_zero.mp
      ((Formula.scope_lower_le _).trans ((scope_tr hP.spec.1 fend).trans hs.le))
    have := sat_of_paThm (paThm_of_payload hpl hsc) M (provOps M gs) (fun _ => 0)
    rwa [sat_lower, sat_tr (realizes hP) _ (noParam_of_fNoParam hfp)] at this
  by_cases h49 : tag = 49
  · simp only [h49, show ¬ ((49 : UInt8) = 48) by decide, ↓reduceIte] at h
    unfold Abstract.body49 at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨y1, ea⟩, hy, h⟩ := h
    cases ea with
    | imp hh f =>
      simp only at h
      split_ifs at h with hf
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨z1, eb⟩, hz, h⟩ := h
      split_ifs at h with heb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have h1 := (hr _ _ _ hy).1
      have h2 := (hr _ _ _ hz).1
      simp only at heb
      subst heb
      rw [not_not] at hf
      subst hf
      exact h1 h2
    | _ => simp at h
  by_cases h53 : tag = 53
  · simp only [h53, show ¬ ((53 : UInt8) = 48) by decide, show ¬ ((53 : UInt8) = 49) by decide,
      ↓reduceIte] at h
    unfold Abstract.body53 at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨y1, ea⟩, hy, h⟩ := h
    split_ifs at h with hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨-, hd, -, -⟩ := hr _ _ _ hy
    simp only at hf
    rw [hf, sat_many_env _ _ _ _ (by simpa using hvs)]
    exact hV.sat _ _ _ (by simp [envM]) (by simp [envM])
      (checkC_of_decode hvp hvs hd (decodeWord_wordnum _))
  simp only [h48, h49, h53, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨⟨y1, a⟩, -, h⟩ := h
  by_cases h50 : tag = 50
  · simp only [h50, ↓reduceIte, Abstract.body50, Option.bind_eq_some_iff] at h
    obtain ⟨term, -, h⟩ := h
    split_ifs at h with hs
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨z1, eb⟩, hz, h⟩ := h
    cases eb with
    | all hh =>
      simp only at h
      split_ifs at h with hi
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have h1 := (hr _ _ _ hz).1
      rw [← hi, sat_instantiate]
      exact h1 _
    | _ => simp at h
  simp only [h50, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨⟨z1, b⟩, -, h⟩ := h
  by_cases h51 : tag = 51
  · simp only [h51, ↓reduceIte, Abstract.body51, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, m, hm, n, hn, h⟩ := h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rw [hc.2]
    change tval (provOps M gs) _ x < tval (provOps M gs) _ y
    rw [tval_cast hP _ _ h0, tval_cast hP _ _ h0, Abstract.value_of_numer _ hm,
      Abstract.value_of_numer _ hn]
    exact_mod_cast hc.1
  simp only [h51, ↓reduceIte, Abstract.body52, Option.bind_eq_some_iff] at h
  obtain ⟨phi, hphi, h⟩ := h
  by_cases hs : 1 < phi.scope
  · simp [hs] at h
  simp only [hs, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨t, -, k, -, ⟨z2, ib⟩, -, t', -, h⟩ := h
  by_cases hins : ib.headD 0 ≠ 48 ∧ ib.headD 0 ≠ 49
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hins)] at h
    simp at h
  simp only [hins, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨bt, hbt, h⟩ : ∃ bt : ℕ × Term, bt.2.value (fun _ => 0) = bt.1 ∧
      Abstract.body52tail vf rec fend phi k z2 bt = some (q, e) := by
    by_cases h49 : ib.headD 0 = 49
    · simp only [h49, ↓reduceIte] at h
      by_cases hm0 : m = 0
      · simp [hm0] at h
      simp only [hm0, ↓reduceIte, Option.bind_some] at h
      exact ⟨_, by simp [Term.value, Abstract.value_of_numer _ hm], h⟩
    · simp only [h49, ↓reduceIte] at h
      exact ⟨_, Abstract.value_of_numer _ hm, h⟩
  unfold Abstract.body52tail at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨c1, ec⟩, hc, h⟩ := h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨-, hd, -, hc2⟩ := hr _ _ _ hc
  simp only [not_or, not_lt, not_not] at h1
  obtain ⟨hbound, hec⟩ := h1
  have hpp : Abstract.fNoParam phi := (Abstract.readFormulaAll_spec hphi).1
  rw [← h2]
  unfold boxend
  have hσ : ∀ i, cons ((wordnum (slice w z2 c1) : ℕ) : M) (fun _ => 0) i =
      (Env.cons (wordnum (slice w z2 c1)) (fun _ => 0) i : M) := by
    intro i
    rcases i with _ | i <;> simp
  refine ⟨((wordnum (slice w z2 c1) : ℕ) : M), ?_, ?_⟩
  · change tval (provOps M gs) _ (.len (.var 0)) < tval (provOps M gs) _ (.succ (bt.2.shift 1 0))
    rw [tval_cast hP _ _ hσ, tval_cast hP _ _ hσ]
    have : (Term.len (.var 0)).value (Env.cons (wordnum (slice w z2 c1)) fun _ => 0) <
        (Term.succ (bt.2.shift 1 0)).value (Env.cons (wordnum (slice w z2 c1)) fun _ => 0) := by
      simp only [Term.value, Abstract.cons_zero, numword_wordnum, Abstract.value_shift_one, hbt,
        Abstract.length_slice hc2]
      omega
    exact_mod_cast this
  · rw [sat_many_env _ _ _ _ (by simpa using hvs)]
    have hinst : instcode (wordnum phi.encode) k =
        wordnum (phi.instantiate (Term.num k)).encode := by
      simp [instcode, Abstract.readFormulaAll_encode hpp]
    refine hV.sat _ (wordnum (slice w z2 c1)) (instcode (wordnum phi.encode) k)
      (by simp [envM, tval]) ?_
      (checkC_of_decode hvp hvs hd (by rw [hinst, decodeWord_wordnum, hec]))
    simp only [envM, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
    rw [tval_cast hP _ _ hσ]
    simp [Term.value]

/-- **Every end of an accepted closed node is true in every model of PA.** -/
theorem certM_true {vf : Formula} (hV : VerifierSat M gs vf) {w : Bytes} :
    ∀ (fuel p q : ℕ) (e : Formula), cert w vf gs false fuel p = some (q, e) →
      sat (provOps M gs) (fun _ => 0) e := by
  intro fuel
  induction fuel with
  | zero => intro p q e h; simp [cert] at h
  | succ f ih =>
    intro p q e h
    have hr : RecSat M gs vf w (cert w vf gs false f) := fun x y e hc => by
      obtain ⟨h1, h2, -⟩ := Abstract.cert_transport w _ gs false f x y e hc
      exact ⟨ih x y e hc, Abstract.decode_slice hc, by omega, h2⟩
    rw [Abstract.cert_succ] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨tag, -, h⟩ := h
    by_cases htg : tag < 48 ∨ 53 < tag
    · simp [htg] at h
    simp only [htg, ↓reduceIte, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, raw⟩, -, fend, hfend, h⟩ := h
    have hfp := (Abstract.readFormulaAll_spec hfend).1
    by_cases hsc : fend.scope ≠ 0
    · simp [hsc] at h
    simp only [hsc, ↓reduceIte, Bool.false_and, Bool.false_eq_true] at h
    exact certBodyM_true hP hV hr hfp (not_not.mp hsc) h

end Model

/-! ## Erasure -/

/-- **Erasure** (Proposition 32): the end of an accepted closed certificate for `V` is a theorem
of PA, the ground symbols read through the provider's graphs. -/
@[headline] theorem decode_paThm {gs : List Formula} (hP : GraphProvider gs) {w : Bytes}
    {F : Formula} (h : decode w (verifier false gs) gs false = some F) : paThm (tr gs F) := by
  have hc := Abstract.cert_of_decode h
  obtain ⟨hfp, hs⟩ := cert_end hc
  exact paThm_tr_of_sat hP (noParam_of_fNoParam hfp) hs fun M _ _ =>
    certM_true hP ⟨InstProg.fNoParam_of_noParam (verifier_noParam false gs),
      verifier_scope false gs, sat_verifier hP false⟩ _ _ _ _ hc

/-- **The field `erasure` of `CertLaws`** for an installation over PA with verifier `V` and a
graph provider as registry. -/
theorem certLaws_erasure {d : LobData} (hpa : d.prov = paProv) (hP : GraphProvider d.gs)
    (hv : d.vf = verifier false d.gs) :
    ∀ {w : Bytes} {F : Formula}, decode w d.vf d.gs false = some F → d.Thm F := by
  intro w F h
  rw [hv] at h
  exact (thm_iff hpa).mpr (decode_paThm hP h)

/-- **The verifier part of the field `wf` of `CertLaws`.** -/
theorem certLaws_wf_vf (pad : Bool) (gs : List Formula) :
    (verifier pad gs).noParam = true ∧ (verifier pad gs).scope ≤ 2 :=
  ⟨verifier_noParam pad gs, verifier_scope pad gs⟩

end Verifier

end CDEBot.Arith
