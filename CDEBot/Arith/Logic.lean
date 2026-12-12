import CDEBot.Arith.Extension
import CDEBot.Arith.Vars

/-!
# The logic fields of the interface over PA

For an installation whose provability is `𝗣𝗔 ⊢` and whose registry is a graph provider, the
fields `mp`, `allMp`, `taut`, `ltMono`, `groundEq`, `groundLt` and `spec` of `CertLaws` hold. Each
uses the model-theoretic characterization of provability. PA proves an ordinary sentence exactly
when it holds in every model of PA (`paThm_of_some`, `sat_of_paThm`). In such a model the graph
translation `F°` interprets the ground symbols of `F` by the functions the registry defines
(`sat_tr`).

* `thm_mp`, `thm_allMp`: modus ponens and `∀`-distribution, read in every model.
* `thm_taut`: a formula that is true under every valuation of its atoms is true in every model
  (`sat_iff_propVal`), and `F°` has the propositional shape of `F` (`propVal_tr`).
* `thm_ltMono`, `thm_groundEq`, `thm_groundLt`: a ground term denotes the numeral of its value
  (`tval_ground`).
* `thm_spec`: instantiation at a ground term. The formula may have template arguments inside its
  atoms; the graph of such a term is unsatisfiable, so its atoms translate to false formulas
  (`sat_tr_killParam`), and the instance is read by `sat_instantiate`. Its translation is a
  sentence because the graph translation keeps every free variable (`scope_le_tr`).
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims
open CDEBot.Interpreter FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-! ## Provability by truth in every model -/

/-- PA proves a surface sentence that lowers to a Foundation sentence and holds in every model of
PA. -/
theorem paThm_of_some {F : Formula} {σ : Sentence ℒₒᵣ} (hσ : toSemiformula 0 F.lower = some σ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], sat (Ops.zero M) (fun _ => 0) F) :
    paThm F := by
  refine ⟨σ, hσ, Arithmetic.complete.{0} 𝗣𝗔 σ fun M _ _ => ?_⟩
  rw [models_iff]
  change Semiformula.Evalb (M := M) ![] σ
  rw [sat_toSemiformula (Ops.zero M) hσ ![] (fun _ => 0) (fun i => i.elim0), sat_lower]
  exact h M

/-- **Modus ponens** for PA on surface sentences. -/
theorem paThm_mp {A B : Formula} (h1 : paThm (.imp A B)) (h2 : paThm A) : paThm B := by
  obtain ⟨σ, hσ, -⟩ := id h1
  simp only [Formula.lower, toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff] at hσ
  obtain ⟨-, -, σB, hB, -⟩ := hσ
  exact paThm_of_some hB fun M _ _ => sat_of_paThm h1 M _ _ (sat_of_paThm h2 M _ _)

/-- **`∀`-distribution** for PA on surface sentences. -/
theorem paThm_allMp {A C : Formula} (h1 : paThm (.all (.imp A C))) (h2 : paThm (.all A)) :
    paThm (.all C) := by
  obtain ⟨σ, hσ, -⟩ := id h1
  simp only [Formula.lower, toSemiformula, Option.bind_eq_bind, Option.bind_eq_some_iff] at hσ
  obtain ⟨-, ⟨-, -, σC, hC, -⟩, -⟩ := hσ
  obtain ⟨τ, hσC⟩ : ∃ τ, toSemiformula 0 (Formula.all C).lower = some τ :=
    ⟨Semiformula.all σC, by simp [Formula.lower, toSemiformula, hC]⟩
  exact paThm_of_some hσC fun M _ _ x =>
    sat_of_paThm h1 M _ _ x (sat_of_paThm h2 M (Ops.zero M) (fun _ => 0) x)

/-! ## Propositional truth -/

section PropVal

variable {M : Type*} [ORingStructure M] (o : Ops M)

/-- Truth of a formula is its propositional value with its atoms valued by their truth. -/
theorem sat_iff_propVal (ρ : ℕ → M) : ∀ X : Formula,
    sat o ρ X ↔ propVal (fun A => @decide (sat o ρ A) (Classical.propDecidable _)) X = true := by
  intro X
  induction X with
  | falsum => simp [sat, propVal]
  | imp p q ihp ihq =>
    simp only [sat, propVal, ihp, ihq, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    cases propVal _ p <;> simp
  | and p q ihp ihq => simp [sat, propVal, ihp, ihq]
  | or p q ihp ihq => simp [sat, propVal, ihp, ihq]
  | eq _ _ | lt _ _ | all _ | ex _ | param _ => simp [propVal]

end PropVal

/-- The graph translation keeps the propositional shape: its atoms are the translations of the
atoms. -/
theorem propVal_tr (gs : List Formula) (v : Formula → Bool) :
    ∀ T : Formula, propVal v (tr gs T) = propVal (fun A => v (tr gs A)) T := by
  intro T
  induction T with
  | falsum => rfl
  | imp p q ihp ihq => simp only [tr, propVal, ihp, ihq]
  | and p q ihp ihq => simp only [tr, propVal, ihp, ihq]
  | or p q ihp ihq => simp only [tr, propVal, ihp, ihq]
  | eq _ _ | lt _ _ => simp [tr, Formula.existn, propVal]
  | all _ | ex _ | param _ => simp [tr, propVal]

/-! ## The fields over a graph provider -/

section Fields

variable {gs : List Formula}

/-- The translation of a formula without template arguments and free slots is a Foundation
sentence after lowering. -/
theorem toSemiformula_tr (hP : GraphProvider gs) {F : Formula} (hp : F.noParam = true)
    (hs : F.scope = 0) : ∃ σ, toSemiformula 0 (tr gs F).lower = some σ :=
  toSemiformula_lower_isSome (ordTerms_tr (fun _ hn => ordTerms_of_provider hP hn) _ hp)
    ((scope_tr hP.spec.1 F).trans hs.le)

/-- PA proves `F°` for a sentence `F` without template arguments that holds in every model of PA
with the ground symbols read through the registry. -/
theorem paThm_tr_of_sat (hP : GraphProvider gs) {F : Formula} (hp : F.noParam = true)
    (hs : F.scope = 0)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], sat (provOps M gs) (fun _ => 0) F) :
    paThm (tr gs F) := by
  obtain ⟨σ, hσ⟩ := toSemiformula_tr hP hp hs
  refine paThm_of_some hσ fun M _ _ => ?_
  rw [sat_ops_congr _ (provOps M gs) _ _
    (ordTerms_tr (fun _ hn => ordTerms_of_provider hP hn) _ hp), sat_tr (realizes hP) _ hp]
  exact h M

/-- **Propositional tautologies**: the universal closure of a tautology in one free slot. -/
theorem paThm_taut (hP : GraphProvider gs) {T : Formula} (hs : T.scope ≤ 1)
    (hp : T.noParam = true) (ht : PropTaut T) : paThm (tr gs (.all T)) := by
  obtain ⟨σ, hσ⟩ := toSemiformula_tr hP (F := .all T) hp (by simp only [Formula.scope]; omega)
  refine paThm_of_some hσ fun M _ _ x => ?_
  rw [sat_iff_propVal, propVal_tr]
  exact ht _

/-- `∀x (K̄' < x → K̄ < x)` for `K ≤ K'`. -/
theorem paThm_ltMono (hP : GraphProvider gs) {K K' : ℕ} (h : K ≤ K') :
    paThm (tr gs (.all (.imp (.lt (Term.num K') (.var 0)) (.lt (Term.num K) (.var 0))))) := by
  refine paThm_tr_of_sat hP (by simp [Formula.noParam, Term.noParam,
      Term.noParam_of_ordinary (Term.ordinary_num _)])
    (by simp [Formula.scope, Term.scope]) fun M _ _ x hx => ?_
  simp only [sat, tval, tval_num, cons_zero] at hx ⊢
  exact lt_of_le_of_lt (Nat.mono_cast h) hx

/-- A true ground equation. -/
theorem paThm_groundEq (hP : GraphProvider gs) {a b : Term} (ha : a.ground = true)
    (hb : b.ground = true) (h : teval a = teval b) : paThm (tr gs (.eq a b)) := by
  rw [ground_iff] at ha hb
  refine paThm_tr_of_sat hP (by simp [Formula.noParam, ha.2, hb.2])
    (by simp [Formula.scope, ha.1, hb.1]) fun M _ _ => ?_
  simp only [sat, tval_ground hP a ha.1 ha.2, tval_ground hP b hb.1 hb.2, h]

/-- A true ground comparison. -/
theorem paThm_groundLt (hP : GraphProvider gs) {a b : Term} (ha : a.ground = true)
    (hb : b.ground = true) (h : teval a < teval b) : paThm (tr gs (.lt a b)) := by
  rw [ground_iff] at ha hb
  refine paThm_tr_of_sat hP (by simp [Formula.noParam, ha.2, hb.2])
    (by simp [Formula.scope, ha.1, hb.1]) fun M _ _ => ?_
  simp only [sat, tval_ground hP a ha.1 ha.2, tval_ground hP b hb.1 hb.2]
  exact Nat.cast_lt.mpr h

/-! ## Template arguments inside atoms -/

/-- No template formula (template terms may occur inside atoms). -/
def noFParam : Formula → Bool
  | .param _ => false
  | .imp p q | .and p q | .or p q => noFParam p && noFParam q
  | .all p | .ex p => noFParam p
  | _ => true

theorem ordTerms_tr_of_noFParam (hP : GraphProvider gs) :
    ∀ F : Formula, noFParam F = true → (tr gs F).ordTerms = true := by
  have h := fun n (hn : n < 8) => ordTerms_of_provider hP hn
  intro F
  induction F with
  | eq a b | lt a b =>
    intro _
    simp only [tr, Formula.ordTerms_existn, Formula.ordTerms, Bool.and_eq_true]
    exact ⟨Formula.ordTerms_instantiate (Formula.ordTerms_shift (ordTerms_graph h a) _ _) rfl,
      Formula.ordTerms_instantiate (Formula.ordTerms_shift (ordTerms_graph h b) _ _) rfl,
      rfl, rfl⟩
  | falsum => intro; rfl
  | param _ => intro hf; simp [noFParam] at hf
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro hf
    simp only [noFParam, Bool.and_eq_true] at hf
    simp [tr, Formula.ordTerms, ihp hf.1, ihq hf.2]
  | all p ih | ex p ih => intro hf; exact ih hf

theorem noFParam_of_ordTerms_tr : ∀ F : Formula, (tr gs F).ordTerms = true → noFParam F = true := by
  intro F
  induction F with
  | eq _ _ | lt _ _ | falsum => intro; rfl
  | param _ => intro h; simp [tr, Formula.ordTerms] at h
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro h
    simp only [tr, Formula.ordTerms, Bool.and_eq_true] at h
    simp [noFParam, ihp h.1, ihq h.2]
  | all p ih | ex p ih => exact ih

theorem noFParam_bind {σ πt : ℕ → ℕ → Term} : ∀ (F : Formula) (n : ℕ),
    noFParam (F.bind σ πt (fun _ j => .param j) n) = noFParam F := by
  intro F
  induction F with
  | eq _ _ | lt _ _ | falsum | param _ => intro; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n; simp only [Formula.bind, noFParam, ihp, ihq]
  | all p ih | ex p ih => intro n; exact ih (n + 1)

theorem noFParam_instantiate (F : Formula) (t : Term) :
    noFParam (F.instantiate t) = noFParam F :=
  noFParam_bind F 0

/-- Replace every atom with a template term, and every template formula, by `⊥`. -/
def killParam : Formula → Formula
  | .eq a b => if a.noParam && b.noParam then .eq a b else .falsum
  | .lt a b => if a.noParam && b.noParam then .lt a b else .falsum
  | .falsum => .falsum
  | .imp p q => .imp (killParam p) (killParam q)
  | .and p q => .and (killParam p) (killParam q)
  | .or p q => .or (killParam p) (killParam q)
  | .all p => .all (killParam p)
  | .ex p => .ex (killParam p)
  | .param _ => .falsum

theorem noParam_killParam : ∀ F : Formula, (killParam F).noParam = true := by
  intro F
  induction F with
  | eq a b | lt a b =>
    simp only [killParam]
    split
    · rename_i h
      simpa [Formula.noParam] using h
    · rfl
  | falsum | param _ => rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    simp [killParam, Formula.noParam, ihp, ihq]
  | all p ih | ex p ih => exact ih

theorem Term.noParam_bind_param {σ : ℕ → Term} (hσ : ∀ i, (σ i).noParam = true) :
    ∀ t : Term, (t.bind σ fun j => .param j).noParam = t.noParam := by
  intro t
  induction t <;> simp_all [Term.bind, Term.noParam]

theorem killParam_bind {σ : ℕ → ℕ → Term} (hσ : ∀ n i, (σ n i).noParam = true) :
    ∀ (F : Formula) (n : ℕ), killParam (F.bind σ (fun _ j => .param j) (fun _ j => .param j) n) =
      (killParam F).bind σ (fun _ j => .param j) (fun _ j => .param j) n := by
  intro F
  induction F with
  | eq a b | lt a b =>
    intro n
    simp only [Formula.bind, killParam, Term.noParam_bind_param (hσ n)]
    split <;> rfl
  | falsum | param _ => intro; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n; simp only [Formula.bind, killParam, ihp, ihq]
  | all p ih | ex p ih => intro n; simp only [Formula.bind, killParam, ih]

theorem killParam_instantiate {t : Term} (ht : t.noParam = true) (F : Formula) :
    killParam (F.instantiate t) = (killParam F).instantiate t := by
  refine killParam_bind (fun n i => ?_) F 0
  simp only [Formula.substVar]
  split_ifs <;> first | rfl | exact Term.noParam_shift ht _ _

section Unsat

variable {M : Type*} [ORingStructure M] (o : Ops M)

theorem unsat_graphNode {children : List Formula} {core : Formula}
    (h : ∃ g ∈ children, ∀ ρ, ¬ sat o ρ g) : ∀ ρ, ¬ sat o ρ (graphNode children core) := by
  intro ρ hs
  obtain ⟨g, hg, hu⟩ := h
  unfold graphNode at hs
  dsimp only at hs
  rw [sat_existn] at hs
  simp only [sat_foldr_and, sat_child] at hs
  obtain ⟨σ, -, hσ, -⟩ := hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  exact hu _ (hσ (children[i], i)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))

/-- **The graph of a term with a template argument is unsatisfiable.** -/
theorem unsat_graph (gs : List Formula) :
    ∀ t : Term, t.noParam = false → ∀ ρ, ¬ sat o ρ (graph gs t) := by
  intro t
  induction t with
  | var _ | zero => intro h; simp [Term.noParam] at h
  | param _ => intro _ ρ h; exact h
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih =>
    intro h
    exact unsat_graphNode o ⟨graph gs a, by simp, ih h⟩
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    intro h
    simp only [Term.noParam, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact unsat_graphNode o ⟨graph gs a, by simp, iha h⟩
    · exact unsat_graphNode o ⟨graph gs b, by simp, ihb h⟩
  | good a b c e iha ihb ihc ihe =>
    intro h
    simp only [Term.noParam, Bool.and_eq_false_iff] at h
    rcases h with ((h | h) | h) | h
    · exact unsat_graphNode o ⟨graph gs a, by simp, iha h⟩
    · exact unsat_graphNode o ⟨graph gs b, by simp, ihb h⟩
    · exact unsat_graphNode o ⟨graph gs c, by simp, ihc h⟩
    · exact unsat_graphNode o ⟨graph gs e, by simp, ihe h⟩

theorem unsat_trAtom {a b : Term} (h : (a.noParam && b.noParam) = false) (core : Formula)
    (ρ : ℕ → M) : ¬ sat o ρ (Formula.existn 2 (.and (((graph gs a).shift 2 1).instantiate (.var 1))
      (.and (((graph gs b).shift 2 1).instantiate (.var 0)) core))) := by
  rw [sat_existn]
  simp only [sat, sat_child]
  rintro ⟨σ, -, h1, h2, -⟩
  simp only [Bool.and_eq_false_iff] at h
  rcases h with h | h
  · exact unsat_graph o gs a h _ h1
  · exact unsat_graph o gs b h _ h2

/-- The translations of `F` and of `killParam F` are equivalent, for any ground symbols. -/
theorem sat_tr_killParam : ∀ (F : Formula) (ρ : ℕ → M),
    sat o ρ (tr gs F) ↔ sat o ρ (tr gs (killParam F)) := by
  intro F
  induction F with
  | eq a b | lt a b =>
    intro ρ
    simp only [killParam]
    split
    · exact Iff.rfl
    · rename_i h
      simp only [tr, sat, iff_false]
      exact unsat_trAtom o (by simpa using h) _ ρ
  | falsum | param _ => intro ρ; exact Iff.rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro ρ; simp only [tr, killParam, sat, ihp, ihq]
  | all p ih | ex p ih => intro ρ; simp only [tr, killParam, sat, ih]

/-- In a model where the registry defines the ground symbols, `F°` means `killParam F`. -/
theorem sat_tr_iff_killParam (hR : Realizes o gs) (F : Formula) (ρ : ℕ → M) :
    sat o ρ (tr gs F) ↔ sat o ρ (killParam F) :=
  (sat_tr_killParam o F ρ).trans (sat_tr hR _ (noParam_killParam F) ρ)

end Unsat

/-- **Instantiation at a ground term.** -/
theorem paThm_spec (hP : GraphProvider gs) {A : Formula} {t : Term} (ht : t.ground = true)
    (h : paThm (tr gs (.all A))) : paThm (tr gs (A.instantiate t)) := by
  rw [ground_iff] at ht
  obtain ⟨σ, hσ, -⟩ := id h
  have hord : (tr gs (.all A)).ordTerms = true := ordTerms_of_toSemiformula_lower hσ
  have hA : A.scope ≤ 1 := by
    have h1 := (ordinary_of_toSemiformula hσ).2
    have h2 := scope_le_lower (tr gs (.all A))
    have h3 := scope_le_tr gs A
    simp only [tr, Formula.scope] at h1 h2
    omega
  have hnf : noFParam (A.instantiate t) = true := by
    rw [noFParam_instantiate]
    exact noFParam_of_ordTerms_tr A hord
  have ho := ordTerms_tr_of_noFParam hP _ hnf
  obtain ⟨σ', hσ'⟩ := toSemiformula_lower_isSome ho
    ((scope_tr hP.spec.1 _).trans (Formula.scope_instantiate_le hA ht.1.le))
  refine paThm_of_some hσ' fun M _ _ => ?_
  rw [sat_ops_congr _ (provOps M gs) _ _ ho, sat_tr_iff_killParam _ (realizes hP),
    killParam_instantiate ht.2, sat_instantiate, ← sat_tr_iff_killParam _ (realizes hP)]
  exact sat_of_paThm h M (provOps M gs) _ _

end Fields

/-! ## The fields of `CertLaws` -/

section CertLaws

variable {d : LobData}

/-- Provability in the installation is provability in PA of the graph translation. -/
theorem thm_iff (hpa : d.prov = paProv) {F : Formula} : d.Thm F ↔ paThm (tr d.gs F) := by
  rw [LobData.Thm, hpa]
  rfl

/-- The field `mp`. -/
theorem thm_mp (hpa : d.prov = paProv) {F G : Formula} (h1 : d.Thm (.imp F G)) (h2 : d.Thm F) :
    d.Thm G :=
  (thm_iff hpa).mpr (paThm_mp ((thm_iff hpa).mp h1) ((thm_iff hpa).mp h2))

/-- The field `allMp`. -/
theorem thm_allMp (hpa : d.prov = paProv) {A C : Formula} (h1 : d.Thm (.all (.imp A C)))
    (h2 : d.Thm (.all A)) : d.Thm (.all C) :=
  (thm_iff hpa).mpr (paThm_allMp ((thm_iff hpa).mp h1) ((thm_iff hpa).mp h2))

/-- The field `taut`. -/
theorem thm_taut (hpa : d.prov = paProv) (hP : GraphProvider d.gs) {T : Formula}
    (hs : T.scope ≤ 1) (hp : T.noParam = true) (ht : PropTaut T) : d.Thm (.all T) :=
  (thm_iff hpa).mpr (paThm_taut hP hs hp ht)

/-- The field `spec`. -/
theorem thm_spec (hpa : d.prov = paProv) (hP : GraphProvider d.gs) {A : Formula} {t : Term}
    (ht : t.ground = true) (h : d.Thm (.all A)) : d.Thm (A.instantiate t) :=
  (thm_iff hpa).mpr (paThm_spec hP ht ((thm_iff hpa).mp h))

/-- The field `ltMono`. -/
theorem thm_ltMono (hpa : d.prov = paProv) (hP : GraphProvider d.gs) {K K' : ℕ} (h : K ≤ K') :
    d.Thm (.all (.imp (.lt (Term.num K') (.var 0)) (.lt (Term.num K) (.var 0)))) :=
  (thm_iff hpa).mpr (paThm_ltMono hP h)

/-- The field `groundEq`. -/
theorem thm_groundEq (hpa : d.prov = paProv) (hP : GraphProvider d.gs) {a b : Term}
    (ha : a.ground = true) (hb : b.ground = true) (h : teval a = teval b) : d.Thm (.eq a b) :=
  (thm_iff hpa).mpr (paThm_groundEq hP ha hb h)

/-- The field `groundLt`. -/
theorem thm_groundLt (hpa : d.prov = paProv) (hP : GraphProvider d.gs) {a b : Term}
    (ha : a.ground = true) (hb : b.ground = true) (h : teval a < teval b) : d.Thm (.lt a b) :=
  (thm_iff hpa).mpr (paThm_groundLt hP ha hb h)

end CertLaws

end CDEBot.Arith
