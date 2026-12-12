import CDEBot.Arith.Return

/-!
# Functionality of the return predicate in PA (M21d)

Two accepting step counts are comparable in a model of PA. The run has already reached the
first halt at the smaller count, and a halt is absorbing for the remaining steps.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open StepProg (Mode)
open RunProg (trCP iterM iterM_add iterM_halt)

section Model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- An accepted step count reaches the halt with its action. -/
theorem halt_of_count (mode : Mode) {ctx n a : M} (h : (trCP mode).eval ![ctx, n, a] = 1) :
    iterM mode n ctx (pair 0 0) = pair 5 a := by
  by_contra hn
  unfold iterM at hn
  simp [trCP, RunProg.initC, hn] at h

private theorem halt_at_later_count (mode : Mode) {ctx n j a : M} (hn : n ≤ j)
    (h : iterM mode n ctx (pair 0 0) = pair 5 a) :
    iterM mode j ctx (pair 0 0) = pair 5 a := by
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hn
  rw [iterM_add, h, iterM_halt]

/-- The return predicate is functional at arbitrary frame codes in every model of PA. -/
theorem ret_functional_model {gs : List Formula} (hP : GraphProvider gs) (mode : Mode)
    (vf : Formula) (m : List Bytes) {ρ σ : ℕ → M}
    (hs : ρ 0 = σ 0) (ht : ρ 1 = σ 1)
    (h : sat (provOps M gs) ρ (retFormula mode vf gs m))
    (h' : sat (provOps M gs) σ (retFormula mode vf gs m)) : ρ 2 = σ 2 := by
  let ctx := returnDataM vf gs m (wordnum (retFormula mode vf gs m).encode : M) (ρ 0) (ρ 1)
  have hR := (retIff hP M mode vf m).iff_
  obtain ⟨n, hn⟩ := (hR ρ).mp h
  obtain ⟨j, hj⟩ := (hR σ).mp h'
  change (trCP mode).eval ![ctx, n, ρ 2] = 1 at hn
  rw [← hs, ← ht] at hj
  change (trCP mode).eval ![ctx, j, σ 2] = 1 at hj
  have hn' := halt_of_count mode hn
  have hj' := halt_of_count mode hj
  have he : pair (5 : M) (ρ 2) = pair 5 (σ 2) := by
    rcases le_total n j with hnj | hjn
    · exact (halt_at_later_count mode hnj hn').symm.trans hj'
    · exact hn'.symm.trans (halt_at_later_count mode hjn hj')
  exact (pair_ext_iff.mp he).2

end Model

/-- With the four slots `s, t, a, b`, two returns at `(s,t)` imply `a = b`. -/
def retFunctionalBody (r : Formula) : Formula :=
  .imp (.and r (r.many [.var 0, .var 1, .var 3])) (.eq (.var 2) (.var 3))

/-- PA proves determinism of returns for each decoder mode. -/
@[headline] theorem ret_functional_paThm {gs : List Formula} (hP : GraphProvider gs)
    (mode : Mode) (vf : Formula) (m : List Bytes) :
    paThm (tr gs (foralln 4 (retFunctionalBody (retFormula mode vf gs m)))) := by
  let r := retFormula mode vf gs m
  have hr := retFormula_scope mode vf gs m
  have hp := retFormula_noParam mode vf gs m
  have hs : (r.many [.var 0, .var 1, .var 3]).scope ≤ 4 := by
    apply Formula.scope_many_le hr
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp [Term.scope]
  have hnp : ((retFormula mode vf gs m).many [.var 0, .var 1, .var 3]).noParam = true := by
    apply Formula.noParam_many hp
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  have hbs : (retFunctionalBody r).scope ≤ 4 := by
    simpa only [retFunctionalBody, Formula.scope, Term.scope, max_le_iff] using
      And.intro (And.intro (hr.trans (by decide)) hs)
        (show 2 + 1 ≤ 4 ∧ 3 + 1 ≤ 4 from by decide)
  refine paThm_tr_of_sat hP (by
    simp [retFunctionalBody, Formula.noParam, Term.noParam, hp, hnp])
    (by rw [Formula.scope_foralln]; exact Nat.sub_eq_zero_of_le hbs) fun M _ _ => ?_
  rw [sat_foralln]
  intro ρ _
  simp only [retFunctionalBody, sat, tval]
  rintro ⟨h, h'⟩
  rw [sat_many_env _ _ _ _ hr] at h'
  let σ := envM [ρ 0, ρ 1, ρ 3]
  change sat (provOps M gs) σ (retFormula mode vf gs m) at h'
  have hEq := ret_functional_model hP mode vf m (σ := σ) (by simp [σ, envM]) (by simp [σ, envM])
    h h'
  simpa [σ, envM] using hEq

end CDEBot.Arith
