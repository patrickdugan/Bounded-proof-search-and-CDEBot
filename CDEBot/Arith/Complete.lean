import CDEBot.Arith.Simulate
import CDEBot.Arith.Encode

/-!
# Completeness of the payload calculus for PA

Every sentence that PA proves has a derivable translation, so the lowering of every surface
sentence that PA proves is the end of an accepted payload (`payload_of_paThm`); with soundness
(`paThm_of_payload`), payloads and PA agree on the ordinary sentences (`payload_iff_paThm`). This is
the field `base` of `CertLaws` (`thm_base`) for every installation over PA.

The route is through Foundation's completeness theorem for the theory `SThy` of sentences with
derivable translations (`Arith.Simulate`):

* `SThy` contains the equality axioms (`eq_subset_sThy`) and the definition `ltDef` of `<` that the
  translation uses (`ltDef_mem`), whose translations are computed by `rfl`.
* In a model of `SThy` every derivable formula holds (`sat_of_hprov_sThy`, through the round trip
  `tr2_toSemiformula` and the replacement theorem), so induction holds on every ordinary formula
  (`ind_sThy`) and the scheme instances give the recursion equations. From these the axioms of PA⁻
  follow (`models_paMinus_of_sThy`), and since the translation means what it translates
  (`sat_tr2`), so does Foundation's induction scheme (`models_ind_of_sThy`).
* A sentence that PA proves therefore holds in every model of `SThy`, `SThy` proves it by
  completeness, and its translation is derivable by the simulation (`hprov_of_paProv`).
-/

namespace CDEBot.Arith
open CDEBot.Surface CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder

theorem mem_sThy_of {σ : Sentence ℒₒᵣ} {k : ℕ} {B : Formula} (hB : HProv B)
    (h : closeAll k B = (tr2 Empty.elim σ).1) : σ ∈ SThy := by
  change HProv _
  rw [← h]
  exact hB.closeAll

private abbrev v (i : ℕ) : Term := .var i

theorem eqRefl_mem : Theory.Eq.refl ℒₒᵣ ∈ SThy :=
  mem_sThy_of (k := 1) (hprov_refl (t := v 0) rfl) rfl

theorem eqSymm_mem : Theory.Eq.symm ℒₒᵣ ∈ SThy :=
  mem_sThy_of (k := 2) (hprov_eq_symm (s := v 0) (t := v 1) rfl rfl) rfl

theorem eqTrans_mem : Theory.Eq.trans ℒₒᵣ ∈ SThy :=
  mem_sThy_of (k := 3) (hprov_eq_trans (r := v 0) (s := v 1) (t := v 2) rfl rfl rfl) rfl

theorem funcExt0_mem (c : Term) (hc : c.ordinary = true) :
    HProv (.imp (.neg .falsum) (.eq c c)) :=
  hprov_of_tautCons (as := [.eq c c]) (by simp [Formula.neg, Formula.ordinary, hc])
    (by simp [hprov_refl hc]) fun w hw => by
      simp only [List.mem_singleton, forall_eq] at hw
      simpa [propVal, Formula.neg] using hw

theorem eqZero_mem : Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.zero ∈ SThy :=
  mem_sThy_of (k := 0) (funcExt0_mem .zero rfl) rfl

theorem eqOne_mem : Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.one ∈ SThy :=
  mem_sThy_of (k := 0) (funcExt0_mem (.succ .zero) rfl) rfl

/-- `x₃ = x₁ ∧ x₂ = x₀` in the translation's encoding. -/
private abbrev conj31 : Formula := .neg (.imp (.eq (v 3) (v 1)) (.neg (.eq (v 2) (v 0))))

theorem funcExt2 (f : Term → Term → Term)
    (hf : ∀ a b, (f a b).ordinary = (a.ordinary && b.ordinary))
    (h1 : tsub 4 (v 3) (f (v 4) (v 2)) = f (v 3) (v 2))
    (h2 : tsub 4 (v 1) (f (v 4) (v 2)) = f (v 1) (v 2))
    (h3 : tsub 4 (v 2) (f (v 1) (v 4)) = f (v 1) (v 2))
    (h4 : tsub 4 (v 0) (f (v 1) (v 4)) = f (v 1) (v 0)) :
    HProv (.imp conj31 (.eq (f (v 3) (v 2)) (f (v 1) (v 0)))) := by
  have c1 := hprov_congr (v := 4) (A := f (v 4) (v 2)) (s := v 3) (t := v 1)
    (by simp [hf, Term.ordinary]) rfl rfl (by simp [Term.scope])
  have c2 := hprov_congr (v := 4) (A := f (v 1) (v 4)) (s := v 2) (t := v 0)
    (by simp [hf, Term.ordinary]) rfl rfl (by simp [Term.scope])
  rw [h1, h2] at c1
  rw [h3, h4] at c2
  have c3 := hprov_eq_trans (r := f (v 3) (v 2)) (s := f (v 1) (v 2)) (t := f (v 1) (v 0))
    (by simp [hf, Term.ordinary]) (by simp [hf, Term.ordinary]) (by simp [hf, Term.ordinary])
  refine hprov_of_tautCons (as := [.imp (.eq (v 3) (v 1)) (.eq (f (v 3) (v 2)) (f (v 1) (v 2))),
    .imp (.eq (v 2) (v 0)) (.eq (f (v 1) (v 2)) (f (v 1) (v 0))),
    .imp (.eq (f (v 3) (v 2)) (f (v 1) (v 2)))
      (.imp (.eq (f (v 1) (v 2)) (f (v 1) (v 0))) (.eq (f (v 3) (v 2)) (f (v 1) (v 0))))]) ?_
    (by simp [c1, c2, c3]) fun w hw => ?_
  · simp [Formula.neg, Formula.ordinary, hf, Term.ordinary]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
    simp only [propVal, Formula.neg, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.or_false, Bool.eq_false_iff, ne_eq] at hw ⊢
    tauto

theorem eqAdd_mem : Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.add ∈ SThy :=
  mem_sThy_of (k := 4) (funcExt2 .add (fun _ _ => rfl) rfl rfl rfl rfl) rfl

theorem eqMul_mem : Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.mul ∈ SThy :=
  mem_sThy_of (k := 4) (funcExt2 .mul (fun _ _ => rfl) rfl rfl rfl rfl) rfl

theorem eqEq_mem : Theory.Eq.relExt (L := ℒₒᵣ) Language.ORing.Rel.eq ∈ SThy := by
  have c1 := hprov_eq_symm (s := v 3) (t := v 1) rfl rfl
  have c2 := hprov_eq_trans (r := v 1) (s := v 3) (t := v 2) rfl rfl rfl
  have c3 := hprov_eq_trans (r := v 1) (s := v 2) (t := v 0) rfl rfl rfl
  refine mem_sThy_of (k := 4) (B := .imp conj31 (.imp (.eq (v 3) (v 2)) (.eq (v 1) (v 0))))
    (hprov_of_tautCons (as := [.imp (.eq (v 3) (v 1)) (.eq (v 1) (v 3)),
      .imp (.eq (v 1) (v 3)) (.imp (.eq (v 3) (v 2)) (.eq (v 1) (v 2))),
      .imp (.eq (v 1) (v 2)) (.imp (.eq (v 2) (v 0)) (.eq (v 1) (v 0)))]) rfl
      (by simp [c1, c2, c3]) fun w hw => ?_) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  simp only [propVal, Formula.neg, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.or_false, Bool.eq_false_iff, ne_eq] at hw ⊢
  tauto

theorem eqLt_mem : Theory.Eq.relExt (L := ℒₒᵣ) Language.ORing.Rel.lt ∈ SThy := by
  have c1 : HProv (.imp (.eq (v 3) (v 1)) (.imp (ltT (v 3) (v 2)) (ltT (v 1) (v 2)))) :=
    hprov_leibniz (v := 4) (h := ltT (v 4) (v 2)) rfl rfl rfl
  have c2 : HProv (.imp (.eq (v 2) (v 0)) (.imp (ltT (v 1) (v 2)) (ltT (v 1) (v 0)))) :=
    hprov_leibniz (v := 4) (h := ltT (v 1) (v 4)) rfl rfl rfl
  refine mem_sThy_of (k := 4)
    (B := .imp conj31 (.imp (ltT (v 3) (v 2)) (ltT (v 1) (v 0))))
    (hprov_of_tautCons (as := [.imp (.eq (v 3) (v 1)) (.imp (ltT (v 3) (v 2)) (ltT (v 1) (v 2))),
      .imp (.eq (v 2) (v 0)) (.imp (ltT (v 1) (v 2)) (ltT (v 1) (v 0)))]) rfl
      (by simp [c1, c2]) fun w hw => ?_) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  simp only [propVal, Formula.neg, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.or_false, Bool.eq_false_iff, ne_eq] at hw ⊢
  tauto

/-- The definition of `<` that the translation uses. -/
abbrev ltDef : Sentence ℒₒᵣ := “∀ a b, a < b ↔ ∃ c, a + (c + 1) = b”

theorem ltDef_mem : ltDef ∈ SThy := by
  let N : Formula := ltT (v 0) (v 1)
  refine mem_sThy_of (k := 2) (B := .neg (.imp (.imp N N) (.neg (.imp N N))))
    (hprov_of_taut rfl fun w => by simp [propVal, Formula.neg]) rfl


theorem eq_subset_sThy : 𝗘𝗤 ℒₒᵣ ⊆ SThy := by
  rintro φ (⟨⟩ : Theory.IsEqAxiom ℒₒᵣ φ)
  case refl => exact eqRefl_mem
  case symm => exact eqSymm_mem
  case trans => exact eqTrans_mem
  case funcExt k f =>
    cases f
    · exact eqZero_mem
    · exact eqOne_mem
    · exact eqAdd_mem
    · exact eqMul_mem
  case relExt k r =>
    cases r
    · exact eqEq_mem
    · exact eqLt_mem

instance : 𝗘𝗤 ℒₒᵣ ⪯ SThy := Entailment.WeakerThan.ofSubset eq_subset_sThy

/-! ## The models of `SThy` -/

theorem update_cons_zero {M : Type*} (y x : M) (r : ℕ → M) :
    Function.update (cons y r) 0 x = cons x r := by
  funext i
  cases i <;> simp [Function.update]

section Model

variable {M : Type} [ORingStructure M] [hM : M↓[ℒₒᵣ] ⊧* SThy]

theorem evalb_of_mem_sThy {σ : Sentence ℒₒᵣ} (h : σ ∈ SThy) :
    Semiformula.Evalb (M := M) ![] σ :=
  models_theory_iff.mp hM σ h

variable (M) in
/-- **Every derivable formula holds** in every model of `SThy`. -/
theorem sat_of_hprov_sThy (o : Ops M) {L : Formula} (h : HProv L) (ρ : ℕ → M) : sat o ρ L := by
  have hC := h.closeAll (k := L.scope)
  have hCs := scope_closeAll (k := L.scope) (f := L) le_rfl
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp (toSemiformula_isSome _ 0 hC.ordinary (by omega))
  have hmem : σ ∈ SThy := by
    change HProv (tr2 Empty.elim σ).1
    rw [tr2_toSemiformula hσ]
    exact hprov_normF hC
  have hev := evalb_of_mem_sThy (M := M) hmem
  rw [sat_toSemiformula o hσ ![] ρ (fun i => i.elim0)] at hev
  exact sat_of_sat_closeAll o _ _ ρ hev

variable (M) in
/-- **Induction** in a model of `SThy`, on an ordinary formula in the variable `0`. -/
theorem ind_sThy {h : Formula} (ho : h.ordinary = true) (r : ℕ → M)
    (h0 : sat (Ops.zero M) (cons 0 r) h)
    (hs : ∀ x, sat (Ops.zero M) (cons x r) h → sat (Ops.zero M) (cons (x + 1) r) h) (x : M) :
    sat (Ops.zero M) (cons x r) h := by
  have hax := sat_of_hprov_sThy M (Ops.zero M)
    (HProv.ax (j := 13) (args := [.var 0, .fm h]) (by simp [SArg.ord, ho]) rfl) (cons 0 r)
  simp only [sat, Formula.lconj, Formula.neg, sat_general, sat_subst0, tval, update_cons_zero]
    at hax
  exact hax (fun hh => hh h0 hs) x

end Model

/-! ## Arithmetic in the models of `SThy` -/

namespace SModel

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* SThy]

theorem sat_ax {j : ℕ} {args : List SArg} {e : Formula} (ha : ∀ a ∈ args, a.ord)
    (he : scheme j args = some e) (ρ : ℕ → M) : sat (Ops.zero M) ρ e :=
  sat_of_hprov_sThy M _ (HProv.ax ha he) ρ

private abbrev z0 : ℕ → M := fun _ => 0

theorem succ_inj {a b : M} (h : a + 1 = b + 1) : a = b := by
  have := sat_ax (M := M) (j := 7) (args := [.tm (.var 0), .tm (.var 1)])
    (by simp [SArg.ord, Term.ordinary]) rfl (cons a (cons b z0))
  simp only [sat, tval, cons_zero, cons_succ] at this
  exact this h

theorem succ_ne_zero (a : M) : a + 1 ≠ 0 := by
  have := sat_ax (M := M) (j := 8) (args := [.tm (.var 0)])
    (by simp [SArg.ord, Term.ordinary]) rfl (cons a z0)
  simp only [sat, tval, Formula.neg, cons_zero] at this
  exact this

theorem add_zero (a : M) : a + 0 = a := by
  have := sat_ax (M := M) (j := 9) (args := [.tm (.var 0)])
    (by simp [SArg.ord, Term.ordinary]) rfl (cons a z0)
  simpa only [sat, tval, cons_zero] using this

theorem add_succ (a b : M) : a + (b + 1) = a + b + 1 := by
  have := sat_ax (M := M) (j := 10) (args := [.tm (.var 0), .tm (.var 1)])
    (by simp [SArg.ord, Term.ordinary]) rfl (cons a (cons b z0))
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem mul_zero (a : M) : a * 0 = 0 := by
  have := sat_ax (M := M) (j := 11) (args := [.tm (.var 0)])
    (by simp [SArg.ord, Term.ordinary]) rfl (cons a z0)
  simpa only [sat, tval, cons_zero] using this

theorem mul_succ (a b : M) : a * (b + 1) = a * b + a := by
  have := sat_ax (M := M) (j := 12) (args := [.tm (.var 0), .tm (.var 1)])
    (by simp [SArg.ord, Term.ordinary]) rfl (cons a (cons b z0))
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem zero_add (x : M) : 0 + x = x := by
  have := ind_sThy M (h := .eq (.add .zero (.var 0)) (.var 0)) rfl z0
    (by simp only [sat, tval, cons_zero]; exact add_zero 0)
    (fun y ih => by
      simp only [sat, tval, cons_zero] at ih ⊢
      rw [add_succ, ih]) x
  simpa only [sat, tval, cons_zero] using this

theorem succ_add (x y : M) : x + 1 + y = x + y + 1 := by
  have := ind_sThy M (h := .eq (.add (.succ (.var 1)) (.var 0)) (.succ (.add (.var 1) (.var 0))))
    rfl (cons x z0)
    (by simp only [sat, tval, cons_zero, cons_succ]; rw [add_zero, add_zero])
    (fun y ih => by
      simp only [sat, tval, cons_zero, cons_succ] at ih ⊢
      rw [add_succ (x + 1) y, ih, add_succ x y]) y
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem add_comm (x y : M) : x + y = y + x := by
  have := ind_sThy M (h := .eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1))) rfl (cons x z0)
    (by simp only [sat, tval, cons_zero, cons_succ]; rw [add_zero, zero_add])
    (fun y ih => by
      simp only [sat, tval, cons_zero, cons_succ] at ih ⊢
      rw [add_succ x y, ih, succ_add y x]) y
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem add_assoc (x y z : M) : x + y + z = x + (y + z) := by
  have := ind_sThy M (h := .eq (.add (.add (.var 1) (.var 2)) (.var 0))
      (.add (.var 1) (.add (.var 2) (.var 0)))) rfl (cons x (cons y z0))
    (by simp only [sat, tval, cons_zero, cons_succ]; rw [add_zero, add_zero])
    (fun z ih => by
      simp only [sat, tval, cons_zero, cons_succ] at ih ⊢
      rw [add_succ (x + y) z, ih, add_succ y z, add_succ x (y + z)]) z
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem add_right_cancel {x y z : M} (h : x + z = y + z) : x = y := by
  have := ind_sThy M (h := .imp (.eq (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0)))
      (.eq (.var 1) (.var 2))) rfl (cons x (cons y z0))
    (by
      simp only [sat, tval, cons_zero, cons_succ]
      intro h
      rwa [add_zero, add_zero] at h)
    (fun z ih => by
      simp only [sat, tval, cons_zero, cons_succ] at ih ⊢
      intro h
      rw [add_succ, add_succ] at h
      exact ih (succ_inj h)) z
  simp only [sat, tval, cons_zero, cons_succ] at this
  exact this h

theorem add_left_cancel {x y z : M} (h : z + x = z + y) : x = y := by
  rw [add_comm z x, add_comm z y] at h
  exact add_right_cancel h

theorem zero_or_succ (x : M) : x = 0 ∨ ∃ c, x = c + 1 := by
  have := ind_sThy M (h := .imp (.neg (.eq (.var 0) .zero))
      (.neg (.all (.neg (.eq (.var 1) (.succ (.var 0))))))) rfl z0
    (by simp [sat, tval, Formula.neg])
    (fun y _ => by
      simp only [sat, tval, Formula.neg, cons_zero, cons_succ]
      exact fun _ h => h y rfl) x
  simp only [sat, tval, Formula.neg, cons_zero, cons_succ] at this
  by_cases hx : x = 0
  · exact Or.inl hx
  · refine Or.inr (Classical.byContradiction fun hc => this hx fun c hc' => hc ⟨c, hc'⟩)

theorem zero_mul (x : M) : 0 * x = 0 := by
  have := ind_sThy M (h := .eq (.mul .zero (.var 0)) .zero) rfl z0
    (by simp only [sat, tval, cons_zero]; exact mul_zero 0)
    (fun y ih => by
      simp only [sat, tval, cons_zero] at ih ⊢
      rw [mul_succ, ih, add_zero]) x
  simpa only [sat, tval, cons_zero] using this

theorem succ_mul (x y : M) : (x + 1) * y = x * y + y := by
  have := ind_sThy M (h := .eq (.mul (.succ (.var 1)) (.var 0)) (.add (.mul (.var 1) (.var 0))
      (.var 0))) rfl (cons x z0)
    (by simp only [sat, tval, cons_zero, cons_succ]; rw [mul_zero, mul_zero, add_zero])
    (fun y ih => by
      simp only [sat, tval, cons_zero, cons_succ] at ih ⊢
      rw [mul_succ (x + 1) y, ih, mul_succ x y, add_assoc (x * y) y (x + 1),
        add_assoc (x * y) x (y + 1), add_succ y x, add_succ x y, add_comm y x]) y
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem mul_comm (x y : M) : x * y = y * x := by
  have := ind_sThy M (h := .eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1))) rfl (cons x z0)
    (by simp only [sat, tval, cons_zero, cons_succ]; rw [mul_zero, zero_mul])
    (fun y ih => by
      simp only [sat, tval, cons_zero, cons_succ] at ih ⊢
      rw [mul_succ x y, ih, succ_mul y x]) y
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem mul_add (x y z : M) : x * (y + z) = x * y + x * z := by
  have := ind_sThy M (h := .eq (.mul (.var 1) (.add (.var 2) (.var 0)))
      (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0)))) rfl (cons x (cons y z0))
    (by simp only [sat, tval, cons_zero, cons_succ]; rw [add_zero, mul_zero, add_zero])
    (fun z ih => by
      simp only [sat, tval, cons_zero, cons_succ] at ih ⊢
      rw [add_succ y z, mul_succ x (y + z), ih, mul_succ x z, add_assoc]) z
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem mul_assoc (x y z : M) : x * y * z = x * (y * z) := by
  have := ind_sThy M (h := .eq (.mul (.mul (.var 1) (.var 2)) (.var 0))
      (.mul (.var 1) (.mul (.var 2) (.var 0)))) rfl (cons x (cons y z0))
    (by simp only [sat, tval, cons_zero, cons_succ]; rw [mul_zero, mul_zero, mul_zero])
    (fun z ih => by
      simp only [sat, tval, cons_zero, cons_succ] at ih ⊢
      rw [mul_succ (x * y) z, ih, mul_succ y z, mul_add x (y * z) y]) z
  simpa only [sat, tval, cons_zero, cons_succ] using this

theorem add_mul (x y z : M) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem zero_add_one : (0 : M) + 1 = 1 := zero_add 1

theorem mul_one (x : M) : x * 1 = x := by
  rw [← zero_add_one, mul_succ, mul_zero, zero_add]

/-- Comparability. -/
theorem total (x y : M) : (∃ c, x + c = y) ∨ ∃ c, y + c = x := by
  have := ind_sThy M (h := .imp (.all (.neg (.eq (.add (.var 2) (.var 0)) (.var 1))))
      (.neg (.all (.neg (.eq (.add (.var 1) (.var 0)) (.var 2)))))) rfl (cons x z0)
    (by
      simp only [sat, tval, Formula.neg, cons_zero, cons_succ]
      exact fun _ h => h x (zero_add x))
    (fun y ih => by
      simp only [sat, tval, Formula.neg, cons_zero, cons_succ] at ih ⊢
      intro hn hc
      refine ih (fun c hxc => hn (c + 1) ?_) fun c hyc => ?_
      · rw [add_succ, hxc]
      · rcases zero_or_succ c with rfl | ⟨d, rfl⟩
        · rw [add_zero] at hyc
          exact hn 1 (by rw [hyc])
        · exact hc d (by rw [succ_add, ← add_succ, hyc])) y
  simp only [sat, tval, Formula.neg, cons_zero, cons_succ] at this
  by_cases h : ∃ c, x + c = y
  · exact Or.inl h
  · exact Or.inr (Classical.byContradiction fun h' =>
      this (fun c hc => h ⟨c, hc⟩) fun c hc => h' ⟨c, hc⟩)

theorem lt_iff : ∀ x y : M, x < y ↔ ∃ c, x + (c + 1) = y := by
  simpa [ltDef] using evalb_of_mem_sThy (M := M) ltDef_mem

end SModel

section PAMinus

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* SThy]

set_option linter.flexible false in
/-- **A model of `SThy` is a model of PA⁻.** -/
instance models_paMinus_of_sThy : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ⟨by
  intro σ h
  rcases h <;>
    simp [models_iff, Semiformula.eval_bexsLTSucc, Tarski.Structure.le_iff_of_eq_of_lt]
  case equal h =>
    have : M↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp this _ h
  case addZero => exact SModel.add_zero
  case addAssoc => exact SModel.add_assoc
  case addComm => exact SModel.add_comm
  case addEqOfLt =>
    intro x y h
    obtain ⟨c, rfl⟩ := (SModel.lt_iff x y).1 h
    exact ⟨c + 1, (SModel.lt_iff _ _).2
      ⟨x, by rw [SModel.add_succ, SModel.add_comm (c + 1) x]⟩, rfl⟩
  case zeroLe =>
    intro x
    rcases SModel.zero_or_succ x with rfl | ⟨c, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ((SModel.lt_iff _ _).2 ⟨c, SModel.zero_add _⟩)
  case zeroLtOne =>
    exact (SModel.lt_iff _ _).2 ⟨0, by rw [SModel.zero_add_one, SModel.zero_add_one]⟩
  case oneLeOfZeroLt =>
    intro x h
    obtain ⟨c, rfl⟩ := (SModel.lt_iff 0 x).1 h
    rw [SModel.zero_add]
    rcases SModel.zero_or_succ c with rfl | ⟨d, rfl⟩
    · exact Or.inl SModel.zero_add_one.symm
    · exact Or.inr ((SModel.lt_iff _ _).2 ⟨d, by rw [SModel.add_comm 1 (d + 1)]⟩)
  case addLtAdd =>
    intro x y z h
    obtain ⟨c, rfl⟩ := (SModel.lt_iff x y).1 h
    exact (SModel.lt_iff _ _).2 ⟨c, by rw [SModel.add_assoc x z (c + 1), SModel.add_comm z (c + 1),
      ← SModel.add_assoc x (c + 1) z]⟩
  case mulZero => exact SModel.mul_zero
  case mulOne => exact SModel.mul_one
  case mulAssoc => exact SModel.mul_assoc
  case mulComm => exact SModel.mul_comm
  case mulLtMul =>
    intro x y z h hz
    obtain ⟨c, rfl⟩ := (SModel.lt_iff x y).1 h
    obtain ⟨d, rfl⟩ := (SModel.lt_iff 0 z).1 hz
    rw [SModel.zero_add (d + 1)]
    exact (SModel.lt_iff _ _).2 ⟨(c + 1) * d + c, by
      rw [SModel.add_mul x (c + 1) (d + 1), SModel.mul_succ (c + 1) d,
        SModel.add_succ ((c + 1) * d) c]⟩
  case distr => exact SModel.mul_add
  case ltIrrefl =>
    intro x h
    obtain ⟨c, hc⟩ := (SModel.lt_iff x x).1 h
    exact SModel.succ_ne_zero c (SModel.add_left_cancel (z := x) (by rw [hc, SModel.add_zero]))
  case ltTrans =>
    intro x y z h1 h2
    obtain ⟨c, rfl⟩ := (SModel.lt_iff _ _).1 h1
    obtain ⟨d, rfl⟩ := (SModel.lt_iff _ _).1 h2
    exact (SModel.lt_iff _ _).2 ⟨c + 1 + d, by
      rw [← SModel.add_succ (c + 1) d, ← SModel.add_assoc x (c + 1) (d + 1)]⟩
  case ltTri =>
    intro x y
    rcases SModel.total x y with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rcases SModel.zero_or_succ c with rfl | ⟨d, rfl⟩
      · exact Or.inr (Or.inl (SModel.add_zero x).symm)
      · exact Or.inl ((SModel.lt_iff _ _).2 ⟨d, rfl⟩)
    · rcases SModel.zero_or_succ c with rfl | ⟨d, rfl⟩
      · exact Or.inr (Or.inl (SModel.add_zero y))
      · exact Or.inr (Or.inr ((SModel.lt_iff _ _).2 ⟨d, rfl⟩))⟩

end PAMinus

/-! ## Truth of the translation -/

section Truth

variable {M : Type*} [ORingStructure M] (o : Ops M) (hone : (0 : M) + 1 = 1)
  (hlt : ∀ a b : M, a < b ↔ ∃ c, a + (c + 1) = b) {ξ : Type*} (e : ξ → ℕ)

include hone in
theorem tval_τt {n : ℕ} : ∀ (t : Semiterm ℒₒᵣ ξ n) (b : Fin n → M) (f : ξ → M) (ρ : ℕ → M),
    (∀ i : Fin n, ρ i = b i) → (∀ x, ρ (n + e x) = f x) →
    tval o ρ (τt e t) = Semiterm.val b f t
  | .bvar i, b, f, ρ, hb, _ => by simp [τt, tval, hb]
  | .fvar x, b, f, ρ, _, hf => by simp [τt, tval, hf]
  | .func g v, b, f, ρ, hb, hf => by
    have ih := fun i => tval_τt (v i) b f ρ hb hf
    cases g <;> simp [τt, funcT, tval, Semiterm.val_func, hone, ih] <;> rfl

section
variable {n : ℕ} {b : Fin n → M} {f : ξ → M}
omit [ORingStructure M] in
theorem eval_verum' [Tarski.Structure ℒₒᵣ M] :
    Semiformula.Eval b f (Semiformula.verum : Semiformula ℒₒᵣ ξ n) ↔ True := Iff.rfl
omit [ORingStructure M] in
theorem eval_falsum' [Tarski.Structure ℒₒᵣ M] :
    Semiformula.Eval b f (Semiformula.falsum : Semiformula ℒₒᵣ ξ n) ↔ False := Iff.rfl
omit [ORingStructure M] in
theorem eval_and' [Tarski.Structure ℒₒᵣ M] (φ ψ : Semiformula ℒₒᵣ ξ n) :
    Semiformula.Eval b f (.and φ ψ) ↔ Semiformula.Eval b f φ ∧ Semiformula.Eval b f ψ := Iff.rfl
omit [ORingStructure M] in
theorem eval_or' [Tarski.Structure ℒₒᵣ M] (φ ψ : Semiformula ℒₒᵣ ξ n) :
    Semiformula.Eval b f (.or φ ψ) ↔ Semiformula.Eval b f φ ∨ Semiformula.Eval b f ψ := Iff.rfl
omit [ORingStructure M] in
theorem eval_all' [Tarski.Structure ℒₒᵣ M] (φ : Semiformula ℒₒᵣ ξ (n + 1)) :
    Semiformula.Eval b f (.all φ) ↔ ∀ x, Semiformula.Eval (x :> b) f φ := Iff.rfl
omit [ORingStructure M] in
theorem eval_exs' [Tarski.Structure ℒₒᵣ M] (φ : Semiformula ℒₒᵣ ξ (n + 1)) :
    Semiformula.Eval b f (.exs φ) ↔ ∃ x, Semiformula.Eval (x :> b) f φ := Iff.rfl
end

include hone hlt in
/-- **The translation means what it translates.** -/
theorem sat_tr2 : ∀ {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n) (b : Fin n → M) (f : ξ → M) (ρ : ℕ → M),
    (∀ i : Fin n, ρ i = b i) → (∀ x, ρ (n + e x) = f x) →
    (sat o ρ (tr2 e φ).1 ↔ Semiformula.Eval b f φ) ∧
      (sat o ρ (tr2 e φ).2 ↔ ¬ Semiformula.Eval b f φ)
  | _, .verum, _, _, _, _, _ => by simp [tr2, sat, Formula.neg, eval_verum']
  | _, .falsum, _, _, _, _, _ => by simp [tr2, sat, Formula.neg, eval_falsum']
  | _, .rel r v, b, f, ρ, hb, hf => by
    have ht := fun i => tval_τt o hone e (v i) b f ρ hb hf
    cases r
    · have hl : Tarski.Structure.rel (L := ℒₒᵣ) (M := M) Language.ORing.Rel.eq
          (Semiterm.val b f ∘ v) ↔
          Semiterm.val b f (v 0) = Semiterm.val b f (v 1) := Iff.rfl
      simp [tr2, relT, sat, Formula.neg, ht, hl]
    · have hl : Tarski.Structure.rel (L := ℒₒᵣ) (M := M) Language.ORing.Rel.lt
          (Semiterm.val b f ∘ v) ↔
          Semiterm.val b f (v 0) < Semiterm.val b f (v 1) := Iff.rfl
      simp [tr2, relT, ltT, sat, Formula.neg, tval, tval_shift_one, hone, ht, hl, hlt]
  | _, .nrel r v, b, f, ρ, hb, hf => by
    have ht := fun i => tval_τt o hone e (v i) b f ρ hb hf
    cases r
    · have hl : Tarski.Structure.rel (L := ℒₒᵣ) (M := M) Language.ORing.Rel.eq
          (Semiterm.val b f ∘ v) ↔
          Semiterm.val b f (v 0) = Semiterm.val b f (v 1) := Iff.rfl
      simp [tr2, relT, sat, Formula.neg, ht, hl]
    · have hl : Tarski.Structure.rel (L := ℒₒᵣ) (M := M) Language.ORing.Rel.lt
          (Semiterm.val b f ∘ v) ↔
          Semiterm.val b f (v 0) < Semiterm.val b f (v 1) := Iff.rfl
      simp [tr2, relT, ltT, sat, Formula.neg, tval, tval_shift_one, hone, ht, hl, hlt]
  | _, .and φ ψ, b, f, ρ, hb, hf => by
    have h1 := sat_tr2 φ b f ρ hb hf
    have h2 := sat_tr2 ψ b f ρ hb hf
    simp only [tr2, sat, Formula.neg, h1.1, h2.2, eval_and']
    tauto
  | _, .or φ ψ, b, f, ρ, hb, hf => by
    have h1 := sat_tr2 φ b f ρ hb hf
    have h2 := sat_tr2 ψ b f ρ hb hf
    simp only [tr2, sat, Formula.neg, h1.2, h2.1, eval_or']
    tauto
  | n, .all φ, b, f, ρ, hb, hf => by
    have h1 := fun x => sat_tr2 φ (x :> b) f (cons x ρ)
      (fun i => Fin.cases (by simp) (fun j => by simp [hb]) i)
      (fun y => by rw [show n + 1 + e y = (n + e y) + 1 by omega, cons_succ, hf])
    simp only [tr2, sat, Formula.neg, eval_all', fun x => (h1 x).1]
    tauto
  | n, .exs φ, b, f, ρ, hb, hf => by
    have h1 := fun x => sat_tr2 φ (x :> b) f (cons x ρ)
      (fun i => Fin.cases (by simp) (fun j => by simp [hb]) i)
      (fun y => by rw [show n + 1 + e y = (n + e y) + 1 by omega, cons_succ, hf])
    simp only [tr2, sat, Formula.neg, eval_exs', fun x => (h1 x).2]
    refine ⟨⟨fun h => ?_, fun ⟨x, hx⟩ h => h x hx⟩,
      ⟨fun h ⟨x, hx⟩ => h x hx, fun h x hx => h ⟨x, hx⟩⟩⟩
    by_contra hn
    exact h fun x hx => hn ⟨x, hx⟩

end Truth

section Ind

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* SThy]

/-- **A model of `SThy` satisfies the induction scheme.** -/
instance models_ind_of_sThy : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) := ⟨by
  have : Nonempty M := ⟨0⟩
  rintro _ ⟨φ, -, rfl⟩
  simp only [models_iff, Semiformula.eval_univCl, succInd]
  intro f
  simp only [Nat.reduceAdd, Fin.Fin1.eq_one, Fin.isValue, Rewriting.subst1_bvar0_eq,
    LogicalConnective.HomClass.map_imply, Semiformula.eval_substs, Matrix.comp₁,
    Semiterm.val_operator, Matrix.comp₀, Tarski.Structure.numeral_eq_numeral,
    ORingStructure.zero_eq_zero, Semiformula.eval_all, Nat.succ_eq_add_one, Matrix.comp₂,
    Semiterm.val_bvar, Matrix.cons_val_fin_one, ORingStructure.one_eq_one,
    Tarski.Structure.Add.add, LogicalConnective.Prop.arrow_eq]
  intro h0 hs x
  have key : ∀ y : M, sat (Ops.zero M) (cons y f) (tr2 id φ).1 ↔ Semiformula.Eval ![y] f φ :=
    fun y => (sat_tr2 (Ops.zero M) SModel.zero_add_one SModel.lt_iff id φ ![y] f (cons y f)
      (fun i => by rw [Fin.fin_one_eq_zero i]; rfl)
      (fun x => by change cons y f (1 + x) = f x; rw [Nat.add_comm]; rfl)).1
  rw [← key]
  exact ind_sThy M (ordinary_tr2 id φ).1 f ((key 0).2 h0)
    (fun y ih => (key (y + 1)).2 (hs y ((key y).1 ih))) x⟩

/-- **A model of `SThy` is a model of PA.** -/
instance models_pa_of_sThy : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_theory_iff.mpr fun σ h => by
  rcases h with h | h
  · exact models_theory_iff.mp models_paMinus_of_sThy σ h
  · exact models_theory_iff.mp models_ind_of_sThy σ h

end Ind

/-! ## Completeness -/

/-- **PA's theorems have derivable translations.** -/
theorem hprov_of_paProv {σ : Sentence ℒₒᵣ} (h : 𝗣𝗔 ⊢ σ) : HProv (tr2 Empty.elim σ).1 :=
  hprov_of_sThy (Arithmetic.complete.{0} SThy σ fun M _ _ =>
    consequence_iff.mp (Theory.Proof.sound h) M inferInstance)

/-- **Completeness of the payload calculus**: the lowering of a surface sentence that PA proves is
derivable. -/
theorem hprov_of_paThm {F : Formula} (h : paThm F) : HProv F.lower := by
  obtain ⟨σ, hσ, hp⟩ := h
  have := hprov_of_paProv hp
  rw [tr2_toSemiformula hσ] at this
  exact hprov_of_normF (ordinary_of_toSemiformula hσ).1 this

/-- **Payload completeness**: the lowering of a surface sentence that PA proves is the end of an
accepted payload. -/
@[headline] theorem payload_of_paThm {F : Formula} (h : paThm F) : ∃ w, payload w F.lower = true :=
  payload_of_hprov (hprov_of_paThm h)

/-- **Payloads and PA agree** on the ordinary sentences: an ordinary surface sentence is the end
of an accepted payload exactly when PA proves it (the erasure of Lemma A.1 and its converse, for
the payload calculus). -/
@[headline] theorem payload_iff_paThm {F : Formula} (ho : F.ordinary = true) (hs : F.scope = 0) :
    (∃ w, payload w F = true) ↔ paThm F := by
  refine ⟨fun ⟨w, h⟩ => paThm_of_payload h hs, fun h => ?_⟩
  have := payload_of_paThm h
  rwa [Formula.lower_of_ordinary F ho] at this

section CertLaws

variable {d : LobData}

/-- The field `base`. -/
theorem thm_base (hpa : d.prov = paProv) {F : Formula} (_ : F.scope = 0)
    (_ : F.noParam = true) (h : d.Thm F) : ∃ p, payload p (tr d.gs F).lower = true :=
  payload_of_paThm ((thm_iff hpa).mp h)

end CertLaws

end CDEBot.Arith
