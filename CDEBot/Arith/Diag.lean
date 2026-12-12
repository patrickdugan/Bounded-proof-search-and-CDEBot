import CDEBot.Arith.InstModel
import CDEBot.Arith.Extension
import CDEBot.Abstract.Semantics

/-!
# The diagonal lemma for the surface coding (M18)

For a formula `G(u, x₁, …, xₙ)` let `H(z, x⃗) = G(d(z), x⃗)` (`diagH`), `h = ⌜H⌝` and
`ψ(x⃗) = H(h̄, x⃗)` (`fixpt`). The ground calculation `d(h̄) = inst(h, h) = ⌜ψ⌝`
(`instcode_diagH`) and the numeral law of the provider give, in every model of PA, `d(h̄) = ⌜ψ⌝`
read as a numeral (`sat_fixpt`); so `PA ⊢ ∀x⃗ (ψ(x⃗) ↔ G(⌜ψ⌝, x⃗))` over every graph provider
(`fixpt_paThm`, `diagonal`).

The case `n = 1` is the field `diag` of the certificate-calculus interface for any installation
over PA whose registry is a graph provider (`certLaws_diag`).
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims
open CDEBot.Interpreter FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Replacing a free variable -/

section Subst

variable {M : Type*} [ORingStructure M] (o : Ops M)

/-- `subst(f, 0, t, 0)`: replace free variable `0` by `t` and keep the slot. -/
theorem sat_subst_zero (ρ : ℕ → M) (t : Term) (f : Formula) :
    sat o ρ (f.subst 0 t 0) ↔ sat o (fun i => if i = 0 then tval o ρ t else ρ i) f := by
  unfold Formula.subst
  refine sat_bind o _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i =
      if i < n then ρ i else if i = n then tval o (fun j => ρ (j + n)) t else ρ i)
    ?_ ?_ f 0 ρ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.substVar]
    by_cases h1 : i < n
    · simp [h1, tval]
    · by_cases h2 : i = n
      · simp [h2, tval_shift_zero]
      · simp [h1, h2, tval]
  · intro n ρ ρ' x h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      by_cases h1 : i < n
      · simp [h1]
      · by_cases h2 : i = n
        · subst h2
          simp [cons_add_succ]
        · simp [h1, h2]
  · intro i
    by_cases h : i = 0 <;> simp [h]

end Subst

/-! ## The diagonal formula -/

/-- `H(z, x⃗) = G(d(z), x⃗)`. -/
def diagH (G : Formula) : Formula := G.subst 0 (.d (.var 0)) 0

/-- **The fixed point** `ψ(x⃗) = H(h̄, x⃗)` with `h = ⌜H⌝`. -/
def fixpt (G : Formula) : Formula :=
  (diagH G).instantiate (Term.num (wordnum (diagH G).encode))

theorem diagH_noParam {G : Formula} (hG : G.noParam = true) : (diagH G).noParam = true :=
  Formula.noParam_bind G 0 hG fun m i => by
    simp only [Formula.substVar]
    split_ifs <;> rfl

theorem diagH_scope {G : Formula} {B : ℕ} (hG : G.scope ≤ B + 1) : (diagH G).scope ≤ B + 1 := by
  unfold diagH Formula.subst
  refine Formula.scope_bind_le G 0 (B + 1) (fun j i hi => ?_) (fun _ _ => by simp [Term.scope])
    (fun _ _ => by simp [Formula.scope])
  simp only [Nat.zero_add, Formula.substVar]
  have hs := Term.scope_shift_le (Term.d (Term.var 0)) j 0
  simp only [Term.scope] at hs
  split_ifs <;> (try simp only [Term.scope] at *) <;> omega

theorem fixpt_noParam {G : Formula} (hG : G.noParam = true) : (fixpt G).noParam = true :=
  Formula.noParam_instantiate (diagH_noParam hG) (Term.noParam_of_ordinary (Term.ordinary_num _))

theorem fixpt_scope {G : Formula} {B : ℕ} (hG : G.scope ≤ B + 1) : (fixpt G).scope ≤ B :=
  Formula.scope_instantiate_le (diagH_scope hG) (by simp)

theorem sat_diagH {M : Type*} [ORingStructure M] (o : Ops M) (ρ : ℕ → M) (G : Formula) :
    sat o ρ (diagH G) ↔ sat o (fun i => if i = 0 then o.d (ρ 0) else ρ i) G := by
  rw [diagH, sat_subst_zero]
  rfl

/-- **The ground calculation** `d(h̄) = ⌜ψ⌝`. -/
theorem instcode_diagH {G : Formula} (hG : G.noParam = true) :
    instcode (wordnum (diagH G).encode) (wordnum (diagH G).encode) = wordnum (fixpt G).encode := by
  simp [instcode, Abstract.readFormulaAll_encode
    (InstProg.fNoParam_of_noParam (diagH_noParam hG)), fixpt]

theorem teval_d_diagH {G : Formula} (hG : G.noParam = true) :
    teval (.d (Term.num (wordnum (diagH G).encode))) = wordnum (fixpt G).encode := by
  simp only [teval, Term.value, Abstract.value_num]
  exact instcode_diagH hG

@[simp] theorem Formula.noParam_foralln (k : ℕ) (f : Formula) :
    (foralln k f).noParam = f.noParam := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [foralln, ih, Formula.noParam]

/-! ## The diagonal lemma -/

/-- **The fixed point in a model of PA**: at every assignment `ψ(x⃗) ↔ G(⌜ψ⌝, x⃗)`, the ground
symbols read through the provider's graphs. -/
theorem sat_fixpt {gs : List Formula} (hP : GraphProvider gs) {G : Formula}
    (hGp : G.noParam = true) (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (σ : ℕ → M) :
    sat (provOps M gs) σ (fixpt G) ↔
      sat (provOps M gs) σ (G.instantiate (Term.num (wordnum (fixpt G).encode))) := by
  have hd : (provOps M gs).d ((wordnum (diagH G).encode : ℕ) : M) =
      ((wordnum (fixpt G).encode : ℕ) : M) := by
    have := tval_ground hP (.d (Term.num (wordnum (diagH G).encode))) (by simp [Term.scope])
      (by simpa [Term.noParam] using Term.noParam_of_ordinary (Term.ordinary_num _)) σ
    rw [teval_d_diagH hGp] at this
    simpa [tval] using this
  refine (sat_instantiate _ σ _ (diagH G)).trans ?_
  rw [tval_num, sat_diagH, sat_instantiate, tval_num]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _ | i
  · simp [hd]
  · simp

/-- **The fixed point in PA**: `PA ⊢ ∀x⃗ (ψ(x⃗) ↔ G(⌜ψ⌝, x⃗))` for `ψ = fixpt G`. -/
theorem fixpt_paThm {gs : List Formula} (hP : GraphProvider gs) (n : ℕ) {G : Formula}
    (hG : G.scope ≤ n + 1) (hGp : G.noParam = true) :
    paThm (tr gs (foralln n
      (iff (fixpt G) (G.instantiate (Term.num (wordnum (fixpt G).encode)))))) := by
  have hord : ∀ n < 8, (graphAt gs n).ordTerms = true := fun n hn => ordTerms_of_provider hP hn
  have hG' : (G.instantiate (Term.num (wordnum (fixpt G).encode))).noParam = true :=
    Formula.noParam_instantiate hGp (Term.noParam_of_ordinary (Term.ordinary_num _))
  have hFp : (foralln n (iff (fixpt G)
      (G.instantiate (Term.num (wordnum (fixpt G).encode))))).noParam = true := by
    simp [iff, Formula.noParam, fixpt_noParam hGp, hG']
  have hFo := ordTerms_tr hord _ hFp
  have hFs : (tr gs (foralln n (iff (fixpt G)
      (G.instantiate (Term.num (wordnum (fixpt G).encode)))))).scope = 0 := by
    have h0 := scope_tr hP.spec.1
      (foralln n (iff (fixpt G) (G.instantiate (Term.num (wordnum (fixpt G).encode)))))
    have h1 := fixpt_scope (B := n) hG
    have h2 : (G.instantiate (Term.num (wordnum (fixpt G).encode))).scope ≤ n :=
      Formula.scope_instantiate_le hG (by simp)
    have h3 : (iff (fixpt G) (G.instantiate (Term.num (wordnum (fixpt G).encode)))).scope ≤ n := by
      simp only [iff, Formula.scope]; omega
    rw [Formula.scope_foralln] at h0
    omega
  refine paThm_of_sat hFo hFs fun M _ _ => ?_
  rw [sat_ops_congr _ (provOps M gs) _ _ hFo, sat_tr (realizes hP) _ hFp, sat_foralln]
  intro σ _
  have key := sat_fixpt hP hGp M σ
  simp only [iff, sat]
  exact ⟨key.mp, key.mpr⟩

/-- **The parameterized diagonal lemma** for PA over every graph provider: for `G(u, x₁, …, xₙ)`
without template arguments there is `ψ(x₁, …, xₙ)` with `PA ⊢ ∀x⃗ (ψ(x⃗) ↔ G(⌜ψ⌝, x⃗))`, the
ground symbols read through the provider's graphs. -/
@[headline] theorem diagonal {gs : List Formula} (hP : GraphProvider gs) (n : ℕ) {G : Formula}
    (hG : G.scope ≤ n + 1) (hGp : G.noParam = true) :
    ∃ ψ : Formula, ψ.scope ≤ n ∧ ψ.noParam = true ∧
      paThm (tr gs (foralln n (iff ψ (G.instantiate (Term.num (wordnum ψ.encode)))))) :=
  ⟨fixpt G, fixpt_scope hG, fixpt_noParam hGp, fixpt_paThm hP n hG hGp⟩

/-- **The field `diag` of `CertLaws`** for an installation over PA whose registry is a graph
provider: the diagonal lemma with one parameter, the budget. -/
theorem certLaws_diag {d : LobData} (hpa : d.prov = paProv) (hP : GraphProvider d.gs) :
    ∀ G : Formula, G.scope ≤ 2 → G.noParam = true → ∃ ψ : Formula, ψ.scope ≤ 1 ∧
      ψ.noParam = true ∧ d.Thm (.all (iff ψ (G.instantiate (Term.num (wordnum ψ.encode))))) := by
  intro G hG hGp
  obtain ⟨ψ, h1, h2, σ, hσ, hprov⟩ := diagonal hP 1 hG hGp
  exact ⟨ψ, h1, h2, σ, hσ, hpa ▸ hprov⟩

end CDEBot.Arith
