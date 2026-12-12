import CDEBot.Arith.Extension

/-!
# Registry entries from Σ₁ definitions (M17b)

The toolkit of decision 2 produces Foundation formulas: a function is defined in every model of
`IΣ₁` by a Σ₁ formula `φ` with its value in slot `0` and its inputs after it. This file turns
such a formula into a registry entry and proves the per-entry laws of `GraphProvider`:

* `ofSemiformula`: Foundation's formulas of `ℒₒᵣ` as surface formulas, truth-preserving in every
  model of `PA⁻` (`sat_ofSemiformula`);
* `graphOf φ`: the entry with the inputs in slots `0, …, k - 1` and the value in slot `k`;
* `Defines φ g`: `φ` defines a total function in every model of PA and the function `g` in ℕ;
* `EntryLaws n G`: the laws `GraphProvider` asks of registry entry `n`, and `graphProvider_of`,
  which assembles a provider from eight entries;
* `entryLaws_graphOf`: the entry of a defining formula satisfies them. Totality comes from the
  definition in every model; the numeral law from Σ₁ upward absoluteness.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-! ## Foundation formulas as surface formulas -/

/-- A Foundation term of `ℒₒᵣ` as a surface term (`1` is `S0`). -/
def ofSemiterm {n : ℕ} : Semiterm ℒₒᵣ Empty n → Term
  | .bvar i => .var i
  | .fvar x => x.elim
  | .func Language.ORing.Func.zero _ => .zero
  | .func Language.ORing.Func.one _ => .succ .zero
  | .func Language.ORing.Func.add v => .add (ofSemiterm (v 0)) (ofSemiterm (v 1))
  | .func Language.ORing.Func.mul v => .mul (ofSemiterm (v 0)) (ofSemiterm (v 1))

/-- A Foundation formula of `ℒₒᵣ` (in negation normal form) as a surface formula. -/
def ofSemiformula : {n : ℕ} → Semisentence ℒₒᵣ n → Formula
  | _, .verum => .imp .falsum .falsum
  | _, .falsum => .falsum
  | _, .rel Language.ORing.Rel.eq v => .eq (ofSemiterm (v 0)) (ofSemiterm (v 1))
  | _, .rel Language.ORing.Rel.lt v => .lt (ofSemiterm (v 0)) (ofSemiterm (v 1))
  | _, .nrel Language.ORing.Rel.eq v => .imp (.eq (ofSemiterm (v 0)) (ofSemiterm (v 1))) .falsum
  | _, .nrel Language.ORing.Rel.lt v => .imp (.lt (ofSemiterm (v 0)) (ofSemiterm (v 1))) .falsum
  | _, .and φ ψ => .and (ofSemiformula φ) (ofSemiformula ψ)
  | _, .or φ ψ => .or (ofSemiformula φ) (ofSemiformula ψ)
  | _, .all φ => .all (ofSemiformula φ)
  | _, .exs φ => .ex (ofSemiformula φ)

theorem ofSemiterm_props {n : ℕ} : ∀ τ : Semiterm ℒₒᵣ Empty n,
    (ofSemiterm τ).ordinary = true ∧ (ofSemiterm τ).scope ≤ n
  | .bvar i => ⟨rfl, by simp [ofSemiterm, Term.scope]⟩
  | .fvar x => x.elim
  | .func Language.ORing.Func.zero _ => ⟨rfl, by simp [ofSemiterm, Term.scope]⟩
  | .func Language.ORing.Func.one _ => ⟨rfl, by simp [ofSemiterm, Term.scope]⟩
  | .func Language.ORing.Func.add v => by
    have h0 := ofSemiterm_props (v 0)
    have h1 := ofSemiterm_props (v 1)
    simp only [ofSemiterm, Term.ordinary, Term.scope, Bool.and_eq_true, max_le_iff]
    exact ⟨⟨h0.1, h1.1⟩, h0.2, h1.2⟩
  | .func Language.ORing.Func.mul v => by
    have h0 := ofSemiterm_props (v 0)
    have h1 := ofSemiterm_props (v 1)
    simp only [ofSemiterm, Term.ordinary, Term.scope, Bool.and_eq_true, max_le_iff]
    exact ⟨⟨h0.1, h1.1⟩, h0.2, h1.2⟩

theorem ofSemiformula_props : ∀ {n : ℕ} (φ : Semisentence ℒₒᵣ n),
    (ofSemiformula φ).ordTerms = true ∧ (ofSemiformula φ).noParam = true ∧
      (ofSemiformula φ).scope ≤ n
  | _, .verum => ⟨rfl, rfl, by simp [ofSemiformula, Formula.scope]⟩
  | _, .falsum => ⟨rfl, rfl, by simp [ofSemiformula, Formula.scope]⟩
  | _, .rel Language.ORing.Rel.eq v | _, .rel Language.ORing.Rel.lt v
  | _, .nrel Language.ORing.Rel.eq v | _, .nrel Language.ORing.Rel.lt v => by
    have h0 := ofSemiterm_props (v 0)
    have h1 := ofSemiterm_props (v 1)
    have p0 := Term.noParam_of_ordinary h0.1
    have p1 := Term.noParam_of_ordinary h1.1
    simp only [ofSemiformula, Formula.ordTerms, Formula.noParam, Formula.scope, h0.1, h1.1, p0,
      p1, Bool.and_self, true_and, max_le_iff]
    omega
  | _, .and φ ψ | _, .or φ ψ => by
    have h := ofSemiformula_props φ
    have h' := ofSemiformula_props ψ
    simp only [ofSemiformula, Formula.ordTerms, Formula.noParam, Formula.scope, h.1, h'.1, h.2.1,
      h'.2.1, Bool.and_self, true_and, max_le_iff]
    exact ⟨h.2.2, h'.2.2⟩
  | _, .all φ | _, .exs φ => by
    have h := ofSemiformula_props φ
    simp only [ofSemiformula, Formula.ordTerms, Formula.noParam, Formula.scope, h.1, h.2.1,
      true_and]
    omega

section PeanoMinus

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (o : Ops M)

theorem tval_ofSemiterm {n : ℕ} (e : Fin n → M) (ρ : ℕ → M) (he : ∀ i : Fin n, ρ i = e i) :
    ∀ τ : Semiterm ℒₒᵣ Empty n, tval o ρ (ofSemiterm τ) = τ.valb e
  | .bvar i => he i
  | .fvar x => x.elim
  | .func Language.ORing.Func.zero _ => rfl
  | .func Language.ORing.Func.one _ => by
    change (0 : M) + 1 = 1
    exact zero_add 1
  | .func Language.ORing.Func.add v => by
    change tval o ρ (ofSemiterm (v 0)) + tval o ρ (ofSemiterm (v 1)) = (v 0).valb e + (v 1).valb e
    rw [tval_ofSemiterm e ρ he (v 0), tval_ofSemiterm e ρ he (v 1)]
  | .func Language.ORing.Func.mul v => by
    change tval o ρ (ofSemiterm (v 0)) * tval o ρ (ofSemiterm (v 1)) = (v 0).valb e * (v 1).valb e
    rw [tval_ofSemiterm e ρ he (v 0), tval_ofSemiterm e ρ he (v 1)]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] in
theorem cons_vec {n : ℕ} (x : M) (e : Fin n → M) (ρ : ℕ → M) (he : ∀ i : Fin n, ρ i = e i) :
    ∀ i : Fin (n + 1), cons x ρ i = (x :> e) i := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · simpa using he i

/-- **Truth agrees with Foundation's evaluation** on converted formulas. -/
theorem sat_ofSemiformula : ∀ {n : ℕ} (φ : Semisentence ℒₒᵣ n) (e : Fin n → M) (ρ : ℕ → M),
    (∀ i : Fin n, ρ i = e i) → (sat o ρ (ofSemiformula φ) ↔ Semiformula.Evalb e φ)
  | _, .verum, e, ρ, he => ⟨fun _ => trivial, fun _ h => h⟩
  | _, .falsum, e, ρ, he => Iff.rfl
  | _, .rel Language.ORing.Rel.eq v, e, ρ, he => by
    change tval o ρ (ofSemiterm (v 0)) = tval o ρ (ofSemiterm (v 1)) ↔ (v 0).valb e = (v 1).valb e
    rw [tval_ofSemiterm o e ρ he, tval_ofSemiterm o e ρ he]
  | _, .rel Language.ORing.Rel.lt v, e, ρ, he => by
    change tval o ρ (ofSemiterm (v 0)) < tval o ρ (ofSemiterm (v 1)) ↔ (v 0).valb e < (v 1).valb e
    rw [tval_ofSemiterm o e ρ he, tval_ofSemiterm o e ρ he]
  | _, .nrel Language.ORing.Rel.eq v, e, ρ, he => by
    change (tval o ρ (ofSemiterm (v 0)) = tval o ρ (ofSemiterm (v 1)) → False) ↔
      ¬ (v 0).valb e = (v 1).valb e
    rw [tval_ofSemiterm o e ρ he, tval_ofSemiterm o e ρ he]
  | _, .nrel Language.ORing.Rel.lt v, e, ρ, he => by
    change (tval o ρ (ofSemiterm (v 0)) < tval o ρ (ofSemiterm (v 1)) → False) ↔
      ¬ (v 0).valb e < (v 1).valb e
    rw [tval_ofSemiterm o e ρ he, tval_ofSemiterm o e ρ he]
  | _, .and φ ψ, e, ρ, he => by
    change sat o ρ (ofSemiformula φ) ∧ sat o ρ (ofSemiformula ψ) ↔
      Semiformula.Evalb e φ ∧ Semiformula.Evalb e ψ
    rw [sat_ofSemiformula φ e ρ he, sat_ofSemiformula ψ e ρ he]
  | _, .or φ ψ, e, ρ, he => by
    change sat o ρ (ofSemiformula φ) ∨ sat o ρ (ofSemiformula ψ) ↔
      Semiformula.Evalb e φ ∨ Semiformula.Evalb e ψ
    rw [sat_ofSemiformula φ e ρ he, sat_ofSemiformula ψ e ρ he]
  | _, .all φ, e, ρ, he => by
    change (∀ x, sat o (cons x ρ) (ofSemiformula φ)) ↔ ∀ x, Semiformula.Evalb (x :> e) φ
    exact forall_congr' fun x => sat_ofSemiformula φ _ _ (cons_vec x e ρ he)
  | _, .exs φ, e, ρ, he => by
    change (∃ x, sat o (cons x ρ) (ofSemiformula φ)) ↔ ∃ x, Semiformula.Evalb (x :> e) φ
    exact exists_congr fun x => sat_ofSemiformula φ _ _ (cons_vec x e ρ he)

end PeanoMinus

/-! ## Truth in ℕ -/

theorem envCons_eq (x : ℕ) (ρ : ℕ → ℕ) : Env.cons x ρ = cons x ρ := by
  funext i
  rcases i with _ | i <;> simp [Env.cons]

theorem value_eq_tval (o : Ops ℕ) (ρ : ℕ → ℕ) :
    ∀ t : Term, t.ordinary = true → t.value ρ = tval o ρ t := by
  intro t h
  induction t <;> simp_all [Term.value, tval, Term.ordinary]

/-- On formulas with ordinary terms, the standard semantics of `Statements` is `sat` at ℕ. -/
theorem holds_iff_sat (o : Ops ℕ) : ∀ (f : Formula) (ρ : ℕ → ℕ), f.ordTerms = true →
    (f.Holds ρ ↔ sat o ρ f) := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro ρ h
    simp only [Formula.ordTerms, Bool.and_eq_true] at h
    simp only [Formula.Holds, sat, value_eq_tval o ρ a h.1, value_eq_tval o ρ b h.2]
  | falsum | param _ => intros; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro ρ h
    simp only [Formula.ordTerms, Bool.and_eq_true] at h
    simp only [Formula.Holds, sat, ihp ρ h.1, ihq ρ h.2]
  | all p ih =>
    intro ρ h
    simp only [Formula.Holds, sat, envCons_eq]
    exact forall_congr' fun x => ih _ h
  | ex p ih =>
    intro ρ h
    simp only [Formula.Holds, sat, envCons_eq]
    exact exists_congr fun x => ih _ h

/-! ## Registry entries -/

/-- The registry entry of a formula `φ` whose slot `0` is the value and whose slots `1, …, k` are
the inputs: inputs in slots `0, …, k - 1`, value in slot `k`. -/
def graphOf {k : ℕ} (φ : 𝚺ᴬ₁.Semisentence (k + 1)) : Formula :=
  (ofSemiformula φ.val).many (Term.var k :: (List.range k).map Term.var)

theorem graphOf_args_scope (k : ℕ) :
    ∀ t ∈ Term.var k :: (List.range k).map Term.var, t.scope ≤ k + 1 := by
  intro t ht
  simp only [List.mem_cons, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | ⟨i, hi, rfl⟩
  · simp [Term.scope]
  · simp [Term.scope]; omega

theorem graphOf_props {k : ℕ} (φ : 𝚺ᴬ₁.Semisentence (k + 1)) :
    (graphOf φ).ordTerms = true ∧ (graphOf φ).noParam = true ∧ (graphOf φ).scope ≤ k + 1 := by
  have h := ofSemiformula_props φ.val
  refine ⟨Formula.ordTerms_many h.1 ?_, Formula.noParam_many h.2.1 ?_,
    Formula.scope_many_le (by simpa using h.2.2) (graphOf_args_scope k)⟩
  · intro t ht
    simp only [List.mem_cons, List.mem_map, List.mem_range] at ht
    rcases ht with rfl | ⟨i, hi, rfl⟩ <;> rfl
  · intro t ht
    simp only [List.mem_cons, List.mem_map, List.mem_range] at ht
    rcases ht with rfl | ⟨i, hi, rfl⟩ <;> rfl

section PeanoMinus

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (o : Ops M)

/-- Truth of a registry entry: Foundation's evaluation at the value slot, then the inputs. -/
theorem sat_graphOf {k : ℕ} (φ : 𝚺ᴬ₁.Semisentence (k + 1)) (ρ : ℕ → M) :
    sat o ρ (graphOf φ) ↔ Semiformula.Evalb (ρ k :> fun i : Fin k => ρ i) φ.val := by
  have h := ofSemiformula_props φ.val
  rw [graphOf, sat_many_env o _ _ _ (by simpa using h.2.2)]
  refine sat_ofSemiformula o _ _ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [envM, tval]
  · simp [envM, tval, List.getD_eq_getElem?_getD]

/-- Truth of a registry entry at inputs `xs` and value `y`. -/
theorem sat_graphOf_env {k : ℕ} (φ : 𝚺ᴬ₁.Semisentence (k + 1)) (xs : List M)
    (hxs : xs.length = k) (y : M) :
    sat o (envM (xs ++ [y])) (graphOf φ) ↔
      Semiformula.Evalb (y :> fun i : Fin k => xs.getD i 0) φ.val := by
  rw [sat_graphOf]
  have e1 : envM (xs ++ [y]) k = y := by
    subst hxs
    simp [envM, List.getD_eq_getElem?_getD]
  have e2 : (fun i : Fin k => envM (xs ++ [y]) i) = fun i : Fin k => xs.getD i 0 := by
    funext i
    simp only [envM, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  rw [e1, e2]

end PeanoMinus

/-- **A defining formula**: `φ` defines a total function in every model of PA, and the function
`g` in ℕ. -/
structure Defines {k : ℕ} (φ : 𝚺ᴬ₁.Semisentence (k + 1)) (g : (Fin k → ℕ) → ℕ) : Prop where
  total : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (v : Fin k → M),
    ∃! y : M, Semiformula.Evalb (y :> v) φ.val
  nat : ∀ (v : Fin k → ℕ) (y : ℕ), Semiformula.Evalb (y :> v) φ.val ↔ y = g v

/-- A formula that defines some function in every model of PA (as Foundation's
`DefinedFunction` provides) and `g` in ℕ. -/
theorem Defines.of_eval {k : ℕ} {φ : 𝚺ᴬ₁.Semisentence (k + 1)} {g : (Fin k → ℕ) → ℕ}
    (hM : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∃ f : (Fin k → M) → M,
      ∀ w : Fin (k + 1) → M, Semiformula.Evalb w φ.val ↔ w 0 = f (fun i => w i.succ))
    (hN : ∀ w : Fin (k + 1) → ℕ, Semiformula.Evalb w φ.val ↔ w 0 = g (fun i => w i.succ)) :
    Defines φ g where
  total M _ _ v := by
    obtain ⟨f, hf⟩ := hM M
    refine ⟨f v, (hf _).mpr (by simp), fun y hy => ?_⟩
    have := (hf _).mp hy
    simpa using this
  nat v y := by simpa using hN (y :> v)

/-- **The laws of `GraphProvider` for registry entry `n`.** -/
structure EntryLaws (n : ℕ) (G : Formula) : Prop where
  scope : G.scope ≤ graphArity.getD n 0
  noParam : G.noParam = true
  ordinary : ∃ σ, toSemiformula (graphArity.getD n 0) G.lower = some σ
  total : paThm (totalForm G (graphInputs n))
  numerals : ∀ ns : List ℕ, ns.length = graphArity.getD n 0 → G.Holds (env ns) →
    paThm (G.many (ns.map Term.num))

/-- **A graph provider from its entries**: eight entries with the laws, correct in ℕ. -/
theorem graphProvider_of {gs : List Formula} (hspec : GroundSpec gs)
    (h : ∀ n < 8, EntryLaws n (graphAt gs n)) : GraphProvider gs :=
  ⟨hspec, fun n hn => (h n hn).noParam, fun n hn => (h n hn).ordinary,
    fun n hn => (h n hn).total, fun n hn => (h n hn).numerals⟩

/-! ## The totality sentence -/

@[simp] theorem Formula.ordTerms_foralln (k : ℕ) (f : Formula) :
    (foralln k f).ordTerms = f.ordTerms := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [foralln, ih, Formula.ordTerms]

@[simp] theorem Formula.scope_foralln (k : ℕ) (f : Formula) :
    (foralln k f).scope = f.scope - k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [foralln, ih, Formula.scope]; omega

theorem totalArgs_scope (k c : ℕ) :
    ∀ t ∈ (List.range k).map (fun i => Term.var (k + c - i)) ++ [Term.var 0],
      t.scope ≤ k + c + 1 := by
  intro t ht
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
  rcases ht with ⟨i, hi, rfl⟩ | rfl <;> simp [Term.scope]

theorem totalForm_props {G : Formula} {k : ℕ} (ho : G.ordTerms = true) (hs : G.scope ≤ k + 1) :
    (totalForm G k).ordTerms = true ∧ (totalForm G k).scope = 0 := by
  have hA : ∀ c, ∀ t ∈ (List.range k).map (fun i => Term.var (k + c - i)) ++ [Term.var 0],
      t.ordinary = true := by
    intro c t ht
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
    rcases ht with ⟨i, hi, rfl⟩ | rfl <;> rfl
  have hl : ∀ c, ((List.range k).map (fun i => Term.var (k + c - i)) ++ [Term.var 0]).length =
      k + 1 := by simp
  have h1 := Formula.scope_many_le (f := G) (B := k + 0 + 1) (by rw [hl 0]; exact hs)
    (totalArgs_scope k 0)
  have h2 := Formula.scope_many_le (f := G) (B := k + 1 + 1) (by rw [hl 1]; exact hs)
    (totalArgs_scope k 1)
  constructor
  · have o1 := Formula.ordTerms_many ho (hA 0)
    have o2 := Formula.ordTerms_many ho (hA 1)
    simp only [Nat.add_zero] at o1
    simp [totalForm, Formula.ordTerms, o1, o2, Term.ordinary]
  · simp only [Nat.add_zero] at h1
    simp only [totalForm, Formula.scope_foralln, Formula.scope, Term.scope]
    omega

section Total

variable {M : Type*} [ORingStructure M] (o : Ops M)

theorem map_totalArgs (σ : ℕ → M) (y : M) (k c : ℕ) (τ : ℕ → M)
    (hτ : ∀ i, i < k → τ (k + c - i) = σ (k - 1 - i)) (hy : τ 0 = y) :
    ((List.range k).map (fun i => Term.var (k + c - i)) ++ [Term.var 0]).map (tval o τ) =
      (List.range k).map (fun i => σ (k - 1 - i)) ++ [y] := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp_apply, tval]
    exact hτ i (List.mem_range.mp hi)
  · simp [tval, hy]

/-- **The totality sentence holds** when the graph defines a function of its inputs. -/
theorem sat_totalForm_of {G : Formula} {k : ℕ} (hG : G.scope ≤ k + 1) (ρ : ℕ → M)
    (h : ∀ xs : List M, xs.length = k → ∃! y, sat o (envM (xs ++ [y])) G) :
    sat o ρ (totalForm G k) := by
  rw [totalForm, sat_foralln]
  intro σ _
  simp only [sat]
  obtain ⟨y, hy, hu⟩ := h ((List.range k).map (fun i => σ (k - 1 - i))) (by simp)
  have hl : ∀ c, ((List.range k).map (fun i => Term.var (k + c - i)) ++ [Term.var 0]).length =
      k + 1 := by simp
  refine ⟨y, ?_, fun y' hy' => ?_⟩
  · rw [show (List.range k).map (fun i => Term.var (k - i)) =
        (List.range k).map (fun i => Term.var (k + 0 - i)) by simp,
      sat_many_env o _ _ _ (by rw [hl 0]; exact hG),
      map_totalArgs o σ y k 0 _ (fun i hi => by
        simp only [Nat.add_zero]
        rw [cons_pos _ _ (by omega)]
        congr 1
        omega) rfl]
    exact hy
  · rw [sat_many_env o _ _ _ (by rw [hl 1]; exact hG),
      map_totalArgs o σ y' k 1 _ (fun i hi => by
        rw [cons_pos _ _ (by omega), cons_pos _ _ (by omega)]
        congr 1
        omega) rfl] at hy'
    simpa [sat, tval] using hu y' hy'

end Total

/-! ## The laws of an entry from its definition -/

theorem vec_cast {k : ℕ} {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (ns : List ℕ) :
    ((envM (ns.map fun m : ℕ => (m : M)) k :> fun i : Fin k =>
      envM (ns.map fun m : ℕ => (m : M)) i)) =
      Nat.cast ∘ (env ns k :> fun i : Fin k => env ns i) := by
  have e : ∀ j, envM (ns.map fun m : ℕ => (m : M)) j = ((env ns j : ℕ) : M) := by
    intro j
    simp only [envM, env, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases ns[j]? with _ | m <;> simp
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [e]
  · simp [e]

/-- **The entry of a defining formula satisfies the provider laws.** -/
theorem entryLaws_graphOf {n k : ℕ} (hk : graphArity.getD n 0 = k + 1)
    {φ : 𝚺ᴬ₁.Semisentence (k + 1)} {g : (Fin k → ℕ) → ℕ} (hφ : Defines φ g) :
    EntryLaws n (graphOf φ) := by
  obtain ⟨ho, hp, hs⟩ := graphOf_props φ
  have hin : graphInputs n = k := by unfold graphInputs; omega
  refine ⟨hk ▸ hs, hp, toSemiformula_lower_isSome ho (hk ▸ hs), ?_, ?_⟩
  · rw [hin]
    obtain ⟨hto, hts⟩ := totalForm_props ho hs
    refine paThm_of_sat hto hts fun M _ _ => sat_totalForm_of _ hs _ fun xs hxs => ?_
    obtain ⟨y, hy, hu⟩ := hφ.total M (fun i : Fin k => xs.getD i 0)
    exact ⟨y, (sat_graphOf_env _ φ xs hxs y).mpr hy,
      fun y' hy' => hu y' ((sat_graphOf_env _ φ xs hxs y').mp hy')⟩
  · intro ns hns hH
    have hlen : (graphOf φ).scope ≤ (ns.map Term.num).length := by
      rw [List.length_map, hns]; exact hk ▸ hs
    have hnum : ∀ t ∈ ns.map Term.num, t.ordinary = true ∧ t.scope ≤ 0 := by
      intro t ht
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨Term.ordinary_num m, by simp⟩
    refine paThm_of_sat (Formula.ordTerms_many ho fun t ht => (hnum t ht).1)
      (Nat.le_zero.mp (Formula.scope_many_le hlen
        fun t ht => (hnum t ht).2)) fun M _ _ => ?_
    have hN := (holds_iff_sat (Ops.zero ℕ) _ _ ho).mp hH
    rw [sat_graphOf] at hN
    have hM := sigmaOne_upward_absolute M φ _ hN
    rw [sat_many_env _ _ _ _ hlen]
    have e : (ns.map Term.num).map (tval (Ops.zero M) fun _ => 0) =
        ns.map fun m : ℕ => (m : M) := by
      simp [List.map_map, Function.comp_def]
    rw [e, sat_graphOf, vec_cast]
    exact hM

end CDEBot.Arith
