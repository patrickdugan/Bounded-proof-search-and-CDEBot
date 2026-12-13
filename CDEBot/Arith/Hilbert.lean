import CDEBot.Arith.Logic
import CDEBot.Abstract.Base

/-!
# The payload calculus and its soundness in PA

A base certificate carries an ordinary Hilbert derivation (`payload`, the base step of the checker
construction in Appendix A): instances of the fourteen schemes, modus ponens and generalization.
`HProv` is that calculus as an inductive predicate.

* `lines_of` extends a property of the scheme instances to every line of an accepted payload when
  it is preserved by modus ponens and generalization. `Abstract.lines_valid` specializes this
  argument to truth in ℕ.
* `hprov_of_payload`: the end of an accepted payload has an `HProv` derivation.
* `HProv.valid`: every `HProv` formula holds in every model of PA. The induction scheme holds
  because PA has induction for every formula (`induction_sat`).
* `paThm_of_payload`: **payload soundness**: PA proves the closed end of an accepted payload.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims CDEBot.Surface.Wire
open CDEBot.Interpreter FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-! ## Substitution and generalization in a model -/

section Model

variable {M : Type*} [ORingStructure M] (o : Ops M)

/-- Mode `0` of `subst`: replace the free variable `v` by `t`. -/
theorem sat_subst0 (ρ : ℕ → M) (v : ℕ) (t : Term) (f : Formula) :
    sat o ρ (f.subst v t 0) ↔ sat o (Function.update ρ v (tval o ρ t)) f := by
  unfold Formula.subst
  refine sat_bind o _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i =
      if i < n then ρ i else if i = n + v then tval o (fun j => ρ (j + n)) t else ρ i)
    ?_ ?_ f 0 ρ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.substVar]
    by_cases h1 : i < n
    · simp [h1, tval]
    · by_cases h2 : i = n + v
      · simp [h2, tval_shift_zero]
      · simp [h1, h2, tval]
  · intro n ρ ρ' k h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      split_ifs <;> first | omega | simp only [cons_add_succ, Nat.add_zero]
  · intro i
    by_cases h : i = v
    · subst h; simp
    · simp [h]

/-- `general`: generalize the free variable `v` into a new outer binder. -/
theorem sat_general (ρ : ℕ → M) (v : ℕ) (f : Formula) :
    sat o ρ (f.general v) ↔ ∀ x, sat o (Function.update ρ v x) f := by
  simp only [Formula.general, sat]
  refine forall_congr' fun x => ?_
  unfold Formula.subst
  refine sat_bind o _ _ _ ?_ ?_
    (fun n ρ ρ' => ∀ i, ρ' i = if i < n then ρ i else if i = n + v then ρ n else ρ (i + 1))
    ?_ ?_ f 0 _ _ ?_
  · intros; rfl
  · intro _ _ _ h; exact h
  · intro n ρ ρ' h i
    rw [h i, Formula.substVar]
    by_cases h1 : i < n
    · simp [h1, tval]
    · by_cases h2 : i = n + v
      · simp [h2, tval]
      · simp [h1, h2, tval]
  · intro n ρ ρ' k h i
    rcases i with _ | i
    · simp
    · rw [cons_succ, h i]
      split_ifs <;> first | omega | simp
  · intro i
    by_cases h : i = v
    · subst h; simp
    · simp [h]

theorem tval_congr_anyVar : ∀ (t : Term) (n : ℕ) (ρ ρ' : ℕ → M), (∀ i < n, ρ i = ρ' i) →
    (∀ i, t.anyVar (· == n + i) = true → ρ (n + i) = ρ' (n + i)) →
      tval o ρ t = tval o ρ' t := by
  intro t n ρ ρ' h1 h2
  induction t with
  | var i =>
    by_cases hi : i < n
    · exact h1 i hi
    · have := h2 (i - n) (by simp [Term.anyVar]; omega)
      rwa [show n + (i - n) = i by omega] at this
  | zero | param _ => rfl
  | succ a ih | dec a ih | len a ih | d a ih | beta a ih =>
    simp only [tval, ih (fun i hi => h2 i (by simpa [Term.anyVar] using hi))]
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    simp only [tval, iha (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihb (fun i hi => h2 i (by simp [Term.anyVar, hi]))]
  | good a b c e iha ihb ihc ihe =>
    simp only [tval, iha (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihb (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihc (fun i hi => h2 i (by simp [Term.anyVar, hi])),
      ihe (fun i hi => h2 i (by simp [Term.anyVar, hi]))]

/-- Truth depends only on the free variables that occur. -/
theorem sat_congr_anyVar : ∀ (f : Formula) (n : ℕ) (ρ ρ' : ℕ → M), (∀ i < n, ρ i = ρ' i) →
    (∀ i, f.anyVar (fun d q => q == d + i) n = true → ρ (n + i) = ρ' (n + i)) →
      (sat o ρ f ↔ sat o ρ' f) := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n ρ ρ' h1 h2
    simp only [sat]
    rw [tval_congr_anyVar o a n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi])),
      tval_congr_anyVar o b n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi]))]
  | falsum | param _ => intros; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n ρ ρ' h1 h2
    simp only [sat]
    rw [ihp n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi])),
      ihq n ρ ρ' h1 (fun i hi => h2 i (by simp [Formula.anyVar, hi]))]
  | all p ih | ex p ih =>
    intro n ρ ρ' h1 h2
    simp only [sat]
    first
    | refine forall_congr' fun x => ih (n + 1) _ _ ?_ ?_
    | refine exists_congr fun x => ih (n + 1) _ _ ?_ ?_
    · intro i hi
      rcases i with _ | i
      · rfl
      · simpa using h1 i (by omega)
    · intro i hi
      rw [show n + 1 + i = n + i + 1 by omega, cons_succ, cons_succ]
      exact h2 i (by simpa [Formula.anyVar] using hi)

theorem sat_update_of_not_frees {p : Formula} {v : ℕ} (h : p.frees v = false) (ρ : ℕ → M)
    (x : M) : sat o (Function.update ρ v x) p ↔ sat o ρ p := by
  refine sat_congr_anyVar o p 0 _ _ (fun _ h => absurd h (Nat.not_lt_zero _)) fun i hi => ?_
  have hiv : i ≠ v := by
    rintro rfl
    rw [Abstract.frees_eq] at h
    simp [h] at hi
  simp [hiv]

end Model

/-! ## Induction in a model of PA -/

section Induction

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (o : Ops M)

instance : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
  Semantics.ModelsSet.of_subset (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) Set.subset_union_right

/-- **Induction on an ordinary formula** in a model of PA, at the free variable `v`. -/
theorem induction_sat {h : Formula} (ho : h.ordinary = true) (v : ℕ) (ρ : ℕ → M)
    (h0 : sat o (Function.update ρ v 0) h)
    (hs : ∀ x, sat o (Function.update ρ v x) h → sat o (Function.update ρ v (x + 1)) h) :
    ∀ x, sat o (Function.update ρ v x) h := by
  obtain ⟨φN, hφN⟩ := Option.isSome_iff_exists.mp
    (toSemiformula_isSome h (max h.scope (v + 1)) ho (le_max_left _ _))
  let ω : Rew ℒₒᵣ Empty (max h.scope (v + 1)) ℕ 1 :=
    Rew.bind (fun i => if (i : ℕ) = v then #0 else &(i : ℕ)) Empty.elim
  refine InductionScheme.succ_induction (C := fun _ => True)
    ⟨ρ, ω ▹ φN, trivial, fun x => ?_⟩ h0 hs
  have e1 : (fun i : Fin _ => Function.update ρ v x i) =
      (Semiterm.val ![x] ρ ∘ ω ∘ Semiterm.bvar) := by
    funext i
    by_cases hi : (i : ℕ) = v
    · simp [ω, hi]
    · simp [ω, hi]
  have e2 : (Empty.elim : Empty → M) = (Semiterm.val ![x] ρ ∘ ω ∘ Semiterm.fvar) := by
    funext e
    exact e.elim
  rw [Semiformula.eval_rew, ← e1, ← e2]
  exact (sat_toSemiformula o hφN _ _ (fun _ => rfl)).symm

end Induction

/-! ## Accepted payloads -/

/-- A scheme argument in the ordinary signature. -/
def _root_.CDEBot.Surface.SArg.ord : SArg → Prop
  | .var _ => True
  | .tm t => t.ordinary = true
  | .fm f => f.ordinary = true

theorem readSArgs_ord (w : Bytes) (ds : List Decl) : ∀ (sig : Bytes) (p q : ℕ) (args : List SArg),
    Payload.readSArgs w ds sig p = some (q, args) → ∀ a ∈ args, a.ord := by
  intro sig
  induction sig with
  | nil =>
    intro p q args h
    simp only [Payload.readSArgs, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | cons s sig ih =>
    intro p q args h
    rw [Payload.readSArgs] at h
    obtain ⟨⟨q1, e⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    have tail : ∀ a : SArg, a.ord → ((Payload.readSArgs w ds sig q1).bind fun x =>
        match x with | (q', rest) => pure (q', a :: rest)) = some (q, args) →
        ∀ b ∈ args, b.ord := by
      intro a ha h
      obtain ⟨⟨q2, rest⟩, hrest, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact ih _ _ _ hrest b hb
    dsimp only at h
    split at h
    · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.map_eq_some_iff] at ha
      obtain ⟨_, -, rfl⟩ := ha
      exact tail (.var _) trivial h
    · split at h
      all_goals first
        | (split at h
           · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
             obtain rfl := Option.some.inj ha
             exact tail _ (by assumption) h
           · simp at h)
        | simp at h

section Lines

variable {P : Formula → Prop}
  (hax : ∀ (j : ℕ) (args : List SArg) (e : Formula), (∀ a ∈ args, a.ord) →
    scheme j args = some e → P e)
  (hmp : ∀ a b : Formula, P (.imp a b) → P a → P b)
  (hgen : ∀ (l : Formula) (v : ℕ), P l → P (l.general v))
include hax hmp hgen

/-- **Every line of an accepted payload has a property** of the scheme instances that is closed
under modus ponens and generalization. -/
theorem lines_of (w : Bytes) : ∀ (fuel : ℕ) (ds : List Decl) (ls : List Formula) (p : ℕ)
    (out : List Formula), Payload.lines w fuel ds ls p = some out → (∀ f ∈ ls, P f) →
      ∀ f ∈ out, P f := by
  intro fuel
  induction fuel with
  | zero => intro ds ls p out h; simp [Payload.lines] at h
  | succ fuel ih =>
    intro ds ls p out h hls
    simp only [Payload.lines] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact hls
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, _, h⟩ := h
        split at h
        · simp at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨q, sig⟩, _, h⟩ := h
          split at h
          · simp at h
          · simp only [Option.bind_eq_some_iff] at h
            obtain ⟨⟨q', body⟩, _, t, _, h⟩ := h
            exact ih _ _ _ _ h hls
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨q, j⟩, _, ⟨q2, hh⟩, _, ⟨q3, expected⟩, hexp, ⟨q4, e⟩, _, actual, _, h⟩ := h
        split at h
        · rename_i hc
          obtain ⟨rfl, -⟩ := hc
          refine ih _ _ _ _ h ?_
          intro f hf
          rcases List.mem_append.1 hf with hf | hf
          · exact hls f hf
          · rw [List.mem_singleton.1 hf]
            split at hexp
            · simp only [Option.bind_eq_some_iff] at hexp
              obtain ⟨sig, _, hexp⟩ := hexp
              split at hexp
              · simp at hexp
              · simp only [Option.pure_def, Option.bind_eq_some_iff] at hexp
                obtain ⟨⟨q5, args⟩, hra, e', he', hexp⟩ := hexp
                simp only [Option.some.injEq, Prod.mk.injEq] at hexp
                rw [← hexp.2]
                exact hax _ _ _ (readSArgs_ord w ds _ _ _ _ hra) he'
            · split at hexp
              · simp only [Option.bind_eq_some_iff] at hexp
                obtain ⟨li, hli, prem, hprem, hexp⟩ := hexp
                split at hexp
                · rename_i a b
                  split at hexp
                  · rename_i hab
                    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hexp
                    rw [← hexp.2]
                    have hi := hls _ (List.mem_of_getElem? hli)
                    have hp := hls _ (List.mem_of_getElem? hprem)
                    subst hab
                    exact hmp _ _ hi hp
                  · simp at hexp
                · simp at hexp
              · split at hexp
                · simp only [Option.bind_eq_some_iff] at hexp
                  obtain ⟨l, hl, hexp⟩ := hexp
                  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hexp
                  rw [← hexp.2]
                  exact hgen _ _ (hls _ (List.mem_of_getElem? hl))
                · simp at hexp
        · simp at h

/-- The end of an accepted payload has the property. -/
theorem payload_of {w : Bytes} {L : Formula} (h : payload w L = true) : P L := by
  unfold payload at h
  split at h
  · rename_i ls hls
    have hl : ls.getLast? = some L := by simpa using h
    exact lines_of hax hmp hgen w _ _ _ _ _ hls (by simp) _ (Abstract.mem_of_getLast? hl)
  · simp at h

end Lines

/-! ## The calculus -/

/-- **The payload calculus**: instances of the fourteen schemes at ordinary arguments, modus
ponens and generalization. -/
inductive HProv : Formula → Prop
  | ax {j : ℕ} {args : List SArg} {e : Formula} :
      (∀ a ∈ args, a.ord) → scheme j args = some e → HProv e
  | mp {a b : Formula} : HProv (.imp a b) → HProv a → HProv b
  | gen {l : Formula} (v : ℕ) : HProv l → HProv (l.general v)

/-- The end of an accepted payload is derivable. -/
theorem hprov_of_payload {w : Bytes} {L : Formula} (h : payload w L = true) : HProv L :=
  payload_of (fun _ _ _ ha he => HProv.ax ha he) (fun _ _ => HProv.mp) (fun _ v => HProv.gen v) h

/-! ## Ordinary formulas -/

theorem Formula.ordinary_bind {σ πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula}
    (hσ : ∀ n i, (σ n i).ordinary = true) :
    ∀ (f : Formula) (n : ℕ), f.ordinary = true → (f.bind σ πt πf n).ordinary = true := by
  intro f
  induction f with
  | eq a b =>
    intro n h
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [Formula.bind, Formula.ordinary, Term.ordinary_bind a h.1 (hσ n),
      Term.ordinary_bind b h.2 (hσ n)]
  | falsum => intros; rfl
  | imp p q ihp ihq =>
    intro n h
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [Formula.bind, Formula.ordinary, ihp n h.1, ihq n h.2]
  | all p ih => intro n h; exact ih (n + 1) h
  | lt _ _ | and _ _ | or _ _ | ex _ | param _ => intro n h; simp [Formula.ordinary] at h

theorem Formula.ordinary_subst {f : Formula} {t : Term} (hf : f.ordinary = true)
    (ht : t.ordinary = true) (v m : ℕ) : (f.subst v t m).ordinary = true := by
  refine Formula.ordinary_bind (fun n i => ?_) f 0 hf
  simp only [Formula.substVar]
  split_ifs <;> first | rfl | exact Term.ordinary_shift ht _ _

theorem Formula.ordinary_general {f : Formula} (hf : f.ordinary = true) (v : ℕ) :
    (f.general v).ordinary = true :=
  Formula.ordinary_subst hf rfl v 2

theorem ordinary_scheme {j : ℕ} {args : List SArg} {e : Formula} (ha : ∀ a ∈ args, a.ord)
    (h : scheme j args = some e) : e.ordinary = true := by
  unfold scheme at h
  split at h <;> (try split at h) <;> first
    | (simp at h; done)
    | (obtain rfl := Option.some.inj h
       simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
         SArg.ord, true_and] at ha
       simp [Formula.ordinary, Formula.neg, Formula.lconj, Term.ordinary, ha,
         Formula.ordinary_subst, Formula.ordinary_general]; done)
    | (rename_i v f
       obtain rfl := Option.some.inj h
       simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
         SArg.ord, true_and] at ha
       have h0 : (f.subst v .zero 0).ordinary = true := Formula.ordinary_subst ha rfl _ _
       have h1 : (f.subst v (.succ (.var v)) 0).ordinary = true :=
         Formula.ordinary_subst ha rfl _ _
       have h2 : ((Formula.imp f (f.subst v (.succ (.var v)) 0)).general v).ordinary = true :=
         Formula.ordinary_general (by simp [Formula.ordinary, ha, h1]) _
       have h3 := Formula.ordinary_general ha v
       simp [Formula.ordinary, Formula.lconj, Formula.neg, h0, h2, h3])

theorem Formula.lower_of_ordinary : ∀ f : Formula, f.ordinary = true → f.lower = f
  | .eq _ _, _ => rfl
  | .falsum, _ => rfl
  | .imp p q, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [Formula.lower, Formula.lower_of_ordinary p h.1, Formula.lower_of_ordinary q h.2]
  | .all p, h => by simp [Formula.lower, Formula.lower_of_ordinary p h]
  | .lt _ _, h | .and _ _, h | .or _ _, h | .ex _, h | .param _, h => by
    simp [Formula.ordinary] at h

theorem HProv.ordinary {f : Formula} (h : HProv f) : f.ordinary = true := by
  induction h with
  | ax ha he => exact ordinary_scheme ha he
  | mp _ _ ih1 _ =>
    simp only [Formula.ordinary, Bool.and_eq_true] at ih1
    exact ih1.2
  | gen v _ ih => exact Formula.ordinary_general ih v

/-! ## Soundness in the models of PA -/

section Sound

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (o : Ops M)

/-- **Every scheme instance holds in every model of PA.** -/
theorem scheme_sat {j : ℕ} {args : List SArg} {e : Formula} (ha : ∀ a ∈ args, a.ord)
    (h : scheme j args = some e) (ρ : ℕ → M) : sat o ρ e := by
  unfold scheme at h
  split at h
  · obtain rfl := Option.some.inj h
    simp only [sat]; tauto
  · obtain rfl := Option.some.inj h
    simp only [sat]; tauto
  · obtain rfl := Option.some.inj h
    simp only [sat, Formula.neg]; tauto
  · obtain rfl := Option.some.inj h
    simp only [sat, sat_general, sat_subst0]
    exact fun hh => hh _
  · split at h
    · simp at h
    · rename_i hv
      obtain rfl := Option.some.inj h
      simp only [sat, sat_general]
      intro hh hp k
      exact hh k ((sat_update_of_not_frees o (Bool.eq_false_iff.mpr hv) ρ k).2 hp)
  · obtain rfl := Option.some.inj h
    simp [sat]
  · obtain rfl := Option.some.inj h
    simp only [sat, sat_subst0]
    intro he
    rw [he]
    exact id
  · obtain rfl := Option.some.inj h
    simp only [sat, tval]
    exact fun h => add_right_cancel h
  · obtain rfl := Option.some.inj h
    simp [sat, Formula.neg, tval]
  · obtain rfl := Option.some.inj h
    simp [sat, tval]
  · obtain rfl := Option.some.inj h
    simp only [sat, tval]
    exact (add_assoc _ _ _).symm
  · obtain rfl := Option.some.inj h
    simp [sat, tval]
  · obtain rfl := Option.some.inj h
    simp [sat, tval, mul_add]
  · rename_i v f
    obtain rfl := Option.some.inj h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      SArg.ord, true_and] at ha
    simp only [sat, Formula.lconj, Formula.neg, sat_general, sat_subst0, tval,
      Function.update_self, Function.update_idem]
    intro hh x
    apply Classical.byContradiction
    intro hk
    apply hh
    intro hz hs
    exact hk (induction_sat o ha v ρ hz hs x)
  · simp at h

end Sound

/-- Truth in every model of PA, at every interpretation of the extension symbols and every
assignment. -/
def PAValid (f : Formula) : Prop :=
  ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (o : Ops M) (ρ : ℕ → M), sat o ρ f

/-- **Soundness of the payload calculus**: every derivable formula holds in every model of PA. -/
theorem HProv.valid {f : Formula} (h : HProv f) : PAValid f := by
  induction h with
  | ax ha he => exact fun M _ _ o ρ => scheme_sat o ha he ρ
  | mp _ _ ih1 ih2 => exact fun M _ _ o ρ => ih1 M o ρ (ih2 M o ρ)
  | gen v _ ih => exact fun M _ _ o ρ => (sat_general o ρ v _).2 fun x => ih M o _

/-- PA proves every derivable sentence. -/
theorem paThm_of_hprov {L : Formula} (h : HProv L) (hs : L.scope = 0) : paThm L := by
  have ho := h.ordinary
  obtain ⟨σ, hσ⟩ := toSemiformula_lower_isSome
    (Formula.ordTerms_of_lower L (by rw [Formula.lower_of_ordinary L ho]; exact ho)) hs.le
  exact paThm_of_some hσ fun M _ _ => h.valid M (Ops.zero M) _

/-- **Payload soundness**: PA proves the end of an accepted payload when it is a sentence. -/
theorem paThm_of_payload {w : Bytes} {L : Formula} (h : payload w L = true) (hs : L.scope = 0) :
    paThm L :=
  paThm_of_hprov (hprov_of_payload h) hs

end CDEBot.Arith
