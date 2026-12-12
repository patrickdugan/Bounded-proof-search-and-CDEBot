import CDEBot.Arith.GoalModel
import CDEBot.Arith.JointTemplate

/-!
# Printing the joint template in a model (M22c)

Filling the budget slot and printing the return formula commutes with filling the two source
slots by their name codes. This identifies the interpreter goal with the end of the bounded box.
-/

namespace CDEBot.Arith

open CDEBot.Abstract (ladderBlocks opponentBlocks ladderBlocks_ok opponentBlocks_ok)
open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialC (wcat)
open InstProg (fPrintM tPrintM varM varM_lt varM_some numcodeM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem tPrintM_shift_of_vars (L L' : List (Option V)) (n q l : ℕ)
    (hvar : ∀ i < l, varM L n (i + q) = varM L' 0 i)
    (t : Term) (h : t.scope ≤ l) :
    tPrintM L n (t.shift q 0) = tPrintM L' 0 t := by
  induction t with
  | var i =>
    have hi : i < l := by simp [Term.scope] at h; omega
    simp only [Term.shift, Term.bind, Nat.zero_le, ↓reduceIte, tPrintM]
    exact hvar i hi
  | zero => rfl
  | param j => rfl
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    simp only [Term.scope] at h
    simp only [Term.shift, Term.bind, tPrintM]
    exact congrArg _ (ih h)
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu | inst t u iht ihu =>
    obtain ⟨ht, hu⟩ := Nat.max_le.mp h
    simp only [Term.shift, Term.bind, tPrintM]
    rw [← Term.shift, iht ht, ← Term.shift, ihu hu]
  | good a b d e iha ihb ihd ihe =>
    simp only [Term.scope, max_le_iff] at h
    simp only [Term.shift, Term.bind, tPrintM]
    rw [← Term.shift, iha h.1.1, ← Term.shift, ihb h.1.2,
      ← Term.shift, ihd h.2.1, ← Term.shift, ihe h.2.2]

private theorem tPrintM_shift_slots (L : List (Option V))
    (hL : ∀ j < L.length, ∃ c, L.getD j none = some c)
    (n : ℕ) (t : Term) (h : t.scope ≤ L.length) :
    tPrintM L n (t.shift n 0) = tPrintM L 0 t := by
  apply tPrintM_shift_of_vars L L n n L.length _ t h
  intro i hi
  obtain ⟨u, hu⟩ := hL i hi
  rw [varM_some (c := u) (n := n) (by omega) (by simpa using hu),
    varM_some (n := 0) (c := u) (by omega) (by simpa using hu)]

/-- The shifted ladder context continues to use the budget slot after the source slot is filled. -/
theorem tPrintM_shift_source (s k : V) (t : Term) (ht : t.scope ≤ 1) :
    tPrintM [some s, some k] 0 (t.shift 1 0) = tPrintM [some k] 0 t := by
  apply tPrintM_shift_of_vars _ _ 0 1 1 _ t ht
  intro i hi
  have h : i = 0 := by omega
  subst i
  simp [varM]

private theorem tPrintM_many_slots (L : List (Option V))
    (hL : ∀ j < L.length, ∃ c, L.getD j none = some c) (args : List Term)
    (ha : ∀ t ∈ args, t.scope ≤ L.length) (n : ℕ) (t : Term) (ht : t.scope ≤ n + args.length) :
    tPrintM L n (t.bind (Formula.manyVar args n) .param) =
      tPrintM (args.map fun t => some (tPrintM L 0 t)) n t := by
  induction t with
  | var i =>
    by_cases h : i < n
    · simp [Term.bind, Formula.manyVar, h, tPrintM, varM_lt h]
    · have hi : i - n < args.length := by simp only [Term.scope] at ht; omega
      have ht' := ha args[i - n] (List.getElem_mem hi)
      simp only [Term.bind, Formula.manyVar, h, ↓reduceIte, List.getElem?_eq_getElem hi]
      rw [tPrintM_shift_slots L hL n _ ht']
      have hslot : (args.map fun t => some (tPrintM L 0 t)).getD (i - n) none =
          some (tPrintM L 0 args[i - n]) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact (varM_some (Nat.le_of_not_gt h) hslot).symm
  | zero => rfl
  | param j => rfl
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    simp only [Term.bind, tPrintM]
    rw [ih ht]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu | inst t u iht ihu =>
    obtain ⟨ht, hu⟩ := Nat.max_le.mp ht
    simp only [Term.bind, tPrintM]
    rw [iht ht, ihu hu]
  | good a b d e iha ihb ihd ihe =>
    simp only [Term.scope, max_le_iff] at ht
    simp only [Term.bind, tPrintM]
    rw [iha ht.1.1, ihb ht.1.2, ihd ht.2.1, ihe ht.2.2]

private theorem fPrintM_many_slots_aux (L : List (Option V))
    (hL : ∀ j < L.length, ∃ c, L.getD j none = some c) (args : List Term)
    (ha : ∀ t ∈ args, t.scope ≤ L.length) (R : Formula) (n : ℕ)
    (hR : R.scope ≤ n + args.length) :
    fPrintM L n
      (R.bind (Formula.manyVar args) (fun _ => .param) (fun _ => .param) n) =
      fPrintM (args.map fun t => some (tPrintM L 0 t)) n R := by
  induction R generalizing n with
  | eq a b | lt a b =>
    obtain ⟨ha', hb'⟩ := Nat.max_le.mp hR
    simp only [Formula.bind, fPrintM, tPrintM_many_slots L hL args ha n a ha',
      tPrintM_many_slots L hL args ha n b hb']
  | falsum => rfl
  | param j => rfl
  | imp R S ihR ihS | and R S ihR ihS | or R S ihR ihS =>
    obtain ⟨hR', hS'⟩ := Nat.max_le.mp hR
    simp only [Formula.bind, fPrintM, ihR n hR', ihS n hS']
  | all R ih | ex R ih =>
    have h : R.scope ≤ (n + 1) + args.length := by simp only [Formula.scope] at hR; omega
    simp only [Formula.bind, fPrintM, ih (n + 1) h]

/-- Printing after substitution gives the same formula as assigning the printed arguments. -/
theorem fPrintM_many_slots (L : List (Option V))
    (hL : ∀ j < L.length, ∃ c, L.getD j none = some c) (args : List Term)
    (ha : ∀ t ∈ args, t.scope ≤ L.length) (R : Formula) (hR : R.scope ≤ args.length) :
    fPrintM L 0 (R.many args) = fPrintM (args.map fun t => some (tPrintM L 0 t)) 0 R :=
  fPrintM_many_slots_aux L hL args ha R 0 (by simpa using hR)

/-- The model printer substitutes the printed arguments of `many` at the budget slot. -/
theorem fPrintM_many_budget (c : V) (args : List Term) (ha : ∀ t ∈ args, t.scope ≤ 1)
    (R : Formula) (hR : R.scope ≤ args.length) :
    fPrintM [some c] 0 (R.many args) =
      fPrintM (args.map fun t => some (tPrintM [some c] 0 t)) 0 R := by
  refine fPrintM_many_slots [some c] ?_ args (by simpa using ha) R hR
  intro i hi
  have he : i < 1 := by simpa using hi
  obtain rfl : i = 0 := by omega
  exact ⟨c, rfl⟩

/-- Match the rendered single and joint goals to the two instantiated name contexts. -/
theorem query_codes_of_names (R : Formula) (hR : Abstract.fNoParam R) (hs : R.scope ≤ 3)
    (u v : Term) (hu : u.scope ≤ 1) (hv : v.scope ≤ 1) (s t k : V) (i : ℕ)
    (hl : NameProg.nameM s = tPrintM [some (numcodeM k)] 0 u)
    (ht : NameProg.nameM t = tPrintM [some (numcodeM k)] 0 v) :
    GoalProg.queryXP.eval ![(wordnum R.encode : V), pair s t, (i : V)] =
      CertProg.atM (R.many [u, v, Term.num i]) k ∧
    GoalProg.queryJP.eval ![(wordnum R.encode : V), pair s t, (i : V)] =
      CertProg.atM (jointTemplate R u v i) k := by
  have hn : tPrintM [some (numcodeM k)] 0 (Term.num i) = numcodeM (i : V) := by
    have he : numcodeM (i : V) = (wordnum (Term.num i).encode : V) := by
      rw [numcodeM, ← InstProg.eval_cast₁, InstProg.numcodeP_nat]
    rw [he]
    have h := InstProg.tPrintM_append ([] : List (Option V)) [some (numcodeM k)]
      (n := 0) (t := Term.num i) (by simp [Term.scope_num])
    simpa [InstProg.tPrintM_nil] using h
  rw [GoalProg.queryXP_model R hR, GoalProg.queryJP_model R hR, hl, ht, ← hn]
  unfold CertProg.atM jointTemplate
  simp only [fPrintM, fPrintM_many_budget (numcodeM k) [u, v, Term.num i]
      (by simp [hu, hv, Term.scope_num]) R hs,
    fPrintM_many_budget (numcodeM k) [v, u, Term.num i]
      (by simp [hu, hv, Term.scope_num]) R hs, List.map_cons, List.map_nil, and_self]

/-- The name program emits the model instance of the ladder name context. -/
theorem ladderName_code (m : List Bytes) (k : V) :
    NameProg.nameM (LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : V)]) =
      tPrintM [some (numcodeM k)] 0 (ladderName m) := by
  rw [ladderP_template, NameProg.nameM_template k _ (ladderBlocks_ok m), templateInstance_print]
  rfl

/-- For a fixed opponent template, the installed single and joint goals have the corresponding
budget instance codes. -/
theorem query_codes_at_budget_action (R : Formula) (hR : Abstract.fNoParam R) (hs : R.scope ≤ 3)
    (m : List Bytes) (p a : Bytes) (T : Tree Bytes Bytes) (i : ℕ) (k : V) :
    let s := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : V)]
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    let u := ladderName m
    let v := opponentName p a T
    GoalProg.queryXP.eval ![(wordnum R.encode : V), pair s t, (i : V)] =
      CertProg.atM (R.many [u, v, Term.num i]) k ∧
    GoalProg.queryJP.eval ![(wordnum R.encode : V), pair s t, (i : V)] =
      CertProg.atM (jointTemplate R u v i) k :=
  query_codes_of_names R hR hs _ _ (ladderName_shape m).2 (opponentName_shape p a T).2 _ _ k _
    (ladderName_code m k) (opponentName_code p a T k)

theorem query_codes_at_budget (R : Formula) (hR : Abstract.fNoParam R) (hs : R.scope ≤ 3)
    (m : List Bytes) (p a : Bytes) (T : Tree Bytes Bytes) (k : V) :
    let s := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : V)]
    let t := (templatePrintP (opponentBlocks p a T)).eval ![k]
    let u := ladderName m
    let v := opponentName p a T
    let i := Installed.aid a
    GoalProg.queryXP.eval ![(wordnum R.encode : V), pair s t, (i : V)] =
      CertProg.atM (R.many [u, v, Term.num i]) k ∧
    GoalProg.queryJP.eval ![(wordnum R.encode : V), pair s t, (i : V)] =
      CertProg.atM (jointTemplate R u v i) k :=
  query_codes_at_budget_action R hR hs m p a T (Installed.aid a) k

/-- For two fixed ladder orders, the installed joint goal has the budget instance code of the
joint template for that orientation. -/
theorem ladderJoint_code (R : Formula) (hR : Abstract.fNoParam R) (hs : R.scope ≤ 3)
    (l r : List Bytes) (a : ℕ) (k : V) :
    let s := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode l : V)]
    let t := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode r : V)]
    GoalProg.queryJP.eval ![(wordnum R.encode : V), pair s t, (a : V)] =
      CertProg.atM (jointTemplate R (ladderName l) (ladderName r) a) k :=
  (query_codes_of_names R hR hs _ _ (ladderName_shape l).2 (ladderName_shape r).2 _ _ k _
    (ladderName_code l k) (ladderName_code r k)).2

end CDEBot.Arith
