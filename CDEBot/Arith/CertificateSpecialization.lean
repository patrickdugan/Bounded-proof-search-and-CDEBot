import CDEBot.Arith.CertificateTransform
import CDEBot.Arith.JointPrintModel
import CDEBot.Arith.Kalmar

/-! Specialization at any fixed number of model numerals in the installed checker. -/

namespace CDEBot.Arith.CertProg

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC InstProg WireProg
open TrProg (gsCode)

private def specializeFromP {k : ℕ} : List (Fn k) → Fn k → Fn k → Fn k × Fn k
  | [], endCode, certificate => (endCode, certificate)
  | n :: ns, endCode, certificate => specializeFromP ns
      (.call₂ specializationEndP n endCode) (.call₃ specializeCodeP n endCode certificate)

/-- The exact end and certificate obtained by specializing `word` in outermost-first order. -/
def specializeManyP {k : ℕ} (F : Formula) (word : Bytes) (values : List (Fn k)) : Fn k × Fn k :=
  specializeFromP values (wordC (foralln values.length F).encode) (wordC word)

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def slots (xs : List V) : List (Option V) := xs.map fun x => some (numcodeM x)

/-- The code of `F` with numerals filling its free slots in slot order. -/
noncomputable def instanceM (F : Formula) (xs : List V) : V := fPrintM (slots xs) 0 F

theorem instanceM_append {F : Formula} (xs ys : List V) (hF : F.scope ≤ xs.length) :
    instanceM F (xs ++ ys) = instanceM F xs := by
  simp only [instanceM, slots, List.map_append]
  exact fPrintM_append_of_scope _ _ (by simpa using hF)

private theorem variable_slot {xs : List V} {i : ℕ} {x : V} (hi : xs[i]? = some x) :
    varM (slots xs) 0 i = numcodeM x := by
  apply varM_some (Nat.zero_le i)
  simp [slots, List.getD_eq_getElem?_getD, hi]

theorem instanceM_eq_vars {xs : List V} {i j : ℕ} {x y : V}
    (hi : xs[i]? = some x) (hj : xs[j]? = some y) :
    instanceM (.eq (.var i) (.var j)) xs =
      wcat (wordnum b!"0" : V) (wcat (numcodeM x) (numcodeM y)) := by
  simp only [instanceM, fPrintM, tPrintM, variable_slot hi, variable_slot hj]

theorem instanceM_eq_closed_term {xs : List V} {i : ℕ} {x : V} {t : Term}
    (hi : xs[i]? = some x) (ht : t.scope = 0) :
    instanceM (.eq (.var i) t) xs =
      wcat (wordnum b!"0" : V) (wcat (numcodeM x) (wordnum t.encode : V)) := by
  have hTerm : tPrintM (slots xs) 0 t = (wordnum t.encode : V) := by
    have hAppend := tPrintM_append [] (slots xs) (n := 0) (t := t) (by simp [ht])
    simpa only [List.nil_append, tPrintM_nil] using hAppend
  change wcat (wordnum b!"0" : V) (wcat (varM (slots xs) 0 i) (tPrintM (slots xs) 0 t)) = _
  rw [variable_slot hi, hTerm]

theorem instanceM_lt_zero {xs : List V} {i : ℕ} {x : V} (hi : xs[i]? = some x) :
    instanceM (.lt .zero (.var i)) xs = at₂M (.lt (.var 0) (.var 1)) (0 : V) x := by
  change wcat (wordnum b!"1" : V) (wcat (wordnum b!"1" : V) (varM (slots xs) 0 i)) =
    wcat (wordnum b!"1" : V) (wcat (numcodeM 0) (numcodeM x))
  rw [variable_slot hi, numcodeM_zero]

theorem instanceM_eq_succ {xs : List V} {i j : ℕ} {x y : V}
    (hi : xs[i]? = some x) (hj : xs[j]? = some y) :
    instanceM (.eq (.succ (.var i)) (.var j)) xs =
      wcat (wordnum b!"0" : V) (wcat (wcat (wordnum b!"2" : V) (numcodeM x)) (numcodeM y)) := by
  simp only [instanceM, fPrintM, tPrintM, variable_slot hi, variable_slot hj]

theorem instanceM_eq_add {xs : List V} {i j l : ℕ} {x y z : V}
    (hi : xs[i]? = some x) (hj : xs[j]? = some y) (hl : xs[l]? = some z) :
    instanceM (.eq (.add (.var i) (.var j)) (.var l)) xs =
      wcat (wordnum b!"0" : V)
        (wcat (wcat (wordnum b!"3" : V) (wcat (numcodeM x) (numcodeM y))) (numcodeM z)) := by
  simp only [instanceM, fPrintM, tPrintM, variable_slot hi, variable_slot hj, variable_slot hl]

theorem instanceM_eq_mul {xs : List V} {i j l : ℕ} {x y z : V}
    (hi : xs[i]? = some x) (hj : xs[j]? = some y) (hl : xs[l]? = some z) :
    instanceM (.eq (.mul (.var i) (.var j)) (.var l)) xs =
      wcat (wordnum b!"0" : V)
        (wcat (wcat (wordnum b!"4" : V) (wcat (numcodeM x) (numcodeM y))) (numcodeM z)) := by
  simp only [instanceM, fPrintM, tPrintM, variable_slot hi, variable_slot hj, variable_slot hl]

/-- Renaming free slots before printing agrees with selecting those model numerals. -/
theorem instanceM_many_vars {F : Formula} (is : List ℕ) (xs : List V)
    (hF : F.scope ≤ is.length) (hI : ∀ i ∈ is, i < xs.length) :
    instanceM (F.many (is.map Term.var)) xs = instanceM F (is.map fun i => xs.getD i 0) := by
  have hSlots : ∀ i < (slots xs).length, ∃ c, (slots xs).getD i none = some c := by
    intro i hi
    have hx : i < xs.length := by simpa [slots] using hi
    refine ⟨numcodeM xs[i], ?_⟩
    simp [slots, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
  have hVars : ∀ t ∈ is.map Term.var, t.scope ≤ (slots xs).length := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    simpa [slots, Term.scope] using Nat.succ_le_of_lt (hI i hi)
  unfold instanceM
  rw [fPrintM_many_slots _ hSlots _ hVars F (by simpa using hF)]
  congr 1
  simp only [slots, List.map_map]
  apply List.map_congr_left
  intro i hi
  have h := hI i hi
  have hLookup : xs[i]? = some (xs.getD i 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact congrArg some (variable_slot hLookup)

private theorem slots_block (xs : List V) : BlockSlots (slots xs) := by
  induction xs with
  | nil => exact blockSlots_nil
  | cons x xs ih =>
    intro i c hi
    cases i with
    | zero =>
      change some (numcodeM x) = some c at hi
      exact Option.some.inj hi ▸ isBlock_numcodeM x
    | succ i => exact ih i c hi

private theorem open_slot_block (xs : List V) : BlockSlots (none :: slots xs) := by
  intro i c hi
  cases i with
  | zero => nomatch hi
  | succ i => exact slots_block xs i c hi

private theorem fill_slots (xs : List V) (c : V) : fillFirst (slots xs) c = slots xs ++ [some c] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change some (numcodeM x) :: fillFirst (slots xs) c = some (numcodeM x) :: (slots xs ++ [some c])
    rw [ih]

theorem isWord_instanceM (F : Formula) (xs : List V) : IsWord (instanceM F xs) :=
  isWord_fPrintM (slots_block xs).wordSlots 0 F

theorem acceptM_instanceM {F : Formula} (hF : F.noParam = true) (xs : List V) :
    acceptM (instanceM F xs) = 1 :=
  acceptAtP_fPrintM (slots_block xs) (fNoParam_of_noParam hF)

theorem instM_instanceM_zero {F : Formula} (hF : F.noParam = true) (xs : List V)
    (hs : F.scope ≤ xs.length) : instM (instanceM F xs) 0 = instanceM F xs := by
  unfold instanceM
  rw [instM_fPrintM (slots_block xs) (fNoParam_of_noParam hF), fill_slots]
  exact fPrintM_append_of_scope _ _ (by simpa [slots] using hs)

private theorem instanceM_all (H : Formula) (xs : List V) :
    instanceM (.all H) xs = wcat (wordnum b!"6" : V) (fPrintM (slots xs) 1 H) := rfl

private theorem byteM_instanceM_all (H : Formula) (xs : List V) :
    byteM (instanceM (.all H) xs) 0 = 54 := by
  have hTag := isWord_cast (V := V) b!"6"
  have hBody := isWord_fPrintM (slots_block xs).wordSlots 1 H
  rw [instanceM_all, byteM_wcat_left hTag.1 hBody (by rw [hTag.2]; simp)]
  simpa using byteM_cast (V := V) b!"6" (i := 0) (by simp)

private theorem specialization_body {H : Formula} (hH : H.noParam = true) (xs : List V) (n : V) :
    let E := instanceM (.all H) xs
    instM (sliceM E 1 (wlen E)) n = instanceM H (n :: xs) := by
  dsimp only
  rw [instanceM_all, sliceM_wcat_one (isWord_cast b!"6").1
    (isWord_fPrintM (slots_block xs).wordSlots 1 H)
    (by rw [(isWord_cast (V := V) b!"6").2]; simp),
    fPrintM_succ (slots xs) 0 H, instM_fPrintM (open_slot_block xs) (fNoParam_of_noParam hH)]
  rfl

private theorem specialize_one_accept {vf H : Formula} {gs : List Formula}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2) (hH : H.noParam = true)
    (xs : List V) (n u : V) (hs : H.scope ≤ (n :: xs).length)
    (hu : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), u, instanceM (.all H) xs] = 1) :
    (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V),
      specializeCodeP.eval ![n, instanceM (.all H) xs, u], instanceM H (n :: xs)] = 1 := by
  have hn := numerM_numcodeM_ne_zero n
  rw [eval_specializeCodeP, specialization_body hH xs n]
  refine checkCP_spec_code hv hvs (isWord_instanceM H (n :: xs))
    (by rw [acceptM_instanceM hH]; exact _root_.one_ne_zero) (instM_instanceM_zero hH (n :: xs) hs)
    (byteM_instanceM_all H xs) (isWord_numcodeM n) hn ?_ hu
  rw [specialization_body hH xs]
  change fPrintM (some (numcodeM (numerM (numcodeM n) - 1)) :: slots xs) 0 H = _
  rw [numerM_spec hn]
  rfl

private theorem foralln_outer (k : ℕ) (F : Formula) :
    foralln (k + 1) F = .all (foralln k F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => exact ih (.all F)

private theorem specializeFromP_accept {vf F : Formula} {gs : List Formula}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2) (hF : F.noParam = true)
    {k : ℕ} (ρ : Fin k → V) (values : List (Fn k)) (xs : List V) (E u : Fn k)
    (hs : F.scope ≤ values.length + xs.length)
    (hE : E.eval ρ = instanceM (foralln values.length F) xs) :
    let result := specializeFromP values E u
    result.1.eval ρ = instanceM F ((values.reverse.map (·.eval ρ)) ++ xs) ∧
      ((checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), u.eval ρ, E.eval ρ] = 1 →
        (checkCP false (gsCode gs)).eval
          ![(wordnum vf.encode : V), result.2.eval ρ, result.1.eval ρ] = 1) := by
  induction values generalizing xs E u with
  | nil => exact ⟨hE, id⟩
  | cons n ns ih =>
    let H := foralln ns.length F
    let E' : Fn k := .call₂ specializationEndP n E
    let u' : Fn k := .call₃ specializeCodeP n E u
    let x := n.eval ρ
    have hH : H.noParam = true := by simpa [H] using hF
    have hS : F.scope ≤ ns.length + (x :: xs).length := by
      simp only [List.length_cons] at hs ⊢
      omega
    have hHS : H.scope ≤ (x :: xs).length := by
      change (foralln ns.length F).scope ≤ _
      rw [Formula.scope_foralln]
      omega
    have hAll : E.eval ρ = instanceM (.all H) xs := by
      simpa only [List.length_cons, foralln_outer, H] using hE
    have hNewE : E'.eval ρ = instanceM H (x :: xs) := by
      change (Fn.call₂ specializationEndP n E).eval ρ = _
      rw [Fn.eval_call₂, eval_specializationEndP, hAll, specialization_body hH]
    have hRest := ih (x :: xs) E' u' hS hNewE
    refine ⟨?_, ?_⟩
    · simpa only [specializeFromP, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append, x, E', u'] using hRest.1
    · intro hu
      have hNewU : (checkCP false (gsCode gs)).eval
          ![(wordnum vf.encode : V), u'.eval ρ, E'.eval ρ] = 1 := by
        rw [hAll] at hu
        change (checkCP false (gsCode gs)).eval
          ![(wordnum vf.encode : V), (Fn.call₃ specializeCodeP n E u).eval ρ, E'.eval ρ] = 1
        rw [hNewE, Fn.eval_call₃, hAll]
        exact specialize_one_accept hv hvs hH xs x (u.eval ρ) hHS hu
      exact hRest.2 hNewU

private theorem wordC_universal_instance {k : ℕ} (ρ : Fin k → V) (k' : ℕ) (F : Formula) :
    (wordC (foralln k' F).encode : Fn k).eval ρ = instanceM (foralln k' F) [] := by
  rw [eval_wordC, instanceM]
  exact (fPrintM_nil 0 _).symm

theorem specializeManyP_accept {vf F : Formula} {gs : List Formula} {word : Bytes}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2) (hF : F.noParam = true)
    {k : ℕ} (ρ : Fin k → V) (values : List (Fn k)) (hs : F.scope ≤ values.length)
    (hw : decode word vf gs false = some (foralln values.length F)) :
    let result := specializeManyP F word values
    result.1.eval ρ = instanceM F (values.reverse.map (·.eval ρ)) ∧
      (checkCP false (gsCode gs)).eval
        ![(wordnum vf.encode : V), result.2.eval ρ, result.1.eval ρ] = 1 := by
  have hE := wordC_universal_instance ρ values.length F
  have hW : (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V),
      (wordC word : Fn k).eval ρ, (wordC (foralln values.length F).encode : Fn k).eval ρ] = 1 := by
    simp only [eval_wordC]
    exact accept_of_entry hv hvs (isWord_cast word).1 (isWord_cast _).1 (word_leaf hw)
  have h := specializeFromP_accept (gs := gs) hv hvs hF ρ values [] _ (wordC word)
    (by simpa using hs) hE
  simpa only [specializeManyP, List.append_nil] using And.intro h.1 (h.2 hW)

/-- The end printer only depends on the quantifier body and the supplied numerals. -/
def numeralInstanceP {k : ℕ} (F : Formula) (values : List (Fn k)) : Fn k :=
  (specializeManyP F [] values).1

theorem eval_numeralInstanceP {k : ℕ} (ρ : Fin k → V) (values : List (Fn k)) {F : Formula}
    (hF : F.noParam = true) (hs : F.scope ≤ values.length) :
    (numeralInstanceP F values).eval ρ = instanceM F (values.reverse.map (·.eval ρ)) := by
  have hV : (Formula.falsum : Formula).noParam = true := rfl
  have hVS : (Formula.falsum : Formula).scope ≤ 2 := by decide
  simpa only [numeralInstanceP, specializeManyP, List.append_nil] using
    (specializeFromP_accept (gs := []) hV hVS hF ρ values [] _ (wordC []) (by simpa using hs)
      (wordC_universal_instance ρ values.length F)).1

/-- Apply a chain of implications to one certificate for each premise, in order. -/
def applyPremisesP {k : ℕ} (values : List (Fn k)) (F : Formula) :
    List (Formula × Fn k) → Fn k → Fn k
  | [], w => w
  | (_, p) :: ps, w =>
    let Q := chain (ps.map Prod.fst) F
    applyPremisesP values F ps (.call₃ modusPonensP (numeralInstanceP Q values) w p)

theorem chain_shape {F : Formula} {bound : ℕ} (hF : F.noParam = true ∧ F.scope ≤ bound)
    (formulas : List Formula) (hs : ∀ P ∈ formulas, P.noParam = true ∧ P.scope ≤ bound) :
    (chain formulas F).noParam = true ∧ (chain formulas F).scope ≤ bound := by
  induction formulas with
  | nil => exact hF
  | cons P ps ih =>
    have hHead := hs P List.mem_cons_self
    have hTail := ih fun Q hQ => hs Q (List.mem_cons_of_mem _ hQ)
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hHead.1, hTail.1⟩, Nat.max_le.mpr ⟨hHead.2, hTail.2⟩⟩

theorem applyPremisesP_accept {vf F : Formula} {gs : List Formula}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    {k : ℕ} (ρ : Fin k → V) (values : List (Fn k)) (premises : List (Formula × Fn k)) (w : Fn k)
    (hF : F.noParam = true ∧ F.scope ≤ values.length)
    (hS : ∀ p ∈ premises, p.1.noParam = true ∧ p.1.scope ≤ values.length)
    (hP : ∀ p ∈ premises, let xs := values.reverse.map (·.eval ρ)
      (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V), p.2.eval ρ, instanceM p.1 xs] = 1)
    (hw : let xs := values.reverse.map (·.eval ρ)
      (checkCP false (gsCode gs)).eval
        ![(wordnum vf.encode : V), w.eval ρ, instanceM (chain (premises.map Prod.fst) F) xs] = 1) :
    (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V),
      (applyPremisesP values F premises w).eval ρ, instanceM F (values.reverse.map (·.eval ρ))] = 1 := by
  induction premises generalizing w with
  | nil => exact hw
  | cons p ps ih =>
    let xs := values.reverse.map (·.eval ρ)
    let Q := chain (ps.map Prod.fst) F
    let w' : Fn k := .call₃ modusPonensP (numeralInstanceP Q values) w p.2
    have hQ : Q.noParam = true ∧ Q.scope ≤ values.length :=
      chain_shape hF (ps.map Prod.fst) fun P hP' => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hP'
        exact hS z (List.mem_cons_of_mem _ hz)
    have hCode : (numeralInstanceP Q values).eval ρ = instanceM Q xs :=
      eval_numeralInstanceP ρ values hQ.1 hQ.2
    have hBound : Q.scope ≤ xs.length := by
      simpa only [xs, List.length_map, List.length_reverse] using hQ.2
    have hAccepted : (checkCP false (gsCode gs)).eval
        ![(wordnum vf.encode : V), w'.eval ρ, instanceM Q xs] = 1 := by
      change (checkCP false (gsCode gs)).eval ![(wordnum vf.encode : V),
        (Fn.call₃ modusPonensP (numeralInstanceP Q values) w p.2).eval ρ, instanceM Q xs] = 1
      rw [Fn.eval_call₃, hCode, eval_modusPonensP]
      exact checkCP_mp_code hv hvs (isWord_instanceM Q xs)
        (by rw [acceptM_instanceM hQ.1]; exact _root_.one_ne_zero)
        (instM_instanceM_zero hQ.1 xs hBound) hw (hP p List.mem_cons_self)
    exact ih w' (fun p hp => hS p (List.mem_cons_of_mem _ hp))
      (fun p hp => hP p (List.mem_cons_of_mem _ hp)) hAccepted

end Model

end CDEBot.Arith.CertProg
