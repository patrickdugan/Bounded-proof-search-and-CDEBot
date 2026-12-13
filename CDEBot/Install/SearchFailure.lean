import CDEBot.Install.ClosedCertificate
import CDEBot.Arith.CertificateTransform

/-!
# Uniform search failure and simultaneous hits

All search and consistency formulas use the installed closed verifier. In particular,
checker consistency refers to the literal end `0 = 1`. The implications about eventual
and cofinal hits are theorems of PA.
-/

namespace CDEBot.Install

-- The installed verifier is large. Check proofs sequentially to limit peak memory.
set_option Elab.async false

open CDEBot.Arith CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open CertProg (checkCP atM atM_closed)
open TrialC (wlen fdiv_nat)
open Verifier (ConcreteOps VerifierIff verifier verifier_scope verifier_noParam)

/-- The literal contradiction searched for by the consistency sentence. -/
def contradictionEnd : Formula := .eq (.num 0) (.num 1)

private theorem contradiction_noParam : contradictionEnd.noParam = true := by
  simp [contradictionEnd, Formula.noParam]

private theorem contradiction_scope : contradictionEnd.scope = 0 := by
  simp [contradictionEnd, Formula.scope]

/-- Full-budget closed search for the literal instance of `F`. -/
noncomputable def hit (F : Formula) : Formula := boxDiv (verifier false gsC) F 1

/-- The unary formula holds above some arithmetic threshold. -/
def eventuallyAt (F : Formula) : Formula := .ex (.all (.imp (.lt (.var 1) (.var 0)) F))

/-- The unary formula holds above every arithmetic threshold at some budget. -/
def cofinallyAt (F : Formula) : Formula := .all (.ex (.and (.lt (.var 1) (.var 0)) F))

private def consistencyFormula (vf : Formula) : Formula :=
  .neg (.ex (vf.many [.var 0, .num (wordnum contradictionEnd.encode)]))

/-- No accepted closed word has literal end `0 = 1`. -/
noncomputable def checkerConsistent : Formula := consistencyFormula (verifier false gsC)

private theorem hit_noParam (F : Formula) : (hit F).noParam = true :=
  Lob.boxDiv_noParam (verifier_noParam false gsC) F 1

private theorem hit_scope (F : Formula) : (hit F).scope ≤ 1 :=
  Lob.boxDiv_scope (verifier_scope false gsC) F 1

private theorem neg_noParam {F : Formula} (hF : F.noParam = true) : F.neg.noParam = true := by
  simpa only [Formula.neg, Formula.noParam, Bool.and_true] using hF

private theorem eventually_scope {F : Formula} (hF : F.scope ≤ 1) : (eventuallyAt F).scope = 0 := by
  simp only [eventuallyAt, Formula.scope, Term.scope]
  omega

private theorem eventually_noParam {F : Formula} (hF : F.noParam = true) :
    (eventuallyAt F).noParam = true := by
  simp [eventuallyAt, Formula.noParam, Term.noParam, hF]

private theorem consistencyFormula_shape {vf : Formula} (hn : vf.noParam = true) (hs : vf.scope ≤ 2) :
    (consistencyFormula vf).noParam = true ∧ (consistencyFormula vf).scope = 0 := by
  have hp := Lob.Formula.noParam_many hn
    (args := [Term.var 0, .num (wordnum contradictionEnd.encode)]) (by simp [Term.noParam])
  have hScope := Lob.Formula.scope_many_le (B := 1) hs
    (args := [Term.var 0, .num (wordnum contradictionEnd.encode)]) (by simp [Term.scope])
  refine ⟨neg_noParam (F := .ex _) hp, ?_⟩
  change max ((vf.many [.var 0, .num (wordnum contradictionEnd.encode)]).scope - 1) 0 = 0
  simp only [Nat.sub_eq_zero_of_le hScope, Nat.max_self]

theorem consistency_shape : checkerConsistent.noParam = true ∧ checkerConsistent.scope = 0 :=
  consistencyFormula_shape (verifier_noParam false gsC) (verifier_scope false gsC)

section Models

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem sat_hit {F : Formula} (hF : F.noParam = true) (k : M) (ρ : ℕ → M) :
    sat (provOps M gsC) (cons k ρ) (hit F) ↔
      ∃ w, wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), w, atM F k] = 1 := by
  simpa [hit, Arithmetic.div_one] using Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hF 1 k ρ

private theorem sat_consistencyFormula {vf : Formula} (hV : VerifierIff M gsC vf) (ρ : ℕ → M) :
    sat (provOps M gsC) ρ (consistencyFormula vf) ↔
      ¬ ∃ w : M, (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum vf.encode : M), w, (wordnum contradictionEnd.encode : M)] = 1 := by
  simp only [consistencyFormula, Formula.neg, sat]
  apply not_congr
  refine exists_congr fun w => ?_
  rw [sat_many_env _ _ _ _ hV.scope, hV.iff]
  simp only [envM, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    tval, cons_zero, tval_num]

private theorem sat_consistent (ρ : ℕ → M) :
    sat (provOps M gsC) ρ checkerConsistent ↔
      ¬ ∃ w : M, (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (verifier false gsC).encode : M), w, (wordnum contradictionEnd.encode : M)] = 1 :=
  sat_consistencyFormula (Verifier.verifierIff graphProvider_gsC M) ρ

private theorem sat_of_proof {m : List Bytes} {F : Formula} (hF : F.noParam = true)
    (h : (dC m).Thm F) (ρ : ℕ → M) : sat (provOps M gsC) ρ F := by
  apply (sat_tr (realizes graphProvider_gsC) F hF ρ).mp
  exact sat_of_paThm ((thm_iff rfl).mp h) M _ _

private theorem sat_standard_box {F : Formula} (hF : F.noParam = true) {k : ℕ} {w : Bytes}
    (D : ℕ) (hLen : w.length ≤ k / D) (hCheck : decode w (verifier false gsC) gsC false = some (F.instantiate (.num k)))
    (ρ : ℕ → M) : sat (provOps M gsC) (cons (k : M) ρ) (boxDiv (verifier false gsC) F D) := by
  apply (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hF D (k : M) ρ).mpr
  refine ⟨(wordnum w : M), ?_, ?_⟩
  · have hDiv : ((k / D : ℕ) : M) = (k : M) / (D : M) := by
      simpa [TrialA.Fn.eval_div, fdiv_nat] using
        (InstProg.eval_cast₂ (V := M) (.div (.var 0) (.var 1)) k D)
    rw [(TrialC.isWord_cast (V := M) w).2, ← hDiv]
    exact Nat.cast_le.mpr hLen
  have hEnd : atM F (k : M) = (wordnum (F.instantiate (.num k)).encode : M) := by
    rw [atM, CertProg.numcodeM_natCast, ← InstProg.printerM_formulaPrinter _ (wordnum ([] : Bytes) : M),
      InstProg.printerM_cast, Lob.formulaPrinter_eval]
  rw [hEnd]
  exact CertProg.accept_of_entry (verifier_noParam false gsC) (verifier_scope false gsC)
    (TrialC.isWord_cast (V := M) w).1 (TrialC.isWord_cast (V := M) _).1 (CertProg.word_leaf hCheck)

end Models

private theorem proof_of_models {m : List Bytes} {F : Formula}
    (hF : F.noParam = true) (hs : F.scope = 0)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], sat (provOps M gsC) (fun _ => 0) F) :
    (dC m).Thm F :=
  (thm_iff rfl).mpr (paThm_tr_of_sat graphProvider_gsC hF hs h)

private theorem uniform_half_failure {m : List Bytes} {F : Formula} (hFn : F.noParam = true)
    (hFs : F.scope ≤ 1) (N : ℕ) (hMiss : (dC m).Thm (tailForm N (.neg (boxHalf (dC m).vf F)))) :
    (dC m).Thm contradictionEnd := by
  have hBox : (boxHalf (dC m).vf F).noParam = true :=
    Lob.boxDiv_noParam (verifier_noParam false gsC) F 2
  have hNeg := neg_noParam hBox
  have hPremise : (dC m).Thm (tailForm N (.imp (boxHalf (dC m).vf F) F)) := by
    refine proof_of_models ?_ ?_ ?_
    · apply Lob.tailForm_noParam
      simp only [Formula.noParam, hBox, hFn, Bool.and_self]
    · apply Lob.tailForm_scope
      exact Nat.max_le.mpr ⟨Lob.boxDiv_scope (verifier_scope false gsC) F 2, hFs⟩
    intro M _ _
    have h := sat_of_proof (Lob.tailForm_noParam hNeg N) hMiss (fun _ => (0 : M))
    simp only [tailForm, Formula.neg, sat, tval, tval_num, cons_zero] at h ⊢
    intro k hk hHalf
    exact (h k hk hHalf).elim
  obtain ⟨K, _, a, b, gen, hGen⟩ := Lob.halfBudgetLifting _ (certLaws_dC m) F N hFs hFn hPremise
  let k := max N (max K (Scheme.thresh 2 a b)) + 1
  have hkN : N < k := Nat.lt_succ_of_le (le_max_left _ _)
  have hkK : K < k := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hkTh : Scheme.thresh 2 a b ≤ k :=
    ((le_max_right K _).trans (le_max_right N _)).trans (Nat.le_succ _)
  obtain ⟨hCheck, hSize⟩ := hGen k hkK
  have hLen : (gen k).length ≤ k / 2 := hSize.trans (Lob.thresholds 2 a b k (by decide) hkTh)
  apply proof_of_models contradiction_noParam contradiction_scope
  intro M _ _
  have h := sat_of_proof (Lob.tailForm_noParam hNeg N) hMiss (fun _ => (0 : M))
  simp only [tailForm, Formula.neg, sat, tval, tval_num, cons_zero] at h
  exact (h (k : M) (Nat.cast_lt.mpr hkN) (sat_standard_box hFn 2 hLen hCheck _)).elim

/-- Proposition 3.2. Lifting a uniform miss produces a concrete accepted word that refutes it
inside PA. The cutoff for the witness adds the threshold for fitting the generated instance. -/
@[headline] theorem uniform_failure {m : List Bytes} {F : Formula} (hFn : F.noParam = true)
    (hFs : F.scope ≤ 1) (N : ℕ) (hMiss : (dC m).Thm (tailForm N (Formula.neg (hit F)))) :
    (dC m).Thm contradictionEnd := by
  apply uniform_half_failure hFn hFs N
  refine proof_of_models ?_ ?_ ?_
  · apply Lob.tailForm_noParam
    exact neg_noParam (Lob.boxDiv_noParam (verifier_noParam false gsC) F 2)
  · apply Lob.tailForm_scope
    exact Nat.max_le.mpr ⟨Lob.boxDiv_scope (verifier_scope false gsC) F 2, by simp [Formula.scope]⟩
  intro M _ _
  have h := sat_of_proof (Lob.tailForm_noParam (neg_noParam (hit_noParam F)) N)
    hMiss (fun _ => (0 : M))
  simp only [tailForm, Formula.neg, sat, tval, tval_num, cons_zero] at h ⊢
  intro k hk hHalf
  obtain ⟨w, hLen, hw⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hFn 2 k (fun _ => 0)).mp hHalf
  exact h k hk ((sat_hit hFn k _).mpr ⟨w, hLen.trans (model_half_le k), hw⟩)

/-- One fixed implication on a full half-budget word produces both full-budget hits in PA. -/
@[headline] theorem uniform_failure_two {m : List Bytes} {F G : Formula}
    (hFn : F.noParam = true) (hGn : G.noParam = true) (hFs : F.scope ≤ 1) (hGs : G.scope ≤ 1)
    (N : ℕ) (hMiss : (dC m).Thm (tailForm N (Formula.neg (.and (hit F) (hit G))))) :
    (dC m).Thm contradictionEnd := by
  let P := Formula.and F G
  have hPn : P.noParam = true := by simp [P, Formula.noParam, hFn, hGn]
  have hPs : P.scope ≤ 1 := Nat.max_le.mpr ⟨hFs, hGs⟩
  have left : PropTaut (.imp P F) := by
    intro v
    simp only [P, propVal]
    cases propVal v F <;> cases propVal v G <;> rfl
  have right : PropTaut (.imp P G) := by
    intro v
    simp only [P, propVal]
    cases propVal v F <;> cases propVal v G <;> rfl
  obtain ⟨KL, hLeft⟩ := closed_transform_model m
    (Nat.max_le.mpr ⟨hPs, hFs⟩) (by simp [Formula.noParam, hPn, hFn]) left
  obtain ⟨KR, hRight⟩ := closed_transform_model m
    (Nat.max_le.mpr ⟨hPs, hGs⟩) (by simp [Formula.noParam, hPn, hGn]) right
  apply uniform_half_failure hPn hPs (max N (max KL KR))
  refine proof_of_models ?_ ?_ ?_
  · apply Lob.tailForm_noParam
    exact neg_noParam (Lob.boxDiv_noParam (verifier_noParam false gsC) P 2)
  · apply Lob.tailForm_scope
    exact Nat.max_le.mpr ⟨Lob.boxDiv_scope (verifier_scope false gsC) P 2, by simp [Formula.scope]⟩
  intro M _ _
  have h := sat_of_proof (Lob.tailForm_noParam (by simp [Formula.neg, Formula.noParam,
    hit_noParam F, hit_noParam G]) N) hMiss (fun _ => (0 : M))
  simp only [tailForm, Formula.neg, sat, tval, tval_num, cons_zero] at h ⊢
  intro k hk hHalf
  obtain ⟨w, hLen, hw⟩ := (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
    (Verifier.verifierIff graphProvider_gsC M) hPn 2 k (fun _ => 0)).mp hHalf
  have hn : (N : M) < k := (Nat.cast_le.mpr (le_max_left _ _)).trans_lt hk
  have hl : (KL : M) < k := (Nat.cast_le.mpr ((le_max_left KL KR).trans (le_max_right N _))).trans_lt hk
  have hr : (KR : M) < k := (Nat.cast_le.mpr ((le_max_right KL KR).trans (le_max_right N _))).trans_lt hk
  exact h k hn ⟨(sat_hit hFn k _).mpr (hLeft M k w hl hLen hw),
    (sat_hit hGn k _).mpr (hRight M k w hr hLen hw)⟩

private theorem contradiction_imp {m : List Bytes} {F : Formula} (hFn : F.noParam = true)
    (hFs : F.scope ≤ 1) : (dC m).Thm (.all (.imp contradictionEnd F)) := by
  apply proof_of_models
  · simpa [contradictionEnd, Formula.noParam, Term.noParam] using hFn
  · simpa [contradictionEnd, Formula.scope, Term.scope] using Nat.sub_eq_zero_of_le hFs
  intro M _ _
  simp [contradictionEnd, sat, tval_num]

private theorem contradiction_word (m : List Bytes) {F : Formula}
    (hFn : F.noParam = true) (hFs : F.scope ≤ 1) :
    ∃ p, decode p (verifier false gsC) gsC false = some (.all (.imp contradictionEnd F)) := by
  let A := Formula.all (.imp contradictionEnd F)
  have hAs : A.scope = 0 := by
    simp only [A, Formula.scope, contradiction_scope, Nat.zero_max]
    exact Nat.sub_eq_zero_of_le hFs
  have hAn : A.noParam = true := by
    simp only [A, Formula.noParam, contradiction_noParam, hFn, Bool.and_self]
  have hProof : (dC m).Thm A := contradiction_imp hFn hFs
  obtain ⟨p, hp⟩ := (certLaws_dC m).base hAs hAn hProof
  rw [show (dC m).gs = gsC by rfl] at hp
  exact ⟨_, Lob.decode_baseWord hAs hAn hp⟩

private theorem eventualHit_of_contradiction {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {vf F : Formula} {gs : List Formula} {p : Bytes} {w : M}
    (hv : vf.noParam = true) (hvs : vf.scope ≤ 2)
    (hs : (Formula.imp contradictionEnd F).scope ≤ 1)
    (hn : (Formula.imp contradictionEnd F).noParam = true)
    (hp : decode p vf gs false = some (.all (.imp contradictionEnd F)))
    (hw : (checkCP false (TrProg.gsCode gs)).eval
      ![(wordnum vf.encode : M), w, (wordnum contradictionEnd.encode : M)] = 1) :
    ∃ n : M, ∀ k > n, ∃ z, wlen z ≤ k ∧
      (checkCP false (TrProg.gsCode gs)).eval ![(wordnum vf.encode : M), z, atM F k] = 1 := by
  let cost := CertProg.transformCost contradictionEnd F p
  let threshold := Scheme.thresh 2 cost.a cost.d
  have hWord := (CertProg.input_leaf hw).1
  refine ⟨max (2 * wlen w) (threshold : M), fun k hk => ?_⟩
  have hLen : wlen w ≤ k / 2 := InstProg.le_div_of_mul_le (by norm_num) (by
    rw [mul_comm]
    exact (le_max_left _ _).trans hk.le)
  have hThreshold : (threshold : M) ≤ k := (le_max_right _ _).trans hk.le
  rw [← atM_closed contradiction_scope k] at hw
  exact ⟨_, CertProg.transformM_fits contradictionEnd F p k w hWord hLen hThreshold,
    CertProg.transformM_accept hv hvs hs hn hp hw⟩

/-- Lemma 3.3. An arbitrary contradiction word gives simultaneous hits at every budget
above a threshold depending on the length of that word. -/
@[headline] theorem simultaneous_hits {m : List Bytes} {F G : Formula}
    (hFn : F.noParam = true) (hGn : G.noParam = true) (hFs : F.scope ≤ 1) (hGs : G.scope ≤ 1) :
    (dC m).Thm (.imp (.neg checkerConsistent) (eventuallyAt (.and (hit F) (hit G)))) := by
  have hAF : (Formula.imp contradictionEnd F).scope ≤ 1 := by
    simpa [contradictionEnd, Formula.scope, Term.scope] using hFs
  have hAG : (Formula.imp contradictionEnd G).scope ≤ 1 := by
    simpa [contradictionEnd, Formula.scope, Term.scope] using hGs
  have hNF : (Formula.imp contradictionEnd F).noParam = true := by
    simpa [contradictionEnd, Formula.noParam, Term.noParam] using hFn
  have hNG : (Formula.imp contradictionEnd G).noParam = true := by
    simpa [contradictionEnd, Formula.noParam, Term.noParam] using hGn
  obtain ⟨_, hF⟩ := contradiction_word m hFn hFs
  obtain ⟨_, hG⟩ := contradiction_word m hGn hGs
  have hHitsN : (Formula.and (hit F) (hit G)).noParam = true := by
    simp only [Formula.noParam, hit_noParam, Bool.and_self]
  have hHitsS : (Formula.and (hit F) (hit G)).scope ≤ 1 :=
    Nat.max_le.mpr ⟨hit_scope F, hit_scope G⟩
  apply proof_of_models
  · change (checkerConsistent.neg.noParam && (eventuallyAt (.and (hit F) (hit G))).noParam) = true
    simp only [neg_noParam consistency_shape.1, eventually_noParam hHitsN, Bool.and_self]
  · change max (max checkerConsistent.scope 0) (eventuallyAt (.and (hit F) (hit G))).scope = 0
    simp only [consistency_shape.2, eventually_scope hHitsS, Nat.max_self]
  intro M _ _
  change (¬ sat (provOps M gsC) (fun _ => 0) checkerConsistent) → _
  rw [sat_consistent, not_not]
  rintro ⟨w, hw⟩
  change ∃ n : M, ∀ k : M, n < k →
    sat (provOps M gsC) (cons k (cons n fun _ => 0)) (hit F) ∧
    sat (provOps M gsC) (cons k (cons n fun _ => 0)) (hit G)
  have hv := verifier_noParam false gsC
  have hvs := verifier_scope false gsC
  obtain ⟨nF, hTailF⟩ := eventualHit_of_contradiction hv hvs hAF hNF hF hw
  obtain ⟨nG, hTailG⟩ := eventualHit_of_contradiction hv hvs hAG hNG hG hw
  exact ⟨max nF nG, fun k hk =>
    ⟨(sat_hit hFn _ _).mpr (hTailF k ((le_max_left _ _).trans_lt hk)),
      (sat_hit hGn _ _).mpr (hTailG k ((le_max_right _ _).trans_lt hk))⟩⟩

/-- A proof of cofinal failure of simultaneous hits gives a proof of checker consistency. -/
theorem consistency_of_cofinal_miss {m : List Bytes} {F G : Formula}
    (hFn : F.noParam = true) (hGn : G.noParam = true) (hFs : F.scope ≤ 1) (hGs : G.scope ≤ 1)
    (hMiss : (dC m).Thm (cofinallyAt (.neg (.and (hit F) (hit G))))) : (dC m).Thm checkerConsistent := by
  apply proof_of_models consistency_shape.1 consistency_shape.2
  intro M _ _
  have hEventual := sat_of_proof (by
    simp [Formula.neg, Formula.noParam, eventuallyAt, Term.noParam, consistency_shape.1,
      hit_noParam F, hit_noParam G]) (simultaneous_hits (m := m) hFn hGn hFs hGs) (fun _ => (0 : M))
  have hCofinal := sat_of_proof (by
    simp [Formula.neg, Formula.noParam, cofinallyAt, Term.noParam, hit_noParam F, hit_noParam G])
    hMiss (fun _ => (0 : M))
  by_contra h
  obtain ⟨n, hn⟩ := hEventual h
  obtain ⟨k, hk, hMissK⟩ := hCofinal n
  exact hMissK (hn k hk)

/-- Any unary property excluded by simultaneous hits yields consistency if it holds cofinally. -/
theorem cofinal_property_consistency {m : List Bytes} {A F G : Formula}
    (hAn : A.noParam = true) (hAs : A.scope ≤ 1)
    (hFn : F.noParam = true) (hGn : G.noParam = true) (hFs : F.scope ≤ 1) (hGs : G.scope ≤ 1)
    (hExclude : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k : M, ∀ ρ,
      sat (provOps M gsC) (cons k ρ) A →
      ¬ (sat (provOps M gsC) (cons k ρ) (hit F) ∧ sat (provOps M gsC) (cons k ρ) (hit G))) :
    (dC m).Thm (.imp (cofinallyAt A) checkerConsistent) := by
  have hCofN : (cofinallyAt A).noParam = true := by
    simp [cofinallyAt, Formula.noParam, Term.noParam, hAn]
  have hCofS : (cofinallyAt A).scope = 0 := by
    simp only [cofinallyAt, Formula.scope, Term.scope]
    omega
  apply proof_of_models (F := .imp (cofinallyAt A) checkerConsistent)
    (by simp only [Formula.noParam, hCofN, consistency_shape.1, Bool.and_self])
    (by simp only [Formula.scope, hCofS, consistency_shape.2, max_self])
  intro M _ _
  change (∀ n : M, ∃ k : M, n < k ∧ sat (provOps M gsC) (cons k (cons n fun _ => 0)) A) → _
  intro hCof
  have hEventual := sat_of_proof (by
    simp [Formula.neg, Formula.noParam, eventuallyAt, Term.noParam, consistency_shape.1,
      hit_noParam F, hit_noParam G])
    (simultaneous_hits (m := m) hFn hGn hFs hGs) (fun _ => (0 : M))
  change sat (provOps M gsC) (fun _ => 0) checkerConsistent
  by_contra h
  obtain ⟨n, hn⟩ := hEventual h
  obtain ⟨k, hk, hA⟩ := hCof n
  exact hExclude M k _ hA (hn k hk)

private theorem closed_hit_check {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {gs : List Formula} {vf F : Formula} (hP : GraphProvider gs) (hC : ConcreteOps gs)
    (hV : VerifierIff M gs vf) (hF : F.noParam = true) (hs : F.scope = 0) (k : M) (ρ : ℕ → M)
    (h : sat (provOps M gs) (cons k ρ) (boxDiv vf F 1)) :
    ∃ w, (checkCP false (TrProg.gsCode gs)).eval ![(wordnum vf.encode : M), w, (wordnum F.encode : M)] = 1 := by
  obtain ⟨w, _, hw⟩ := (Verifier.sat_boxDiv_iff hP hC hV hF 1 k ρ).mp h
  rw [atM_closed hs k] at hw
  exact ⟨w, hw⟩

private theorem model_contradiction_miss {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {gs : List Formula} {vf : Formula} (hP : GraphProvider gs) (hC : ConcreteOps gs)
    (hV : VerifierIff M gs vf) (ρ : ℕ → M)
    (hNoWord : ¬ ∃ w : M, (checkCP false (TrProg.gsCode gs)).eval
      ![(wordnum vf.encode : M), w, (wordnum contradictionEnd.encode : M)] = 1) :
    sat (provOps M gs) ρ (tailForm 0 (.neg (boxDiv vf contradictionEnd 1))) := by
  intro k _ hHit
  exact hNoWord (closed_hit_check hP hC hV contradiction_noParam contradiction_scope k ρ hHit)

private theorem consistency_implies_miss {m : List Bytes} {vf : Formula}
    (hn : vf.noParam = true) (hs : vf.scope ≤ 2)
    (hV : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], VerifierIff M gsC vf) :
    (dC m).Thm (.imp (consistencyFormula vf) (tailForm 0 (.neg (boxDiv vf contradictionEnd 1)))) := by
  have hScope : (Formula.neg (boxDiv vf contradictionEnd 1)).scope ≤ 1 :=
    Nat.max_le.mpr ⟨Lob.boxDiv_scope hs _ _, Nat.zero_le 1⟩
  have hTailN := Lob.tailForm_noParam (neg_noParam (Lob.boxDiv_noParam hn contradictionEnd 1)) 0
  have hConsN := (consistencyFormula_shape hn hs).1
  have hConsS := (consistencyFormula_shape hn hs).2
  refine proof_of_models ?_ ?_ ?_
  · simp only [Formula.noParam, hConsN, hTailN, Bool.and_self]
  · simp only [Formula.scope, hConsS, Lob.tailForm_scope hScope 0, Nat.max_self]
  intro M _ _ hCons
  exact model_contradiction_miss graphProvider_gsC concreteOps_gsC (hV M) _
    ((sat_consistencyFormula (hV M) _).mp hCons)

private theorem contradiction_miss_of_consistency {m : List Bytes}
    (hCons : (dC m).Thm checkerConsistent) :
    (dC m).Thm (tailForm 0 (.neg (hit contradictionEnd))) :=
  (certLaws_dC m).mp (consistency_implies_miss (verifier_noParam false gsC)
    (verifier_scope false gsC) (fun M _ _ => Verifier.verifierIff graphProvider_gsC M)) hCons

/-- From a PA implication from cofinal truth to consistency and a proof of its antecedent,
derive an object-language proof with the literal contradiction end. -/
@[headline] theorem refute_cofinal_property {m : List Bytes} {A : Formula}
    (hImp : (dC m).Thm (.imp (cofinallyAt A) checkerConsistent))
    (hCof : (dC m).Thm (cofinallyAt A)) : (dC m).Thm contradictionEnd :=
  uniform_failure contradiction_noParam (contradiction_scope.le.trans (Nat.zero_le _)) 0
    (contradiction_miss_of_consistency ((certLaws_dC m).mp hImp hCof))

/-- Eventual truth of a unary formula gives cofinal truth inside PA. -/
@[headline] theorem eventually_implies_cofinally {m : List Bytes} {A : Formula}
    (hn : A.noParam = true) (hs : A.scope ≤ 1) :
    (dC m).Thm (.imp (eventuallyAt A) (cofinallyAt A)) := by
  refine proof_of_models ?_ ?_ ?_
  · simp [Formula.noParam, eventuallyAt, cofinallyAt, Term.noParam, hn]
  · simp only [Formula.scope, eventuallyAt, cofinallyAt, Term.scope]
    omega
  intro M _ _
  change (∃ N : M, ∀ k : M, N < k → sat (provOps M gsC) (cons k (cons N fun _ => 0)) A) →
    ∀ n : M, ∃ k : M, n < k ∧ sat (provOps M gsC) (cons k (cons n fun _ => 0)) A
  rintro ⟨N, hN⟩ n
  let k := max N n + 1
  refine ⟨k, (le_max_right N n).trans_lt (lt_add_one _), ?_⟩
  have ht := hN k ((le_max_left N n).trans_lt (lt_add_one _))
  exact (sat_congr (provOps M gsC) A _ _ (fun i hi => by
    obtain rfl : i = 0 := by omega
    rfl)).mp ht

/-- A fixed incompatibility proof combines two model certificates into a checked
contradiction. Their lengths can exceed the encounter budget. -/
theorem accepted_instances_contradict_consistency {m : List Bytes} {F G : Formula}
    (hFn : F.noParam = true) (hGn : G.noParam = true) (hFs : F.scope ≤ 1) (hGs : G.scope ≤ 1)
    (hImp : (dC m).Thm (.all (.imp F (.imp G contradictionEnd))))
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : M) (ρ : ℕ → M)
    (hCons : sat (provOps M gsC) ρ checkerConsistent)
    {w v : M}
    (hw : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (verifier false gsC).encode : M),
      w, atM F k] = 1)
    (hv : (checkCP false (TrProg.gsCode gsC)).eval ![(wordnum (verifier false gsC).encode : M),
      v, atM G k] = 1) : False := by
  let A := Formula.imp F (.imp G contradictionEnd)
  have hs : A.scope ≤ 1 := Nat.max_le.mpr ⟨hFs, Nat.max_le.mpr ⟨hGs, by rw [contradiction_scope]; omega⟩⟩
  have hn : A.noParam = true := by simp [A, Formula.noParam, hFn, hGn, contradiction_noParam]
  have hClosed : A.all.scope = 0 := Nat.sub_eq_zero_of_le hs
  obtain ⟨p, hp⟩ := (certLaws_dC m).base hClosed hn hImp
  rw [show (dC m).gs = gsC by rfl] at hp
  have hWord := Lob.decode_baseWord (vf := Verifier.verifier false gsC) hClosed hn hp
  have hCheck := CertProg.transformTwoM_accept (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC) hs hn hWord hw hv
  have hNo := (sat_consistencyFormula (Verifier.verifierIff graphProvider_gsC M) ρ).mp hCons
  rw [atM_closed contradiction_scope k] at hCheck
  exact hNo ⟨_, hCheck⟩

/-- A fixed incompatibility proof turns simultaneous hits into a contradiction certificate. -/
theorem simultaneous_hits_contradict_consistency {m : List Bytes} {F G : Formula}
    (hFn : F.noParam = true) (hGn : G.noParam = true) (hFs : F.scope ≤ 1) (hGs : G.scope ≤ 1)
    (hImp : (dC m).Thm (.all (.imp F (.imp G contradictionEnd))))
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : M) (ρ : ℕ → M)
    (hCons : sat (provOps M gsC) ρ checkerConsistent)
    (hF : sat (provOps M gsC) (cons k ρ) (hit F))
    (hG : sat (provOps M gsC) (cons k ρ) (hit G)) : False := by
  obtain ⟨w, _, hw⟩ := (sat_hit hFn k ρ).mp hF
  obtain ⟨v, _, hv⟩ := (sat_hit hGn k ρ).mp hG
  exact accepted_instances_contradict_consistency hFn hGn hFs hGs hImp k ρ hCons hw hv

/-- Lemma 3.3. Cofinal failure of simultaneous hits yields a proof of literal `0 = 1`. -/
@[headline] theorem cofinal_failure {m : List Bytes} {F G : Formula}
    (hFn : F.noParam = true) (hGn : G.noParam = true) (hFs : F.scope ≤ 1) (hGs : G.scope ≤ 1)
    (hMiss : (dC m).Thm (cofinallyAt (.neg (.and (hit F) (hit G))))) : (dC m).Thm contradictionEnd :=
  uniform_failure contradiction_noParam (contradiction_scope.le.trans (Nat.zero_le _)) 0
    (contradiction_miss_of_consistency (consistency_of_cofinal_miss hFn hGn hFs hGs hMiss))

/-- If a cooperation hit excludes defection in PA, a proof of uniform defection gives a
uniform miss of that search. The hypothesis is supplied by the scan and return determinism. -/
@[headline] theorem uniform_defection_failure {m : List Bytes} {F Defect : Formula}
    (hFn : F.noParam = true) (hFs : F.scope ≤ 1) (hDn : Defect.noParam = true)
    (N : ℕ) (hHit : (dC m).Thm (.all (.imp (hit F) (.neg Defect))))
    (hDefect : (dC m).Thm (tailForm N Defect)) : (dC m).Thm contradictionEnd := by
  apply uniform_failure hFn hFs N
  refine proof_of_models ?_ ?_ ?_
  · apply Lob.tailForm_noParam
    exact neg_noParam (hit_noParam F)
  · apply Lob.tailForm_scope
    exact Nat.max_le.mpr ⟨hit_scope F, by simp [Formula.scope]⟩
  intro M _ _
  have h₁ := sat_of_proof (by simp [Formula.noParam, Formula.neg, hit_noParam F, hDn]) hHit
    (fun _ => (0 : M))
  have h₂ := sat_of_proof (Lob.tailForm_noParam hDn N) hDefect (fun _ => (0 : M))
  exact fun k hk hw => h₁ k hw (h₂ k hk)

/-- Stage `n` of the search for a raw PA payload with the literal contradiction end. -/
def contradictionPayloadAt (n : ℕ) : Option Bytes :=
  (bytesUpTo n).find? (fun p => payload p contradictionEnd)

/-- The payload search terminates given any of the PA contradiction proofs above. -/
theorem contradictionPayloadAt_complete {m : List Bytes} (h : (dC m).Thm contradictionEnd) :
    ∃ n p, contradictionPayloadAt n = some p ∧ payload p contradictionEnd = true := by
  have ho : contradictionEnd.ordinary = true := by
    simp [contradictionEnd, Formula.ordinary, Term.ordinary_num]
  have hOrd : contradictionEnd.ordTerms = true := by
    simp [contradictionEnd, Formula.ordTerms, Term.ordinary_num]
  obtain ⟨σ, hσ⟩ := toSemiformula_lower_isSome hOrd contradiction_scope.le
  have hPA := paThm_of_some hσ fun M _ _ => by
    have hm := sat_of_proof contradiction_noParam h (fun _ => (0 : M))
    rwa [sat_ops_congr _ (provOps M gsC) _ _ hOrd]
  obtain ⟨p, hp⟩ := (payload_iff_paThm ho contradiction_scope).mpr hPA
  have hFound : ∃ q, contradictionPayloadAt p.length = some q :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨p, Lob.mem_bytesUpTo _ _ le_rfl, hp⟩)
  obtain ⟨q, hq⟩ := hFound
  exact ⟨p.length, q, hq, List.find?_some (p := fun r => payload r contradictionEnd) hq⟩

/-- A checked proof payload for the premise of a refutation makes the contradiction
payload search terminate. This applies to uniform misses and cofinal simultaneous misses. -/
@[headline] theorem contradictionPayloadAt_of_payload {m : List Bytes} {A : Formula} {p : Bytes}
    (hs : A.scope = 0) (hn : A.noParam = true) (hp : payload p (tr gsC A).lower = true)
    (refute : (dC m).Thm A → (dC m).Thm contradictionEnd) :
    ∃ n q, contradictionPayloadAt n = some q ∧ payload q contradictionEnd = true :=
  contradictionPayloadAt_complete
    (refute ((certLaws_dC m).erasure (Lob.decode_baseWord hs hn hp)))

end CDEBot.Install
