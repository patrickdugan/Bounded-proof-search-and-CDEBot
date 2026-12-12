import CDEBot.Install.Benchmarks
import CDEBot.Install.SearchFailure
import CDEBot.Install.SharedReturn
import CDEBot.Install.TraceReplay

/-! First-search behavior and checker-consistency equivalences for ordered menus. -/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Guest
  CDEBot.Guest.Canonical CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Both orientations return the same action at the budget in the free slot. -/
def agrees (R : Formula) (U W : Term) : Formula :=
  .ex (.and (R.many [U.shift 1 0, W.shift 1 0, .var 0])
    (R.many [W.shift 1 0, U.shift 1 0, .var 0]))

private theorem agreement_shape {R : Formula} (hRn : R.noParam = true) (hRs : R.scope ≤ 3)
    {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1) :
    (agrees R U W).noParam = true ∧ (agrees R U W).scope ≤ 1 := by
  have hu := Lob.Term.noParam_shift hU.1 1 0
  have hw := Lob.Term.noParam_shift hW.1 1 0
  have hsU : (U.shift 1 0).scope ≤ 2 := (Lob.Term.scope_shift_le U 1 0).trans (by omega)
  have hsW : (W.shift 1 0).scope ≤ 2 := (Lob.Term.scope_shift_le W 1 0).trans (by omega)
  have n₁ := Lob.Formula.noParam_many (args := [U.shift 1 0, W.shift 1 0, .var 0]) hRn
    (by simp [hu, hw, Term.noParam])
  have n₂ := Lob.Formula.noParam_many (args := [W.shift 1 0, U.shift 1 0, .var 0]) hRn
    (by simp [hu, hw, Term.noParam])
  have s₁ := Lob.Formula.scope_many_le (B := 2) (args := [U.shift 1 0, W.shift 1 0, .var 0])
    hRs (by simp [hsU, hsW, Term.scope])
  have s₂ := Lob.Formula.scope_many_le (B := 2) (args := [W.shift 1 0, U.shift 1 0, .var 0])
    hRs (by simp [hsU, hsW, Term.scope])
  simp only [agrees, Formula.noParam, Formula.scope, n₁, n₂, Bool.and_self, true_and]
  omega

private theorem agreement_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (R : Formula) (hs : R.scope ≤ 3) (ρ : ℕ → M) (U W : Term) :
    let o := provOps M gsC
    let u := tval o ρ U
    let w := tval o ρ W
    sat o ρ (agrees R U W) ↔
      ∃ a : M, sat o (envM [u, w, a]) R ∧ sat o (envM [w, u, a]) R := by
  simp only [agrees, sat]
  apply exists_congr
  intro a
  rw [sat_many_env _ _ _ _ hs, sat_many_env _ _ _ _ hs]
  simp only [List.map_cons, List.map_nil, tval_shift_one, tval, cons_zero]

private theorem returnTemplate_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (R : Formula) (hs : R.scope ≤ 3) (U W : Term) (a : ℕ) (ρ : ℕ → M) :
    let o := provOps M gsC
    sat o ρ (R.many [U, W, Term.num a]) ↔
      sat o (envM [tval o ρ U, tval o ρ W, (a : M)]) R := by
  dsimp only
  rw [sat_many_env _ _ _ _ hs]
  simp only [List.map_cons, List.map_nil, tval_num]

private theorem scope_one_model {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {F : Formula} (hs : F.scope ≤ 1) (k : M) (ρ : ℕ → M) :
    sat (provOps M gsC) (cons k ρ) F ↔
      sat (provOps M gsC) (cons k (fun _ => 0)) F :=
  sat_congr _ _ _ _ fun i hi => by
    obtain rfl : i = 0 := by omega
    rfl

private theorem returnTemplate_shape {R : Formula} (hRn : R.noParam = true) (hRs : R.scope ≤ 3)
    {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1)
    (a : ℕ) :
    (R.many [U, W, Term.num a]).noParam = true ∧ (R.many [U, W, Term.num a]).scope ≤ 1 :=
  ⟨Lob.Formula.noParam_many hRn (by simp [hU.1, hW.1]),
    Lob.Formula.scope_many_le hRs (by simp [hU.2, hW.2, Term.scope_num])⟩

private theorem jointTemplate_shape {R : Formula} (hRn : R.noParam = true) (hRs : R.scope ≤ 3)
    {U W : Term} (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1)
    (a : ℕ) :
    (jointTemplate R U W a).noParam = true ∧ (jointTemplate R U W a).scope ≤ 1 := by
  have h₁ := returnTemplate_shape hRn hRs hU hW a
  have h₂ := returnTemplate_shape hRn hRs hW hU a
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h₁.1, h₂.1⟩, Nat.max_le.mpr ⟨h₁.2, h₂.2⟩⟩

private theorem unary_iff_pa {m : List Bytes} {X H : Formula}
    (hX : X.noParam = true ∧ X.scope ≤ 1) (hH : H.noParam = true ∧ H.scope ≤ 1)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k : M,
      sat (provOps M gsC) (cons k (fun _ => 0)) X ↔
      sat (provOps M gsC) (cons k (fun _ => 0)) H) :
    (dC m).Thm (.all (iff X H)) := by
  apply (thm_iff rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC ?_ ?_ ?_
  · simp [iff, Formula.noParam, hX.1, hH.1]
  · simp only [iff, Formula.scope]
    omega
  intro M _ _
  change ∀ k : M,
    (sat (provOps M gsC) (cons k (fun _ => 0)) X →
      sat (provOps M gsC) (cons k (fun _ => 0)) H) ∧
    (sat (provOps M gsC) (cons k (fun _ => 0)) H →
      sat (provOps M gsC) (cons k (fun _ => 0)) X)
  exact fun k => ⟨(h M k).mp, (h M k).mpr⟩

/-- A universal statement implies its eventual form in PA. -/
theorem all_implies_eventually {m : List Bytes} {A : Formula}
    (hn : A.noParam = true) (hs : A.scope ≤ 1) :
    (dC m).Thm (.imp (.all A) (eventuallyAt A)) := by
  apply (thm_iff rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC ?_ ?_ ?_
  · simp [Formula.noParam, eventuallyAt, Term.noParam, hn]
  · simp only [Formula.scope, eventuallyAt, Term.scope]
    omega
  intro M _ _
  change (∀ k : M, sat (provOps M gsC) (cons k (fun _ => 0)) A) →
    ∃ N : M, ∀ k : M, N < k → sat (provOps M gsC) (cons k (cons N (fun _ => 0))) A
  intro h
  exact ⟨0, fun k _ => (scope_one_model hs k _).mpr (h k)⟩

private theorem return_iff_joint_hit_pa {m : List Bytes} {R : Formula} {U W : Term}
    (hRn : R.noParam = true) (hRs : R.scope ≤ 3)
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1) (a : ℕ)
    (hRun : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k : M,
      sat (provOps M gsC) (cons k (fun _ => 0)) (R.many [U, W, Term.num a]) ↔
        ∃ w, TrialC.wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gsC)).eval
          ![(wordnum (dC m).vf.encode : M), w, CertProg.atM (jointTemplate R U W a) k] = 1) :
    (dC m).Thm (.all (iff (R.many [U, W, Term.num a]) (hit (jointTemplate R U W a)))) := by
  let F := jointTemplate R U W a
  have hF := jointTemplate_shape hRn hRs hU hW a
  refine unary_iff_pa (H := hit F) (returnTemplate_shape hRn hRs hU hW a)
    ⟨Lob.boxDiv_noParam (Verifier.verifier_noParam false gsC) F 1,
      Lob.boxDiv_scope (Verifier.verifier_scope false gsC) F 1⟩ ?_
  intro M _ _ k
  exact (hRun M k).trans (sat_hit hF.1 k _).symm

/-- The object-language PA equivalence between the first return and the first joint
hit for two ladder orders. -/
@[headline] theorem ladder_first_search_pa {m l r : List Bytes} {a : Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m)
    (ha : l.head? = some a) :
    let d := dC m
    let U := ladderName l
    let W := ladderName r
    let u := Installed.aid a
    d.Thm (.all (iff (d.ret.many [U, W, Term.num u]) (hit (jointTemplate d.ret U W u)))) :=
  return_iff_joint_hit_pa (m := m) (retFormula_noParam .closed (dC m).vf gsC m)
    (retFormula_scope .closed (dC m).vf gsC m) (ladderName_shape l) (ladderName_shape r) _
    (fun _ _ _ k => ladder_first_search_model hm hm2 hl hr ha k)

/-- The first-search table in PA for the shared selector and ordinary return predicate. -/
@[headline] theorem ladder_first_search_shared_pa {m l r : List Bytes} {a : Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m)
    (ha : l.head? = some a) :
    let d := dShared m
    let U := ladderName l
    let W := ladderName r
    let u := Installed.aid a
    d.Thm (.all (iff (d.ret.many [U, W, Term.num u]) (hit (jointTemplate d.ret U W u)))) :=
  return_iff_joint_hit_pa (m := m) (SelectorReturn.retFormula_noParam gsC m)
    (SelectorReturn.retFormula_scope gsC m) (ladderName_shape l) (ladderName_shape r) _
    (fun _ _ _ k => ladder_first_search_shared_model hm hm2 hl hr ha k)

/-- The object-language PA equivalence for a ladder facing any fixed printed benchmark
with a common budget in its tests. -/
@[headline] theorem benchmark_first_search_pa {m : List Bytes} {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)) :
    let d := dC m
    let U := ladderName m
    let W := opponentName p (act m i) T
    let u := Installed.aid (act m (Lob.firstEligibleIndex m (act m i) T))
    d.Thm (.all (iff (d.ret.many [U, W, Term.num u]) (hit (jointTemplate d.ret U W u)))) :=
  return_iff_joint_hit_pa (m := m) (retFormula_noParam .closed (dC m).vf gsC m)
    (retFormula_scope .closed (dC m).vf gsC m) (ladderName_shape m) (opponentName_shape p (act m i) T) _
    (fun _ _ _ k => benchmark_first_search_model hm hi hil h k)

/-- The first-search table against a fixed printed benchmark in the shared installation. -/
@[headline] theorem benchmark_first_search_shared_pa {m : List Bytes} {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)) :
    let d := dShared m
    let U := ladderName m
    let W := opponentName p (act m i) T
    let u := Installed.aid (act m (Lob.firstEligibleIndex m (act m i) T))
    d.Thm (.all (iff (d.ret.many [U, W, Term.num u]) (hit (jointTemplate d.ret U W u)))) :=
  return_iff_joint_hit_pa (m := m) (SelectorReturn.retFormula_noParam gsC m)
    (SelectorReturn.retFormula_scope gsC m) (ladderName_shape m) (opponentName_shape p (act m i) T) _
    (fun _ _ _ k => benchmark_first_search_shared_model hm hi hil h k)

/-- The benchmark's root-hit implication as a theorem of PA. -/
@[headline] theorem benchmark_root_search_pa {m : List Bytes} {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (hm : Installed.menugood m = true)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)) :
    let d := dShared m
    let U := ladderName m
    let W := opponentName p (act m i) T
    let u := Installed.aid (act m i)
    d.Thm (.all (.imp (hit (d.ret.many [U, W, Term.num u])) (d.ret.many [W, U, Term.num u]))) := by
  let d := dShared m
  let U := ladderName m
  let W := opponentName p (act m i) T
  let u := Installed.aid (act m i)
  let F := d.ret.many [U, W, Term.num u]
  let X := d.ret.many [W, U, Term.num u]
  have hRn := SelectorReturn.retFormula_noParam gsC m
  have hRs := SelectorReturn.retFormula_scope gsC m
  have hU := ladderName_shape m
  have hW := opponentName_shape p (act m i) T
  have hF := returnTemplate_shape hRn hRs hU hW u
  have hX : X.noParam = true ∧ X.scope ≤ 1 := returnTemplate_shape hRn hRs hW hU u
  have hN : (hit F).noParam = true := Lob.boxDiv_noParam (Verifier.verifier_noParam false gsC) F 1
  have hS : (hit F).scope ≤ 1 := Lob.boxDiv_scope (Verifier.verifier_scope false gsC) F 1
  change d.Thm (.all (.imp (hit F) X))
  apply (thm_iff rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC
    (by simp only [Formula.noParam, hN, hX.1, Bool.and_self])
    (by simp only [Formula.scope]; omega) ?_
  intro M _ _
  change ∀ k : M, sat (provOps M gsC) (cons k (fun _ => 0)) (hit F) →
    sat (provOps M gsC) (cons k (fun _ => 0)) X
  intro k hk
  obtain ⟨w, hLen, hCheck⟩ := (sat_hit hF.1 k _).mp hk
  exact benchmark_root_return_shared_model hm h k w hLen hCheck

/-- The benchmark's root return is equivalent in PA to its individual hit when
its fallback tree has no root-action leaf. -/
@[headline] theorem benchmark_root_search_of_no_leaf_pa {m : List Bytes} {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes}
    (hm : Installed.menugood m = true) (hne : act m i ∉ T.leaves)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)) :
    let d := dShared m
    let U := ladderName m
    let W := opponentName p (act m i) T
    let u := Installed.aid (act m i)
    d.Thm (.all (iff (d.ret.many [W, U, Term.num u]) (hit (d.ret.many [U, W, Term.num u])))) := by
  let d := dShared m
  let a := act m i
  let U := ladderName m
  let W := opponentName p a T
  let u := Installed.aid a
  let F := d.ret.many [U, W, Term.num u]
  let X := d.ret.many [W, U, Term.num u]
  have hRn := SelectorReturn.retFormula_noParam gsC m
  have hRs := SelectorReturn.retFormula_scope gsC m
  have hU := ladderName_shape m
  have hW := opponentName_shape p a T
  have hF : F.noParam = true ∧ F.scope ≤ 1 := returnTemplate_shape hRn hRs hU hW u
  have hX : X.noParam = true ∧ X.scope ≤ 1 := returnTemplate_shape hRn hRs hW hU u
  refine unary_iff_pa (m := m) (X := X) (H := hit F) hX
    ⟨Lob.boxDiv_noParam (Verifier.verifier_noParam false gsC) F 1,
      Lob.boxDiv_scope (Verifier.verifier_scope false gsC) F 1⟩ ?_
  intro M _ _ k
  have hHit := sat_hit (F := F) hF.1 k (fun _ => 0)
  constructor
  · intro hr
    exact hHit.mpr (benchmark_root_check_shared_model hm h hne k hr)
  · intro hcheck
    obtain ⟨w, hLen, hWord⟩ := hHit.mp hcheck
    exact benchmark_root_return_shared_model hm h k w hLen hWord

/-- The benchmark's root return is equivalent in PA to its individual hit when
its fallback is a distinct leaf. -/
@[headline] theorem benchmark_root_search_iff_pa {m : List Bytes} {p b : Bytes} {i : ℕ}
    (hm : Installed.menugood m = true) (hne : act m i ≠ b)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) (.leaf b))) :
    let d := dShared m
    let U := ladderName m
    let W := opponentName p (act m i) (.leaf b)
    let u := Installed.aid (act m i)
    d.Thm (.all (iff (d.ret.many [W, U, Term.num u]) (hit (d.ret.many [U, W, Term.num u])))) :=
  benchmark_root_search_of_no_leaf_pa hm (by simpa [Tree.leaves] using hne) h

/-- Simultaneous first hits for different actions exclude agreement by PA determinism. -/
private theorem firstHit_consistency {m : List Bytes} {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1)
    {F G : Formula} (hF : F.noParam = true ∧ F.scope ≤ 1)
    (hG : G.noParam = true ∧ G.scope ≤ 1) {a b : ℕ} (hab : a ≠ b)
    (R : Formula) (hRn : R.noParam = true) (hRs : R.scope ≤ 3)
    (hFunctional : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ u w c e : M,
      sat (provOps M gsC) (envM [u, w, c]) R → sat (provOps M gsC) (envM [u, w, e]) R → c = e)
    (hLeft : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k : M, ∀ ρ,
      sat (provOps M gsC) (cons k ρ) (hit F) →
      sat (provOps M gsC) (cons k ρ) (R.many [U, W, Term.num a]))
    (hRight : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k : M, ∀ ρ,
      sat (provOps M gsC) (cons k ρ) (hit G) →
      sat (provOps M gsC) (cons k ρ) (R.many [W, U, Term.num b])) :
    (dC m).Thm (.imp (cofinallyAt (agrees R U W)) checkerConsistent) := by
  have hA := agreement_shape hRn hRs hU hW
  refine cofinal_property_consistency hA.1 hA.2 hF.1 hG.1 hF.2 hG.2 ?_
  intro M _ _ k ρ hAgree ⟨hL, hR⟩
  obtain ⟨c, hX, hY⟩ := (agreement_model R hRs (cons k ρ) U W).mp hAgree
  have hX' := (returnTemplate_model R hRs U W a _).mp (hLeft M k ρ hL)
  have hY' := (returnTemplate_model R hRs W U b _).mp (hRight M k ρ hR)
  let u := tval (provOps M gsC) (cons k ρ) U
  let w := tval (provOps M gsC) (cons k ρ) W
  have hC : c = (a : M) := hFunctional M u w c (a : M) hX hX'
  have hD : c = (b : M) := hFunctional M w u c (b : M) hY hY'
  exact hab (Nat.cast_inj.mp (hC.symm.trans hD))

/-- Proposition 3.5 for two ladder orders with different first actions. -/
@[headline] theorem ladder_cofinal_agreement {m l r : List Bytes} {a b : Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length)
    (hl : l.Perm m) (hr : r.Perm m) (ha : l.head? = some a) (hb : r.head? = some b) (hne : a ≠ b) :
    (dShared m).Thm (.imp (cofinallyAt (agrees (dShared m).ret (ladderName l) (ladderName r)))
      checkerConsistent) := by
  let d := dShared m
  let U := ladderName l
  let W := ladderName r
  let x := Installed.aid a
  let y := Installed.aid b
  let F := jointTemplate d.ret U W x
  let G := jointTemplate d.ret W U y
  have hU := ladderName_shape l
  have hW := ladderName_shape r
  have hRn := SelectorReturn.retFormula_noParam gsC m
  have hRs := SelectorReturn.retFormula_scope gsC m
  have hF := jointTemplate_shape hRn hRs hU hW x
  have hG := jointTemplate_shape hRn hRs hW hU y
  have hXY : x ≠ y := fun h => hne (Installed.aid_injOn hm
    (hl.mem_iff.mp (List.mem_of_mem_head? ha)) (hr.mem_iff.mp (List.mem_of_mem_head? hb)) h)
  refine firstHit_consistency (m := m) (F := F) (G := G) hU hW hF hG hXY d.ret hRn hRs ?_ ?_ ?_
  · intro M _ _ u w c e hX hY
    exact SelectorReturn.ret_functional_model_of graphProvider_gsC m
      (ρ := envM [u, w, c]) (σ := envM [u, w, e]) rfl rfl hX hY
  · intro M _ _ k ρ h
    apply (scope_one_model (returnTemplate_shape hRn hRs hU hW x).2 k ρ).mpr
    exact (ladder_first_search_shared_model hm hm2 hl hr ha k).mpr ((sat_hit hF.1 k ρ).mp h)
  · intro M _ _ k ρ h
    apply (scope_one_model (returnTemplate_shape hRn hRs hW hU y).2 k ρ).mpr
    exact (ladder_first_search_shared_model hm hm2 hr hl hb k).mpr ((sat_hit hG.1 k ρ).mp h)

/-- Proposition 3.5 for a printed benchmark whose root differs from the ladder's first
eligible action. The benchmark's hit is the individual target about its partner. -/
@[headline] theorem benchmark_cofinal_agreement {m : List Bytes} {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T))
    (hne : act m (Lob.firstEligibleIndex m (act m i) T) ≠ act m i) :
    (dShared m).Thm (.imp (cofinallyAt
      (agrees (dShared m).ret (ladderName m) (opponentName p (act m i) T))) checkerConsistent) := by
  let d := dShared m
  let a := act m i
  let b := act m (Lob.firstEligibleIndex m a T)
  let U := ladderName m
  let W := opponentName p a T
  let x := Installed.aid b
  let y := Installed.aid a
  let F := jointTemplate d.ret U W x
  let G := d.ret.many [U, W, Term.num y]
  have hU := ladderName_shape m
  have hW := opponentName_shape p a T
  have hRn := SelectorReturn.retFormula_noParam gsC m
  have hRs := SelectorReturn.retFormula_scope gsC m
  have hF := jointTemplate_shape hRn hRs hU hW x
  have hG := returnTemplate_shape hRn hRs hU hW y
  have ha : a ∈ m := Abstract.act_mem hi hil.le
  have hb : b ∈ m := Abstract.act_mem (Nat.le_add_left _ _)
    ((Lob.firstEligibleIndex_le hi (T := T) hil).trans hil.le)
  have hXY : x ≠ y := fun he => hne (Installed.aid_injOn hm hb ha he)
  refine firstHit_consistency (m := m) (F := F) (G := G) hU hW hF hG hXY d.ret hRn hRs ?_ ?_ ?_
  · intro M _ _ u w c e hX hY
    exact SelectorReturn.ret_functional_model_of graphProvider_gsC m
      (ρ := envM [u, w, c]) (σ := envM [u, w, e]) rfl rfl hX hY
  · intro M _ _ k ρ hw
    apply (scope_one_model (returnTemplate_shape hRn hRs hU hW x).2 k ρ).mpr
    exact (benchmark_first_search_shared_model hm hi hil h k).mpr ((sat_hit hF.1 k ρ).mp hw)
  · intro M _ _ k ρ hw
    apply (scope_one_model (returnTemplate_shape hRn hRs hW hU y).2 k ρ).mpr
    obtain ⟨w, hLen, hCheck⟩ := (sat_hit hG.1 k ρ).mp hw
    exact benchmark_root_return_shared_model hm h k w hLen hCheck

private theorem sat_unary_iff_pa {m : List Bytes} {A B : Formula}
    (ha : A.noParam = true) (hb : B.noParam = true) (h : (dC m).Thm (.all (iff A B)))
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : M) :
    sat (provOps M gsC) (cons k (fun _ => 0)) A ↔
      sat (provOps M gsC) (cons k (fun _ => 0)) B := by
  have hn : (Formula.all (iff A B)).noParam = true := by simp [iff, Formula.noParam, ha, hb]
  have hSat := (sat_tr (realizes graphProvider_gsC) _ hn (fun _ => (0 : M))).mp
    (sat_of_paThm ((thm_iff rfl).mp h) M _ _)
  exact ⟨(hSat k).1, (hSat k).2⟩

/-- For a one-test benchmark with a distinct fallback, its root return paired
with the ladder's first eligible return is equivalent to the two first hits. -/
theorem benchmark_pair_hits {m : List Bytes} {p b : Bytes} {i : ℕ}
    (hm : Installed.menugood m = true) (hi : 1 ≤ i) (hil : i < m.length)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) (.leaf b))) (hne : act m i ≠ b) :
    let d := dShared m
    let U := ladderName m
    let W := opponentName p (act m i) (.leaf b)
    let a := Installed.aid (act m (Lob.firstEligibleIndex m (act m i) (.leaf b)))
    let c := Installed.aid (act m i)
    let X := d.ret.many [U, W, Term.num a]
    let Y := d.ret.many [W, U, Term.num c]
    let F := jointTemplate d.ret U W a
    let G := d.ret.many [U, W, Term.num c]
    d.Thm (.all (iff (.and X Y) (.and (hit F) (hit G)))) := by
  let d := dShared m
  let T : Tree Bytes Bytes := .leaf b
  let U := ladderName m
  let W := opponentName p (act m i) T
  let a := Installed.aid (act m (Lob.firstEligibleIndex m (act m i) T))
  let c := Installed.aid (act m i)
  let X := d.ret.many [U, W, Term.num a]
  let Y := d.ret.many [W, U, Term.num c]
  let F := jointTemplate d.ret U W a
  let G := d.ret.many [U, W, Term.num c]
  have hn := SelectorReturn.retFormula_noParam gsC m
  have hs := SelectorReturn.retFormula_scope gsC m
  have hu := ladderName_shape m
  have hw := opponentName_shape p (act m i) T
  have hX : X.noParam = true ∧ X.scope ≤ 1 := returnTemplate_shape hn hs hu hw a
  have hY : Y.noParam = true ∧ Y.scope ≤ 1 := returnTemplate_shape hn hs hw hu c
  have hitN (A : Formula) : (hit A).noParam = true :=
    Lob.boxDiv_noParam (Verifier.verifier_noParam false gsC) A 1
  have hitS (A : Formula) : (hit A).scope ≤ 1 :=
    Lob.boxDiv_scope (Verifier.verifier_scope false gsC) A 1
  refine unary_iff_pa (m := m) (X := .and X Y) (H := .and (hit F) (hit G))
    ⟨Bool.and_eq_true_iff.mpr ⟨hX.1, hY.1⟩, Nat.max_le.mpr ⟨hX.2, hY.2⟩⟩
    ⟨Bool.and_eq_true_iff.mpr ⟨hitN F, hitN G⟩, Nat.max_le.mpr ⟨hitS F, hitS G⟩⟩ ?_
  intro M _ _ k
  have hLeft : d.Thm (.all (iff X (hit F))) := benchmark_first_search_shared_pa hm hi hil h
  have hRight : d.Thm (.all (iff Y (hit G))) := benchmark_root_search_iff_pa hm hne h
  exact and_congr (sat_unary_iff_pa (m := m) hX.1 (hitN F) hLeft k)
    (sat_unary_iff_pa (m := m) hY.1 (hitN G) hRight k)

/-- A paired outcome equivalent to incompatible first hits has the four
consistency implications in PA. -/
theorem paired_exclusion_consistency {m : List Bytes} {Bad F G : Formula}
    (hBad : Bad.noParam = true ∧ Bad.scope ≤ 1)
    (hF : F.noParam = true ∧ F.scope ≤ 1) (hG : G.noParam = true ∧ G.scope ≤ 1)
    (hPair : (dC m).Thm (.all (iff Bad (.and (hit F) (hit G)))))
    (hConflict : (dC m).Thm (.all (.imp F (.imp G contradictionEnd)))) :
    let d := dC m
    d.Thm (.imp checkerConsistent (.all Bad.neg)) ∧
      d.Thm (.imp (.all Bad.neg) (eventuallyAt Bad.neg)) ∧
      d.Thm (.imp (eventuallyAt Bad.neg) (cofinallyAt Bad.neg)) ∧
      d.Thm (.imp (cofinallyAt Bad.neg) checkerConsistent) := by
  have hn : Bad.neg.noParam = true := by simp [Formula.neg, Formula.noParam, hBad.1]
  have hs : Bad.neg.scope ≤ 1 := Nat.max_le.mpr ⟨hBad.2, by simp [Formula.scope]⟩
  have hHits : (Formula.and (hit F) (hit G)).noParam = true :=
    Bool.and_eq_true_iff.mpr ⟨Lob.boxDiv_noParam (Verifier.verifier_noParam false gsC) F 1,
      Lob.boxDiv_noParam (Verifier.verifier_noParam false gsC) G 1⟩
  refine ⟨?_, all_implies_eventually hn hs, eventually_implies_cofinally hn hs, ?_⟩
  · apply (thm_iff rfl).mpr
    refine paThm_tr_of_sat graphProvider_gsC ?_ ?_ ?_
    · simp only [Formula.noParam, hn, consistency_shape.1, Bool.and_self]
    · simp only [Formula.scope, consistency_shape.2, Nat.sub_eq_zero_of_le hs, max_self]
    intro M _ _ hCons k hB
    obtain ⟨hLeft, hRight⟩ := (sat_unary_iff_pa hBad.1 hHits hPair k).mp hB
    exact simultaneous_hits_contradict_consistency hF.1 hG.1 hF.2 hG.2 hConflict k _
      hCons hLeft hRight
  · refine cofinal_property_consistency (F := F) (G := G) hn hs hF.1 hG.1 hF.2 hG.2 ?_
    intro M _ _ k ρ hNot ⟨hLeft, hRight⟩
    have hs' : (Formula.and (hit F) (hit G)).scope ≤ 1 :=
      Nat.max_le.mpr ⟨Lob.boxDiv_scope (Verifier.verifier_scope false gsC) F 1,
        Lob.boxDiv_scope (Verifier.verifier_scope false gsC) G 1⟩
    have hw : sat (provOps M gsC) (cons k ρ) (.and (hit F) (hit G)) := ⟨hLeft, hRight⟩
    exact hNot ((scope_one_model hBad.2 k ρ).mpr
      ((sat_unary_iff_pa hBad.1 hHits hPair k).mpr ((scope_one_model hs' k ρ).mp hw)))

private theorem incompatible_return_targets {m : List Bytes} {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1)
    (R : Formula) (hn : R.noParam = true) (hs : R.scope ≤ 3)
    (hFunctional : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ u w c e : M,
      sat (provOps M gsC) (envM [u, w, c]) R → sat (provOps M gsC) (envM [u, w, e]) R → c = e)
    {a b : ℕ} (hne : a ≠ b) (reversed : Bool := false) :
    let F := jointTemplate R U W a
    let G := R.many [if reversed then W else U, if reversed then U else W, Term.num b]
    (dC m).Thm (.all (.imp F (.imp G contradictionEnd))) := by
  let d := dC m
  let U' := if reversed then W else U
  let W' := if reversed then U else W
  let F := jointTemplate R U W a
  let G := R.many [U', W', Term.num b]
  change d.Thm (.all (.imp F (.imp G contradictionEnd)))
  have hU' : U'.noParam = true ∧ U'.scope ≤ 1 := by cases reversed <;> assumption
  have hW' : W'.noParam = true ∧ W'.scope ≤ 1 := by cases reversed <;> assumption
  have hF : F.noParam = true ∧ F.scope ≤ 1 := jointTemplate_shape hn hs hU hW a
  have hG : G.noParam = true ∧ G.scope ≤ 1 := returnTemplate_shape hn hs hU' hW' b
  apply (thm_iff rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC ?_ ?_ ?_
  · simp [Formula.noParam, hF.1, hG.1, contradictionEnd, Term.noParam]
  · simp only [Formula.scope, contradictionEnd, Term.scope_num]
    omega
  intro M _ _ k hF' hG'
  let o := provOps M gsC
  let ρ := cons k (fun _ => 0)
  have hX : sat o ρ (R.many [U', W', Term.num a]) := by
    cases reversed
    · exact hF'.1
    · exact hF'.2
  have ha := (returnTemplate_model R hs U' W' a ρ).mp hX
  have hb := (returnTemplate_model R hs U' W' b ρ).mp hG'
  let u := tval o ρ U'
  let w := tval o ρ W'
  have he := hFunctional M u w (a : M) (b : M) ha hb
  exact (hne (Nat.cast_inj.mp he)).elim

/-- Proposition 3.7, including the exact pair of hits used for the forward
consistency implication. The last four conjuncts give a cycle of PA implications. -/
@[headline] theorem cupod_consistency_equivalences :
    let d := dShared cdeMenu
    let U := ladderName cdeMenu
    let W := opponentName b!"CU" b!"D" (.leaf b!"C")
    let a := Installed.aid b!"C"
    let b := Installed.aid b!"D"
    let Bad := Formula.and (d.ret.many [U, W, Term.num a]) (d.ret.many [W, U, Term.num b])
    let F := jointTemplate d.ret U W a
    let G := d.ret.many [U, W, Term.num b]
    d.Thm (.all (iff Bad (.and (hit F) (hit G)))) ∧
      d.Thm (.imp checkerConsistent (.all Bad.neg)) ∧
      d.Thm (.imp (.all Bad.neg) (eventuallyAt Bad.neg)) ∧
      d.Thm (.imp (eventuallyAt Bad.neg) (cofinallyAt Bad.neg)) ∧
      d.Thm (.imp (cofinallyAt Bad.neg) checkerConsistent) := by
  let d := dShared cdeMenu
  let T : Tree Bytes Bytes := .leaf b!"C"
  let U := ladderName cdeMenu
  let W := opponentName b!"CU" (act cdeMenu 2) T
  let a := Installed.aid (act cdeMenu (Lob.firstEligibleIndex cdeMenu (act cdeMenu 2) T))
  let b := Installed.aid (act cdeMenu 2)
  let X := d.ret.many [U, W, Term.num a]
  let Y := d.ret.many [W, U, Term.num b]
  let Bad := Formula.and X Y
  let F := jointTemplate d.ret U W a
  let G := d.ret.many [U, W, Term.num b]
  have hm : Installed.menugood cdeMenu = true := by decide
  have hp : Printed b!"CU" cdeMenu (.node 0 (act cdeMenu 2) (.leaf (act cdeMenu 2)) T) :=
    printed_single_fallback 0 hm (by decide) (by decide) (by decide)
  have hPair : d.Thm (.all (iff Bad (.and (hit F) (hit G)))) :=
    benchmark_pair_hits hm (by decide : 1 ≤ 2) (by decide : 2 < cdeMenu.length) hp (by decide)
  have hn := SelectorReturn.retFormula_noParam gsC cdeMenu
  have hs := SelectorReturn.retFormula_scope gsC cdeMenu
  have hU := ladderName_shape cdeMenu
  have hW : W.noParam = true ∧ W.scope ≤ 1 := opponentName_shape b!"CU" (act cdeMenu 2) T
  have hX : X.noParam = true ∧ X.scope ≤ 1 := returnTemplate_shape hn hs hU hW a
  have hY : Y.noParam = true ∧ Y.scope ≤ 1 := returnTemplate_shape hn hs hW hU b
  have hBad : Bad.noParam = true ∧ Bad.scope ≤ 1 :=
    ⟨Bool.and_eq_true_iff.mpr ⟨hX.1, hY.1⟩, Nat.max_le.mpr ⟨hX.2, hY.2⟩⟩
  have hF : F.noParam = true ∧ F.scope ≤ 1 := jointTemplate_shape hn hs hU hW a
  have hG : G.noParam = true ∧ G.scope ≤ 1 := returnTemplate_shape hn hs hU hW b
  have hConflict : d.Thm (.all (.imp F (.imp G contradictionEnd))) :=
    incompatible_return_targets (m := cdeMenu) hU hW d.ret hn hs
      (fun M _ _ u w c e hc he => SelectorReturn.ret_functional_model_of graphProvider_gsC cdeMenu
        (ρ := envM [u, w, c]) (σ := envM [u, w, e]) rfl rfl hc he)
      (show a ≠ b by decide)
  exact ⟨hPair, paired_exclusion_consistency (m := cdeMenu) hBad hF hG hPair hConflict⟩

/-- Cofinal exclusion of the literal CUPOD outcome (C,D) implies checker consistency. -/
@[headline] theorem cupod_cofinal_exclusion :
    let d := dShared cdeMenu
    let U := ladderName cdeMenu
    let W := opponentName b!"CU" b!"D" (.leaf b!"C")
    let Bad := Formula.and (d.ret.many [U, W, Term.num (Installed.aid b!"C")])
      (d.ret.many [W, U, Term.num (Installed.aid b!"D")])
    d.Thm (.imp (cofinallyAt Bad.neg) checkerConsistent) :=
  cupod_consistency_equivalences.2.2.2.2

/-- The instances of uniform trace certification needed for one orientation of a ladder pair. -/
def LadderReplay (m l r : List Bytes) : Prop :=
  ∀ a ∈ m,
    let Z := (dShared m).ret.many [ladderName l, ladderName r, Term.num (Installed.aid a)]
    (dShared m).Thm (.all (.imp Z (certifiedAt Z)))

private theorem checked_word_of_replay {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {m : List Bytes} {G : Formula} (hG : G.noParam = true)
    (hProof : (dShared m).Thm (.all (.imp G (certifiedAt G)))) (k : M)
    (hReturn : sat (provOps M gsC) (cons k (fun _ => 0)) G) :
    ∃ w, (CertProg.checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dShared m).vf.encode : M), w, CertProg.atM G k] = 1 := by
  let R := Formula.all (.imp G (certifiedAt G))
  have hShape : R.noParam = true := by
    simp only [R, Formula.noParam, hG, (certifiedAt_shape G).1, Bool.and_self]
  have hM : sat (provOps M gsC) (fun _ => 0) R :=
    (sat_tr (realizes graphProvider_gsC) R hShape (fun _ => (0 : M))).mp
      (sat_of_paThm ((thm_iff (d := dShared m) rfl).mp hProof) M _ _)
  exact (sat_certifiedAt (F := G) hG k (fun _ => 0)).mp (hM k hReturn)

private theorem ladder_disagreement_contradiction {M : Type} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {m l r : List Bytes} (hm : Installed.menugood m = true)
    (hReplay : LadderReplay m r l) {a b : Bytes} (ha : a ∈ m) (hb : b ∈ m) (hne : a ≠ b) (k : M)
    (hCons : sat (provOps M gsC) (fun _ => 0) checkerConsistent)
    (hHit : ∃ w, (CertProg.checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dShared m).vf.encode : M), w,
        CertProg.atM (jointTemplate (dShared m).ret (ladderName l) (ladderName r) (Installed.aid a)) k] = 1)
    (hReturn : sat (provOps M gsC) (cons k (fun _ => 0))
      ((dShared m).ret.many [ladderName r, ladderName l, Term.num (Installed.aid b)])) : False := by
  let d := dShared m
  let U := ladderName l
  let W := ladderName r
  let u := Installed.aid a
  let w := Installed.aid b
  let F := jointTemplate d.ret U W u
  let G := d.ret.many [W, U, Term.num w]
  have hn := SelectorReturn.retFormula_noParam gsC m
  have hs := SelectorReturn.retFormula_scope gsC m
  have hU := ladderName_shape l
  have hW := ladderName_shape r
  have hF : F.noParam = true ∧ F.scope ≤ 1 := jointTemplate_shape hn hs hU hW u
  have hG : G.noParam = true ∧ G.scope ≤ 1 := returnTemplate_shape hn hs hW hU w
  obtain ⟨v, hv⟩ := checked_word_of_replay (G := G) hG.1 (hReplay b hb) k hReturn
  obtain ⟨p, hp⟩ := hHit
  have hIds : u ≠ w := fun he => hne (Installed.aid_injOn hm ha hb he)
  have hConflict : d.Thm (.all (.imp F (.imp G contradictionEnd))) :=
    incompatible_return_targets (m := m) hU hW d.ret hn hs
      (fun M _ _ u w c e hc he => SelectorReturn.ret_functional_model_of graphProvider_gsC m
        (ρ := envM [u, w, c]) (σ := envM [u, w, e]) rfl rfl hc he) hIds true
  exact accepted_instances_contradict_consistency (m := m) (F := F) (G := G)
    hF.1 hG.1 hF.2 hG.2 hConflict k (fun _ => 0) hCons hp hv

/-- Proposition 3.6 follows in PA from the two orientations of Lemma A.3. -/
theorem ladder_consistency_equivalences_of_replay {m l r : List Bytes} {a b : Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m)
    (ha : l.head? = some a) (hb : r.head? = some b) (hne : a ≠ b) (hDef : dflt l = dflt r)
    (hlReplay : LadderReplay m l r) (hrReplay : LadderReplay m r l) :
    let d := dShared m
    let Agr := agrees d.ret (ladderName l) (ladderName r)
    d.Thm (.imp checkerConsistent (.all Agr)) ∧
      d.Thm (.imp (.all Agr) (eventuallyAt Agr)) ∧
      d.Thm (.imp (eventuallyAt Agr) (cofinallyAt Agr)) ∧
      d.Thm (.imp (cofinallyAt Agr) checkerConsistent) := by
  let d := dShared m
  let U := ladderName l
  let W := ladderName r
  let Agr := agrees d.ret U W
  have hn := SelectorReturn.retFormula_noParam gsC m
  have hs := SelectorReturn.retFormula_scope gsC m
  have hAgr : Agr.noParam = true ∧ Agr.scope ≤ 1 :=
    agreement_shape hn hs (ladderName_shape l) (ladderName_shape r)
  refine ⟨?_, all_implies_eventually (m := m) hAgr.1 hAgr.2,
    eventually_implies_cofinally (m := m) hAgr.1 hAgr.2,
    ladder_cofinal_agreement hm hm2 hl hr ha hb hne⟩
  apply (thm_iff rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC (F := .imp checkerConsistent (.all Agr)) ?_ ?_ ?_
  · simp only [Formula.noParam, consistency_shape.1, hAgr.1, Bool.and_self]
  · simp only [Formula.scope, consistency_shape.2, Nat.sub_eq_zero_of_le hAgr.2, max_self]
  intro M _ _ hCons k
  obtain ⟨a', ha', hX, hCX⟩ := ladder_outcome_shared_model hm hl hr k
  obtain ⟨b', hb', hY, hCY⟩ := ladder_outcome_shared_model hm hr hl k
  have he : a' = b' := by
    by_contra hn'
    by_cases hd : a' = dflt l
    · have hf : b' ≠ dflt r := fun hf => hn' (hd.trans (hDef.trans hf.symm))
      obtain ⟨w, _, hw⟩ := hCY hf
      exact ladder_disagreement_contradiction hm hlReplay hb' ha' (Ne.symm hn') k
        hCons ⟨w, hw⟩ hX
    · obtain ⟨w, _, hw⟩ := hCX hd
      exact ladder_disagreement_contradiction hm hrReplay ha' hb' hn' k hCons ⟨w, hw⟩ hY
  subst b'
  exact (agreement_model d.ret hs _ U W).mpr
    ⟨(Installed.aid a' : M), (returnTemplate_model d.ret hs U W _ _).mp hX,
      (returnTemplate_model d.ret hs W U _ _).mp hY⟩

end CDEBot.Install
