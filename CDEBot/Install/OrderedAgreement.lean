import CDEBot.Install.Benchmarks
import CDEBot.Install.SharedReturn

/-! Standard-budget agreement for ladders with a common default. -/

namespace CDEBot.Install

open CDEBot.Abstract CDEBot.Bytes CDEBot.Claims CDEBot.Guest
  CDEBot.Guest.Canonical CDEBot.Interpreter CDEBot.Surface
open CDEBot.Arith (gsC groundSpec_gsC)

private theorem ladder_exhausted {m l r : List Bytes} (hm : Installed.menugood m = true)
    (hl : l.Perm m) (hr : r.Perm m) (k : ℕ)
    (hMiss : ∀ a ∈ l.dropLast, ∀ w ∈ searchWords k,
      (dShared m).closedI.decode (ladder k l, ladder k r) w ≠
        some (queryJ (dShared m).ret (ladder k l, ladder k r) (Installed.aid a))) :
    returnSet (dShared m).closedI m (ladder k l, ladder k r) = {dflt l} := by
  let I := (dShared m).closedI
  let x : Frame := (ladder k l, ladder k r)
  have hlm := Lob.menugood_perm hl hm
  have hrm := Lob.menugood_perm hr hm
  have hL := ladread_ladder hlm k
  have hRange : ret l (ladder k r) = l :=
    ret_ladder (fun _ => Installed.ident_of_menugood hrm) l k
  have hStart : step I m x .init = .stage 0 := by
    have hAll : m.all (· ∈ l) = true := List.all_eq_true.mpr fun b hb => by
      simpa using hl.mem_iff.mpr hb
    simp only [step, x, hL, hl.length_eq, hAll, and_self, ↓reduceIte]
  have hPath : ∀ d i : ℕ, i + d + 1 = l.length →
      ∃ log, Path I m x (.stage i) (.halt (Installed.aid (dflt l))) log := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hi' : i < l.length := by omega
      have hEnd : i + 1 = l.length := by omega
      have hA : dflt l = l[i] := by
        simp [dflt, List.getLast?_eq_getElem?, show l.length - 1 = i by omega, hi']
      refine ⟨_, .step (by simp [Config.IsHalt]) ?_ (.refl _)⟩
      simp [step, x, hL, List.getElem?_eq_getElem hi', hEnd, hA]
    | succ d ih =>
      intro i hi
      have hi' : i < l.length := by omega
      have hMore : i + 1 < l.length := by omega
      let a := l[i]
      have hA : a ∈ l := List.getElem_mem hi'
      have hEnabled : l[i] ∈ ret l (ladder k r) := hRange.symm ▸ hA
      have hs : step I m x (.stage i) =
          .scan (jointQuery b!"L_k" a) k 0 (.halt (Installed.aid a)) (.stage (i + 1)) b!"L_k" := by
        simp only [step, x, hL, List.getElem?_eq_getElem hi', hMore.ne, hEnabled, ↓reduceIte, a]
      obtain ⟨_, hScan⟩ := path_scan_any (I := I) (m := m) (x := x) (q := jointQuery b!"L_k" a)
        (who := b!"L_k") (k := k) (y := .halt (Installed.aid a)) (n := .stage (i + 1))
        (Words.searchSize 100 k) 0 (by omega)
      have hNone : (searchWords k).any (trial I m x (jointQuery b!"L_k" a) b!"L_k") = false := by
        rw [List.any_eq_false]
        intro w hw
        have hGoal := eventgoal_joint I.ret x (hl.mem_iff.mp hA)
        have hDrop : a ∈ l.dropLast := by
          have hd : i < l.dropLast.length := by simp; omega
          simpa only [List.getElem_dropLast] using List.getElem_mem hd
        have hRejected : I.decode x w ≠ some (queryJ I.ret x (Installed.aid a)) := hMiss a hDrop w hw
        simp [trial, hGoal, hRejected]
      rw [filterMap_range'_zero, hNone] at hScan
      obtain ⟨_, ht⟩ := ih (i + 1) (by omega)
      exact ⟨_, .step (by simp [Config.IsHalt]) hs (hScan.trans ht)⟩
  have hn : 0 < l.length := List.length_pos_iff.mpr (Installed.ne_nil_of_menugood hlm)
  obtain ⟨_, h⟩ := hPath (l.length - 1) 0 (by omega)
  exact returnSet_eq_singleton hm (hl.mem_iff.mp (dflt_mem hlm))
    (.step (by simp [Config.IsHalt]) hStart h)

/-- At every standard budget, permutations with a common default return the same action.
A joint certificate gives two returns by protection. When every joint search misses,
both ladders reach their common default. -/
@[headline] theorem ladder_common_default_standard {m l r : List Bytes}
    (hm : Installed.menugood m = true) (hl : l.Perm m) (hr : r.Perm m)
    (hDefault : dflt l = dflt r) (k : ℕ) :
    ∃ a ∈ m, Coordinates (dShared m).closedI m (ladder k l) (ladder k r) a := by
  let d := dShared m
  let x : Frame := (ladder k l, ladder k r)
  let I := d.closedI
  have hI : I ∈ principal d.vf d.gs d.ret := List.mem_cons_self
  have singleton {y : Frame} {a : Bytes} (ha : a ∈ m) (h : Returns I m y (Installed.aid a)) :
      returnSet I m y = {a} := by
    ext b
    constructor
    · rintro ⟨hb, hRet⟩
      exact Set.mem_singleton_iff.mpr (Installed.aid_injOn hm hb ha (retCodes_subsingleton I m y hRet h))
    · intro hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact ⟨ha, h⟩
  have coord {y : Frame} {a : Bytes} {w : Bytes} (ha : a ∈ m)
      (hL : Arith.SelectorReturn.readBudgetP.eval ![wordnum y.1] = 0)
      (hR : Arith.SelectorReturn.readBudgetP.eval ![wordnum y.2] = 0)
      (hw : I.decode y w = some (queryJ d.ret y (Installed.aid a))) :
      Coordinates I m y.1 y.2 a := by
    have hJ := sound_principal hI groundSpec_gsC (Arith.Verifier.verifierSpec_closed gsC) _ _ _ hw
    exact Prod.ext (singleton ha (shared_returns_of_true hL hJ.1))
      (singleton ha (shared_returns_of_true hR hJ.2))
  by_cases hL : ∃ a ∈ l.dropLast, ∃ w ∈ searchWords k,
    I.decode x w = some (queryJ d.ret x (Installed.aid a))
  · obtain ⟨a, ha, w, _, hw⟩ := hL
    have ham := hl.mem_iff.mp (List.mem_of_mem_dropLast ha)
    exact ⟨a, ham, coord (y := x) (a := a) (w := w) ham
      (readBudgetP_ladder_nat l k) (readBudgetP_ladder_nat r k) hw⟩
  by_cases hR : ∃ a ∈ r.dropLast, ∃ w ∈ searchWords k,
    I.decode x.swap w = some (queryJ d.ret x.swap (Installed.aid a))
  · obtain ⟨a, ha, w, _, hw⟩ := hR
    have ham := hr.mem_iff.mp (List.mem_of_mem_dropLast ha)
    have h : Coordinates I m (ladder k r) (ladder k l) a :=
      coord (y := x.swap) (a := a) (w := w) ham
        (readBudgetP_ladder_nat r k) (readBudgetP_ladder_nat l k) hw
    exact ⟨a, ham, Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
  have h₁ := ladder_exhausted hm hl hr k fun a ha w hw he => hL ⟨a, ha, w, hw, he⟩
  have h₂ := ladder_exhausted hm hr hl k fun a ha w hw he => hR ⟨a, ha, w, hw, he⟩
  exact ⟨dflt l, hl.mem_iff.mp (dflt_mem (Lob.menugood_perm hl hm)),
    Prod.ext h₁ (h₂.trans (congrArg Set.singleton hDefault.symm))⟩

/-- The two returns of each concrete common-default encounter have exact PA proofs. -/
@[headline] theorem ladder_common_default_proofs {m l r : List Bytes}
    (hm : Installed.menugood m = true) (hl : l.Perm m) (hr : r.Perm m)
    (hDefault : dflt l = dflt r) (k : ℕ) :
    let d := dShared m
    let x : Frame := (ladder k l, ladder k r)
    ∃ a ∈ m, d.Thm (queryX d.ret x (Installed.aid a)) ∧
      d.Thm (queryX d.ret x.swap (Installed.aid a)) := by
  let x : Frame := (ladder k l, ladder k r)
  obtain ⟨a, ha, h⟩ := ladder_common_default_standard hm hl hr hDefault k
  have h₁ : returnSet (dShared m).closedI m x = {a} := congrArg Prod.fst h
  have h₂ : returnSet (dShared m).closedI m x.swap = {a} := congrArg Prod.snd h
  have hx : a ∈ returnSet (dShared m).closedI m x := h₁.symm ▸ Set.mem_singleton a
  have hy : a ∈ returnSet (dShared m).closedI m x.swap := h₂.symm ▸ Set.mem_singleton a
  exact ⟨a, ha, proof_of_standard_shared_return m x _ (readBudgetP_ladder_nat l k) hx.2,
    proof_of_standard_shared_return m x.swap _ (readBudgetP_ladder_nat r k) hy.2⟩

/-- At every standard budget the ordinary ladder's cooperation cannot coincide with
literal CUPOD returning defection. -/
@[headline] theorem cupod_bad_impossible_standard (k : ℕ) :
    let d := dShared cdeMenu
    let x : Frame := (ladder k cdeMenu, cu b!"CU" k)
    ¬ (b!"C" ∈ returnSet d.closedI cdeMenu x ∧ b!"D" ∈ returnSet d.closedI cdeMenu x.swap) := by
  let d := dShared cdeMenu
  let x : Frame := (ladder k cdeMenu, cu b!"CU" k)
  have hm : Installed.menugood cdeMenu = true := by decide
  have hc : b!"C" ∈ cdeMenu.dropLast := by decide
  change ¬ (b!"C" ∈ returnSet d.closedI cdeMenu x ∧ b!"D" ∈ returnSet d.closedI cdeMenu x.swap)
  rintro ⟨hC, hD⟩
  have hOrd := readBudgetP_opponent_nat b!"CU" b!"D" (.leaf b!"C") k
  have hMatch := shared_partner_of_ladder hm k x.2 b!"C" hc hOrd hC
  have hEq := retCodes_subsingleton d.closedI cdeMenu x.swap hMatch.2 hD.2
  exact (by decide : Installed.aid b!"C" ≠ Installed.aid b!"D") hEq

end CDEBot.Install
