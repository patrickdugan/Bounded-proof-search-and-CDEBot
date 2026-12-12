import CDEBot.Abstract.Run
import CDEBot.Meta.Headline

/-!
# Stage composition and adequacy (M8)

The priority program `L_k` of Section 5 is the stage composite (5) in the exception monad: stage
`h` skips `a_h` outside `Ret(t)`, else runs the scan (6) for the joint query of `a_h` and stops
with `a_h` on acceptance; the default `a_r` closes the composite.

* `actionAdequacy` (Proposition 14): the interpreter run of the ladder print returns exactly the
  action of the stage composite, `e(s_k, t) = {L_k(t)}`;
* `traceAdequacy` (Proposition 35, Appendix E): the writer-exception lift `liftedLadder` logs
  the transcript of the trace and erases to the stage composite.

The proof computes the run stage by stage (`path_stage`), with the scan of one stage in
`path_scan`, and compares it with the fold of the lifted stages.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

variable {I : Installation} {m : List Bytes}

/-! ## The joint query of the ladder -/

theorem jointQuery_inj {p a b : Bytes} (h : jointQuery p a = jointQuery p b) : a = b := by
  have hl : a.length = b.length := by
    have := congrArg List.length h
    simp [jointQuery, ownQuery, otherQuery, oppQuery] at this
    omega
  simp only [jointQuery, ownQuery, otherQuery, oppQuery, List.append_assoc, List.cons_append,
    List.nil_append, List.cons.injEq, List.append_cancel_left_eq, true_and] at h
  exact (List.append_inj h hl).1

/-- The joint query of a menu action asks its joint goal `J_a`. -/
theorem eventgoal_joint (R : Formula) (x : Frame) {a : Bytes} :
    ∀ {m : List Bytes}, a ∈ m →
      eventgoal R x (jointQuery b!"L_k" a) b!"L_k" m = some (queryJ R x (Installed.aid a))
  | [], h => absurd h List.not_mem_nil
  | b :: m, h => by
    have h1 : jointQuery b!"L_k" a ≠ ownQuery b!"L_k" b := by simp [jointQuery, ownQuery]
    have h2 : jointQuery b!"L_k" a ≠ otherQuery b!"L_k" b := by
      simp [jointQuery, otherQuery, oppQuery]
    simp only [eventgoal, h1, h2, ↓reduceIte]
    by_cases hb : jointQuery b!"L_k" a = jointQuery b!"L_k" b
    · simp only [↓reduceIte, jointQuery_inj hb]
    · simp only [hb, ↓reduceIte]
      have : a ≠ b := fun e => hb (e ▸ rfl)
      exact eventgoal_joint R x ((List.mem_cons.1 h).resolve_left this)

/-! ## The scan of one stage -/

theorem rankword_isSome_iff {k j : ℕ} :
    (Words.rankword k j).isSome ↔ j < Words.searchSize 100 k := by
  simp [Words.rankword, Words.unrank_isSome_iff]

/-- **The scan (6) of one stage.** From trial `j`, the scan for a query whose goal is `H` accepts
at the first word that decodes to `H`, logging its trials and the commitment of the stage, or
exhausts the words and passes to the next stage. -/
theorem path_scan (hr : RejectsShort I) {x : Frame} {q who : Bytes} {H : Formula}
    (hg : eventgoal I.ret x q who m = some H) (k h : ℕ) {y : Config} (hy : y.IsHalt) :
    ∀ d j, j + d = Words.searchSize 100 k →
      Path I m x (.scan q k j y (.stage h) who)
        (if (scanLog I x H ((List.range' j d).filterMap (Words.rankword k))).2 then y
          else .stage h)
        (if (scanLog I x H ((List.range' j d).filterMap (Words.rankword k))).2 then
          (scanLog I x H ((List.range' j d).filterMap (Words.rankword k))).1 ++ [.commit h]
        else (scanLog I x H ((List.range' j d).filterMap (Words.rankword k))).1) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have hw : Words.rankword k j = none :=
      Option.not_isSome_iff_eq_none.1 fun h' => by have := rankword_isSome_iff.1 h'; omega
    simp only [List.range'_zero, List.filterMap_nil, scanLog, Bool.false_eq_true, ↓reduceIte]
    exact .cons' (by simp [Config.IsHalt]) (by simp [Interpreter.step, hw]) (.refl _)
      (by simp [stepEvents, hw])
  | succ d ih =>
    intro j hj
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1
      (rankword_isSome_iff.2 (by omega : j < Words.searchSize 100 k))
    simp only [List.range'_succ, List.filterMap_cons, hw, scanLog]
    by_cases hd : I.decode x w = some H
    · have h3 : 3 ≤ w.length := by
        by_contra hlt
        rw [hr x w (by omega)] at hd
        cases hd
      simp only [hd, ↓reduceIte]
      exact .cons' (by simp [Config.IsHalt]) (by simp [Interpreter.step, hw, hg, hd, h3])
        (.refl _) (by simp [stepEvents, hw, hg])
    · have hne : Config.scan q k (j + 1) y (.stage h) who ≠ y := fun e => by
        rw [← e] at hy
        exact hy
      have ih' := ih (j + 1) (by omega)
      simp only [hd, ↓reduceIte]
      refine .cons' (by simp [Config.IsHalt]) (by simp [Interpreter.step, hw, hg, hd]) ih' ?_
      cases (scanLog I x H ((List.range' (j + 1) d).filterMap (Words.rankword k))).2 <;>
        simp [stepEvents, hw, hg, hne]

/-! ## The stage composite and its lift -/

/-- One lifted stage, as a step of the fold in `liftedLadder`. -/
def stageStep (I : Installation) (m : List Bytes) (k : ℕ) (acc : WE Bytes Frame)
    (ai : Bytes × ℕ) : WE Bytes Frame :=
  acc.bind (liftedStage I m k (ai.2 + 1) ai.1)

/-- The fallback that closes the stage composite. -/
def finish (m : List Bytes) : WE Bytes Frame → List Event × Bytes
  | (l, .inl a) => (l, a)
  | (l, .inr _) => (l ++ [.fallback (Installed.aid (dflt m))], dflt m)

theorem liftedLadder_eq (k : ℕ) (x : Frame) :
    liftedLadder I m k x =
      finish m ((m.dropLast.zipIdx).foldl (stageStep I m k) (WE.pure x)) := rfl

theorem stageStep_inr (k : ℕ) (l : List Event) (y : Frame) (e : Bytes × ℕ) :
    stageStep I m k (l, .inr y) e =
      (l ++ (liftedStage I m k (e.2 + 1) e.1 y).1, (liftedStage I m k (e.2 + 1) e.1 y).2) :=
  rfl

theorem foldl_inl (k : ℕ) (l : List Event) (a : Bytes) :
    ∀ L : List (Bytes × ℕ), L.foldl (stageStep I m k) (l, .inl a) = (l, .inl a)
  | [] => rfl
  | e :: L => by rw [List.foldl_cons]; exact foldl_inl k l a L

theorem foldl_inr (k : ℕ) : ∀ (L : List (Bytes × ℕ)) (l : List Event) (y : Frame),
    L.foldl (stageStep I m k) (l, .inr y) =
      (l ++ (L.foldl (stageStep I m k) (WE.pure y)).1, (L.foldl (stageStep I m k) (WE.pure y)).2)
  | [], l, y => by simp [WE.pure]
  | e :: L, l, y => by
    rw [List.foldl_cons, List.foldl_cons, stageStep_inr, show WE.pure y = ([], .inr y) from rfl,
      stageStep_inr]
    cases liftedStage I m k (e.2 + 1) e.1 y with
    | mk l' v =>
      cases v with
      | inl b => simp only [foldl_inl, List.nil_append]
      | inr y' => simp only [foldl_inr k L, List.nil_append, List.append_assoc]

theorem finish_append (l₀ : List Event) :
    ∀ u : WE Bytes Frame, finish m (l₀ ++ u.1, u.2) = (l₀ ++ (finish m u).1, (finish m u).2)
  | (_, .inl _) => rfl
  | (_, .inr _) => by simp [finish]

/-! ## The stage composite erases to `ladderMap` -/

theorem scanLog_snd (x : Frame) (H : Formula) : ∀ ws : List Bytes,
    (scanLog I x H ws).2 = (ws.find? fun w => I.decode x w = some H).isSome
  | [] => rfl
  | w :: ws => by
    by_cases h : I.decode x w = some H
    · simp [scanLog, h]
    · simp [scanLog, h, scanLog_snd x H ws]

theorem search_isSome (x : Frame) (k : ℕ) (H : Formula) :
    (search I x k H).isSome = (scanLog I x H (searchWords k)).2 := by
  rw [scanLog_snd]
  rfl

theorem finish_foldl_snd (k : ℕ) (x : Frame) : ∀ L : List (Bytes × ℕ),
    (finish m (L.foldl (stageStep I m k) (WE.pure x))).2 =
      ((L.map Prod.fst).find? fun a => decide (a ∈ ret m x.2) &&
        (search I x k (queryJ I.ret x (Installed.aid a))).isSome).getD (dflt m)
  | [] => rfl
  | e :: L => by
    rw [List.foldl_cons, show WE.pure x = ([], .inr x) from rfl, stageStep_inr]
    simp only [List.map_cons, List.find?_cons]
    unfold liftedStage
    by_cases hret : e.1 ∈ ret m x.2
    · cases hb : (scanLog I x (queryJ I.ret x (Installed.aid e.1)) (searchWords k)).2
      · have hs : (search I x k (queryJ I.ret x (Installed.aid e.1))).isSome = false := by
          rw [search_isSome, hb]
        simp only [hret, hb, hs, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.nil_append]
        rw [foldl_inr, finish_append]
        exact finish_foldl_snd k x L
      · have hs : (search I x k (queryJ I.ret x (Installed.aid e.1))).isSome = true := by
          rw [search_isSome, hb]
        simp only [hret, hb, hs, decide_true, Bool.and_true, ↓reduceIte, foldl_inl, finish,
          Option.getD_some]
    · simp only [hret, decide_false, Bool.false_and, ↓reduceIte, List.nil_append]
      rw [foldl_inr, finish_append]
      exact finish_foldl_snd k x L

theorem ladderMap_eq (k : ℕ) (x : Frame) :
    ladderMap I m k x =
      (m.dropLast.find? fun a => decide (a ∈ ret m x.2) &&
        (search I x k (queryJ I.ret x (Installed.aid a))).isSome).getD (dflt m) := by
  unfold ladderMap
  cases List.find? (fun a => decide (a ∈ ret m x.2) &&
    (search I x k (queryJ I.ret x (Installed.aid a))).isSome) m.dropLast <;> rfl

/-- **The lift erases to the stage composite** (the second half of Proposition 35). -/
theorem liftedLadder_snd (k : ℕ) (x : Frame) : (liftedLadder I m k x).2 = ladderMap I m k x := by
  rw [liftedLadder_eq, finish_foldl_snd, List.zipIdx_map_fst, ladderMap_eq]

theorem dflt_mem (hm : Installed.menugood m = true) : dflt m ∈ m := by
  have hne := Installed.ne_nil_of_menugood hm
  rw [dflt, List.getLast?_eq_some_getLast hne, Option.getD_some]
  exact List.getLast_mem hne

theorem ladderMap_mem (hm : Installed.menugood m = true) (k : ℕ) (x : Frame) :
    ladderMap I m k x ∈ m := by
  rw [ladderMap_eq]
  cases hf : List.find? _ m.dropLast with
  | none => exact dflt_mem hm
  | some a => exact List.mem_of_mem_dropLast (List.mem_of_find?_eq_some hf)

/-! ## The run of the ladder -/

theorem step_init_ladder (hm : Installed.menugood m = true) (k : ℕ) (t : Bytes) :
    Interpreter.step I m (ladder k m, t) .init = .stage 0 := by
  simp [Interpreter.step, ladread_ladder hm]

theorem step_stage (hm : Installed.menugood m = true) (k : ℕ) (t : Bytes) {i : ℕ} {a : Bytes}
    (ha : m[i]? = some a) :
    Interpreter.step I m (ladder k m, t) (.stage i) =
      if i + 1 = m.length then .halt (Installed.aid a)
      else if a ∈ ret m t then
        .scan (jointQuery b!"L_k" a) k 0 (.halt (Installed.aid a)) (.stage (i + 1)) b!"L_k"
      else .stage (i + 1) := by
  simp only [Interpreter.step, ladread_ladder hm, ha]

/-- **The run from stage `i`** returns the action of the remaining stages of the composite and
logs their lifted events. -/
theorem path_stage (hm : Installed.menugood m = true) (hr : RejectsShort I) (k : ℕ)
    (t : Bytes) : ∀ d i, i + d + 1 = m.length →
      Path I m (ladder k m, t) (.stage i)
        (.halt (Installed.aid (finish m ((m.dropLast.zipIdx.drop i).foldl (stageStep I m k)
          (WE.pure (ladder k m, t)))).2))
        (finish m ((m.dropLast.zipIdx.drop i).foldl (stageStep I m k)
          (WE.pure (ladder k m, t)))).1 := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have hi' : i < m.length := by omega
    have hlast : i + 1 = m.length := by omega
    have hL : m.dropLast.zipIdx.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    have hd : dflt m = m[i] := by
      simp [dflt, List.getLast?_eq_getElem?, show m.length - 1 = i by omega, hi']
    rw [hL, List.foldl_nil, show WE.pure (ladder k m, t) = ([], .inr (ladder k m, t)) from rfl]
    simp only [finish, List.nil_append, hd]
    exact .cons' (by simp [Config.IsHalt])
      (by rw [step_stage hm k t (List.getElem?_eq_getElem hi')]; simp [hlast]) (.refl _)
      (by simp [stepEvents])
  | succ d ih =>
    intro i hi
    have hi' : i < m.length := by omega
    have hiL : i < m.dropLast.zipIdx.length := by simp; omega
    have ha := List.getElem?_eq_getElem hi'
    have hlast : ¬ i + 1 = m.length := by omega
    rw [List.drop_eq_getElem_cons hiL, List.getElem_zipIdx, List.getElem_dropLast,
      List.foldl_cons, show WE.pure (ladder k m, t) = ([], .inr (ladder k m, t)) from rfl,
      stageStep_inr]
    simp only [Nat.zero_add]
    unfold liftedStage
    dsimp only
    by_cases hret : m[i] ∈ ret m t
    · have hg := eventgoal_joint I.ret (ladder k m, t) (List.getElem_mem hi')
      have hsc := path_scan (I := I) hr hg k (i + 1) (y := .halt (Installed.aid m[i])) trivial
        (Words.searchSize 100 k) 0 (Nat.zero_add _)
      rw [← List.range_eq_range', ← searchWords] at hsc
      have hs : Interpreter.step I m (ladder k m, t) (.stage i) =
          .scan (jointQuery b!"L_k" m[i]) k 0 (.halt (Installed.aid m[i])) (.stage (i + 1))
            b!"L_k" := by
        rw [step_stage hm k t ha]
        simp [hlast, hret]
      cases hb : (scanLog I (ladder k m, t) (queryJ I.ret (ladder k m, t) (Installed.aid m[i]))
          (searchWords k)).2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsc
        simp only [hret, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [foldl_inr, finish_append]
        exact .cons' (by simp [Config.IsHalt]) hs (hsc.trans (ih (i + 1) (by omega)))
          (by simp [stepEvents])
      · simp only [hb, ↓reduceIte] at hsc
        simp only [hret, ↓reduceIte, List.nil_append, foldl_inl, finish]
        exact .cons' (by simp [Config.IsHalt]) hs hsc (by simp [stepEvents])
    · simp only [hret, ↓reduceIte, List.nil_append]
      rw [foldl_inr, finish_append]
      exact .cons' (by simp [Config.IsHalt])
        (by rw [step_stage hm k t ha]; simp [hlast, hret]) (ih (i + 1) (by omega))
        (by simp [stepEvents])

/-- The run of the ladder print returns the action of the lifted composite with its log. -/
theorem path_ladder (hm : Installed.menugood m = true) (hr : RejectsShort I) (k : ℕ)
    (t : Bytes) :
    Path I m (ladder k m, t) .init
      (.halt (Installed.aid (liftedLadder I m k (ladder k m, t)).2))
      (liftedLadder I m k (ladder k m, t)).1 := by
  have hpos : 0 < m.length := List.length_pos_iff.2 (Installed.ne_nil_of_menugood hm)
  have h := path_stage hm hr k t (m.length - 1) 0 (by omega)
  rw [List.drop_zero] at h
  rw [liftedLadder_eq]
  exact .cons' (by simp [Config.IsHalt]) (step_init_ladder hm k t) h (by simp [stepEvents])

/-- **Proposition 14 (action adequacy).** The computation of the ladder print `s_k` against `t`
returns exactly the action `L_k(t)` of the stage composite (5). -/
@[headline] theorem actionAdequacy : ActionAdequacy := by
  intro I m hm hr k t
  have h := path_ladder (I := I) hm hr k t
  rw [liftedLadder_snd] at h
  exact returnSet_eq_singleton hm (ladderMap_mem hm k _) h

/-- **Proposition 35 (trace adequacy).** The writer-exception lift of the stage composite logs the
transcript of the first-return trace of the ladder print and erases to the composite. -/
@[headline] theorem traceAdequacy : TraceAdequacy := by
  intro I m hm hr
  refine ⟨fun k t z a hz => ?_, fun k x => liftedLadder_snd k x⟩
  have h := path_ladder (I := I) hm hr k t
  have hb : (liftedLadder I m k (ladder k m, t)).2 ∈ m := by
    rw [liftedLadder_snd]
    exact ladderMap_mem hm k _
  exact (h.transcript_eq (Installed.aid_mem_Icc hm hb).1 (Installed.aid_mem_Icc hm hb).2 hz).symm

end CDEBot.Abstract
