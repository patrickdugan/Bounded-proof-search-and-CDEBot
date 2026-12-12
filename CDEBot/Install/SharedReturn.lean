import CDEBot.Abstract.SelectorNames
import CDEBot.Arith.SelectorExecution
import CDEBot.Arith.TextPrefixModel
import CDEBot.Install.LadderExchange
import CDEBot.Install.OpponentReturn
import CDEBot.Lob.Logarithmic
import CDEBot.Lob.Selector

/-! The closed PA installation with the return code used by the selector. -/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Interpreter CDEBot.Surface
open CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC (IsWord byteM wcat wlen isWord_cast)
open InstProg (eval_wordC)

/-- The closed checker with the extended return predicate for the installed menu. -/
noncomputable def dShared (m : List Bytes) : LobData :=
  { dC m with ret := SelectorReturn.retFormula gsC m }

theorem certLaws_dShared (m : List Bytes) : CertLaws (dShared m) := by
  let h := certLaws_dC m
  obtain ⟨hvN, hvS, _, _, hcN, hcS, _, _, hc₀, hc₁⟩ := h.wf
  obtain ⟨hr₀, hr₁⟩ := SelectorReturn.retFormula_frees gsC m
  exact { h with wf := ⟨hvN, hvS, SelectorReturn.retFormula_noParam gsC m,
    SelectorReturn.retFormula_scope gsC m, hcN, hcS, hr₀, hr₁, hc₀, hc₁⟩ }

/-- On the selector's menu the two installations use identical decoders and return codes. -/
theorem dShared_selector_installation :
    (dShared Selector.menu).closedI = (SelectorReturn.language gsC).installation := rfl

/-- Half-budget lifting for the installation shared by the ordinary and selector programs. -/
theorem halfBudget_lifting_shared (m : List Bytes) : HalfBudgetLifting (dShared m) :=
  Lob.lemma17 _ (certLaws_dShared m)

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem readBudgetP_other_prefix (b : UInt8) (bs : Bytes) (hb : b.toNat ≠ 83)
    {rest : M} (hRest : IsWord rest) :
    SelectorReturn.readBudgetP.eval ![wcat (wordnum (b :: bs) : M) rest] = 0 := by
  let pre : M := (wordnum b!"SELECT(" : M)
  let s := wcat (wordnum (b :: bs) : M) rest
  have hPre := isWord_cast (V := M) b!"SELECT("
  have hHead := isWord_cast (V := M) (b :: bs)
  have hPrePos : 0 < wlen pre := by
    change 0 < wlen (wordnum b!"SELECT(" : M)
    rw [hPre.2]
    exact Nat.cast_pos.mpr (by decide)
  have hHeadPos : 0 < wlen (wordnum (b :: bs) : M) := by
    rw [hHead.2]
    exact Nat.cast_pos.mpr (by simp)
  have hB : byteM (wordnum (b :: bs) : M) 0 = (b.toNat : M) := by
    have hIndex : 0 < (b :: bs).length := by simp
    have hByte : getElem (b :: bs) 0 hIndex = b := rfl
    simpa only [Nat.cast_zero] using (TrialC.byteM_cast (V := M) (b :: bs) hIndex).trans
      (congrArg (fun c : UInt8 => (c.toNat : M)) hByte)
  have h83 : byteM pre 0 = ((83 : ℕ) : M) := by
    simpa [pre] using TrialC.byteM_cast (V := M) b!"SELECT(" (i := 0) (by decide)
  have hFirst : byteM s 0 ≠ byteM pre 0 := by
    dsimp only [s]
    rw [TrialC.byteM_wcat_left hHead.1 hRest hHeadPos, hB, h83]
    exact fun h => hb (Nat.cast_inj.mp h)
  have hAt : TextProg.atP.eval ![s, 0, pre] = 0 :=
    TextModel.atP_first_byte (TrialC.isWord_wcat hHead.1 hRest) hPre.1 hPrePos hFirst
  have hStrip : TextProg.stripPrefixP.eval ![pre, s] = 0 := by simp [TextProg.stripPrefixP, hAt]
  change SelectorReturn.readBudgetP.eval ![s] = 0
  simp only [SelectorReturn.readBudgetP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_var,
    Matrix.cons_val_zero, eval_wordC, ← show pre = (wordnum b!"SELECT(" : M) from rfl,
    hStrip, ↓reduceIte, Fn.eval_zero]

/-- Canonical ladder sources enter the ordinary branch at arbitrary model budgets. -/
theorem readBudgetP_ladder (m : List Bytes) (k : M) :
    SelectorReturn.readBudgetP.eval ![LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : M)]] = 0 := by
  rw [ladderP_template]
  simp only [Abstract.ladderBlocks, templatePrintP, Fn.eval_cat, Fn.eval_call₁, Fn.eval_var,
    Matrix.cons_val_zero, eval_wordC, Fn.eval_one, DecProg.decP_eval]
  refine readBudgetP_other_prefix _ _ (by decide) ?_
  exact TrialC.isWord_wcat (decimal_word k).1
    (TrialC.isWord_wcat (isWord_cast _).1 TrialC.isWord_one)

/-- Canonical tree sources enter the ordinary branch at arbitrary model budgets. -/
theorem readBudgetP_opponent (p a : Bytes) (T : Tree Bytes Bytes) (k : M) :
    SelectorReturn.readBudgetP.eval ![(templatePrintP (Abstract.opponentBlocks p a T)).eval ![k]] =
      0 := by
  simp only [Abstract.opponentBlocks, templatePrintP, Fn.eval_cat, eval_wordC]
  exact readBudgetP_other_prefix _ _ (by decide) (templatePrintP_word _ _)

/-- A checked ordinary count witnesses a return with the shared predicate and goal codes. -/
theorem sat_shared_of_halt (m : List Bytes) (s t n a : M)
    (hOrdinary : SelectorReturn.readBudgetP.eval ![s] = 0) (hs : IsWord s) (ht : IsWord t)
    (hPos : 0 < a) (hBound : a ≤ (m.length : M))
    (hHalt : let d := dShared m
      RunProg.iterM .closed n (returnDataM d.vf gsC m (wordnum d.ret.encode : M) s t)
        (pair 0 0) = pair 5 a) :
    sat (provOps M gsC) (envM [s, t, a]) (dShared m).ret := by
  apply (SelectorReturn.ordinary_ret_model graphProvider_gsC (envM [s, t, a]) hOrdinary m).mpr
  exact ⟨n, RunProg.trCP_of_halt .closed (dShared m).vf (dShared m).ret gsC m s t n a
    hs ht hPos hBound hHalt⟩

/-- Both ladders have a return at every model budget. A nondefault return comes with
its accepted joint word at the shared code. -/
theorem ladder_outcome_shared_model {m l r : List Bytes} (hm : Installed.menugood m = true)
    (hl : l.Perm m) (hr : r.Perm m) (k : M) :
    let d := dShared m
    let U := ladderName l
    let W := ladderName r
    ∃ a ∈ m, sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many [U, W, Term.num (Installed.aid a)]) ∧
      (a ≠ dflt l → ∃ w, wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, CertProg.atM (jointTemplate d.ret U W (Installed.aid a)) k] = 1) := by
  let s := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode l : M)]
  let t := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode r : M)]
  refine ladder_outcome_model_of hm hl hr k (dShared m).ret
    (SelectorReturn.retFormula_noParam gsC m) (SelectorReturn.retFormula_scope gsC m) ?_
  dsimp only
  intro a hn
  let ρ := envM [s, t, a]
  exact (SelectorReturn.ordinary_ret_model graphProvider_gsC ρ (readBudgetP_ladder l k) m).mpr hn

/-- In every model of PA, the first joint scan uses the same return and checker codes as the
selector and certifies the first return for the supplied ladder order. -/
theorem ladder_first_search_shared_model {m l r : List Bytes} {a : Bytes}
    (hm : Installed.menugood m = true) (hm2 : 2 ≤ m.length) (hl : l.Perm m) (hr : r.Perm m)
    (ha : l.head? = some a) (k : M) :
    let d := dShared m
    let X := d.ret.many [ladderName l, ladderName r, Term.num (Installed.aid a)]
    let P := jointTemplate d.ret (ladderName l) (ladderName r) (Installed.aid a)
    sat (provOps M gsC) (cons k (fun _ => 0)) X ↔
      ∃ w, wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w, CertProg.atM P k] = 1 := by
  let s := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode l : M)]
  let t := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode r : M)]
  let ρ := envM [s, t, (Installed.aid a : M)]
  have hOrdinary : SelectorReturn.readBudgetP.eval ![ρ 0] = 0 := readBudgetP_ladder l k
  exact ladder_first_search_model_of hm hm2 hl hr ha k (dShared m).ret
    (SelectorReturn.retFormula_noParam gsC m) (SelectorReturn.retFormula_scope gsC m)
    (SelectorReturn.ordinary_ret_model graphProvider_gsC ρ hOrdinary m)

/-- The first eligible ladder action against a canonical tree uses the shared return predicate. -/
theorem benchmark_first_search_shared_model {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (hi : 1 ≤ i) (hil : i < m.length)
    (h : Printed p m (.node 0 (act m i) (.leaf (act m i)) T)) (k : M) :
    let d := dShared m
    let a := act m i
    let b := act m (Lob.firstEligibleIndex m a T)
    let U := ladderName m
    let W := opponentName p a T
    sat (provOps M gsC) (cons k (fun _ => 0)) (d.ret.many [U, W, Term.num (Installed.aid b)]) ↔
      ∃ w, wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum d.vf.encode : M), w,
          CertProg.atM (jointTemplate d.ret U W (Installed.aid b)) k] = 1 := by
  let a := act m i
  let b := act m (Lob.firstEligibleIndex m a T)
  let s := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : M)]
  let t := (templatePrintP (Abstract.opponentBlocks p a T)).eval ![k]
  let ρ := envM [s, t, (Installed.aid b : M)]
  have hOrdinary : SelectorReturn.readBudgetP.eval ![ρ 0] = 0 := readBudgetP_ladder m k
  exact benchmark_first_search_model_of hm hi hil h k (dShared m).ret
    (SelectorReturn.retFormula_noParam gsC m) (SelectorReturn.retFormula_scope gsC m)
    (SelectorReturn.ordinary_ret_model graphProvider_gsC ρ hOrdinary m)

private theorem benchmark_root_trace_shared (m : List Bytes) (p a : Bytes)
    (T : Tree Bytes Bytes) (k : M) :
    sat (provOps M gsC) (cons k (fun _ => 0))
        ((dShared m).ret.many [opponentName p a T, ladderName m, Term.num (Installed.aid a)]) ↔
    let s := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : M)]
    let t := (templatePrintP (Abstract.opponentBlocks p a T)).eval ![k]
    ∃ n, (RunProg.trCP .closed).eval
      ![returnDataM (dShared m).vf gsC m (wordnum (dShared m).ret.encode : M) t s,
        n, (Installed.aid a : M)] = 1 := by
  let s := LadderProg.ladderP.eval ![k, (MenuProg.wordsCode m : M)]
  let t := (templatePrintP (Abstract.opponentBlocks p a T)).eval ![k]
  let ρ := envM [t, s, (Installed.aid a : M)]
  have hOrdinary : SelectorReturn.readBudgetP.eval ![ρ 0] = 0 := readBudgetP_opponent p a T k
  exact benchmark_root_trace_iff_return m p a T k (dShared m).ret
    (SelectorReturn.retFormula_scope gsC m)
    (SelectorReturn.ordinary_ret_model graphProvider_gsC ρ hOrdinary m)

/-- A bounded individual certificate triggers the root return with the shared return code. -/
theorem benchmark_root_return_shared_model {m : List Bytes} (hm : Installed.menugood m = true)
    {p a : Bytes} {T : Tree Bytes Bytes} (h : Printed p m (.node 0 a (.leaf a) T))
    (k w : M) (hw : wlen w ≤ k)
    (hCheck : (CertProg.checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dShared m).vf.encode : M), w,
        CertProg.atM ((dShared m).ret.many [ladderName m, opponentName p a T,
          Term.num (Installed.aid a)]) k] = 1) :
    sat (provOps M gsC) (cons k (fun _ => 0))
      ((dShared m).ret.many [opponentName p a T, ladderName m, Term.num (Installed.aid a)]) :=
  (benchmark_root_trace_shared m p a T k).mpr
    (benchmark_root_trace_of_hit hm h (dShared m).ret (SelectorReturn.retFormula_noParam gsC m)
      (SelectorReturn.retFormula_scope gsC m) k w hw hCheck)

/-- In the absence of a root-action fallback leaf, the shared return has a bounded root hit. -/
theorem benchmark_root_check_shared_model {m : List Bytes} (hm : Installed.menugood m = true)
    {p a : Bytes} {T : Tree Bytes Bytes} (h : Printed p m (.node 0 a (.leaf a) T))
    (haT : a ∉ T.leaves) (k : M)
    (hRet : sat (provOps M gsC) (cons k (fun _ => 0))
      ((dShared m).ret.many [opponentName p a T, ladderName m, Term.num (Installed.aid a)])) :
    ∃ w, wlen w ≤ k ∧ (CertProg.checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum (dShared m).vf.encode : M), w,
        CertProg.atM ((dShared m).ret.many [ladderName m, opponentName p a T,
          Term.num (Installed.aid a)]) k] = 1 :=
  benchmark_root_hit_of_trace hm h haT k (dShared m).ret (SelectorReturn.retFormula_noParam gsC m)
    (SelectorReturn.retFormula_scope gsC m) ((benchmark_root_trace_shared m p a T k).mp hRet)

end Model

/-- On an ordinary source, truth of the shared return has the executable count semantics. -/
theorem shared_return_nat (m : List Bytes) (x : Frame) (a : ℕ)
    (hOrd : SelectorReturn.readBudgetP.eval ![wordnum x.1] = 0) :
    ((dShared m).ret).Holds (envM [wordnum x.1, wordnum x.2, a]) ↔
      Returns (dShared m).closedI m x a := by
  let d := dShared m
  let ρ := envM [wordnum x.1, wordnum x.2, a]
  have hModel := (SelectorReturn.holds_iff_model_of graphProvider_gsC m (wordnum x.1) (wordnum x.2) a).trans
    (SelectorReturn.ordinary_ret_model graphProvider_gsC ρ hOrd m)
  let data := RunProg.rawRunData d.vf gsC m (wordnum d.ret.encode) (wordnum x.1) (wordnum x.2)
  have hTrace : d.ret.Holds ρ ↔ ∃ n, (RunProg.trCP .closed).eval ![data, n, a] = 1 := by
    simpa only [ρ, envM, List.getD_cons_zero, List.getD_cons_succ, TrialC.fcast_nat,
      d, dShared, dC, returnDataM, data, RunProg.rawRunData, ElabProg.checkData] using hModel
  rw [hTrace]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨ha, hm, h⟩ := (RunProg.trCP_nat .closed m x d.vf d.ret gsC
      (SelectorReturn.retFormula_noParam gsC m) n a).mp hn
    exact (returns_iff_iterate d.closedI m x a).mpr ⟨ha, hm, n, h⟩
  · intro h
    obtain ⟨ha, hm, n, hn⟩ := (returns_iff_iterate d.closedI m x a).mp h
    exact ⟨n, (RunProg.trCP_nat .closed m x d.vf d.ret gsC
      (SelectorReturn.retFormula_noParam gsC m) n a).mpr ⟨ha, hm, hn⟩⟩

theorem readBudgetP_ladder_nat (l : List Bytes) (k : ℕ) :
    SelectorReturn.readBudgetP.eval ![wordnum (ladder k l)] = 0 := by
  simpa only [TrialC.fcast_nat, LadderProg.ladderP_nat] using readBudgetP_ladder (M := ℕ) l k

theorem readBudgetP_opponent_nat (p a : Bytes) (T : Tree Bytes Bytes) (k : ℕ) :
    SelectorReturn.readBudgetP.eval ![wordnum (opponent p a T k)] = 0 := by
  simpa only [templatePrintP_nat, Abstract.opponent_eq] using
    readBudgetP_opponent (M := ℕ) p a T k

theorem shared_returns_of_true {m : List Bytes} {x : Frame} {a : ℕ}
    (hOrd : SelectorReturn.readBudgetP.eval ![wordnum x.1] = 0)
    (h : (queryX (dShared m).ret x a).True') : Returns (dShared m).closedI m x a := by
  unfold Formula.True' queryX at h
  rw [Abstract.holds_many_env _ _ _ (SelectorReturn.retFormula_scope gsC m)] at h
  simp only [List.map_cons, List.map_nil, Abstract.value_name, Abstract.value_num] at h
  exact (shared_return_nat m x a hOrd).mp h

/-- A nondefault ladder return certifies its ordinary partner's matching return. -/
theorem shared_partner_of_ladder {m : List Bytes} (hm : Installed.menugood m = true)
    (k : ℕ) (t a : Bytes) (ha : a ∈ m.dropLast)
    (hOrd : SelectorReturn.readBudgetP.eval ![wordnum t] = 0)
    (h : a ∈ returnSet (dShared m).closedI m (ladder k m, t)) :
    a ∈ returnSet (dShared m).closedI m (t, ladder k m) := by
  let d := dShared m
  let I := d.closedI
  have hI : I ∈ principal d.vf gsC d.ret := List.mem_cons_self
  rw [Abstract.actionAdequacy I m hm (Abstract.rejectsShort_closed _ _ _ _)] at h
  obtain ⟨_, w, hw⟩ := Abstract.ladderMap_accepts hm ha h.symm
  have hJoint := Abstract.sound_principal hI groundSpec_gsC (Verifier.verifierSpec_closed gsC)
    _ w _ (Abstract.search_spec hw)
  exact ⟨List.mem_of_mem_dropLast ha, shared_returns_of_true hOrd hJoint.2⟩

/-- The ladder's label test preserves the first accepted joint goal at the shared code. -/
theorem shared_ladderMap_first_joint {m : List Bytes} (hm : Installed.menugood m = true)
    (k : ℕ) (x : Frame) :
    let d := dShared m
    ladderMap d.closedI m k x =
      (m.dropLast.find? fun a => (search d.closedI x k (queryJ d.ret x (Installed.aid a))).isSome
        ).getD (dflt m) := by
  let d := dShared m
  let I := d.closedI
  have hI : I ∈ principal d.vf gsC d.ret := List.mem_cons_self
  change ladderMap I m k x = _
  rw [Abstract.ladderMap_eq]
  congr 1
  apply List.find?_congr
  intro a ha
  change (decide (a ∈ Guest.ret m x.2) && (search I x k (queryJ I.ret x (Installed.aid a))).isSome) =
    (search I x k (queryJ I.ret x (Installed.aid a))).isSome
  cases hw : search I x k (queryJ I.ret x (Installed.aid a)) with
  | none => simp
  | some w =>
    have hMem := List.mem_of_mem_dropLast ha
    have hLabel : a ∈ Guest.ret m x.2 := by
      cases hRead : Selector.readBudget x.2 with
      | none =>
        have hOrd : SelectorReturn.readBudgetP.eval ![wordnum x.2] = 0 := by
          rw [SelectorReturn.readBudgetP_nat, hRead]
          rfl
        have hJoint := Abstract.sound_principal hI groundSpec_gsC (Verifier.verifierSpec_closed gsC)
          x w _ (Abstract.search_spec hw)
        exact Abstract.retSoundness I m hm x.2 x.1 ⟨hMem, shared_returns_of_true hOrd hJoint.2⟩
      | some j =>
        rw [Selector.source_of_readBudget hRead, Selector.ret_source]
        exact hMem
    simp [hLabel]

/-- Every nondefault return of the CDE ladder gives its partner a matching return in the
extended interpreter, including when the partner is itself a selector. -/
@[headline] theorem shared_ladder_protection (k : ℕ) (t a : Bytes)
    (ha : a ∈ Selector.menu.dropLast)
    (h : a ∈ returnSet (dShared Selector.menu).closedI Selector.menu (ladder k Selector.menu, t)) :
    (SelectorReturn.language gsC).Returns (t, ladder k Selector.menu) (Installed.aid a) := by
  let d := dShared Selector.menu
  let I := d.closedI
  have hm : Installed.menugood Selector.menu = true := by decide
  have hI : I ∈ principal d.vf gsC d.ret := List.mem_cons_self
  rw [Abstract.actionAdequacy I Selector.menu hm (Abstract.rejectsShort_closed _ _ _ _)] at h
  obtain ⟨_, w, hw⟩ := Abstract.ladderMap_accepts hm ha h.symm
  have hJoint := Abstract.sound_principal hI groundSpec_gsC (Verifier.verifierSpec_closed gsC)
    _ w _ (Abstract.search_spec hw)
  exact Selector.Language.returns_of_true (SelectorReturn.returnSpec graphProvider_gsC) hJoint.2

/-- A standard first-return trace of an ordinary source gives an exact PA proof at the
shared return predicate. -/
theorem proof_of_standard_shared_return (m : List Bytes) (x : Frame) (a : ℕ)
    (hOrd : SelectorReturn.readBudgetP.eval ![wordnum x.1] = 0)
    (h : Returns (dShared m).closedI m x a) : (dShared m).Thm (queryX (dShared m).ret x a) := by
  let d := dShared m
  let args := [name x.1, name x.2, Term.num a]
  have hScope := SelectorReturn.retFormula_scope gsC m
  have hParam := SelectorReturn.retFormula_noParam gsC m
  obtain ⟨ha, hm, n, hn⟩ := (returns_iff_iterate d.closedI m x a).mp h
  have hTrace := (RunProg.trCP_nat .closed m x d.vf d.ret gsC hParam n a).mpr ⟨ha, hm, hn⟩
  change d.Thm (d.ret.many args)
  apply (thm_iff (d := d) rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC (Lob.Formula.noParam_many hParam (by simp [args]))
    (Nat.le_zero.mp (Lob.Formula.scope_many_le hScope (by simp [args, Term.scope_num]))) ?_
  intro M _ _
  rw [sat_many_env _ _ _ _ hScope]
  simp only [args, List.map_cons, List.map_nil, tval_num,
    tval_ground graphProvider_gsC _ (Lob.Term.scope_name _) (Lob.Term.noParam_name _),
    teval, Abstract.value_name]
  let ρ := envM [(wordnum x.1 : M), (wordnum x.2 : M), (a : M)]
  have hRead : SelectorReturn.readBudgetP.eval ![ρ 0] = 0 := by
    change SelectorReturn.readBudgetP.eval ![(wordnum x.1 : M)] = 0
    rw [← InstProg.eval_cast₁, hOrd, Nat.cast_zero]
  apply (SelectorReturn.ordinary_ret_model graphProvider_gsC ρ hRead m).mpr
  refine ⟨(n : M), ?_⟩
  have hCast := congrArg (fun v : ℕ => (v : M)) hTrace
  rw [← LadderProg.eval_cast₃, Nat.cast_one] at hCast
  simpa only [d, dShared, dC, ρ, envM, List.getD_cons_zero, List.getD_cons_succ, StepProg.runData,
    returnDataM, ElabProg.checkData, ElabProg.frameCode, nat_cast_pair] using hCast

/-- Two orders with the same first action have the half-budget premise for the shared code. -/
theorem ladderExchange_shared {m : List Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) : LadderExchangePremise (dShared m) m := by
  apply ladderExchange_of (dShared m).ret (SelectorReturn.retFormula_noParam gsC m)
    (SelectorReturn.retFormula_scope gsC m)
  intro M _ _ l r a hl hr ha k w hw hChk
  exact (ladder_first_search_shared_model hm hm2 hl hr ha k).mpr ⟨w, hw, hChk⟩

/-- A single cutoff serves every pair of orders with the same first action at the shared code. -/
theorem ladder_common_first_cutoff_shared {m : List Bytes} (hm : Installed.menugood m = true)
    (hm2 : 2 ≤ m.length) :
    ∃ K, ∀ k, K < k → ∀ l r a, l.Perm m → r.Perm m → l.head? = some a → r.head? = some a →
      Coordinates (dShared m).closedI m (ladder k l) (ladder k r) a :=
  Lob.corollary20 _ m (certLaws_dShared m) hm hm2 (ladderExchange_shared hm hm2)

/-- The half-budget premise for the matching ladder and tree at the selector's return code. -/
theorem firstEligible_sharedPremise {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (h : Lob.FirstEligible m p i T) :
    Premise8 (dShared m) (dShared m).ret (templateFrame m p (act m i) T) (act m i) := by
  let R := (dShared m).ret
  have hParam : R.noParam = true := SelectorReturn.retFormula_noParam gsC m
  have hScope : R.scope ≤ 3 := SelectorReturn.retFormula_scope gsC m
  apply firstEligible_closedPremise_of (m := m) (p := p) (i := i) (T := T) R hParam hScope
  intro M _ _ k w v
  dsimp only
  intro hw hv hW hV
  refine firstEligible_return_of_checks_of hm h k w v hw hv R hParam hScope ?_ hW hV
  dsimp only
  intro s t hPair
  let ρ := envM [s, t, (Installed.aid (act m i) : M)]
  have hOrdinary : SelectorReturn.readBudgetP.eval ![ρ 0] = 0 := by
    change SelectorReturn.readBudgetP.eval ![s] = 0
    rcases hPair with ⟨hL, _⟩ | ⟨hL, _⟩
    · rw [hL]
      exact readBudgetP_ladder m k
    · rw [hL]
      exact readBudgetP_opponent p (act m i) T k
  exact SelectorReturn.ordinary_ret_model graphProvider_gsC ρ hOrdinary m

/-- A matching ladder and tree coordinate on a tail using the selector's literal search goals.
Both shortest certificates satisfy the logarithmic length bounds on that same tail. -/
theorem firstEligible_tail_shared {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (h : Lob.FirstEligible m p i T) :
    ∃ K c C : ℕ, 0 < c ∧ ∀ k, K < k →
      let d := dShared m
      let x := templateFrame m p (act m i) T k
      Coordinates d.closedI m x.1 x.2 (act m i) ∧
      ∃ w₁ w₂,
        search d.closedI x k (queryJ d.ret x (Installed.aid (act m i))) = some w₁ ∧
        search d.closedI x.swap k (queryY d.ret x.swap (Installed.aid (act m i))) = some w₂ ∧
        ell k ≤ c * w₁.length ∧ w₁.length ≤ C * ell k ∧
        ell k ≤ c * w₂.length ∧ w₂.length ≤ C * ell k := by
  obtain ⟨K, c, C, hc, hWords⟩ :=
    Lob.shortest_template_words (certLaws_dShared m) (firstEligible_sharedPremise hm h)
  refine ⟨K, c, C, hc, fun k hk => ?_⟩
  obtain ⟨w₁, w₂, hw₁, hw₂, hLen⟩ := hWords k hk
  exact ⟨Lob.coordinates_firstEligible hm (Abstract.rejectsShort_closed _ _ _ _) h (k := k)
    (Option.isSome_iff_exists.mpr ⟨w₁, hw₁⟩) (Option.isSome_iff_exists.mpr ⟨w₂, hw₂⟩),
    w₁, w₂, hw₁, hw₂, hLen⟩

/-- A recognized opponent coordinates with the ladder beyond the cutoff for its shared goals. -/
theorem closed_tail_shared {m : List Bytes} (hm : Installed.menugood m = true)
    {p : Bytes} {i : ℕ} {T : Tree Bytes Bytes} (h : Recognized m p i T) :
    ∃ K, ∀ k, K < k →
      Coordinates (dShared m).closedI m (ladder k m) (opponent p (act m i) T k) (act m i) := by
  obtain ⟨K, _, _, _, hTail⟩ := firstEligible_tail_shared hm (Lob.FirstEligible.ofRecognized hm h)
  exact ⟨K, fun k hk => (hTail k hk).1⟩

end CDEBot.Install
