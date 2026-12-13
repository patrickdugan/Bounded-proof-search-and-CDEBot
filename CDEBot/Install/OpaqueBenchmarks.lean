import CDEBot.Arith.RegisterExecution
import CDEBot.Arith.RegisterNames
import CDEBot.Arith.SelectorRuleProof
import CDEBot.Install.SharedReturn

/-!
# The selector against the register benchmarks

The selector and the compiled DUPOC, EUPOD and CUPOD register programs of Proposition 4.3.

* `register_benchmark_model`: in every model of PA each compiled program returns its designated
  action on a bounded certificate and its fallback on exhaustion;
* `register_rule_certificate`: a fixed base word certifies the response rule of each program;
* `register_halfBudget_premise`: the half-budget premise (4) for each joint target;
* `register_benchmark_dovetail`: dovetailing finds a tail proof and computes a cutoff from it;
* `selector_register_outcomes`: the three pairs of returns above a single cutoff;
* `register_cupod_cooperates`: register CUPOD cooperates with every unconditional cooperator.
-/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Surface CDEBot.Interpreter
open CDEBot.Guest CDEBot.Guest.Selector
open CDEBot.Lob
open CDEBot.Guest.RegisterBenchmark (Benchmark)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open CertProg (checkCP atM)

attribute [local irreducible] checkCP Fn.eval gsC tr

/-- The cooperating or defecting branch of each benchmark, using the selector's action code. -/
def registerAction : Benchmark → Action
  | .dupoc => .coop
  | .eupod | .cupod => .defect

@[simp] theorem registerAction_id (b : Benchmark) : (registerAction b).id = b.success := by
  cases b <;> decide

private noncomputable def registerBody (b : Benchmark) : Fn 2 :=
  RegisterBenchmark.benchmarkP b (TrProg.gsCode gsC)
    (wordnum (dShared menu).vf.encode) (wordnum (dShared menu).ret.encode)

/-- The fixed, executable register prefix. Its source packs the variable budget as data. -/
noncomputable def registerProgram (b : Benchmark) : List RMInstr :=
  RegisterProg.compiledProgram (registerBody b)

private theorem registerProgram_eq (b : Benchmark) :
    registerProgram b = RegisterProg.compiledProgram (registerBody b) := rfl

attribute [local irreducible] registerProgram

noncomputable def registerSource (b : Benchmark) (k : ℕ) : Bytes :=
  Guest.RegisterBenchmark.source (registerProgram b) k

noncomputable def registerRule (b : Benchmark) (word : Bytes) : Rule :=
  ⟨registerAction b, Guest.RegisterBenchmark.sourceGuard (registerProgram b), word⟩

noncomputable def registerJoint (b : Benchmark) : Formula :=
  jointTemplate (dShared menu).ret selectorName (registerName (registerProgram b)) (registerAction b).id

noncomputable def registerIndividual (b : Benchmark) : Formula :=
  (dShared menu).ret.many [selectorName, registerName (registerProgram b), Term.num (registerAction b).id]

private theorem targetP_pair {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (r u v a : M) :
    SelectorLanguage.targetP.eval ![r, u, v, a] = GoalProg.queryXP.eval ![r, pair u v, a] := by
  simp only [SelectorLanguage.targetP, Fn.eval_call₃, Fn.eval_pr, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

attribute [local irreducible] SelectorLanguage.targetP

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem register_ordinary (program : List RMInstr) (k : M) :
    SelectorReturn.readBudgetP.eval ![RegisterBenchmark.sourceM program k] = 0 :=
  readBudgetP_other_prefix 82 b!"M:" (by decide) (decimal_word _).1

private theorem register_bounded_return (b : Benchmark) (k u : M) (hu : TrialC.IsWord u)
    {a : ℕ} (ha : a = b.success ∨ a = b.fallback)
    (hEval : (registerBody b).eval ![RegisterBenchmark.sourceM (registerProgram b) k, u] = (a : M)) :
    sat (provOps M gsC) (envM [RegisterBenchmark.sourceM (registerProgram b) k, u, (a : M)])
      (dShared menu).ret := by
  let d := dShared menu
  let v := RegisterBenchmark.sourceM (registerProgram b) k
  have hPos : 0 < a := by rcases ha with rfl | rfl <;> cases b <;> decide
  have hBound : a ≤ menu.length := by rcases ha with rfl | rfl <;> cases b <;> decide
  have hIdx : a - 1 < menu.length := by omega
  have hId : Installed.aid menu[a - 1] = a := by rcases ha with rfl | rfl <;> cases b <;> rfl
  have hCompiled : (registerBody b).eval
      ![RegisterBenchmark.sourceM (RegisterProg.compiledProgram (registerBody b)) k, u] = (a : M) := by
    simpa only [registerProgram_eq] using hEval
  obtain ⟨n, hRun⟩ := RegisterProg.compiled_halt d.vf d.ret gsC menu (registerBody b) k u hPos hIdx hCompiled
  apply sat_shared_of_halt menu v u n (a : M) (register_ordinary _ k) (RegisterBenchmark.sourceM_word _ k)
    hu (Nat.cast_pos.mpr hPos) (Nat.cast_le.mpr hBound)
  change RunProg.iterM .closed n (returnDataM d.vf gsC menu (wordnum d.ret.encode : M) v u)
    (pair 0 0) = pair 5 (a : M)
  simpa only [v, registerProgram_eq, hId] using hRun

private def responseHit (b : Benchmark) (k u v : M) : Prop :=
  ∃ w : M, TrialC.wlen w ≤ k ∧ (checkCP false (TrProg.gsCode gsC)).eval
    ![(wordnum (dShared menu).vf.encode : M), w,
      GoalProg.queryXP.eval ![(wordnum (dShared menu).ret.encode : M), pair u v, (b.success : M)]] = 1

/-- Each compiled prefix halts at its designated action upon finding a bounded certificate, and
at its designated fallback on exhaustion, for every partner and every model budget. -/
@[headline] theorem register_benchmark_model (b : Benchmark) (k u : M) (hu : TrialC.IsWord u) :
    let v := RegisterBenchmark.sourceM (registerProgram b) k
    (responseHit b k u v → sat (provOps M gsC) (envM [v, u, (b.success : M)]) (dShared menu).ret) ∧
      (¬ responseHit b k u v → sat (provOps M gsC) (envM [v, u, (b.fallback : M)]) (dShared menu).ret) := by
  let d := dShared menu
  let v := RegisterBenchmark.sourceM (registerProgram b) k
  have hResponse := RegisterBenchmark.responseP_model (TrProg.gsCode gsC)
    (wordnum d.vf.encode) (wordnum d.ret.encode) b.success b.fallback v u k
    (RegisterBenchmark.budgetP_sourceM _ k)
  constructor
  · intro h
    have hEval : (registerBody b).eval ![v, u] = (b.success : M) := hResponse.1 h
    exact register_bounded_return b k u hu (Or.inl rfl) hEval
  · intro h
    have hEval : (registerBody b).eval ![v, u] = (b.fallback : M) := hResponse.2 h
    exact register_bounded_return b k u hu (Or.inr rfl) hEval

end Model

/-- A fixed base word certifies the exact guarded response of each compiled benchmark. -/
@[headline] theorem register_rule_certificate (b : Benchmark) :
    ∃ p, (SelectorReturn.language gsC).valid (registerRule b p) = true := by
  apply SelectorReturn.fixed_rule_of_response (registerAction b) _
    (Guest.RegisterBenchmark.sourceGuard_shape (registerProgram b))
  intro M _ _ k u v ρ hu _ hGuard hHit
  obtain ⟨_, hv⟩ := (RegisterBenchmark.sourceGuard_model (registerProgram b) k u v).mp hGuard
  subst v
  have h := (SelectorLanguage.sat_individualHit_iff graphProvider_gsC concreteOps_gsC
    (SelectorReturn.retFormula gsC) (registerAction b) k u (RegisterBenchmark.sourceM (registerProgram b) k)).mp hHit
  rw [registerAction_id]
  apply (register_benchmark_model b k u hu).1
  simpa only [responseHit, registerAction_id, targetP_pair, dShared, dC] using h

private theorem register_goal_shapes (b : Benchmark) :
    ((registerJoint b).noParam = true ∧ (registerJoint b).scope ≤ 1) ∧
      ((registerIndividual b).noParam = true ∧ (registerIndividual b).scope ≤ 1) := by
  let R := (dShared menu).ret
  let U := selectorName
  let W := registerName (registerProgram b)
  let a := (registerAction b).id
  have hR := SelectorReturn.retFormula_scope gsC
  have hN := SelectorReturn.retFormula_noParam gsC
  have hU := selectorName_shape
  have hW := registerName_shape (registerProgram b)
  have h12 : (R.many [U, W, Term.num a]).noParam = true ∧ (R.many [U, W, Term.num a]).scope ≤ 1 :=
    ⟨Lob.Formula.noParam_many hN (by simp [U, W, hU.1, hW.1]),
      Lob.Formula.scope_many_le hR (by simp [U, W, hU.2, hW.2])⟩
  have h21 : (R.many [W, U, Term.num a]).noParam = true ∧ (R.many [W, U, Term.num a]).scope ≤ 1 :=
    ⟨Lob.Formula.noParam_many hN (by simp [U, W, hU.1, hW.1]),
      Lob.Formula.scope_many_le hR (by simp [U, W, hU.2, hW.2])⟩
  exact ⟨⟨Bool.and_eq_true_iff.mpr ⟨h12.1, h21.1⟩, Nat.max_le.mpr ⟨h12.2, h21.2⟩⟩, h12⟩

private theorem register_joint_instance (b : Benchmark) {k : ℕ} (hk : 0 < k) :
    (registerJoint b).instantiate (Term.num k) =
      queryJ (dShared menu).ret (Selector.source k, registerSource b k) (registerAction b).id :=
  jointTemplate_instance_of_names (SelectorReturn.retFormula_scope gsC) k (registerAction b).id
    (selectorName_subst k) (registerName_subst (registerProgram b) hk)

private theorem sat_joint_names {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (o : Ops M) (ρ : ℕ → M) (R : Formula) (hScope : R.scope ≤ 3) (U W : Term)
    (u v : M) (hU : tval o ρ U = u) (hW : tval o ρ W = v) (a : ℕ) :
    sat o ρ (jointTemplate R U W a) ↔
      sat o (envM [u, v, (a : M)]) R ∧ sat o (envM [v, u, (a : M)]) R := by
  change (sat o ρ (R.many [U, W, Term.num a]) ∧ sat o ρ (R.many [W, U, Term.num a])) ↔ _
  rw [sat_many_env o ρ [U, W, Term.num a] R hScope, sat_many_env o ρ [W, U, Term.num a] R hScope]
  simp only [List.map_cons, List.map_nil, hU, hW, tval_num]

private theorem register_joint_truth {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (b : Benchmark) (k : M) :
    let u := SelectorReturn.sourceM k
    let v := RegisterBenchmark.sourceM (registerProgram b) k
    let a := ((registerAction b).id : M)
    let o := provOps M gsC
    let R := (dShared menu).ret
    sat o (cons k (fun _ => 0)) (registerJoint b) ↔
      sat o (envM [u, v, a]) R ∧ sat o (envM [v, u, a]) R := by
  let ρ := cons k (fun _ => (0 : M))
  have hVal := RegisterBenchmark.sourceTerm_value (registerProgram b) (.var 0) ρ
  change tval (provOps M gsC) ρ (registerName (registerProgram b)) =
    RegisterBenchmark.sourceM (registerProgram b) k at hVal
  exact sat_joint_names (provOps M gsC) ρ (dShared menu).ret (SelectorReturn.retFormula_scope gsC)
    selectorName (registerName (registerProgram b)) _ _ (selectorName_value k) hVal (registerAction b).id

private theorem halfBudget_premise_of_model (m : List Bytes) (P : Formula) (K : ℕ)
    (hP : P.noParam = true ∧ P.scope ≤ 1)
    (hModel : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], ∀ k w : M,
      (K : M) < k → TrialC.wlen w ≤ k / 2 →
      (checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (dShared m).vf.encode : M), w, atM P k] = 1 →
      sat (provOps M gsC) (cons k (fun _ => 0)) P) :
    (dShared m).Thm (tailForm K (.imp (boxHalf (dShared m).vf P) P)) := by
  let vf := (dShared m).vf
  have hVn : vf.noParam = true := Verifier.verifier_noParam false gsC
  have hVs : vf.scope ≤ 2 := Verifier.verifier_scope false gsC
  let premise := Formula.imp (boxHalf vf P) P
  have hN : premise.noParam = true := Bool.and_eq_true_iff.mpr ⟨Lob.boxDiv_noParam hVn P 2, hP.1⟩
  have hS : premise.scope ≤ 1 := Nat.max_le.mpr ⟨Lob.boxDiv_scope hVs P 2, hP.2⟩
  apply (thm_iff (d := dShared m) rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC (F := tailForm K premise)
    (Lob.tailForm_noParam hN K) (Lob.tailForm_scope hS K) ?_
  intro M _ _ k hAbove hSat
  let ρ : ℕ → M := fun _ => 0
  have hK : (K : M) < k := by simpa only [sat, tval_num, tval, cons_zero] using hAbove
  obtain ⟨w, hw, hChecked⟩ :=
    (Verifier.sat_boxDiv_iff graphProvider_gsC concreteOps_gsC
      (Verifier.verifierIff graphProvider_gsC M) hP.1 2 k ρ).mp hSat
  exact hModel M k w hK hw hChecked

/-- The PA half-budget premise for the two literal source names, with room for the fixed rule
and the projection certificate. -/
@[headline] theorem register_halfBudget_premise (b : Benchmark) (p : Bytes)
    (hValid : (SelectorReturn.language gsC).valid (registerRule b p) = true) :
    ∃ K : ℕ, (dShared menu).Thm (tailForm K (.imp (boxHalf (dShared menu).vf (registerJoint b))
      (registerJoint b))) := by
  let d := dShared menu
  let q := registerRule b p
  let P := registerJoint b
  let Q := registerIndividual b
  obtain ⟨hP, hQ⟩ := register_goal_shapes b
  have hImpS : (Formula.imp P Q).scope ≤ 1 := Nat.max_le.mpr ⟨hP.2, hQ.2⟩
  have hImpN : (Formula.imp P Q).noParam = true := Bool.and_eq_true_iff.mpr ⟨hP.1, hQ.1⟩
  have hProp : PropTaut (.imp P Q) := by
    intro val
    let other := d.ret.many [registerName (registerProgram b), selectorName, Term.num (registerAction b).id]
    change propVal val (.imp (.and Q other) Q) = true
    simp only [propVal]
    cases propVal val Q <;> simp
  obtain ⟨T, hProj⟩ := closed_transform_model (P := P) (Q := Q) menu hImpS hImpN hProp
  let K := max T q.encode.length
  refine ⟨K, halfBudget_premise_of_model menu P K hP ?_⟩
  intro M _ _ k w hK hw hChecked
  let u := SelectorReturn.sourceM k
  let v := RegisterBenchmark.sourceM (registerProgram b) k
  have hk : 0 < k := lt_of_le_of_lt zero_le hK
  have hT : (T : M) < k := (Nat.cast_le.mpr (le_max_left _ _)).trans_lt hK
  have hLen : (q.encode.length : M) ≤ k := (Nat.cast_le.mpr (le_max_right _ _)).trans hK.le
  obtain ⟨j, hj, hIndividual⟩ := hProj M k w hT hw hChecked
  have hCodes := query_codes_of_names d.ret
    (InstProg.fNoParam_of_noParam (SelectorReturn.retFormula_noParam gsC))
    (SelectorReturn.retFormula_scope gsC) selectorName (registerName (registerProgram b))
    selectorName_shape.2 (registerName_shape (registerProgram b)).2 u v k (registerAction b).id
    (selectorName_code k) (registerName_code _ k hk)
  have hCheckJ : (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum d.vf.encode : M), w,
        GoalProg.queryJP.eval ![(wordnum d.ret.encode : M), pair u v, ((registerAction b).id : M)]] = 1 := by
    rw [hCodes.2]
    exact hChecked
  have hCheckI : (checkCP false (TrProg.gsCode gsC)).eval
      ![(wordnum d.vf.encode : M), j,
        SelectorLanguage.targetP.eval ![(wordnum d.ret.encode : M), u, v, ((registerAction b).id : M)]] = 1 := by
    rw [targetP_pair, hCodes.1]
    exact hIndividual
  have hg := (RegisterBenchmark.sourceGuard_model (registerProgram b) k u v).mpr ⟨hk, rfl⟩
  exact (register_joint_truth b k).mpr
    (SelectorReturn.finite_selection_returns_of_checks q hValid k v w j
      (RegisterBenchmark.sourceM_word _ _) hLen hg (hw.trans (model_half_le k)) hj hCheckJ hCheckI)

private theorem selector_sound : Sound (SelectorReturn.language gsC).installation := by
  intro x w F hw
  exact Abstract.sound_principal (show (dShared menu).closedI ∈ principal
    (dShared menu).vf gsC (dShared menu).ret from List.mem_cons_self)
    groundSpec_gsC (Verifier.verifierSpec_closed gsC) x w F hw

/-- Compute the cutoff from a tail proof and its fixed instance-word printer. -/
def registerTailCutoff (F : Formula) (K : ℕ) (word : Bytes) : ℕ :=
  let cost := (Lob.tailPrinter F K word).lam
  max K (Scheme.thresh 1 cost.a cost.d)

private theorem registerTailWord_fits {F : Formula} {K : ℕ} {p : Bytes} {k : ℕ}
    (hk : registerTailCutoff F K p < k) : (tailWord F K p k).length ≤ k := by
  have h := Lob.lengthRecursion (Lob.tailPrinter F K p) k []
  rw [Lob.tailPrinter_eval] at h
  simp only [Cost.bound, Lob.tailPrinter_m, zero_mul, add_zero] at h
  let c := (Lob.tailPrinter F K p).lam
  have hc : Scheme.thresh 1 c.a c.d ≤ k := (le_max_right K _).trans hk.le
  have hLength := Lob.thresholds 1 c.a c.d k le_rfl hc
  rw [Nat.div_one] at hLength
  exact h.trans hLength

private theorem returns_of_bounded_word {L : Guest.Selector.Language} (hR : L.ReturnSpec)
    (hs : Sound L.installation) (x : Frame) (a k : ℕ) (w : Bytes) (hMember : w ∈ searchWords k)
    (hDec : L.installation.decode x w = some (queryJ L.ret x a)) :
    L.Returns x a ∧ L.Returns x.swap a := by
  obtain ⟨found, hFound⟩ := Option.isSome_iff_exists.mp (Abstract.search_of_mem hMember hDec)
  exact Selector.Language.returns_of_certificate hR hs (Abstract.search_spec hFound)

private theorem returns_of_tail_payload {L : Guest.Selector.Language} (hR : L.ReturnSpec)
    (hs : Sound L.installation) {P : Formula} (hP : P.noParam = true ∧ P.scope ≤ 1)
    {K k : ℕ} {p : Bytes} (hp : payload p (tr L.registry (tailForm K P)).lower = true)
    (hk : registerTailCutoff P K p < k) (x : Frame) (a : ℕ)
    (hInstance : P.instantiate (Term.num k) = queryJ L.ret x a) :
    L.Returns x a ∧ L.Returns x.swap a := by
  have hK : K < k := (le_max_left K _).trans_lt hk
  have hEnd := Lob.decode_tailWord (vf := L.verifier) hP.2 hP.1 hp hK
  rw [hInstance] at hEnd
  let w := tailWord P K p k
  have hPrint := Abstract.length_of_decode hEnd
  have hPos : 0 < w.length := (Nat.succ_pos _).trans_le hPrint
  have hMember : w ∈ searchWords k := Lob.mem_searchWords (Nat.zero_le K |>.trans_lt hK)
    (Lob.tailWord_printable P K p k) hPos (registerTailWord_fits hk)
  exact returns_of_bounded_word hR hs x a k w hMember hEnd

/-- At every budget above the computed cutoff for a lifted proof, the literal joint word fits
the selector search and certifies both executable returns. -/
theorem register_returns_from_tail (b : Benchmark) (K : ℕ) (p : Bytes)
    (hp : payload p (tr gsC (tailForm K (registerJoint b))).lower = true) (k : ℕ)
    (hk : registerTailCutoff (registerJoint b) K p < k) :
    let L := SelectorReturn.language gsC
    L.Returns (Selector.source k, registerSource b k) (registerAction b).id ∧
      L.Returns (registerSource b k, Selector.source k) (registerAction b).id :=
  returns_of_tail_payload (SelectorReturn.returnSpec graphProvider_gsC) selector_sound
    (register_goal_shapes b).1 hp hk (Selector.source k, registerSource b k) (registerAction b).id
    (register_joint_instance b ((Nat.zero_le _).trans_lt hk))

/-- Dovetailing finds a tail payload for each compiled encounter. Its instance printer
computes a cutoff from the first accepted pair. -/
@[headline] theorem register_benchmark_dovetail (b : Benchmark) : ∃ stage K p,
    dovetail gsC (registerJoint b) stage = some (K, p) ∧
    ∀ k > registerTailCutoff (registerJoint b) K p,
    let L := SelectorReturn.language gsC
    L.Returns (Selector.source k, registerSource b k) (registerAction b).id ∧
      L.Returns (registerSource b k, Selector.source k) (registerAction b).id := by
  obtain ⟨p, hp⟩ := register_rule_certificate b
  obtain ⟨K₀, hPremise⟩ := register_halfBudget_premise b p hp
  have hP := (register_goal_shapes b).1
  let d := dShared menu
  obtain ⟨K, hTail⟩ := Lob.halfBudget_tail (certLaws_dShared menu) hP.2 hP.1 hPremise
  obtain ⟨w, hw⟩ := (certLaws_dShared menu).base (Lob.tailForm_scope hP.2 K)
    (Lob.tailForm_noParam hP.1 K) hTail
  obtain ⟨K', p, hFound, hp⟩ := Lob.dovetail_complete hw
  exact ⟨K + w.length, K', p, hFound, register_returns_from_tail b K' p hp⟩

/-- Each compiled benchmark has a tail cutoff computed from the dovetailed proof. -/
theorem register_benchmark_tail (b : Benchmark) : ∃ K : ℕ, ∀ k > K,
    let L := SelectorReturn.language gsC
    L.Returns (Selector.source k, registerSource b k) (registerAction b).id ∧
      L.Returns (registerSource b k, Selector.source k) (registerAction b).id := by
  obtain ⟨_, K, p, _, hTail⟩ := register_benchmark_dovetail b
  exact ⟨registerTailCutoff (registerJoint b) K p, hTail⟩

/-- The three literal pairs of returns in Proposition 4.3 share a single cutoff. -/
@[headline] theorem selector_register_outcomes : ∃ K : ℕ, ∀ k > K,
    let L := SelectorReturn.language gsC
    (L.Returns (Selector.source k, registerSource .dupoc k) Action.coop.id ∧
      L.Returns (registerSource .dupoc k, Selector.source k) Action.coop.id) ∧
    (L.Returns (Selector.source k, registerSource .eupod k) Action.defect.id ∧
      L.Returns (registerSource .eupod k, Selector.source k) Action.defect.id) ∧
    (L.Returns (Selector.source k, registerSource .cupod k) Action.defect.id ∧
      L.Returns (registerSource .cupod k, Selector.source k) Action.defect.id) := by
  obtain ⟨D, hD⟩ := register_benchmark_tail .dupoc
  obtain ⟨E, hE⟩ := register_benchmark_tail .eupod
  obtain ⟨C, hC⟩ := register_benchmark_tail .cupod
  refine ⟨max D (max E C), fun k hk => ⟨hD k ((le_max_left _ _).trans_lt hk), ?_, ?_⟩⟩
  · exact hE k ((le_max_left E C).trans_lt ((le_max_right D _).trans_lt hk))
  · exact hC k ((le_max_right E C).trans_lt ((le_max_right D _).trans_lt hk))

/-- At every budget register CUPOD cooperates with any partner that always cooperates. -/
@[headline] theorem register_cupod_cooperates (cooperator : Bytes)
    (hCoop : ∀ t, (SelectorReturn.language gsC).Returns (cooperator, t) Action.coop.id) (k : ℕ) :
    (SelectorReturn.language gsC).Returns (registerSource .cupod k, cooperator) Action.coop.id := by
  let L := SelectorReturn.language gsC
  let d := dShared menu
  let v := registerSource .cupod k
  let u := cooperator
  let F := queryX d.ret (u, v) Action.defect.id
  have hNo := Selector.Language.no_defection_hit_of_cooperator
    (SelectorReturn.returnSpec graphProvider_gsC) selector_sound k (hCoop v)
  have hCast : RegisterBenchmark.sourceM (registerProgram .cupod) (k : ℕ) = wordnum v := by
    simpa only [v, registerSource, TrialC.fcast_nat] using
      RegisterBenchmark.sourceM_cast (M := ℕ) (registerProgram .cupod) k
  have hMiss : ¬ responseHit .cupod k (wordnum u) (wordnum v) := by
    intro h
    have hCode : GoalProg.queryXP.eval ![wordnum (dShared menu).ret.encode, pair (wordnum u) (wordnum v),
        Benchmark.cupod.success] = wordnum F.encode := GoalProg.queryXP_nat d.ret
      (SelectorReturn.retFormula_noParam gsC) (u, v) Action.defect.id
    unfold responseHit at h
    simp only [TrialC.fcast_nat] at h
    rw [hCode] at h
    have hReg := (BoundedSearch.scanP_hit (TrProg.gsCode gsC) k (wordnum d.vf.encode)
      (wordnum F.encode)).mpr h
    have hFound := (BoundedSearch.scanP_iff_search gsC d.ret F (v, u) k).mp hReg
    change (search L.installation (v, u) k F).isSome = true at hFound
    have hNone : search L.installation (v, u) k F = none := hNo
    simp only [hNone, Option.isSome_none, Bool.false_eq_true] at hFound
  have hu : TrialC.IsWord (wordnum u) := by
    simpa only [TrialC.fcast_nat] using (TrialC.isWord_cast (V := ℕ) u).1
  have hModel := (register_benchmark_model .cupod (M := ℕ) k (wordnum u) hu).2
  rw [hCast] at hModel
  have hSat : sat (provOps ℕ gsC) (envM [wordnum v, wordnum u, Action.coop.id]) d.ret := hModel hMiss
  exact (SelectorReturn.returnSpec graphProvider_gsC).2 (v, u) Action.coop.id |>.mp
    ((SelectorReturn.holds_iff_model graphProvider_gsC _ _ _).mpr hSat)

end CDEBot.Install
