import CDEBot.Install.SearchFailure
import CDEBot.Arith.LadderModel
import CDEBot.Arith.LiteralRetraction

/-! Exact-end PA certificates for standard closed return traces. -/

namespace CDEBot.Install

open CDEBot.Arith CDEBot.Bytes CDEBot.Claims CDEBot.Interpreter CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

private def certInstanceArgs (code : ℕ) : List Term := [.var 0, .inst (Term.num code) (.var 1)]

/-- An unbounded certificate with the literal budget instance as its end. -/
noncomputable def certifiedAt (F : Formula) : Formula :=
  .ex ((Verifier.verifier false gsC).many (certInstanceArgs (wordnum F.encode)))

private theorem certInstance_shape (vf : Formula) (hn : vf.noParam = true) (hs : vf.scope ≤ 2)
    (code : ℕ) : (Formula.ex (vf.many (certInstanceArgs code))).noParam = true ∧
      (Formula.ex (vf.many (certInstanceArgs code))).scope ≤ 1 := by
  have hN : (vf.many (certInstanceArgs code)).noParam = true :=
    Lob.Formula.noParam_many (args := certInstanceArgs code) hn (by simp [certInstanceArgs, Term.noParam])
  have hS : (vf.many (certInstanceArgs code)).scope ≤ 2 :=
    Lob.Formula.scope_many_le (B := 2) (args := certInstanceArgs code) hs
      (by simp [certInstanceArgs, Term.scope, Term.scope_num])
  exact ⟨hN, Nat.sub_le_sub_right hS 1⟩

theorem certifiedAt_shape (F : Formula) : (certifiedAt F).noParam = true ∧ (certifiedAt F).scope ≤ 1 :=
  certInstance_shape (Verifier.verifier false gsC) (Verifier.verifier_noParam false gsC)
    (Verifier.verifier_scope false gsC) (wordnum F.encode)

theorem sat_certifiedAt {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {F : Formula} (hF : F.noParam = true) (k : M) (ρ : ℕ → M) :
    sat (provOps M gsC) (cons k ρ) (certifiedAt F) ↔
      ∃ w, (CertProg.checkCP false (TrProg.gsCode gsC)).eval
        ![(wordnum (Verifier.verifier false gsC).encode : M), w, CertProg.atM F k] = 1 := by
  simp only [certifiedAt, sat]
  apply exists_congr
  intro w
  have hs : (Verifier.verifier false gsC).scope ≤ (certInstanceArgs (wordnum F.encode)).length :=
    Verifier.verifier_scope false gsC
  rw [sat_many_env _ _ _ _ hs, (Verifier.verifierIff graphProvider_gsC M).iff]
  simp only [certInstanceArgs, envM, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    tval, cons_zero, cons_succ, tval_num, Verifier.provOps_inst graphProvider_gsC concreteOps_gsC,
    CertProg.instM_cast_atM hF]

/-- The concrete count witness supplies an object-language PA proof of its exact return
query. The same natural count witnesses the return in every model of PA. -/
theorem proof_of_standard_trace (m : List Bytes) (x : Frame) (n a : ℕ)
    (h : (RunProg.trCP .closed).eval
      ![RunProg.rawRunData (dC m).vf gsC m (wordnum (dC m).ret.encode)
        (wordnum x.1) (wordnum x.2), n, a] = 1) :
    (dC m).Thm (queryX (dC m).ret x a) := by
  let d := dC m
  let args := [name x.1, name x.2, Term.num a]
  have hs := retFormula_scope .closed d.vf gsC m
  have hn := retFormula_noParam .closed d.vf gsC m
  change d.Thm (d.ret.many args)
  apply (thm_iff rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC (Lob.Formula.noParam_many hn (by simp [args]))
    (Nat.le_zero.mp (Lob.Formula.scope_many_le hs (by simp [args, Term.scope_num]))) ?_
  intro M _ _
  rw [sat_many_env _ _ _ _ hs]
  change sat (provOps M gsC) _ (retFormula .closed d.vf gsC m)
  rw [(retIff graphProvider_gsC M .closed d.vf m).iff_]
  refine ⟨(n : M), ?_⟩
  have hc := congrArg (fun v : ℕ => (v : M)) h
  rw [← LadderProg.eval_cast₃, Nat.cast_one] at hc
  simpa only [d, dC, args, List.map_cons, List.map_nil, envM, List.getD_cons_zero,
    List.getD_cons_succ, tval_num,
    tval_ground graphProvider_gsC _ (Lob.Term.scope_name _) (Lob.Term.noParam_name _),
    teval, Abstract.value_name, RunProg.rawRunData, ElabProg.checkData, returnDataM,
    nat_cast_pair] using hc

/-- Any standard first-return trace yields a proof of its ground return sentence. -/
theorem proof_of_standard_return (m : List Bytes) (x : Frame) (a : ℕ)
    (h : Returns (dC m).closedI m x a) :
    (dC m).Thm (queryX (dC m).ret x a) := by
  let d := dC m
  obtain ⟨ha, hm, n, hn⟩ := (returns_iff_iterate d.closedI m x a).mp h
  apply proof_of_standard_trace m x n a
  exact (RunProg.trCP_codes_nat .closed m d.vf d.ret gsC
    (retFormula_noParam .closed d.vf gsC m) (wordnum x.1) (wordnum x.2) n a).mpr
    ⟨x.1, x.2, decodeWord_wordnum _, decodeWord_wordnum _, ha, hm, hn⟩

/-- A standard count also certifies the literal budget instance of a fixed unary
return template, with its source terms left in the certificate's conclusion. -/
theorem proof_of_standard_template_trace (m : List Bytes) {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1)
    (k n a : ℕ)
    (h : (RunProg.trCP .closed).eval
      ![RunProg.rawRunData (dC m).vf gsC m (wordnum (dC m).ret.encode)
        (U.value (env [k])) (W.value (env [k])), n, a] = 1) :
    let Z := (dC m).ret.many [U, W, Term.num a]
    (dC m).Thm (Z.instantiate (Term.num k)) := by
  let d := dC m
  let Z := d.ret.many [U, W, Term.num a]
  have hR := retFormula_scope .closed d.vf gsC m
  have hZn : Z.noParam = true := Lob.Formula.noParam_many (retFormula_noParam .closed d.vf gsC m)
    (by simp [hU.1, hW.1])
  have hZs : Z.scope ≤ 1 := Lob.Formula.scope_many_le hR (by simp [hU.2, hW.2])
  apply (thm_iff rfl).mpr
  refine paThm_tr_of_sat graphProvider_gsC (Lob.Formula.noParam_instantiate hZn (by simp))
    (Nat.le_zero.mp (Lob.Formula.scope_instantiate_le (B := 0) hZs (Term.scope_num k))) ?_
  intro M _ _
  rw [sat_instantiate, tval_num]
  change sat (provOps M gsC) (cons (k : M) (fun _ => 0)) (d.ret.many [U, W, Term.num a])
  rw [sat_many_env _ _ _ _ hR]
  change sat (provOps M gsC) _ (retFormula .closed d.vf gsC m)
  rw [(retIff graphProvider_gsC M .closed d.vf m).iff_]
  refine ⟨(n : M), ?_⟩
  have hEnv (i : ℕ) : cons (k : M) (fun _ => 0) i = (env [k] i : M) := by
    cases i <;> simp [env, cons]
  have hValue := Verifier.tval_cast graphProvider_gsC (env [k]) _ hEnv
  have hc := congrArg (fun v : ℕ => (v : M)) h
  rw [← LadderProg.eval_cast₃, Nat.cast_one] at hc
  simpa only [d, dC, List.map_cons, List.map_nil, envM, List.getD_cons_zero, List.getD_cons_succ,
    tval_num, hValue, Abstract.value_num, RunProg.rawRunData, ElabProg.checkData, returnDataM,
    nat_cast_pair] using hc

/-- Enumerate checked raw proof payloads by finite length, then wrap the first proof found
as a closed certificate with the requested literal end. -/
def traceCertificateAt (F : Formula) (bound : ℕ) : Option Bytes :=
  ((bytesUpTo bound).find? fun p => payload p (tr gsC F).lower).map (baseWord F)

private theorem traceCertificateAt_of_proof {m : List Bytes} {F : Formula}
    (hs : F.scope = 0) (hn : F.noParam = true) (h : (dC m).Thm F) :
    ∀ x : Frame, ∃ bound w, traceCertificateAt F bound = some w ∧
      (dC m).closedI.decode x w = some F := by
  intro x
  obtain ⟨p, hp⟩ := (certLaws_dC m).base hs hn h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨p, Lob.mem_bytesUpTo _ _ le_rfl, hp⟩ :
      ((bytesUpTo p.length).find? fun q => payload q (tr gsC F).lower).isSome)
  have hPayload : payload q (tr gsC F).lower = true := List.find?_some
    (p := fun q => payload q (tr gsC F).lower) hq
  refine ⟨p.length, baseWord F q, ?_, Lob.decode_baseWord hs hn hPayload⟩
  simp [traceCertificateAt, hq]

/-- For an accepting standard count witness, exact-end certificate search terminates.
There is no length restriction from the encounter budget on the returned word. -/
@[headline] theorem traceCertificateAt_complete (m : List Bytes) (x : Frame) (n a : ℕ)
    (h : (RunProg.trCP .closed).eval
      ![RunProg.rawRunData (dC m).vf gsC m (wordnum (dC m).ret.encode)
        (wordnum x.1) (wordnum x.2), n, a] = 1) :
    ∃ bound w, traceCertificateAt (queryX (dC m).ret x a) bound = some w ∧
      (dC m).closedI.decode x w = some (queryX (dC m).ret x a) := by
  let d := dC m
  let F := queryX d.ret x a
  let args := [name x.1, name x.2, Term.num a]
  have hs : F.scope = 0 := Nat.le_zero.mp (Lob.Formula.scope_many_le
    (retFormula_scope .closed d.vf gsC m) (by simp [Term.scope_num]))
  have hn : F.noParam = true := Lob.queryX_noParam (retFormula_noParam .closed d.vf gsC m) x a
  exact traceCertificateAt_of_proof hs hn (proof_of_standard_trace m x n a h) x

/-- Exact-end certificate search also terminates for a standard returning instance
of a unary return template. -/
theorem traceCertificateAt_template_complete (m : List Bytes) {U W : Term}
    (hU : U.noParam = true ∧ U.scope ≤ 1) (hW : W.noParam = true ∧ W.scope ≤ 1)
    (k n a : ℕ)
    (h : (RunProg.trCP .closed).eval
      ![RunProg.rawRunData (dC m).vf gsC m (wordnum (dC m).ret.encode)
        (U.value (env [k])) (W.value (env [k])), n, a] = 1) :
    let F := ((dC m).ret.many [U, W, Term.num a]).instantiate (Term.num k)
    ∀ x : Frame, ∃ bound w, traceCertificateAt F bound = some w ∧
      (dC m).closedI.decode x w = some F := by
  let Z := (dC m).ret.many [U, W, Term.num a]
  have hZn : Z.noParam = true := Lob.Formula.noParam_many
    (retFormula_noParam .closed (dC m).vf gsC m) (by simp [hU.1, hW.1])
  have hZs : Z.scope ≤ 1 := Lob.Formula.scope_many_le
    (retFormula_scope .closed (dC m).vf gsC m) (by simp [hU.2, hW.2])
  exact traceCertificateAt_of_proof
    (Nat.le_zero.mp (Lob.Formula.scope_instantiate_le (B := 0) hZs (Term.scope_num k)))
    (Lob.Formula.noParam_instantiate hZn (by simp))
    (proof_of_standard_template_trace m hU hW k n a h)

end CDEBot.Install
