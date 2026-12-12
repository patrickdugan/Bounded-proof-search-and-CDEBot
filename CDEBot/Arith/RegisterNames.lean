import CDEBot.Arith.RegisterBenchmark
import CDEBot.Arith.JointPrintModel
import CDEBot.Arith.SelectorReturn

/-! Literal names of the sources used by the register-program encounters. -/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Guest CDEBot.Surface
open CDEBot.Abstract (Block)
open CDEBot.Lob
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open InstProg (numcodeM tPrintM)
open TrialC (IsWord byteM wcat wlen isWord_cast isWord_wcat isWord_one)

private def selectorBlocks : List Block := [.hole b!"SELECT(" b!")"]

private theorem runs_one_class (b : UInt8) (tail : Bytes)
    (h : ∀ c ∈ b :: tail, (isDigit c == isDigit b) = true) :
    runs (b :: tail) = [b :: tail] := by
  rw [Abstract.runs_eq (e := b) rfl, Abstract.takeWhile_of_forall h, List.drop_length,
    Abstract.runs_nil]

private theorem selectorBlocks_ok : ∀ b ∈ selectorBlocks, b.Ok := by
  intro b h
  have he : b = .hole b!"SELECT(" b!")" := by simpa [selectorBlocks] using h
  subst b
  exact ⟨⟨b!"SELECT", 40, rfl, by decide⟩, ⟨41, [], rfl, by decide⟩⟩

/-- The selector name term with the budget in free slot zero. -/
def selectorName : Term := Selector.nameTemplate.plug [.inl (.var 0)]

/-- The register name term with the budget in free slot zero. -/
def registerName (program : List RMInstr) : Term := Guest.RegisterBenchmark.sourceTerm program (.var 0)

theorem selectorName_shape : selectorName.noParam = true ∧ selectorName.scope ≤ 1 :=
  templateName_shape selectorBlocks

private theorem appendBits_shape (width suffix : ℕ) :
    let t := Guest.RegisterBenchmark.appendBits (.var 0) width suffix
    t.noParam = true ∧ t.scope ≤ 1 := by
  induction width generalizing suffix with
  | zero => simp [Guest.RegisterBenchmark.appendBits, Term.noParam, Term.scope]
  | succ width ih =>
    obtain ⟨hn, hs⟩ := ih (suffix / 2)
    by_cases h : suffix % 2 = 1 <;>
      simp [Guest.RegisterBenchmark.appendBits, Term.two, Term.noParam, Term.scope, h, hn, hs]

theorem registerName_shape (program : List RMInstr) :
    (registerName program).noParam = true ∧ (registerName program).scope ≤ 1 := by
  obtain ⟨hn, hs⟩ := appendBits_shape (Guest.RegisterBenchmark.prefixBits program)
    (Guest.RegisterBenchmark.programNumber program 0)
  simp [registerName, Guest.RegisterBenchmark.sourceTerm, Term.noParam, Term.scope,
    Lob.Term.noParam_name, Lob.Term.scope_name, hn, hs]

theorem selectorName_subst (k : ℕ) : Term.subst 0 (Term.num k) 1 selectorName = name (Selector.source k) := by
  simpa only [selectorName, Selector.nameTemplate, selectorBlocks, Selector.source, List.flatMap_cons,
    List.flatMap_nil, Block.inst, List.append_nil] using tmpl_subst selectorBlocks k selectorBlocks_ok

private theorem appendBits_subst (k width suffix : ℕ) :
    Term.subst 0 (Term.num k) 1 (Guest.RegisterBenchmark.appendBits (.var 0) width suffix) =
      Guest.RegisterBenchmark.appendBits (Term.num k) width suffix := by
  induction width generalizing suffix with
  | zero => simp [Guest.RegisterBenchmark.appendBits, Term.subst, Term.bind, Formula.substVar, Term.shift]
  | succ width ih =>
    simp only [Guest.RegisterBenchmark.appendBits, Term.subst, Term.bind] at ih ⊢
    rw [ih]
    split <;> rfl

theorem registerName_subst (program : List RMInstr) {k : ℕ} (hk : 0 < k) :
    Term.subst 0 (Term.num k) 1 (registerName program) = name (Guest.RegisterBenchmark.source program k) := by
  let width := Guest.RegisterBenchmark.prefixBits program
  let suffix := Guest.RegisterBenchmark.programNumber program 0
  have hPrefix : Term.subst 0 (Term.num k) 1 (name b!"RM:") = name b!"RM:" :=
    Term.bind_closed (Lob.Term.scope_name _) _
  have hPrint := Guest.RegisterBenchmark.appendBits_num hk width suffix
    (Guest.RegisterBenchmark.programNumber_zero_lt program)
  have hName : name (Guest.RegisterBenchmark.source program k) =
      .cat (name b!"RM:") (.dec (Term.num (Guest.RegisterBenchmark.programNumber program k))) := by
    rw [Guest.RegisterBenchmark.source_name program hk]
    change Term.cat ((name b!"RM:").plug _) (.dec ((Guest.RegisterBenchmark.appendBits (.param 0) width suffix).plug _)) = _
    have hp : (name b!"RM:").plug [.inl (Term.num k)] = name b!"RM:" := by
      change (Abstract.nameFrom (Term.num 1) (runs b!"RM:")).plug _ = _
      rw [Abstract.plug_nameFrom, Abstract.plug_num]
      rfl
    rw [hp, Guest.RegisterBenchmark.appendBits_plug, show (Term.param 0).plug [.inl (Term.num k)] = Term.num k by
      simp [Term.plug, Term.bind, Term.shift, Abstract.bind_num], hPrint,
      ← Guest.RegisterBenchmark.programNumber_affine]
  rw [hName]
  change Term.cat (Term.subst 0 (Term.num k) 1 (name b!"RM:"))
    (.dec (Term.subst 0 (Term.num k) 1 (Guest.RegisterBenchmark.appendBits (.var 0) width suffix))) = _
  rw [hPrefix, appendBits_subst, hPrint, ← Guest.RegisterBenchmark.programNumber_affine]

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem selectorPrint (k : M) : (templatePrintP selectorBlocks).eval ![k] = SelectorReturn.sourceM k := by
  simp [selectorBlocks, templatePrintP, SelectorReturn.sourceM, InstProg.eval_wordC, DecProg.decP_eval,
    TrialC.wcat_one_right (isWord_cast (V := M) b!")").1]

theorem selectorName_code (k : M) :
    NameProg.nameM (SelectorReturn.sourceM k) = tPrintM [some (numcodeM k)] 0 selectorName := by
  rw [← selectorPrint]
  exact (NameProg.nameM_template k selectorBlocks selectorBlocks_ok).trans (templateInstance_print k selectorBlocks)

theorem selectorName_value (k : M) :
    tval (provOps M gsC) (cons k (fun _ => 0)) selectorName = SelectorReturn.sourceM k := by
  have hl : selectorName = .cat (.cat (name b!"SELECT(") (.dec (.var 0))) (chunk b!")") := by
    have hRuns : runs b!")" = [b!")"] := runs_one_class 41 [] (by simp)
    change (Abstract.nameFrom (.cat (name b!"SELECT(") (.dec (.param 0))) (runs b!")")).plug
      [.inl (.var 0)] = _
    rw [hRuns, Abstract.plug_nameFrom]
    have hP : (name b!"SELECT(").plug [.inl (.var 0)] = name b!"SELECT(" := by
      change (Abstract.nameFrom (Term.num 1) (runs b!"SELECT(")).plug [.inl (.var 0)] = _
      rw [Abstract.plug_nameFrom, Abstract.plug_num]
      rfl
    change Abstract.nameFrom (.cat ((name b!"SELECT(").plug [.inl (.var 0)]) (.dec (.var 0)))
      [b!")"] = _
    rw [hP]
    rfl
  have hP : tval (provOps M gsC) (cons k (fun _ => 0)) (name b!"SELECT(") = (wordnum b!"SELECT(" : M) := by
    rw [tval_ground graphProvider_gsC _ (Lob.Term.scope_name _) (Lob.Term.noParam_name _)]
    exact_mod_cast (Abstract.value_name (fun _ => 0) b!"SELECT(")
  have hS : tval (provOps M gsC) (cons k (fun _ => 0)) (chunk b!")") = (wordnum b!")" : M) := by
    rw [tval_ground graphProvider_gsC _ (Lob.Term.scope_chunk _) (Lob.Term.noParam_chunk _)]
    exact congrArg (fun n : ℕ => (n : M)) (Abstract.value_of_evalWord _ (evalWord_chunk b!")"))
  rw [hl]
  simp only [tval, provOps_gsC_cat, provOps_gsC_dec, cons_zero]
  change wcat (wcat (tval (provOps M gsC) (cons k (fun _ => 0)) (name b!"SELECT(")) (TrialC.dec k))
    (tval (provOps M gsC) (cons k (fun _ => 0)) (chunk b!")")) = _
  rw [hP, hS, TrialC.wcat_assoc (isWord_cast _).1 (decimal_word k).1 (isWord_cast _).1]
  rfl

private theorem print_closed (c : M) {t : Term} (h : t.scope = 0) :
    tPrintM [some c] 0 t = (wordnum t.encode : M) := by
  have e := InstProg.tPrintM_append ([] : List (Option M)) [some c] (n := 0) (t := t) (by simp [h])
  simpa only [List.nil_append, InstProg.tPrintM_nil] using e

private theorem appendBits_print (k : M) (hk : 0 < k) (width suffix : ℕ)
    (hSuffix : suffix < 2 ^ width) :
    tPrintM [some (numcodeM k)] 0 (Guest.RegisterBenchmark.appendBits (.var 0) width suffix) =
      numcodeM (((2 ^ width : ℕ) : M) * k + (suffix : M)) := by
  induction width generalizing suffix with
  | zero =>
    have hz : suffix = 0 := by simp at hSuffix; omega
    simp only [Guest.RegisterBenchmark.appendBits, tPrintM, hz, pow_zero, Nat.cast_one, Nat.cast_zero,
      one_mul, add_zero]
    exact InstProg.varM_some (L := [some (numcodeM k)]) (n := 0) (i := 0) le_rfl rfl
  | succ width ih =>
    let mid := ((2 ^ width : ℕ) : M) * k + ((suffix / 2 : ℕ) : M)
    let bit := ((suffix % 2 : ℕ) : M)
    have hb : bit < 2 := by
      change ((suffix % 2 : ℕ) : M) < ((2 : ℕ) : M)
      exact Nat.cast_lt.mpr (Nat.mod_lt suffix (by decide))
    have hMid : 0 < mid := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) hk) le_self_add
    have hAffine : ((2 ^ (width + 1) : ℕ) : M) * k + (suffix : M) = 2 * mid + bit := by
      have he : (suffix : M) = 2 * ((suffix / 2 : ℕ) : M) + bit := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, bit] using
          congrArg (fun u : ℕ => (u : M)) (Nat.div_add_mod suffix 2).symm
      simp only [mid, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      rw [he]
      ring
    have hDiv : (2 * mid + bit) / 2 = mid := div_mul_add' mid 2 hb
    have hMod : (2 * mid + bit) % 2 = bit := by rw [mod_mul_add' _ _ (by norm_num), mod_eq_self_of_lt hb]
    have hPos : 0 < 2 * mid + bit := lt_of_lt_of_le (mul_pos (by norm_num) hMid) le_self_add
    have hHalf : suffix / 2 < 2 ^ width := by rw [pow_succ] at hSuffix; omega
    rw [hAffine, InstProg.numcodeM_horner hPos, hDiv, hMod, Guest.RegisterBenchmark.appendBits]
    have hBody := ih _ hHalf
    change tPrintM [some (numcodeM k)] 0 (Guest.RegisterBenchmark.appendBits (.var 0) width (suffix / 2)) =
      numcodeM mid at hBody
    have hWord := InstProg.isWord_numcodeM mid
    have h₃ := (isWord_cast (V := M) [51]).1
    have h₄ := (isWord_cast (V := M) [52]).1
    have hTwo := (isWord_cast (V := M) [50, 50, 49]).1
    have hJoin : wcat (wordnum [51] : M) (wcat (wordnum [52] : M)
        (wcat (wordnum [50, 50, 49] : M) (numcodeM mid))) =
        wcat (wordnum [51, 52, 50, 50, 49] : M) (numcodeM mid) := by
      rw [← TrialC.wcat_assoc h₄ hTwo hWord, ← TrialC.wcat_assoc h₃ (isWord_wcat h₄ hTwo) hWord,
        TrialC.wcat_cast, TrialC.wcat_cast]
      rfl
    have hLast (tail : M) (ht : IsWord tail) : wcat (wordnum [51] : M)
        (wcat (wcat (wordnum [52] : M) (wcat (wordnum [50, 50, 49] : M) (numcodeM mid))) tail) =
        wcat (wcat (wordnum [51, 52, 50, 50, 49] : M) (numcodeM mid)) tail := by
      rw [← TrialC.wcat_assoc h₃ (isWord_wcat h₄ (isWord_wcat hTwo hWord)) ht, hJoin]
    rcases Nat.mod_two_eq_zero_or_one suffix with hBit | hBit
    · simp only [tPrintM, Term.two, hBody, hBit, bit, Nat.cast_zero, zero_ne_one, ite_true,
        ite_false, TrialC.wcat_cast]
      exact hLast _ (isWord_cast [49]).1
    · simp only [tPrintM, Term.two, hBody, hBit, bit, Nat.cast_one, _root_.one_ne_zero, ite_true,
        ite_false, TrialC.wcat_cast]
      exact hLast _ (isWord_cast [50, 49]).1

/-- The literal register name code contains the PA numeral for the affine program number. -/
theorem registerName_code (program : List RMInstr) (k : M) (hk : 0 < k) :
    NameProg.nameM (RegisterBenchmark.sourceM program k) = tPrintM [some (numcodeM k)] 0 (registerName program) := by
  let n := RegisterBenchmark.programNumberM program k
  let pre := (wordnum b!"RM:" : M)
  let d := TrialC.dec n
  let start := (wordnum (Term.num 1).encode : M)
  let p := (wordnum (name b!"RM:").encode : M)
  have hp := isWord_cast (V := M) b!"RM:"
  have hpd : 0 < wlen pre := by change 0 < wlen (wordnum b!"RM:" : M); rw [hp.2]; norm_num
  have hd := decimal_word n
  have hDigits : ∀ i < wlen pre, TextProg.digitC.eval ![byteM pre i] = 0 := by
    apply TextModel.byte_property_cast b!"RM:" (P := fun c : M => TextProg.digitC.eval ![c] = 0)
    intro c hc
    have hDigit (c : UInt8) (he : isDigit c = false) : TextProg.digitC.eval ![(c.toNat : M)] = 0 := by
      rw [← InstProg.eval_cast₁, TextProg.digitC_nat, he, InstProg.b2n_false, Nat.cast_zero]
    change c ∈ ([82, 77, 58] : Bytes) at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact hDigit _ (by decide)
  have hChunk : NameProg.nameChunkP.eval ![pre] = (wordnum (chunk b!"RM:").encode : M) := by
    rw [← InstProg.eval_cast₁, NameProg.nameChunkP_nat]
  have hFirst : NameProg.nameStepP.eval ![pair (wcat pre d) start] = pair d p := by
    rw [NameProg.nameStepP_boundary false hp.1 hd.1 hpd hDigits
      (fun h => NameProg.digitC_decimal n h), hChunk]
    simp only [start, p, TrialC.wcat_cast]
    have hRuns : runs b!"RM:" = [b!"RM:"] := by
      apply runs_one_class 82 [77, 58]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    rw [name, hRuns]
    rfl
  have hSecond : NameProg.nameStepP.eval ![pair d p] =
      pair 1 (wcat (wordnum [53] : M) (wcat p (wcat (wordnum [54] : M) (numcodeM n)))) := by
    rw [← TrialC.wcat_one_right (show IsWord d from hd.1), NameProg.nameStepP_boundary true hd.1 isWord_one hd.2
      (fun i hi => NameProg.digitC_decimal n hi) (by simp [TrialC.wlen_one]), NameProg.nameChunkP_decimal]
  have hRun : LadderProg.iterateM NameProg.nameStepP 2 (pair (wcat pre d) start) =
      pair 1 (wcat (wordnum [53] : M) (wcat p (wcat (wordnum [54] : M) (numcodeM n)))) := by
    rw [show (2 : M) = 0 + 1 + 1 by ring, LadderProg.iterateM_succ, LadderProg.iterateM_succ,
      LadderProg.iterateM_zero, hFirst, hSecond]
  have hName := NameProg.nameM_of_iterate (j := (2 : M)) (isWord_wcat hp.1 hd.1) hRun
  change NameProg.nameM (wcat pre d) = _
  rw [hName]
  unfold registerName Guest.RegisterBenchmark.sourceTerm
  rw [tPrintM, tPrintM, print_closed _ (Lob.Term.scope_name _),
    appendBits_print k hk _ _ (Guest.RegisterBenchmark.programNumber_zero_lt program),
    ← RegisterBenchmark.programNumberM_affine]

end Model
end CDEBot.Arith
