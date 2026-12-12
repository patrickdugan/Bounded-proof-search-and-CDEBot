import CDEBot.Arith.ContextualTemplate
import CDEBot.Arith.JointPrintModel
import CDEBot.Arith.ScanModel

/-!
# The two contextual certificate prefixes in a model (M22b)

The specialization uses the source in the indicated frame slot. The recognizer equality
discharges its antecedent, and the tree's prefix projects the first return.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Claims CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialC
open InstProg (fPrintM tPrintM numcodeM varM)
open MenuProg (wordsCode)
open CertProg (checkCP atM)
open ReadProg (ReadBlock ReadSlots)
open GoalProg (queryXP queryJP)
open ElabProg (contextualWord)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem tPrintM_num_slots (L : List (Option V)) (n : ℕ) :
    tPrintM L 0 (Term.num n) = numcodeM (n : V) := by
  have h := InstProg.tPrintM_append ([] : List (Option V)) L
    (n := 0) (t := Term.num n) (by simp [Term.scope_num])
  have he : numcodeM (n : V) = (wordnum (Term.num n).encode : V) := by
    rw [numcodeM, ← InstProg.eval_cast₁, InstProg.numcodeP_nat]
  simpa [InstProg.tPrintM_nil, he] using h

private noncomputable def recognizedTermM (m : List Bytes) (i : ℕ) (k t : V) : V :=
  wcat (wordnum [99] : V) (wcat (numcodeM (Installed.menucode m : V))
    (wcat (numcodeM (i : V)) (wcat (numcodeM k) (NameProg.nameM t))))

private theorem contextualBody_print (R : Formula) (hR : R.noParam = true)
    (hs : R.scope ≤ 3) (m : List Bytes) (i : ℕ) (k t : V) :
    let s := LadderProg.ladderP.eval ![k, (wordsCode m : V)]
    let u := (Installed.aid (act m i) : V)
    fPrintM [some (NameProg.nameM t), some (numcodeM k)] 0 (contextualBody R m i) =
      wcat (wordnum [51, 48] : V) (wcat (recognizedTermM m i k t)
        (wcat (numcodeM 1) (queryJP.eval ![(wordnum R.encode : V), pair s t, u]))) := by
  let L := [some (NameProg.nameM t), some (numcodeM k)]
  let u := (ladderName m).shift 1 0
  let a := Term.num (Installed.aid (act m i))
  let s := LadderProg.ladderP.eval ![k, (wordsCode m : V)]
  let J := queryJP.eval ![(wordnum R.encode : V), pair s t, (Installed.aid (act m i) : V)]
  let G := recognizedTermM m i k t
  have hslot (j : ℕ) (hj : j < L.length) : ∃ c, L.getD j none = some c := by
    rcases j with _ | _ | j
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · simp [L] at hj
  have hu : u.scope ≤ 2 := (Lob.Term.scope_shift_le _ _ _).trans
    (Nat.add_le_add_right (ladderName_shape m).2 1)
  have hsource : tPrintM L 0 (.var 0) = NameProg.nameM t := by simp [tPrintM, varM, L]
  have hbudget : tPrintM L 0 (.var 1) = numcodeM k := by simp [tPrintM, varM, L]
  have hl : tPrintM L 0 u = NameProg.nameM s := by
    exact (tPrintM_shift_source (NameProg.nameM t) (numcodeM k) _ (ladderName_shape m).2).trans
      (ladderName_code m k).symm
  have ha : tPrintM L 0 a = numcodeM (Installed.aid (act m i) : V) :=
    tPrintM_num_slots L _
  have hx := fPrintM_many_slots L hslot [u, .var 0, a]
    (by simp [hu, L, a, Term.scope, Term.scope_num]) R hs
  have hy := fPrintM_many_slots L hslot [.var 0, u, a]
    (by simp [hu, L, a, Term.scope, Term.scope_num]) R hs
  have hj : fPrintM L 0 (.and (R.many [u, .var 0, a]) (R.many [.var 0, u, a])) = J := by
    have hR' := (Lob.Formula.noParam_iff _).mp hR
    rw [show J = queryJP.eval ![(wordnum R.encode : V), pair s t,
      (Installed.aid (act m i) : V)] from rfl, GoalProg.queryJP_model R hR']
    simp only [fPrintM, hx, hy, List.map_cons, List.map_nil, hl, hsource, ha]
  have hg : tPrintM L 0 (.good (Term.num (Installed.menucode m)) (Term.num i) (.var 1) (.var 0)) =
      G := by
    simp only [tPrintM, tPrintM_num_slots, G, recognizedTermM]
    rw [show varM L 0 1 = numcodeM k from hbudget,
      show varM L 0 0 = NameProg.nameM t from hsource]
  change fPrintM L 0 (contextualBody R m i) = _
  change _ = wcat (wordnum [51, 48] : V) (wcat G (wcat (numcodeM 1) J))
  change fPrintM L 0 (.imp (.eq (.good (Term.num (Installed.menucode m)) (Term.num i)
    (.var 1) (.var 0)) (Term.num 1)) (.and (R.many [u, .var 0, a]) (R.many [.var 0, u, a]))) = _
  rw [fPrintM, hj, fPrintM, hg, tPrintM_num_slots]
  have hG : IsWord G := by
    have h2 := isWord_wcat (InstProg.isWord_numcodeM k) (InstProg.nameM_block t).1
    exact isWord_wcat (isWord_cast _).1 (isWord_wcat (InstProg.isWord_numcodeM _)
      (isWord_wcat (InstProg.isWord_numcodeM _) h2))
  have hOne := InstProg.isWord_numcodeM (1 : V)
  have hJ : IsWord J := by
    rw [← hj]
    exact InstProg.isWord_fPrintM (by
      intro j c h
      rcases j with _ | _ | j
      · have h' : NameProg.nameM t = c := by simpa [L] using h
        exact h' ▸ (InstProg.nameM_block t).1
      · have h' : numcodeM k = c := by simpa [L] using h
        exact h' ▸ InstProg.isWord_numcodeM k
      · simp [L] at h) _ _
  simp only [Nat.cast_one]
  have h51 := (isWord_cast (V := V) [51]).1
  have h48 := (isWord_cast (V := V) [48]).1
  rw [wcat_assoc h48 (isWord_wcat hG hOne) hJ, wcat_assoc hG hOne hJ,
    ← wcat_assoc h51 h48 (isWord_wcat hG (isWord_wcat hOne hJ)), wcat_cast]
  rfl

private theorem queryXP_readBlock (R : Formula) (hR : R.noParam = true) (s t u : V) :
    ReadBlock 1 (queryXP.eval ![(wordnum R.encode : V), pair s t, u]) := by
  rw [GoalProg.queryXP_model R ((Lob.Formula.noParam_iff _).mp hR)]
  apply ReadProg.readBlock_fPrintM _ 0 R hR
  intro j a ha
  rcases j with _ | _ | _ | j
  · have h : NameProg.nameM s = a := by simpa using ha
    exact h ▸ ReadProg.nameM_readBlock s
  · have h : NameProg.nameM t = a := by simpa using ha
    exact h ▸ ReadProg.nameM_readBlock t
  · have h : numcodeM u = a := by simpa using ha
    exact h ▸ ReadProg.numcodeM_readBlock u
  · simp at ha

/-- An accepted contextual goal yields the two required ends under the installed decoder. -/
theorem contextualWords_decode (d : LobData) (m : List Bytes) (i : ℕ) (k t w : V)
    (hR : d.retLoc.noParam = true) (hs : d.retLoc.scope ≤ 3) (hw : IsWord w) (ht : IsWord t)
    (hg : GoodProg.goodP.eval ![(Installed.menucode m : V), (i : V), k, t] = 1)
    (hcheck : (checkCP false (TrProg.gsCode d.gs)).eval
      ![(wordnum d.vf.encode : V), w, atM (contextualTemplate d m i) k] = 1) :
    let s := LadderProg.ladderP.eval ![k, (wordsCode m : V)]
    let r := (wordnum d.retLoc.encode : V)
    let a := (Installed.aid (act m i) : V)
    let check := pair (wordnum d.vf.encode : V) (TrProg.gsCode d.gs : V)
    ElabProg.elaborateP.eval ![contextualWord b!"da" w, check, pair s t] =
      queryJP.eval ![r, pair s t, a] + 1 ∧
    ElabProg.elaborateP.eval ![contextualWord b!"pds" w, check, pair t s] =
      queryXP.eval ![r, pair s t, a] + 1 := by
  let s := LadderProg.ladderP.eval ![k, (wordsCode m : V)]
  let R := d.retLoc
  let r : V := (wordnum R.encode : V)
  let a : V := (Installed.aid (act m i) : V)
  let check := pair (wordnum d.vf.encode : V) (TrProg.gsCode d.gs : V)
  let F := contextualTemplate d m i
  let H := contextualBody R m i
  let G := recognizedTermM m i k t
  let J := queryJP.eval ![r, pair s t, a]
  let X := queryXP.eval ![r, pair s t, a]
  let Y := queryXP.eval ![r, pair t s, a]
  let E := wcat (wordnum [51, 48] : V) (wcat G (wcat (numcodeM 1) J))
  have hH : Abstract.fNoParam H := (Lob.Formula.noParam_iff _).mp
    (contextualTemplate_noParam d m i hR)
  have hX := queryXP_readBlock R hR s t a
  have hY := queryXP_readBlock R hR t s a
  have hJ : J = wcat (wordnum [52] : V) (wcat X Y) := by
    rw [show J = queryJP.eval ![r, pair s t, a] from rfl]
    simp [queryJP, X, Y, InstProg.eval_wordC]
  have hJw : IsWord J := by
    rw [hJ]
    exact isWord_wcat (isWord_cast _).1 (isWord_wcat hX.1 hY.1)
  have hf : (ElabProg.closedP false).eval ![w, check] = atM F k + 1 :=
    RunProg.closedDecode_of_check (TrProg.gsCode d.gs) (wordnum d.vf.encode : V) w (atM F k)
      (pair s t) hcheck
  have hspec := ElabProg.elabStepP_specialize_names H hH k s t
  have hspecSwap := ElabProg.elabStepP_specialize_names H hH k t s
  have hEnds := contextualBody_print R hR hs m i k t
  have hSpecL : ElabProg.elabStepP.eval ![pair s t, 97, atM F k] = E + 1 := by
    change ElabProg.elabStepP.eval ![pair s t, 97, atM (.all H) k] = _
    rw [hspec.1]
    exact congrArg (· + 1) hEnds
  have hSpecR : ElabProg.elabStepP.eval ![pair t s, 115, atM F k] = E + 1 := by
    change ElabProg.elabStepP.eval ![pair t s, 115, atM (.all H) k] = _
    rw [hspecSwap.2]
    exact congrArg (· + 1) hEnds
  have hG : ReadBlock 0 G := ReadProg.readBlock_good (ReadProg.numcodeM_readBlock _)
    (ReadProg.numcodeM_readBlock _) (ReadProg.numcodeM_readBlock _) (ReadProg.nameM_readBlock _)
  have hval : ValueProg.tevalM G = ValueProg.tevalM (numcodeM (1 : V)) := by
    have h := (ValueProg.numcodeM_value (Installed.menucode m : V)).good
      (ValueProg.numcodeM_value (i : V)) (ValueProg.numcodeM_value k) (NameProg.nameM_value ht)
    rw [hg] at h
    exact h.teval.trans (ValueProg.numcodeM_value (1 : V)).teval.symm
  have hDis (frame : V) : ElabProg.elabStepP.eval ![frame, 100, E] = J + 1 :=
    ElabProg.elabStepP_discharge_eq frame hG (ReadProg.numcodeM_readBlock 1) hJw hval
  have hProj : ElabProg.elabStepP.eval ![pair t s, 112, J] = X + 1 := by
    rw [hJ]
    exact ElabProg.elabStepP_project (pair t s) hX hY.1
  constructor
  · change ElabProg.elaborateP.eval ![contextualWord b!"da" w, check, pair s t] = J + 1
    rw [ElabProg.elaborateP_contextualWord b!"da" (by decide) hw, hf]
    norm_num [List.foldr_cons, List.foldr_nil, ElabProg.elabFoldStepP_enabled, hSpecL, hDis]
  · change ElabProg.elaborateP.eval ![contextualWord b!"pds" w, check, pair t s] = X + 1
    rw [ElabProg.elaborateP_contextualWord b!"pds" (by decide) hw, hf]
    norm_num [List.foldr_cons, List.foldr_nil, ElabProg.elabFoldStepP_enabled, hSpecR, hDis, hProj]

end CDEBot.Arith
