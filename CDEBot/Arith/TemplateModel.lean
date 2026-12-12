import CDEBot.Arith.RunModel
import CDEBot.Arith.PrintModel

/-!
# The machine on printed words inside a model (M20d)

The template principle: in a model of `IΣ₁` the instance machine reads a printed formula
(`fPrintM`), with numeral codes in some of its free slots, exactly as it reads the encoding of a
formula in ℕ (`Machine.run_term`, `Machine.run_formula`). Between the slots the machine is in a
standard state and reads standard bytes, so ℕ computes it (`runA_cast`); each slot is a numeral
block (`isBlock_numcodeM`). The output fills the first open slot with the substituted term.

* `run_termM`, `run_formulaM`: **the machine reads a printed term or formula**;
* `acceptAtP_fPrintM`: a printed formula is accepted;
* `instM_fPrintM`: `inst` of a printed formula fills its first open slot with the numeral;
* the three facts the checker uses on ends that contain the budget numeral:
  `instM_fPrintM_closed` (a printed end of scope at most one is closed: its instance at `0̄` is
  itself), `instM_specBody` (the body of a printed `∀`-end instantiated at the budget numeral is
  the printed end of the specialization), and `instM_cast_formula` (`inst` of a standard
  formula at any `k`).
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC

namespace InstProg

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Every assigned slot of `L` is a block (`IsBlock`). -/
def BlockSlots (L : List (Option V)) : Prop := ∀ j c, L.getD j none = some c → IsBlock c

theorem BlockSlots.wordSlots {L : List (Option V)} (hL : BlockSlots L) : WordSlots L :=
  fun j c h => (hL j c h).1

theorem blockSlots_fillFirst {L : List (Option V)} (hL : BlockSlots L) {c : V} (hc : IsBlock c) :
    BlockSlots (fillFirst L c) := by
  intro j d h
  rw [getD_fillFirst] at h
  split_ifs at h
  · cases h
    exact hc
  · exact hL j d h

theorem wordSlots_fillFirst {L : List (Option V)} (hL : WordSlots L) {c : V} (hc : IsWord c) :
    WordSlots (fillFirst L c) := by
  intro j d h
  rw [getD_fillFirst] at h
  split_ifs at h
  · cases h
    exact hc
  · exact hL j d h

theorem blockSlots_nil : BlockSlots ([] : List (Option V)) := by
  intro j d h
  simp at h

private theorem blockSlots_cons {o : Option V} {L : List (Option V)}
    (ho : ∀ c, o = some c → IsBlock c) (hL : BlockSlots L) : BlockSlots (o :: L) := by
  intro j d h
  cases j with
  | zero =>
    rw [List.getD_cons_zero] at h
    exact ho d h
  | succ j =>
    rw [List.getD_cons_succ] at h
    exact hL j d h

/-! ### Reading a standard byte and a variable -/

private theorem pval_some_nil (c : V) : pval c (some ([] : Bytes)) = 1 := by
  change ((wordnum ([] : Bytes) : ℕ) : V) = 1
  rw [show wordnum ([] : Bytes) = 1 from rfl, Nat.cast_one]

private theorem isWord_pval {c : V} (hc : IsWord c) : ∀ p : Machine.Piece, IsWord (pval c p)
  | none => hc
  | some w => (isWord_cast w).1

private theorem joinM_cons_nil (c : V) (ps : List Machine.Piece) :
    joinM c (some [] :: ps) = joinM c ps := by
  have h : wcat (1 : V) (pval c (some [])) = 1 := by
    rw [pval_some_nil, wcat_one_left (isWord_one (V := V))]
  simp only [joinM, List.foldl_cons, h]

private theorem joinM_replicate_nil (c : V) (m : ℕ) (ps : List Machine.Piece) :
    joinM c (List.replicate m (some []) ++ ps) = joinM c ps := by
  induction m with
  | zero => rw [List.replicate_zero, List.nil_append]
  | succ m ih => rw [List.replicate_succ, List.cons_append, joinM_cons_nil, ih]

private theorem joinM_singleton {c : V} {p : Machine.Piece} (hp : IsWord (pval c p)) :
    joinM c [p] = pval c p := by
  simp only [joinM, List.foldl_cons, List.foldl_nil]
  exact wcat_one_left hp

/-- A byte that one step reads as a literal: the next state, and the byte as the output. -/
private theorem read_byte {s s' : Machine.St} {x : UInt8} (h : Machine.step s x = (s', some [x]))
    (c : V) :
    runA ((encS s : ℕ) : V) ((wordnum [x] : ℕ) : V) = ((encS s' : ℕ) : V) ∧
      outA ((encS s : ℕ) : V) ((wordnum [x] : ℕ) : V) c = ((wordnum [x] : ℕ) : V) := by
  refine ⟨?_, ?_⟩
  · rw [runA_cast, Machine.runS_cons, Machine.runS_nil, h]
  · rw [outA_cast, Machine.runP_cons, Machine.runP_nil, h]
    simp only [joinM, List.foldl_cons, List.foldl_nil, pval]
    exact wcat_one_left (isWord_cast _).1

/-- The output of a variable read from a term state is its piece (`Machine.run_var`). -/
private theorem joinM_var {c : V} (hc : IsWord c) (j : ℕ) {tc : ℕ} (htc : 0 < tc) (td : ℕ)
    (fs : List ℕ) :
    joinM c (Machine.runP (Machine.N tc td fs) (Term.var j).encode) =
      pval c (Machine.varPiece j td) := by
  have e : (Term.var j).encode = 48 :: (Term.binary j ++ [46]) := rfl
  have h1 : Machine.step (Machine.N tc td fs) 48 =
      (⟨false, tc - 1, td, fs, true, 0, 0, 0⟩, some []) := by
    simp [Machine.step, htc]
  obtain ⟨hb1, hb2⟩ := Machine.run_binary j (tc - 1) td fs
  have hlen : (Term.binary j).length ≠ 0 := by
    have := List.length_pos_of_ne_nil (Abstract.binary_ne_nil j); omega
  rw [e, Machine.runP_cons, h1, Machine.runP_append, hb1, hb2, Machine.runP_cons,
    Machine.runP_nil, Machine.step_dot _ rfl rfl hlen]
  change joinM c (some [] :: (List.replicate (Term.binary j).length (some []) ++
    [Machine.varPiece j td])) = pval c (Machine.varPiece j td)
  rw [joinM_cons_nil, joinM_replicate_nil, joinM_singleton (isWord_pval hc _)]

/-- A variable printed as a standard word is read as one term; its output is its piece. -/
private theorem read_var_word {c : V} (hc : IsWord c) (j tc n : ℕ) (fs : List ℕ) {P' : V}
    (hP : pval c (Machine.varPiece j n) = P') :
    runA ((encS (Machine.N (tc + 1) n fs) : ℕ) : V) ((wordnum (Term.var j).encode : ℕ) : V) =
        ((encS (Machine.N tc n fs) : ℕ) : V) ∧
      outA ((encS (Machine.N (tc + 1) n fs) : ℕ) : V) ((wordnum (Term.var j).encode : ℕ) : V) c =
        P' := by
  have htc : 0 < tc + 1 := Nat.succ_pos tc
  refine ⟨?_, ?_⟩
  · rw [runA_cast, (Machine.run_var j [] htc n fs).1, Nat.add_sub_cancel]
  · rw [outA_cast, joinM_var hc j htc n fs, hP]

/-! ### Terms -/

/-- `P` is read as `k` terms from every term state at depth `n` with formula stack `fs`, and its
output is `P'`. -/
private def KTerms (n : ℕ) (fs : List ℕ) (c : V) (k : ℕ) (P P' : V) : Prop :=
  IsWord P ∧ ∀ tc : ℕ,
    runA ((encS (Machine.N (tc + k) n fs) : ℕ) : V) P = ((encS (Machine.N tc n fs) : ℕ) : V) ∧
      outA ((encS (Machine.N (tc + k) n fs) : ℕ) : V) P c = P'

private theorem kterms_wcat {n : ℕ} {fs : List ℕ} {c : V} (hc : IsWord c) {j k : ℕ}
    {P P' Q Q' : V} (hP : KTerms n fs c j P P') (hQ : KTerms n fs c k Q Q') :
    KTerms n fs c (j + k) (wcat P Q) (wcat P' Q') := by
  refine ⟨isWord_wcat hP.1 hQ.1, fun tc => ?_⟩
  obtain ⟨p1, p2⟩ := hP.2 (tc + k)
  obtain ⟨q1, q2⟩ := hQ.2 tc
  have e : tc + (j + k) = tc + k + j := by omega
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [runA_wcat hP.1 hQ.1, p1, q1]
  · rw [outA_wcat hP.1 hQ.1 _ hc, p2, p1, q2]

/-- A term tag of arity `k` followed by `k` terms is one term. -/
private theorem kterms_tag {n : ℕ} {fs : List ℕ} {c : V} (hc : IsWord c) (x : UInt8)
    (h48 : x.toNat ≠ 48) (h5 : Machine.tArity x.toNat < 5) {k : ℕ}
    (ha : Machine.tArity x.toNat = k) {Q Q' : V} (hQ : KTerms n fs c k Q Q') :
    KTerms n fs c 1 (wcat ((wordnum [x] : ℕ) : V) Q) (wcat ((wordnum [x] : ℕ) : V) Q') := by
  have hX := (isWord_cast (V := V) [x]).1
  refine ⟨isWord_wcat hX hQ.1, fun tc => ?_⟩
  have htc : 0 < tc + 1 := Nat.succ_pos tc
  have hs := Machine.step_term x htc n fs h48 h5
  rw [ha, Nat.add_sub_cancel] at hs
  obtain ⟨r1, r2⟩ := read_byte hs c
  obtain ⟨q1, q2⟩ := hQ.2 tc
  refine ⟨?_, ?_⟩
  · rw [runA_wcat hX hQ.1, r1, q1]
  · rw [outA_wcat hX hQ.1 _ hc, r2, r1, q2]

private theorem kterms_zero (n : ℕ) (fs : List ℕ) (c : V) :
    KTerms n fs c 1 ((wordnum [49] : ℕ) : V) ((wordnum [49] : ℕ) : V) := by
  refine ⟨(isWord_cast _).1, fun tc => ?_⟩
  have htc : 0 < tc + 1 := Nat.succ_pos tc
  have h0 : Machine.tArity (49 : UInt8).toNat = 0 := by decide
  have hs := Machine.step_term (49 : UInt8) htc n fs (by decide) (by decide)
  rw [h0, Nat.add_sub_cancel, Nat.add_zero] at hs
  exact read_byte hs c

/-- A variable: printed literally (bound, or an open slot renumbered), or a block in its slot. -/
private theorem kterms_var {L : List (Option V)} (hL : BlockSlots L) {c : V} (hc : IsWord c)
    (n : ℕ) (fs : List ℕ) (i : ℕ) :
    KTerms n fs c 1 (varM L n i) (varM (fillFirst L c) n i) := by
  refine ⟨isWord_varM hL.wordSlots n i, fun tc => ?_⟩
  rcases lt_or_ge i n with h | h
  · rw [varM_lt h, varM_lt h]
    refine read_var_word hc i tc n fs ?_
    simp [Machine.varPiece, h, pval]
  · cases hd : L.getD (i - n) none with
    | none =>
      rw [varM_none h hd]
      by_cases hf : i - n = firstOpen L
      · have e1 : (fillFirst L c).getD (i - n) none = some c := by
          rw [getD_fillFirst, ite_eq_left hf]
        have e2 : openRank L (i - n) = 0 := by
          rw [hf]
          exact openRank_firstOpen L
        rw [varM_some h e1, e2, Nat.add_zero]
        refine read_var_word hc n tc n fs ?_
        simp [Machine.varPiece, pval]
      · have e1 : (fillFirst L c).getD (i - n) none = none := by
          rw [getD_fillFirst, ite_eq_right hf, hd]
        have hpos := openRank_pos hd hf
        rw [varM_none h e1, openRank_fillFirst hd hf c]
        refine read_var_word hc _ tc n fs ?_
        have h1 : ¬ n + openRank L (i - n) < n := by omega
        have h2 : n + openRank L (i - n) ≠ n := by omega
        have h3 : n + openRank L (i - n) - 1 = n + (openRank L (i - n) - 1) := by omega
        simp only [Machine.varPiece, h1, h2, ↓reduceIte, h3, pval]
    | some d =>
      have hb := hL _ _ hd
      have hne : i - n ≠ firstOpen L := by
        intro hf
        rw [hf, getD_firstOpen] at hd
        cases hd
      have e1 : (fillFirst L c).getD (i - n) none = some d := by
        rw [getD_fillFirst, ite_eq_right hne, hd]
      rw [varM_some h hd, varM_some h e1, encS_N_cast (tc + 1) n fs, encS_N_cast tc n fs,
        Nat.cast_succ]
      exact ⟨(hb.2 _ _ _).1, (hb.2 _ _ _).2 c hc⟩

private theorem kterms_tPrintM {L : List (Option V)} (hL : BlockSlots L) {c : V}
    (hc : IsWord c) : ∀ t : Term, Abstract.tNoParam t → ∀ (n : ℕ) (fs : List ℕ),
      KTerms n fs c 1 (tPrintM L n t) (tPrintM (fillFirst L c) n t) := by
  intro t ht
  induction t with
  | var i =>
    intro n fs
    simp only [tPrintM]
    exact kterms_var hL hc n fs i
  | param j => exact absurd ht id
  | zero =>
    intro n fs
    simp only [tPrintM]
    exact kterms_zero n fs c
  | succ a iha | dec a iha | len a iha | d a iha | beta a iha =>
    intro n fs
    simp only [tPrintM]
    exact kterms_tag hc _ (by decide) (by decide) (by decide) (iha ht n fs)
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb
  | inst a b iha ihb =>
    intro n fs
    obtain ⟨ha, hb⟩ := ht
    simp only [tPrintM]
    exact kterms_tag hc _ (by decide) (by decide) (by decide)
      (kterms_wcat hc (iha ha n fs) (ihb hb n fs))
  | good a b e f iha ihb ihe ihf =>
    intro n fs
    obtain ⟨ha, hb, he, hf⟩ := ht
    simp only [tPrintM]
    exact kterms_tag hc _ (by decide) (by decide) (by decide)
      (kterms_wcat hc (iha ha n fs) (kterms_wcat hc (ihb hb n fs)
        (kterms_wcat hc (ihe he n fs) (ihf hf n fs))))

/-- **The machine reads a printed term**: from a standard term state at the printing depth, it
uses up one pending term, and its output fills the first open slot with `c`. -/
theorem run_termM {L : List (Option V)} (hL : BlockSlots L) {c : V} (hc : IsWord c) :
    ∀ t : Term, Abstract.tNoParam t → ∀ (tc n : ℕ) (fs : List ℕ), 0 < tc →
      runA ((encS (Machine.N tc n fs) : ℕ) : V) (tPrintM L n t) =
          ((encS (Machine.N (tc - 1) n fs) : ℕ) : V) ∧
        outA ((encS (Machine.N tc n fs) : ℕ) : V) (tPrintM L n t) c =
          tPrintM (fillFirst L c) n t := by
  intro t ht tc n fs htc
  obtain ⟨m, rfl⟩ : ∃ m, tc = m + 1 := ⟨tc - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact (kterms_tPrintM hL hc t ht n fs).2 m

/-! ### Formulas -/

private theorem step_fAtom {x : UInt8} (hx : x.toNat = 48 ∨ x.toNat = 49) (td n : ℕ)
    (S : List ℕ) : Machine.step (Machine.N 0 td (n :: S)) x = (Machine.N 2 n S, some [x]) := by
  rw [Machine.step_formula, ite_eq_left hx]

private theorem step_fFalsum {x : UInt8} (hx : x.toNat = 50) (td n : ℕ) (S : List ℕ) :
    Machine.step (Machine.N 0 td (n :: S)) x = (Machine.N 0 td S, some [x]) := by
  have h1 : ¬ (x.toNat = 48 ∨ x.toNat = 49) := by omega
  rw [Machine.step_formula, ite_eq_right h1, ite_eq_left hx]

private theorem step_fBin {x : UInt8} (hx : x.toNat = 51 ∨ x.toNat = 52 ∨ x.toNat = 53)
    (td n : ℕ) (S : List ℕ) :
    Machine.step (Machine.N 0 td (n :: S)) x = (Machine.N 0 td (n :: n :: S), some [x]) := by
  have h1 : ¬ (x.toNat = 48 ∨ x.toNat = 49) := by omega
  have h2 : ¬ x.toNat = 50 := by omega
  rw [Machine.step_formula, ite_eq_right h1, ite_eq_right h2, ite_eq_left hx]

private theorem step_fQuant {x : UInt8} (hx : x.toNat = 54 ∨ x.toNat = 55) (td n : ℕ)
    (S : List ℕ) :
    Machine.step (Machine.N 0 td (n :: S)) x = (Machine.N 0 td ((n + 1) :: S), some [x]) := by
  have h1 : ¬ (x.toNat = 48 ∨ x.toNat = 49) := by omega
  have h2 : ¬ x.toNat = 50 := by omega
  have h3 : ¬ (x.toNat = 51 ∨ x.toNat = 52 ∨ x.toNat = 53) := by omega
  rw [Machine.step_formula, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hx]

/-- `P` is read as one formula from every formula state with the depth `n` on top of its stack,
and its output is `P'`. -/
private def OneFormula (n : ℕ) (c P P' : V) : Prop :=
  ∀ (td : ℕ) (S : List ℕ), ∃ td' : ℕ,
    runA ((encS (Machine.N 0 td (n :: S)) : ℕ) : V) P = ((encS (Machine.N 0 td' S) : ℕ) : V) ∧
      outA ((encS (Machine.N 0 td (n :: S)) : ℕ) : V) P c = P'

private theorem oneFormula_atom {n : ℕ} {c : V} (hc : IsWord c) (x : UInt8)
    (hx : x.toNat = 48 ∨ x.toNat = 49) {Q Q' : V} (hQ : ∀ S : List ℕ, KTerms n S c (1 + 1) Q Q') :
    OneFormula n c (wcat ((wordnum [x] : ℕ) : V) Q) (wcat ((wordnum [x] : ℕ) : V) Q') := by
  have hX := (isWord_cast (V := V) [x]).1
  intro td S
  obtain ⟨r1, r2⟩ := read_byte (step_fAtom hx td n S) c
  obtain ⟨q1, q2⟩ := (hQ S).2 0
  have e : (0 + (1 + 1) : ℕ) = 2 := rfl
  rw [e] at q1 q2
  refine ⟨n, ?_, ?_⟩
  · rw [runA_wcat hX (hQ S).1, r1, q1]
  · rw [outA_wcat hX (hQ S).1 _ hc, r2, r1, q2]

private theorem oneFormula_falsum (n : ℕ) (c : V) :
    OneFormula n c ((wordnum [50] : ℕ) : V) ((wordnum [50] : ℕ) : V) := by
  intro td S
  exact ⟨td, read_byte (step_fFalsum (x := 50) (by decide) td n S) c⟩

private theorem oneFormula_bin {n : ℕ} {c : V} (hc : IsWord c) (x : UInt8)
    (hx : x.toNat = 51 ∨ x.toNat = 52 ∨ x.toNat = 53) {P P' Q Q' : V} (hP : IsWord P)
    (hQ : IsWord Q) (ihP : OneFormula n c P P') (ihQ : OneFormula n c Q Q') :
    OneFormula n c (wcat ((wordnum [x] : ℕ) : V) (wcat P Q))
      (wcat ((wordnum [x] : ℕ) : V) (wcat P' Q')) := by
  have hX := (isWord_cast (V := V) [x]).1
  intro td S
  obtain ⟨r1, r2⟩ := read_byte (step_fBin hx td n S) c
  obtain ⟨td1, p1, p2⟩ := ihP td (n :: S)
  obtain ⟨td2, q1, q2⟩ := ihQ td1 S
  refine ⟨td2, ?_, ?_⟩
  · rw [runA_wcat hX (isWord_wcat hP hQ), r1, runA_wcat hP hQ, p1, q1]
  · rw [outA_wcat hX (isWord_wcat hP hQ) _ hc, r2, r1, outA_wcat hP hQ _ hc, p2, p1, q2]

private theorem oneFormula_quant {n : ℕ} {c : V} (hc : IsWord c) (x : UInt8)
    (hx : x.toNat = 54 ∨ x.toNat = 55) {P P' : V} (hP : IsWord P)
    (ihP : OneFormula (n + 1) c P P') :
    OneFormula n c (wcat ((wordnum [x] : ℕ) : V) P) (wcat ((wordnum [x] : ℕ) : V) P') := by
  have hX := (isWord_cast (V := V) [x]).1
  intro td S
  obtain ⟨r1, r2⟩ := read_byte (step_fQuant hx td n S) c
  obtain ⟨td1, p1, p2⟩ := ihP td S
  refine ⟨td1, ?_, ?_⟩
  · rw [runA_wcat hX hP, r1, p1]
  · rw [outA_wcat hX hP _ hc, r2, r1, p2]

private theorem oneFormula_fPrintM {L : List (Option V)} (hL : BlockSlots L) {c : V}
    (hc : IsWord c) : ∀ G : Formula, Abstract.fNoParam G → ∀ n : ℕ,
      OneFormula n c (fPrintM L n G) (fPrintM (fillFirst L c) n G) := by
  intro G hG
  induction G with
  | param j => exact absurd hG id
  | eq a b | lt a b =>
    intro n
    obtain ⟨ha, hb⟩ := hG
    simp only [fPrintM]
    exact oneFormula_atom hc _ (by decide) fun S =>
      kterms_wcat hc (kterms_tPrintM hL hc a ha n S) (kterms_tPrintM hL hc b hb n S)
  | falsum =>
    intro n
    simp only [fPrintM]
    exact oneFormula_falsum n c
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n
    obtain ⟨hp, hq⟩ := hG
    simp only [fPrintM]
    exact oneFormula_bin hc _ (by decide) (isWord_fPrintM hL.wordSlots n p)
      (isWord_fPrintM hL.wordSlots n q) (ihp hp n) (ihq hq n)
  | all p ih | ex p ih =>
    intro n
    simp only [fPrintM]
    exact oneFormula_quant hc _ (by decide) (isWord_fPrintM hL.wordSlots (n + 1) p)
      (ih hG (n + 1))

/-- **The machine reads a printed formula**: from a standard formula state whose stack holds the
printing depth on top, it pops that entry, and its output fills the first open slot with `c`. -/
theorem run_formulaM {L : List (Option V)} (hL : BlockSlots L) {c : V} (hc : IsWord c) :
    ∀ G : Formula, Abstract.fNoParam G → ∀ (td n : ℕ) (S : List ℕ), ∃ td' : ℕ,
      runA ((encS (Machine.N 0 td (n :: S)) : ℕ) : V) (fPrintM L n G) =
          ((encS (Machine.N 0 td' S) : ℕ) : V) ∧
        outA ((encS (Machine.N 0 td (n :: S)) : ℕ) : V) (fPrintM L n G) c =
          fPrintM (fillFirst L c) n G := by
  intro G hG td n S
  exact oneFormula_fPrintM hL hc G hG n td S

/-- **A printed formula is accepted.** -/
theorem acceptAtP_fPrintM {L : List (Option V)} (hL : BlockSlots L) {G : Formula}
    (hG : Abstract.fNoParam G) : acceptAtP.eval ![fPrintM L 0 G] = 1 := by
  obtain ⟨td', h1, -⟩ := run_formulaM hL (isWord_one (V := V)) G hG 0 0 []
  have hinit : (initM : V) = ((encS (Machine.N 0 0 [0]) : ℕ) : V) := rfl
  have hacc : Machine.accepts (Machine.N 0 td' []) := ⟨rfl, rfl, rfl, rfl⟩
  rw [acceptAtP_eq, hinit, h1, ← eval_cast₁, acceptP_nat, ite_eq_left hacc, Nat.cast_one]

/-- **`inst` of a printed formula** fills its first open slot with the numeral code. -/
theorem instM_fPrintM {L : List (Option V)} (hL : BlockSlots L) {G : Formula}
    (hG : Abstract.fNoParam G) (k : V) :
    instM (fPrintM L 0 G) k = fPrintM (fillFirst L (numcodeM k)) 0 G := by
  have hacc : acceptP.eval ![runA initM (fPrintM L 0 G)] ≠ 0 := by
    rw [← acceptAtP_eq, acceptAtP_fPrintM hL hG]
    exact _root_.one_ne_zero
  obtain ⟨td', -, h2⟩ := run_formulaM hL (isWord_numcodeM k) G hG 0 0 []
  rw [instM_eq_outA (isWord_fPrintM hL.wordSlots 0 G) hacc k]
  exact h2

/-- **A printed end is closed**: with a block in its slot, the printed word of a formula of scope
at most one is its own instance at `0̄`. -/
theorem instM_fPrintM_closed {c : V} (hc : IsBlock c) {G : Formula} (hG : Abstract.fNoParam G)
    (hs : G.scope ≤ 1) : instM (fPrintM [some c] 0 G) 0 = fPrintM [some c] 0 G := by
  have hL : BlockSlots [some c] := blockSlots_fillFirst blockSlots_nil hc
  have e : fillFirst [some c] (numcodeM (0 : V)) = [some c] ++ [some (numcodeM 0)] := rfl
  rw [instM_fPrintM hL hG 0, e, fPrintM_append_of_scope [some c] [some (numcodeM 0)]
    (by simpa using hs)]

/-- **The specialization equation**: the body of the printed end `(∀ H)(k̄)`, instantiated at a
numeral with the same code as `k̄`, is the printed end of `H(#0, #0)`. -/
theorem instM_specBody (k k' : V) (hk : numcodeM k' = numcodeM k) {H : Formula}
    (hH : Abstract.fNoParam H) :
    instM (fPrintM [some (numcodeM k)] 1 H) k' =
      fPrintM [some (numcodeM k)] 0 (H.instantiate (.var 0)) := by
  have hL : BlockSlots [none, some (numcodeM k)] :=
    blockSlots_cons (fun _ h => nomatch h)
      (blockSlots_cons (fun _ h => Option.some.inj h ▸ isBlock_numcodeM k) blockSlots_nil)
  have e1 : fPrintM [some (numcodeM k)] 1 H = fPrintM [none, some (numcodeM k)] 0 H :=
    fPrintM_succ [some (numcodeM k)] 0 H
  have e2 : fillFirst [none, some (numcodeM k)] (numcodeM k') =
      [some (numcodeM k'), some (numcodeM k)] := rfl
  rw [e1, instM_fPrintM hL hH k', e2, hk, fPrintM_instantiate_var0]

/-- **`inst` of a standard formula** at any `k`: its printed word with `k̄` in the slot. -/
theorem instM_cast_formula {G : Formula} (hG : Abstract.fNoParam G) (k : V) :
    instM ((wordnum G.encode : ℕ) : V) k = fPrintM [some (numcodeM k)] 0 G := by
  rw [← fPrintM_nil (V := V) 0 G]
  exact instM_fPrintM blockSlots_nil hG k

end Model

end InstProg

end CDEBot.Arith
