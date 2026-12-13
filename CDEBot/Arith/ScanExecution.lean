import CDEBot.Arith.BoundedSearch
import CDEBot.Arith.VerifierModel
import CDEBot.Abstract.Sizes

/-! The arithmetic scan checks the same literal certificate words as executable search. -/

namespace CDEBot.Arith.BoundedSearch

open CDEBot.Bytes CDEBot.Claims CDEBot.Interpreter CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)

theorem wordCountM_nat (k : ℕ) : RankProg.wordCountM k = Words.wordCount 100 k := by
  induction k with
  | zero => simp [Words.wordCount]
  | succ k ih =>
    rw [RankProg.wordCountM_succ, ih, Words.wordCount_succ]
    rw [RankProg.powerM, RankProg.pow100P_nat]

private theorem count_le_searchSize (k : ℕ) : RankProg.wordCountM k ≤ Words.searchSize 100 k := by
  rw [wordCountM_nat, Words.searchSize]
  split_ifs with hk
  · subst k; simp [Words.wordCount]
  · exact le_rfl

private theorem check_literal_word {gs : List Formula} {vf : Formula}
    (hn : Abstract.fNoParam vf) (hs : vf.scope ≤ 2) (w : Bytes) (F : Formula) :
    (CertProg.checkCP false (TrProg.gsCode gs)).eval
        ![wordnum vf.encode, wordnum w, wordnum F.encode] = 1 ↔ decode w vf gs false = some F := by
  rw [CertProg.checkCP_nat]
  simp only [checkC, decodeWord_wordnum, Abstract.readFormulaAll_encode hn, hs, ↓reduceIte]
  cases hd : decode w vf gs false with
  | none => simp [InstProg.b2n]
  | some H => simp [InstProg.b2n, Syn.fencode_injective.eq_iff]

theorem check_literal_word_iff {gs : List Formula} (w : Bytes) (F : Formula) :
    (CertProg.checkCP false (TrProg.gsCode gs)).eval
        ![wordnum (Verifier.verifier false gs).encode, wordnum w, wordnum F.encode] = 1 ↔
      decode w (Verifier.verifier false gs) gs false = some F :=
  check_literal_word (gs := gs) (vf := Verifier.verifier false gs)
    ((Lob.Formula.noParam_iff (Verifier.verifier false gs)).mp (Verifier.verifier_noParam false gs))
    (Verifier.verifier_scope false gs) w F

private theorem scanP_iff_search_of_verifier (gs : List Formula) (vf r F : Formula)
    (hn : Abstract.fNoParam vf) (hScope : vf.scope ≤ 2) (x : Frame) (k : ℕ) :
    (BoundedSearch.scanP (TrProg.gsCode gs)).eval
        ![k, wordnum vf.encode, wordnum F.encode] ≠ 0 ↔
      (search (Installation.closed vf gs r) x k F).isSome := by
  let d := pair k (pair (wordnum vf.encode) (wordnum F.encode))
  constructor
  · intro h
    change (BoundedSearch.firstRankP (BoundedSearch.trialP (TrProg.gsCode gs))).eval
      ![RankProg.wordCountM k, d] ≠ 0 at h
    obtain ⟨j, hj, hTrial⟩ := (BoundedSearch.firstRankP_hit
      (BoundedSearch.trialP (TrProg.gsCode gs)) d (RankProg.wordCountM k)).mp h
    obtain ⟨w, hRank, _, hCheck⟩ := (BoundedSearch.trialP_hit (M := ℕ) (gs := TrProg.gsCode gs)
      (k := k) (v := wordnum vf.encode) (e := wordnum F.encode) (j := j)).mp hTrial
    rw [RankProg.rankwordP_nat] at hRank
    cases hrank : Words.rankword k j with
    | none => simp [hrank, WireProg.optB] at hRank
    | some b =>
      have hw : wordnum b = w := by simpa [hrank, WireProg.optB] using hRank
      subst w
      have hb : b ∈ searchWords k := List.mem_filterMap.mpr
        ⟨j, List.mem_range.mpr (hj.trans_le (count_le_searchSize k)), hrank⟩
      exact Abstract.search_of_mem hb ((check_literal_word (gs := gs) hn hScope b F).mp hCheck)
  · intro hs
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
    have hMem : w ∈ searchWords k := List.mem_of_find?_eq_some hw
    have hDecode : decode w vf gs false = some F := by
      exact Abstract.search_spec hw
    refine (BoundedSearch.scanP_hit _ k (wordnum vf.encode) (wordnum F.encode)).mpr
      ⟨wordnum w, ?_, (check_literal_word (gs := gs) hn hScope w F).mpr hDecode⟩
    rw [TrialC.wlen_wordnum]
    exact (TrialC.fle_nat _ _).mpr (Abstract.length_le_of_mem_searchWords hMem)

/-- The arithmetic scan detects exactly the literal words accepted by executable search. -/
@[headline] theorem scanP_iff_search (gs : List Formula) (r F : Formula) (x : Frame) (k : ℕ) :
    (BoundedSearch.scanP (TrProg.gsCode gs)).eval
        ![k, wordnum (Verifier.verifier false gs).encode, wordnum F.encode] ≠ 0 ↔
      (search (Installation.closed (Verifier.verifier false gs) gs r) x k F).isSome :=
  scanP_iff_search_of_verifier gs (Verifier.verifier false gs) r F
    ((Lob.Formula.noParam_iff (Verifier.verifier false gs)).mp (Verifier.verifier_noParam false gs))
    (Verifier.verifier_scope false gs) x k

end CDEBot.Arith.BoundedSearch
