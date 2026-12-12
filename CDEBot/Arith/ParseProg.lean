import CDEBot.Arith.CanonProg

/-!
# The tree parser and `parseText` as programs (M21a)

The parser `P_j` of Appendix D (`Guest/Tree.lean`, `parseWith`) consumes classified lines. Run on
lines that are already classified (the identity classifier), it only needs positions: from a
position and a level it either fails or stops at the position of the rest. `parseAtP` computes
this with the table device of `ReadProg.lean`, so no tree is ever coded. A successful parse
consumes exactly the classified lines of its tree (`parseWith_ops`, `eq_of_parseWith`), so the
tree is read back as the stack of those lines.

* `parseAtP`: `parse` on a stack of classified lines (`optOp` codes), by position;
* `parseTextP`: the full-consumption parser `P_A` of canonical prints (`parseText`), whose result
  is the identifier with the classified lines of the tree, `ops 1 T` (`optPT`).

The literal parser of M21b runs the same `parseAtP` on the rows it classifies.
-/

namespace CDEBot.Arith.ParseProg

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (ifEq ifEq₂ ltP wordC encL b2n)
open MenuProg (wordsCode)
open CanonProg (opCode optOp)

/-- **The code of a parse of a canonical print**: its identifier and the stack of the classified
lines of its tree. -/
noncomputable def optPT : Option (Bytes × Tree Bytes Bytes) → ℕ
  | none => 0
  | some (p, T) => pair (wordnum p) (encL ((ops 1 T).map opCode)) + 1

open InstProg (eval_ifEq_nat eval_ifEq₂_nat eval_ltP_nat)
open TrialC (fsub_nat)
open CanonProg (opCode classifyP classifyP_nat headnameP headnameP_nat)
open TextProg (lenLP lenLP_nat linesP linesP_nat validtextP validtextP_nat)
open MenuProg (tabulateP tabulateP_nat lastP lastP_nat dropLastP dropLastP_nat
  valididP valididP_nat)
open SubstProg (dropP nthP)
open TableProg (dropP_all nthP_getD tableP table_spec pi₁_zero' pi₂_zero')
open WireProg (optB)

/-! ## The positional parser -/

/-- Indentation level at a classified row, with zero at an absent row. -/
def firstLevel (o : Option (Op Bytes Bytes)) : ℕ := (o.map Op.level).getD 0

/-- An optional classified row at a position. -/
def rowAt (cs : List (Option (Op Bytes Bytes))) (pos : ℕ) : Option (Op Bytes Bytes) :=
  cs.getD pos none

/-- Parse to an end position, with zero denoting failure and every position shifted by one. -/
def parseEnd (cs : List (Option (Op Bytes Bytes))) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, pos, j =>
    match rowAt cs pos with
    | some (.leaf j' _) => if j' = j then pos + 2 else 0
    | some (.guard j' _ _) =>
      if j' = j then
        let a := parseEnd cs f (pos + 1) (j + 1)
        if a ≠ 0 ∧ rowAt cs (a - 1) = some (.els j) then parseEnd cs f a (j + 1) else 0
      else 0
    | _ => 0

theorem parseEnd_level (cs : List (Option (Op Bytes Bytes))) (f pos j : ℕ) :
    parseEnd cs f pos j =
      if firstLevel (rowAt cs pos) = j then parseEnd cs f pos (firstLevel (rowAt cs pos))
      else 0 := by
  cases f with
  | zero => simp [parseEnd]
  | succ f =>
    rcases hr : rowAt cs pos with _ | o
    · simp [parseEnd, hr]
    cases o with
    | leaf => simp [parseEnd, hr, firstLevel, Op.level]
    | els => simp [parseEnd, hr]
    | guard j' d b => by_cases h : j' = j <;> simp [parseEnd, hr, firstLevel, Op.level, h]

private theorem rowAt_drop (cs : List (Option (Op Bytes Bytes))) (p : ℕ) :
    rowAt cs p = (cs.drop p).head?.getD none := by
  rw [rowAt, List.getD_eq_getElem?_getD, List.head?_eq_getElem?, List.getElem?_drop]
  simp

private theorem rest_drop (cs : List (Option (Op Bytes Bytes))) (f pos j : ℕ)
    {T : Tree Bytes Bytes} {r : List (Option (Op Bytes Bytes))}
    (h : parseWith id f j (cs.drop pos) = some (T, r)) :
    cs.drop (cs.length - r.length) = r := by
  have e := eq_of_parseWith id some (fun _ _ h => h) f j _ _ _ h
  have hl := congrArg List.length e
  simp only [List.length_drop, List.length_append, List.length_map] at hl
  have hp : pos ≤ cs.length := by
    have hn := List.length_pos_iff.2 (ops_ne_nil j T)
    omega
  have he : cs.length - r.length = pos + (ops j T).length := by omega
  rw [he, ← List.drop_drop, e]
  simpa only [List.length_map] using List.drop_left (l₁ := (ops j T).map some) (l₂ := r)

private theorem parseEnd_nat (cs : List (Option (Op Bytes Bytes))) (f pos j : ℕ) :
    parseEnd cs f pos j =
      match parseWith id f j (cs.drop pos) with
      | none => 0
      | some (_, r) => cs.length - r.length + 1 := by
  induction f generalizing pos j with
  | zero => rfl
  | succ f ih =>
    have hrow := rowAt_drop cs pos
    rcases hr : cs.drop pos with _ | ⟨o, v⟩
    · simp [parseEnd, parseWith, hr, hrow]
    have hv : cs.drop (pos + 1) = v := by rw [← List.drop_drop, hr]; rfl
    have hp : pos < cs.length := by
      have h := congrArg List.length hr
      simp only [List.length_drop, List.length_cons] at h
      omega
    rcases o with _ | o
    · simp [parseEnd, parseWith, hr, hrow]
    cases o with
    | els j' => simp [parseEnd, parseWith, hr, hrow]
    | leaf j' a =>
      have hl : cs.length - v.length + 1 = pos + 2 := by
        have h := congrArg List.length hv
        simp only [List.length_drop] at h
        omega
      by_cases h : j' = j <;> simp [parseEnd, parseWith, hr, hrow, h, hl]
    | guard j' d b =>
      by_cases h : j' = j
      · subst j'
        simp only [parseEnd, hrow, hr, List.head?_cons, Option.getD_some, ↓reduceIte,
          parseWith, id_eq]
        rw [ih, hv]
        rcases hu : parseWith id f (j + 1) v with _ | ⟨U, r⟩
        · simp
        have he := rest_drop cs f (pos + 1) (j + 1) (hv.symm ▸ hu)
        let q := cs.length - r.length
        have hq : rowAt cs q = r.head?.getD none := by rw [rowAt_drop, he]
        rcases r with _ | ⟨c, r⟩
        · have hnil : rowAt cs cs.length = none := by simpa [q] using hq
          simp [hnil]
        have hvr : cs.drop (q + 1) = r := by rw [← List.drop_drop, he]; rfl
        simp only [Nat.add_sub_cancel]
        change (if q + 1 ≠ 0 ∧ rowAt cs q = some (.els j)
          then parseEnd cs f (q + 1) (j + 1) else 0) = _
        rw [hq, ih, hvr]
        rcases c with _ | c
        · simp
        cases c with
        | leaf => simp
        | guard => simp
        | els j'' =>
          by_cases heq : j'' = j <;> simp [heq]
          cases parseWith id f (j + 1) r <;> rfl
      · simp [parseEnd, parseWith, hr, hrow, h]

private theorem parseWith_saturated (cs : List (Option (Op Bytes Bytes))) (j f : ℕ)
    (h : cs.length ≤ f) : parseWith id f j cs = parse id j cs := by
  have good {f f' : ℕ} {T : Tree Bytes Bytes} {r : List (Option (Op Bytes Bytes))}
      (he : parseWith id f j cs = some (T, r)) (hl : cs.length ≤ f') :
      parseWith id f' j cs = some (T, r) := by
    have e := eq_of_parseWith id some (fun _ _ e => e) f j cs T r he
    have hx : (ops j T).length ≤ cs.length := by rw [e]; simp
    rw [e]
    exact parseWith_ops id some T j r f' (by simp) (hx.trans hl)
  unfold parse
  rcases e : parseWith id f j cs with _ | ⟨T, r⟩
  · rcases e' : parseWith id cs.length j cs with _ | ⟨T, r⟩
    · rfl
    · rw [good e' h] at e
      contradiction
  · exact (good e le_rfl).symm

/-! ## The table on classified lines -/

/-- Fetch a classified line by position. -/
def rowP : Fn 2 := .call₂ nthP (.var 1) (.var 0)

private theorem rowP_nat (cs : List (Option (Op Bytes Bytes))) (p : ℕ) :
    rowP.eval ![encL (cs.map optOp), p] = optOp (rowAt cs p) := by
  simp only [rowP, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    nthP_getD, rowAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[p]? <;> rfl

/-- Read the level from a coded optional row. -/
def firstLevelP : Fn 1 :=
  let o : Fn 1 := .sub (.var 0) .one
  ifEq (.fst o) 2 (.snd o) (.fst (.snd o))

private theorem firstLevelP_nat (o : Option (Op Bytes Bytes)) :
    firstLevelP.eval ![optOp o] = firstLevel o := by
  rcases o with _ | o
  · simp [firstLevelP, eval_ifEq_nat, optOp, firstLevel, pi₁_zero', pi₂_zero']
  cases o <;> simp [firstLevelP, eval_ifEq_nat, optOp, opCode, firstLevel, Op.level]

/-- Lookup in a parser table, checking that the requested level matches the row. Inputs are the
table, classified rows, and the packed position and level. -/
def checkedP : Fn 3 :=
  let p : Fn 3 := .fst (.var 2)
  let j : Fn 3 := .snd (.var 2)
  ifEq₂ (.call₁ firstLevelP (.call₂ rowP (.var 1) p)) j
    (.call₂ nthP p (.var 0)) .zero

private theorem checkedP_nat (cs : List (Option (Op Bytes Bytes))) (f t : ℕ)
    (ht : ∀ p, nthP.eval ![p, t] = parseEnd cs f p (firstLevel (rowAt cs p))) (p j : ℕ) :
    checkedP.eval ![t, encL (cs.map optOp), pair p j] = parseEnd cs f p j := by
  simp only [checkedP, eval_ifEq₂_nat, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_var, Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pi₁_pair, pi₂_pair, rowP_nat, firstLevelP_nat, ht]
  exact (parseEnd_level cs f p j).symm

/-- Compute one row's end position from the preceding table round. -/
def parseStepP : Fn 3 :=
  let o : Fn 3 := .call₂ rowP (.var 2) (.var 0)
  let tag : Fn 3 := .fst (.sub o .one)
  let j : Fn 3 := .fst (.snd (.sub o .one))
  let d : Fn 3 := .add j .one
  let a : Fn 3 := .call₃ checkedP (.var 1) (.var 2) (.pr (.add (.var 0) .one) d)
  .ite o (ifEq tag 0 (.add (.var 0) (.num 2))
    (ifEq tag 1
      (.ite a
        (ifEq₂ (.call₂ rowP (.var 2) (.sub a .one)) (.add (.pr (.num 2) j) .one)
          (.call₃ checkedP (.var 1) (.var 2) (.pr a d)) .zero) .zero) .zero)) .zero

private theorem rowAt_els_iff (o : Option (Op Bytes Bytes)) (j : ℕ) :
    optOp o = optOp (some (.els j)) ↔ o = some (.els j) := by
  rcases o with _ | o
  · simp [optOp]
  cases o <;> simp [optOp, opCode, pair_ext_iff]

private theorem parseStepP_nat (cs : List (Option (Op Bytes Bytes))) (f t : ℕ)
    (ht : ∀ p, nthP.eval ![p, t] = parseEnd cs f p (firstLevel (rowAt cs p))) (p : ℕ) :
    parseStepP.eval ![p, t, encL (cs.map optOp)] =
      parseEnd cs (f + 1) p (firstLevel (rowAt cs p)) := by
  simp only [parseStepP, Fn.eval_ite, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_var, Fn.eval_one,
    Fn.eval_zero, Fn.eval_sub, Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, InstProg.eval_num_nat,
    fsub_nat, eval_ifEq_nat, eval_ifEq₂_nat, rowP_nat, checkedP_nat cs f t ht, parseEnd]
  cases hr : rowAt cs p with
  | none => rfl
  | some o =>
    cases o with
    | leaf => simp [optOp, opCode, firstLevel, Op.level]
    | els => simp [optOp, opCode]
    | guard j d b =>
      simp only [optOp, opCode, firstLevel, Op.level, Option.map_some, Option.getD_some,
        Nat.add_one_ne_zero, Nat.add_sub_cancel, pi₁_pair, pi₂_pair, ↓reduceIte]
      let a := parseEnd cs f (p + 1) (j + 1)
      have he := rowAt_els_iff (rowAt cs (a - 1)) j
      change (if a = 0 then 0 else if optOp (rowAt cs (a - 1)) = optOp (some (.els j))
        then parseEnd cs f a (j + 1) else 0) = _
      by_cases h : a = 0 <;> simp [a, h, he]

private theorem parseTable_nat (cs : List (Option (Op Bytes Bytes))) (f p : ℕ) :
    nthP.eval ![p, (tableP parseStepP lenLP).eval ![f, encL (cs.map optOp)]] =
      parseEnd cs f p (firstLevel (rowAt cs p)) := by
  let good := fun f p n => n = parseEnd cs f p (firstLevel (rowAt cs p))
  have hlen : lenLP.eval ![encL (cs.map optOp)] = cs.length := by simp [lenLP_nat]
  apply table_spec parseStepP lenLP _ _ hlen good
  · intro p n hn
    exact hn
  · intro f p n hn hp
    have hr : rowAt cs p = none := List.getD_eq_default _ _ hp
    simpa [good, parseEnd, hr] using hn
  · intro f t ht p n h _
    rw [show n = _ from h]
    exact parseStepP_nat cs f t (fun p => ht p _ rfl) p
  · rfl

/-- **`parse` on classified lines, by position** (inputs `C`, `⟪pos, lev⟫`): `0` if the parser at
level `lev` fails on the lines from `pos` on, else one more than the position of the rest. -/
def parseAtP : Fn 2 :=
  .call₃ checkedP (.call₂ (tableP parseStepP lenLP) (.call₁ lenLP (.var 0)) (.var 0))
    (.var 0) (.var 1)

theorem parseAtP_nat (cs : List (Option (Op Bytes Bytes))) (pos lev : ℕ) :
    parseAtP.eval ![encL (cs.map optOp), pair pos lev] =
      match parse id lev (cs.drop pos) with
      | none => 0
      | some (_, r) => cs.length - r.length + 1 := by
  simp only [parseAtP, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_nat, List.length_map]
  rw [checkedP_nat cs _ _ (parseTable_nat cs _), parseEnd_nat, parseWith_saturated]
  simp

/-! ## Canonical sources -/

private theorem parseWith_classify_map {L : Type} (cls : L → Option (Op Bytes Bytes))
    (f j : ℕ) (ls : List L) :
    parseWith id f j (ls.map cls) = (parseWith cls f j ls).map fun (T, r) => (T, r.map cls) := by
  induction f generalizing j ls with
  | zero => rfl
  | succ f ih =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      simp only [List.map_cons, parseWith, id_eq]
      cases hc : cls l with
      | none => rfl
      | some o =>
        cases o with
        | els => rfl
        | leaf j' a =>
          by_cases h : j' = j <;> simp [h]
        | guard j' d b =>
          by_cases h : j' = j
          · simp only [h, ↓reduceIte, ih]
            rcases parseWith cls f (j + 1) ls with _ | ⟨U, _ | ⟨e, v⟩⟩
            · rfl
            · rfl
            simp only [Option.map_some, List.map_cons]
            cases hce : cls e with
            | none => rfl
            | some o =>
              cases o with
              | leaf => rfl
              | guard => rfl
              | els j'' =>
                by_cases h' : j'' = j
                · simp only [h', ↓reduceIte, ih]
                  cases parseWith cls f (j + 1) v <;> rfl
                · simp [h']
          · simp [h]

theorem parse_classify_map {L : Type} (cls : L → Option (Op Bytes Bytes))
    (j : ℕ) (ls : List L) :
    parse id j (ls.map cls) = (parse cls j ls).map fun (T, r) => (T, r.map cls) := by
  simp [parse, parseWith_classify_map]

/-- Classify every body line at a fixed identifier and menu. -/
def classRowsP : Fn 3 :=
  let get : Fn 2 := .call₃ classifyP (.fst (.var 1)) (.fst (.snd (.var 1)))
    (.call₂ nthP (.var 0) (.snd (.snd (.var 1))))
  .call₂ (tabulateP get) (.call₁ lenLP (.var 2)) (.pr (.var 0) (.pr (.var 1) (.var 2)))

private theorem classRowsP_nat (p : Bytes) (m ls : List Bytes) :
    classRowsP.eval ![wordnum p, wordsCode m, wordsCode ls] =
      encL ((ls.map (classify p m)).map optOp) := by
  have hlen : lenLP.eval ![wordsCode ls] = ls.length := by simp [wordsCode, lenLP_nat]
  simp only [classRowsP, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_pr, Fn.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hlen, tabulateP_nat,
    Fn.eval_call₃, Fn.eval_fst, Fn.eval_snd, pi₁_pair, pi₂_pair]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < ls.length := by simpa using h₂
    have he : nthP.eval ![i, wordsCode ls] = wordnum ls[i] := by
      simp [wordsCode, nthP_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [List.getElem_map, List.getElem_range, he, classifyP_nat]

/-- On a full parse of the classified lines, return the identifier and those lines (inputs the
identifier and the stack of classified lines). -/
def finishParseP : Fn 2 :=
  let rows : Fn 2 := .var 1
  let size : Fn 2 := .call₁ lenLP rows
  let get : Fn 2 := .sub (.call₂ nthP (.var 0) (.var 1)) .one
  ifEq₂ (.call₂ parseAtP (.var 1) (.pr .zero .one))
    (.add size .one) (.add (.pr (.var 0) (.call₂ (tabulateP get) size rows)) .one) .zero

private theorem stripOpTags_nat (ls : List (Op Bytes Bytes)) :
    (tabulateP (.sub (.call₂ nthP (.var 0) (.var 1)) .one)).eval
      ![ls.length, encL ((ls.map some).map optOp)] = encL (ls.map opCode) := by
  rw [tabulateP_nat]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < ls.length := by simpa using h₂
    simp [nthP_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, optOp]

theorem finishParseP_nat (p : Bytes) (cs : List (Option (Op Bytes Bytes))) :
    finishParseP.eval ![wordnum p, encL (cs.map optOp)] =
      optPT (match parse id 1 cs with | some (T, []) => some (p, T) | _ => none) := by
  simp only [finishParseP, eval_ifEq₂_nat, Fn.eval_call₂, Fn.eval_call₁, Fn.eval_pr, Fn.eval_add,
    Fn.eval_var, Fn.eval_zero, Fn.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, lenLP_nat,
    List.length_map, parseAtP_nat, List.drop_zero]
  unfold parse
  rcases hp : parseWith id cs.length 1 cs with _ | ⟨T, _ | ⟨c, r⟩⟩
  · simp [optPT]
  · have he := eq_of_parseWith id some (fun _ _ e => e) cs.length 1 cs T [] hp
    rw [show cs = (ops 1 T).map some by simpa using he]
    have hs := stripOpTags_nat (ops 1 T)
    simp only [List.map_map] at hs
    simp [optPT, hs]
  · have he := eq_of_parseWith id some (fun _ _ e => e) cs.length 1 cs T _ hp
    have hl := congrArg List.length he
    simp only [List.length_append, List.length_map, List.length_cons] at hl
    have hn : cs.length - (r.length + 1) ≠ cs.length := by omega
    simp [hn, optPT]

/-- Parse the header and body of a newline-terminated list of lines. -/
def parseRowsP : Fn 2 :=
  let v : Fn 2 := .call₁ dropLastP (.var 1)
  let p : Fn 2 := .call₁ headnameP (.call₂ nthP .zero v)
  let name : Fn 2 := .sub p .one
  .ite v
    (.ite p
      (.ite (.call₂ valididP name (.var 0))
        (.call₂ finishParseP name (.call₃ classRowsP name (.var 0) (.call₂ dropP .one v)))
        .zero)
      .zero) .zero

private theorem parseRowsP_nat (m : List Bytes) (rows : List Bytes) :
    parseRowsP.eval ![wordsCode m, wordsCode rows] =
      optPT (match rows.dropLast with
        | [] => none
        | h :: v => match headname h with
          | none => none
          | some p =>
            if validid p m then
              match parseBody p m 1 v with
              | some (T, []) => some (p, T)
              | _ => none
            else none) := by
  have hd : dropLastP.eval ![wordsCode rows] = wordsCode rows.dropLast := by
    simp [wordsCode, dropLastP_nat, List.map_dropLast]
  simp only [parseRowsP, Fn.eval_ite, Fn.eval_call₃, Fn.eval_call₂, Fn.eval_call₁,
    Fn.eval_sub, Fn.eval_var, Fn.eval_one, Fn.eval_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, hd, fsub_nat]
  rcases h : rows.dropLast with _ | ⟨r, v⟩
  · simp [wordsCode, encL, optPT]
  have hn : nthP.eval ![0, wordsCode (r :: v)] = wordnum r := by simp [wordsCode, nthP_getD]
  have ht : dropP.eval ![1, wordsCode (r :: v)] = wordsCode v := by simp [wordsCode, dropP_all]
  have hv : wordsCode (r :: v) ≠ 0 := by simp [wordsCode, encL]
  simp only [hv, ↓reduceIte, hn, headnameP_nat]
  rcases headname r with _ | p
  · simp [optB, optPT]
  simp only [optB, Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, valididP_nat, ht,
    classRowsP_nat, finishParseP_nat, parse_classify_map, parseBody]
  cases validid p m
  · simp [optPT]
  rcases parse (classify p m) 1 v with _ | ⟨T, _ | ⟨r', v'⟩⟩ <;> simp

/-- **`parseText`** (inputs `S`, `t`). -/
def parseTextP : Fn 2 :=
  let rows : Fn 2 := .call₁ linesP (.var 1)
  let valid : Fn 2 := .call₁ validtextP (.var 1)
  .ite (.mul valid (ltP (.num 2) (.call₁ lenLP rows)))
    (ifEq (.call₁ lastP rows) 1 (.call₂ parseRowsP (.var 0) rows) .zero) .zero

theorem parseTextP_nat (m : List Bytes) (t : Bytes) :
    parseTextP.eval ![wordsCode m, wordnum t] = optPT (parseText m t) := by
  generalize hr : splitOn newline t = rows
  have hlast : ((rows.map wordnum).getLast?).getD 0 = 1 ↔ rows.getLast? = some [] := by
    rw [List.getLast?_map]
    cases rows.getLast? with
    | none => simp
    | some r =>
      change wordnum r = wordnum [] ↔ some r = some []
      simp [wordnum_injective.eq_iff]
  have hp := parseRowsP_nat m rows
  change parseRowsP.eval ![wordsCode m, encL (rows.map wordnum)] = _ at hp
  simp only [parseTextP, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_var,
    Fn.eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one, linesP_nat, validtextP_nat,
    eval_ltP_nat, InstProg.eval_num_nat, eval_ifEq_nat, lenLP_nat, List.length_map, lastP_nat,
    hr, hlast, hp, parseText]
  have hh : 2 < rows.length ↔ 3 ≤ rows.length := by omega
  cases validtext t <;> by_cases hn : 3 ≤ rows.length <;>
    by_cases hl : rows.getLast? = some [] <;> simp [hn, hl, hh, optPT]
  rfl

end CDEBot.Arith.ParseProg
