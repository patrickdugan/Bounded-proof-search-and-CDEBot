import CDEBot.Arith.LowerProg

/-!
# The graph translation `tr gs` as a program (M20a)

The table of `AttrTable` again, with the registry code `gsCode gs` as the extra input. The
attribute of a term is the code of its value graph `graph gs t`, and the attribute of a formula
is the code of `tr gs` of it.

A value graph of a term with tag `c` and children `t₀, …, t_{m-1}` is
`graphNode [graph gs t₀, …] core`: `m` existential binders, a conjunct for each child graph with
its inputs moved past the witnesses, and the core of the tag, which for the word operations is an
entry of the registry instantiated by `many`. The term step builds it from the children's graphs
on the stack of the children loop (`chainG`).

## Main results

* `TrProg.trP_nat`: `trP` computes `tr gs` on codes.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL ifEq c256 wordC tArityP varCodeP)
open SubstProg (nthP)
open TableProg WireProg ReadProg AttrTable AttrProg

namespace TrProg

/-! ## Programs -/

section Programs

/-- Registry entry `n` (`⊥` when absent), from the registry code `gX`. -/
def gsAt (n : ℕ) : Fn 3 :=
  .ite (.call₂ nthP (.num n) gX) (.call₂ nthP (.num n) gX) (wordC [50])

/-- The graph of registry entry `n` at the slots `args`. -/
noncomputable def regC (n : ℕ) (args : List Term) : Fn 3 :=
  .call₂ SubstProg.fmanyP (gsAt n) (.num (pair args.length (SubstProg.termsCode args)))

/-- The core of the value graph of a term with the tag at the position. -/
noncomputable def coreC : Fn 3 :=
  ifEq cX 49 (wordC (Formula.eq (.var 0) .zero).encode)
  (ifEq cX 50 (wordC (Formula.eq (.var 1) (.succ (.var 0))).encode)
  (ifEq cX 51 (wordC (Formula.eq (.var 2) (.add (.var 1) (.var 0))).encode)
  (ifEq cX 52 (wordC (Formula.eq (.var 2) (.mul (.var 1) (.var 0))).encode)
  (ifEq cX 53 (regC 0 [.var 1, .var 0, .var 2])
  (ifEq cX 54 (regC 1 [.var 0, .var 1])
  (ifEq cX 55 (regC 2 [.var 0, .var 1])
  (ifEq cX 56 (regC 3 [.var 1, .var 0, .var 2])
  (ifEq cX 57 (regC 4 [.var 0, .var 1])
  (ifEq cX 97 (regC 5 [.var 1, .var 0, .var 2])
  (ifEq cX 98 (regC 6 [.var 0, .var 1])
  (regC 7 [.var 3, .var 2, .var 1, .var 0, .var 4])))))))))))

/-- `m` existential tags. -/
def sevensG : Fn 1 := .prec (wordC []) (.cat (.var 0) (wordC [55]))

/-- The conjuncts of a value graph (inputs `j`, `S`, `m`): `4 G₀' 4 G₁' ⋯` for the first `j`
children, where `S` is the reversed stack of the `m` children's graphs and `Gᵢ'` is graph `i`
with its inputs moved past the witnesses, at witness `m - 1 - i`. -/
def bodyG : Fn 3 :=
  .prec (wordC [])
    (.cat (.cat (.var 0) (wordC [52]))
      (.call₂ SubstProg.finstP
        (.call₃ SubstProg.fshiftP (.call₂ nthP (.sub (.sub (.var 3) (.var 1)) .one) (.var 2))
          (.add (.var 3) .one) .one)
        (.call₁ varCodeP (.sub (.sub (.var 3) (.var 1)) .one))))

/-- The number field after the tag. -/
def numFX : Fn 3 := .call₂ numFieldP aX (.add pX .one)

/-- The entry of a term: its end and the code of its value graph. -/
noncomputable def trT : Fn 3 :=
  ifEq cX 48 (pushP chQ (.cat (wordC [48, 48, 48, 46])
      (.call₁ varCodeP (.add (.snd (.sub numFX .one)) .one))))
    (ifEq cX 63 (pushP chQ (wordC [50]))
      (pushP (.fst chainT) (.cat (.cat (.call₁ sevensG (tArityP cX))
        (.call₃ bodyG (tArityP cX) (.snd (.snd chainT)) (tArityP cX))) coreC)))

/-- A graph with its inputs moved past two witnesses, at witness `n`. -/
def instC (c : Fn 3) (n : ℕ) : Fn 3 :=
  .call₂ SubstProg.finstP (.call₃ SubstProg.fshiftP c (.num 2) .one) (.call₁ varCodeP (.num n))

/-- The translation of an atomic formula with tag `k`. -/
def atomC (k : UInt8) : Fn 3 :=
  .cat (.cat (.cat (.cat (wordC [55, 55, 52]) (instC (c₁ 0) 1)) (wordC [52])) (instC (c₂ 0) 0))
    (wordC [k, 48, 49, 46, 48, 48, 46])

/-- The entry of a formula: its end and the code of `tr gs` of it. -/
def trF : Fn 3 :=
  ifEq cX 48 (pushP (q₂ 0) (atomC 48))
  (ifEq cX 49 (pushP (q₂ 0) (atomC 49))
  (ifEq cX 50 (pushP (.add pX .one) (wordC [50]))
  (ifEq cX 51 (pushP (q₂ 1) (.cat (.cat (wordC [51]) (c₁ 1)) (c₂ 1)))
  (ifEq cX 52 (pushP (q₂ 1) (.cat (.cat (wordC [52]) (c₁ 1)) (c₂ 1)))
  (ifEq cX 53 (pushP (q₂ 1) (.cat (.cat (wordC [53]) (c₁ 1)) (c₂ 1)))
  (ifEq cX 54 (pushP (q₁ 1) (.cat (wordC [54]) (c₁ 1)))
  (ifEq cX 55 (pushP (q₁ 1) (.cat (wordC [55]) (c₁ 1)))
  (pushP chQ fieldCode))))))))

/-- One entry of the table of `tr gs`. -/
noncomputable def trStep : Fn 3 := .ite (.mod (.var 0) (.num 2)) trF trT

/-- **`tr gs`** (inputs `a` and the registry code). -/
noncomputable def trP : Fn 2 :=
  .snd (.sub (lookP (.call₂ (tableP trStep sizeA) (.add (.len (.var 0)) .one)
    (.pr (.var 0) (.var 1))) (.num 1)) .one)

/-- The children of a term. -/
def kids : Term → List Term
  | .succ a | .dec a | .len a | .d a | .beta a => [a]
  | .add a b | .mul a b | .cat a b | .quot a b | .inst a b => [a, b]
  | .good a b c e => [a, b, c, e]
  | _ => []

/-- The wire tag of a term. -/
def tagOf : Term → UInt8
  | .var _ => 48 | .zero => 49 | .succ _ => 50 | .add .. => 51 | .mul .. => 52
  | .cat .. => 53 | .dec _ => 54 | .len _ => 55 | .quot .. => 56 | .d _ => 57
  | .inst .. => 97 | .beta _ => 98 | .good .. => 99 | .param _ => 63

end Programs

section Nat

open TrialC InstProg

variable (gs : List Formula)

/-- The code of a registry. -/
noncomputable def gsCode : ℕ := encL (gs.map fun g => wordnum g.encode)

/-- The core of the value graph of a term. -/
def gcore : Term → Formula
  | .zero => .eq (.var 0) .zero
  | .succ _ => .eq (.var 1) (.succ (.var 0))
  | .add .. => .eq (.var 2) (.add (.var 1) (.var 0))
  | .mul .. => .eq (.var 2) (.mul (.var 1) (.var 0))
  | .cat .. => registry gs 0 [.var 1, .var 0, .var 2]
  | .dec _ => registry gs 1 [.var 0, .var 1]
  | .len _ => registry gs 2 [.var 0, .var 1]
  | .quot .. => registry gs 3 [.var 1, .var 0, .var 2]
  | .d _ => registry gs 4 [.var 0, .var 1]
  | .inst .. => registry gs 5 [.var 1, .var 0, .var 2]
  | .beta _ => registry gs 6 [.var 0, .var 1]
  | .good .. => registry gs 7 [.var 3, .var 2, .var 1, .var 0, .var 4]
  | _ => .falsum

theorem kids_spec (t : Term) (hv : ∀ i, t ≠ .var i) (hp : ∀ j, t ≠ .param j) :
    t.encode = tagOf t :: ((kids t).map Term.encode).flatten ∧
      Machine.tArity (tagOf t).toNat = (kids t).length ∧ (tagOf t).toNat ≠ 48 ∧
      (tagOf t).toNat ≠ 63 ∧ graph gs t = graphNode ((kids t).map (graph gs)) (gcore gs t) := by
  cases t
  case var i => exact absurd rfl (hv i)
  case param j => exact absurd rfl (hp j)
  all_goals exact ⟨by simp [Term.encode, kids, tagOf], rfl, by simp [tagOf], by simp [tagOf], rfl⟩

theorem gsAt_nat {v : Fin 3 → ℕ} (hG : gX.eval v = gsCode gs) (n : ℕ) :
    (gsAt n).eval v = wordnum (gs.getD n .falsum).encode := by
  simp only [gsAt, Fn.eval_ite, Fn.eval_call₂, eval_num_nat, hG, gsCode, nthP_getD,
    eval_wordC_nat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases h : gs[n]? with
  | none => simp [Formula.encode]
  | some g =>
    have := one_le_wordnum g.encode
    simp [show wordnum g.encode ≠ 0 by omega]

theorem regC_nat {v : Fin 3 → ℕ} (hG : gX.eval v = gsCode gs) (n : ℕ) (args : List Term) :
    (regC n args).eval v = wordnum (registry gs n args).encode := by
  simp only [regC, Fn.eval_call₂, gsAt_nat gs hG, eval_num_nat, SubstProg.fmanyP_nat, registry]

theorem coreC_nat {v : Fin 3 → ℕ} (hG : gX.eval v = gsCode gs) (t : Term)
    (hv : ∀ i, t ≠ .var i) (hp : ∀ j, t ≠ .param j) (hX : cX.eval v = (tagOf t).toNat) :
    coreC.eval v = wordnum (gcore gs t).encode := by
  cases t
  case var i => exact absurd rfl (hv i)
  case param j => exact absurd rfl (hp j)
  all_goals
    simp only [tagOf, UInt8.reduceToNat] at hX
    simp [coreC, eval_ifEq_nat, hX, regC_nat gs hG, eval_wordC_nat, gcore]

theorem sevensG_nat (m : ℕ) : sevensG.eval ![m] = wordnum (List.replicate m 55) := by
  induction m with
  | zero => simp [sevensG, eval_wordC_nat, wordnum]
  | succ m ih =>
    rw [show sevensG.eval ![m + 1] = wcat (sevensG.eval ![m]) (wordnum [55]) by
      simp [sevensG, eval_wordC_nat], ih, wcat_nat, catCode_wordnum, List.replicate_succ']

/-- The conjunct of child `i` in a value graph with `m` children. -/
def conj (m : ℕ) (g : Formula) (i : ℕ) : Formula :=
  (g.shift (m + 1) 1).instantiate (.var (m - 1 - i))

theorem bodyG_nat (ks : List Formula) : ∀ j ≤ ks.length,
    bodyG.eval ![j, encL (ks.reverse.map fun g => wordnum g.encode), ks.length] =
      wordnum (((ks.zipIdx.take j).map fun p => 52 :: (conj ks.length p.1 p.2).encode).flatten)
  | 0, _ => by simp [bodyG, eval_wordC_nat, wordnum]
  | j + 1, hj => by
    have ih := bodyG_nat ks j (by omega)
    have hnth : nthP.eval ![ks.length - j - 1, encL (ks.reverse.map fun g => wordnum g.encode)] =
        wordnum ks[j].encode := by
      rw [nthP_getD, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
        List.getElem_reverse]
      congr 3
      omega
    have h1 : bodyG.eval ![j + 1, encL (ks.reverse.map fun g => wordnum g.encode), ks.length] =
        wcat (wcat (bodyG.eval ![j, encL (ks.reverse.map fun g => wordnum g.encode), ks.length])
          (wordnum [52]))
          (SubstProg.finstP.eval ![SubstProg.fshiftP.eval ![nthP.eval ![ks.length - j - 1,
            encL (ks.reverse.map fun g => wordnum g.encode)], ks.length + 1, 1],
            varCodeP.eval ![ks.length - j - 1]]) := by
      simp [bodyG, eval_wordC_nat, fsub_nat]
    rw [h1, ih, hnth, SubstProg.fshiftP_nat, varCodeP_nat, SubstProg.finstP_nat, wcat_nat,
      wcat_nat, catCode_wordnum, catCode_wordnum,
      List.take_succ_eq_append_getElem (by simp; omega), List.getElem_zipIdx]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, conj, Nat.zero_add, List.append_assoc,
      List.singleton_append,
      show ks.length - j - 1 = ks.length - 1 - j by omega]

theorem existn_encode (n : ℕ) (f : Formula) :
    (Formula.existn n f).encode = List.replicate n 55 ++ f.encode := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [Formula.existn, ih, Formula.encode, List.replicate_succ']

theorem foldr_encode (m : ℕ) (core : Formula) (l : List (Formula × ℕ)) :
    (l.foldr (fun (p : Formula × ℕ) acc => .and (conj m p.1 p.2) acc) core).encode =
      (l.map fun p => 52 :: (conj m p.1 p.2).encode).flatten ++ core.encode := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [Formula.encode, ih]

theorem graphNode_encode (ks : List Formula) (core : Formula) :
    (graphNode ks core).encode = List.replicate ks.length 55 ++
      ((ks.zipIdx.map fun p => 52 :: (conj ks.length p.1 p.2).encode).flatten ++ core.encode) := by
  rw [graphNode, existn_encode, ← foldr_encode]
  rfl

theorem binary_one : Term.binary 1 = [49] := by
  rw [Term.binary]; rfl

/-! ## The steps -/

/-- The entries of the table of `tr gs`. -/
abbrev LooksR (w : Bytes) (f T : ℕ) : Prop :=
  LooksA w (fun t => wordnum (graph gs t).encode) (fun g => wordnum (tr gs g).encode) f T

theorem trT_nat {w : Bytes} {f T : ℕ} (hL : LooksR gs w f T) {P : ℕ} {t : Term} {r : Bytes}
    (hd : w.drop P = t.encode ++ r) (hl : t.encode.length < f + 1) :
    trT.eval ![2 * P, T, xA w (gsCode gs)] =
      pair (P + t.encode.length) (wordnum (graph gs t).encode) + 1 := by
  obtain ⟨hA, hG, hP, -⟩ := ctxA w P 0 T (gsCode gs) (by norm_num)
  simp only [Nat.add_zero] at hA hG hP
  by_cases hv : ∃ i, t = .var i
  · obtain ⟨i, rfl⟩ := hv
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc] at hd ⊢
    obtain ⟨hq, -⟩ := field_nat hA hP hd (Abstract.dot_not_mem_binary i)
    have hX : cX.eval ![2 * P, T, xA w (gsCode gs)] = 48 := by rw [cX_nat hA hP hd]; rfl
    have hn : numField w (P + 1) = some (P + 1 + (Term.binary i).length + 1, i) :=
      Abstract.numField_eq_some.2 ⟨_, Abstract.chunk_eq_some.2 ⟨r,
        by rw [Abstract.drop_succ_of_drop hd], Abstract.dot_not_mem_binary i, rfl⟩,
        Abstract.numfield_binary i⟩
    have hN : numFX.eval ![2 * P, T, xA w (gsCode gs)] =
        pair (P + 1 + (Term.binary i).length + 1) i + 1 := by
      simp only [numFX, Fn.eval_call₂, Fn.eval_add, Fn.eval_one, hA, hP, numFieldP_nat, hn,
        optNN]
    simp only [trT, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      hq, Fn.eval_cat, eval_wordC_nat, Fn.eval_call₁, Fn.eval_snd, Fn.eval_sub, hN, fsub_nat,
      Nat.add_sub_cancel, pi₂_pair, varCodeP_nat, wcat_nat, catCode_wordnum, graph,
      Formula.encode, Term.encode, binary_zero, List.cons_append, List.nil_append]
  by_cases hp : ∃ j, t = .param j
  · obtain ⟨j, rfl⟩ := hp
    simp only [Term.encode, List.cons_append, List.nil_append, List.append_assoc] at hd ⊢
    obtain ⟨hq, -⟩ := field_nat hA hP hd (Abstract.dot_not_mem_binary j)
    have hX : cX.eval ![2 * P, T, xA w (gsCode gs)] = 63 := by rw [cX_nat hA hP hd]; rfl
    simp only [trT, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      hq, eval_wordC_nat, graph, Formula.encode, show (63 : ℕ) ≠ 48 by decide]
  have hv' : ∀ i, t ≠ .var i := fun i h => hv ⟨i, h⟩
  have hp' : ∀ j, t ≠ .param j := fun j h => hp ⟨j, h⟩
  obtain ⟨he, har, h48, h63, hg⟩ := kids_spec gs t hv' hp'
  rw [he] at hd hl
  rw [hg, he]
  simp only [List.cons_append] at hd
  have hX : cX.eval ![2 * P, T, xA w (gsCode gs)] = (tagOf t).toNat := cX_nat hA hP hd
  have hd1 := Abstract.drop_succ_of_drop hd
  have hlc : ∀ u ∈ kids t, u.encode.length < f := fun u hu => by
    have := length_le_flatten hu
    simp only [List.length_cons] at hl
    omega
  have hch := chainG_nat w _ _ f T (P + 1) (kids t) r hd1 hlc hL (kids t).length le_rfl
  rw [List.take_length] at hch
  have hC : chainT.eval ![2 * P, T, xA w (gsCode gs)] =
      chainG.eval ![(kids t).length, T, P + 1] := by
    simp only [chainT, Fn.eval_call₃, eval_tArityP_nat, hX, har, Fn.eval_var, Fn.eval_add,
      Fn.eval_one, hP, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hbody := bodyG_nat ((kids t).map (graph gs)) _ le_rfl
  rw [List.take_of_length_le (by simp), List.length_map,
    show ((kids t).map (graph gs)).reverse.map (fun g => wordnum g.encode) =
      (kids t).reverse.map (fun t => wordnum (graph gs t).encode) by simp] at hbody
  have hcore := coreC_nat gs hG t hv' hp' hX
  simp only [trT, eval_ifEq_nat, hX, h48, h63, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr,
    Fn.eval_one, Fn.eval_fst, Fn.eval_snd, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₃,
    eval_tArityP_nat, har, hC, hch, pi₁_pair, pi₂_pair, sevensG_nat, hcore, wcat_nat,
    catCode_wordnum, graphNode_encode, List.length_map, hbody]
  simp only [List.length_cons, List.append_assoc]
  congr 2
  omega

theorem trF_nat {w : Bytes} {f T : ℕ} (hL : LooksR gs w f T) {P : ℕ} {g : Formula} {r : Bytes}
    (hd : w.drop P = g.encode ++ r) (hl : g.encode.length < f + 1) :
    trF.eval ![2 * P + 1, T, xA w (gsCode gs)] =
      pair (P + g.encode.length) (wordnum (tr gs g).encode) + 1 := by
  obtain ⟨hA, -, hP, -⟩ := ctxA w P 1 T (gsCode gs) (by norm_num)
  have hT : (![2 * P + 1, T, xA w (gsCode gs)] : Fin 3 → ℕ) 1 = T := rfl
  cases g with
  | eq a b =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 48 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookT w _ _ hL ha (by omega)
    have l₂ := lookT w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 0 (by rw [Nat.add_zero]; exact l₁)
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 0 (by rw [Nat.add_zero]; exact l₁)
      (by rw [Nat.add_zero]; exact l₂)
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      atomC, instC, Fn.eval_cat, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_call₁, eval_num_nat,
      eval_wordC_nat, hq₂, hc₁, hc₂, SubstProg.fshiftP_nat, varCodeP_nat, SubstProg.finstP_nat,
      wcat_nat, catCode_wordnum, tr, existn_encode, Formula.encode]
    simp only [Term.encode, binary_zero, binary_one, List.cons_append, List.nil_append,
      List.append_assoc, List.replicate_succ, List.replicate_zero]
    congr 2
    omega
  | lt a b =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 49 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookT w _ _ hL ha (by omega)
    have l₂ := lookT w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 0 (by rw [Nat.add_zero]; exact l₁)
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 0 (by rw [Nat.add_zero]; exact l₁)
      (by rw [Nat.add_zero]; exact l₂)
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      atomC, instC, Fn.eval_cat, Fn.eval_call₂, Fn.eval_call₃, Fn.eval_call₁, eval_num_nat,
      eval_wordC_nat, hq₂, hc₁, hc₂, SubstProg.fshiftP_nat, varCodeP_nat, SubstProg.finstP_nat,
      wcat_nat, catCode_wordnum, tr, existn_encode, Formula.encode, show (49 : ℕ) ≠ 48 by decide]
    simp only [Term.encode, binary_zero, binary_one, List.cons_append, List.nil_append,
      List.append_assoc, List.replicate_succ, List.replicate_zero]
    congr 2
    omega
  | falsum =>
    simp only [Formula.encode, List.cons_append, List.nil_append] at hd ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 50 := by rw [cX_nat hA hP hd]; rfl
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      eval_wordC_nat, hP, tr, Formula.encode, List.length_singleton,
      show (50 : ℕ) ≠ 48 by decide, show (50 : ℕ) ≠ 49 by decide]
  | imp p q =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 51 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookF w _ _ hL ha (by omega)
    have l₂ := lookF w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 1 l₁
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 1 l₁ l₂
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₂, hc₁, hc₂, wcat_nat, catCode_wordnum, tr,
      Formula.encode, List.cons_append, List.nil_append,
      show (51 : ℕ) ≠ 48 by decide, show (51 : ℕ) ≠ 49 by decide, show (51 : ℕ) ≠ 50 by decide]
    congr 2
    omega
  | and p q =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 52 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookF w _ _ hL ha (by omega)
    have l₂ := lookF w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 1 l₁
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 1 l₁ l₂
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₂, hc₁, hc₂, wcat_nat, catCode_wordnum, tr,
      Formula.encode, List.cons_append, List.nil_append,
      show (52 : ℕ) ≠ 48 by decide, show (52 : ℕ) ≠ 49 by decide, show (52 : ℕ) ≠ 50 by decide,
      show (52 : ℕ) ≠ 51 by decide]
    congr 2
    omega
  | or p q =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc,
      List.length_cons, List.length_append] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 53 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have hb := Abstract.drop_add_of_drop ha
    have l₁ := lookF w _ _ hL ha (by omega)
    have l₂ := lookF w _ _ hL hb (by omega)
    obtain ⟨-, hc₁⟩ := child₁ hP hT 1 l₁
    obtain ⟨hq₂, hc₂⟩ := child₂ hP hT 1 l₁ l₂
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₂, hc₁, hc₂, wcat_nat, catCode_wordnum, tr,
      Formula.encode, List.cons_append, List.nil_append,
      show (53 : ℕ) ≠ 48 by decide, show (53 : ℕ) ≠ 49 by decide, show (53 : ℕ) ≠ 50 by decide,
      show (53 : ℕ) ≠ 51 by decide, show (53 : ℕ) ≠ 52 by decide]
    congr 2
    omega
  | all p =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 54 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have l₁ := lookF w _ _ hL ha (by omega)
    obtain ⟨hq₁, hc₁⟩ := child₁ hP hT 1 l₁
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₁, hc₁, wcat_nat, catCode_wordnum, tr,
      Formula.encode, List.cons_append, List.nil_append,
      show (54 : ℕ) ≠ 48 by decide, show (54 : ℕ) ≠ 49 by decide, show (54 : ℕ) ≠ 50 by decide,
      show (54 : ℕ) ≠ 51 by decide, show (54 : ℕ) ≠ 52 by decide, show (54 : ℕ) ≠ 53 by decide]
    congr 2
    omega
  | ex p =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.length_cons] at hd hl ⊢
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 55 := by rw [cX_nat hA hP hd]; rfl
    have ha := Abstract.drop_succ_of_drop hd
    have l₁ := lookF w _ _ hL ha (by omega)
    obtain ⟨hq₁, hc₁⟩ := child₁ hP hT 1 l₁
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      Fn.eval_cat, eval_wordC_nat, hq₁, hc₁, wcat_nat, catCode_wordnum, tr,
      Formula.encode, List.cons_append, List.nil_append,
      show (55 : ℕ) ≠ 48 by decide, show (55 : ℕ) ≠ 49 by decide, show (55 : ℕ) ≠ 50 by decide,
      show (55 : ℕ) ≠ 51 by decide, show (55 : ℕ) ≠ 52 by decide, show (55 : ℕ) ≠ 53 by decide,
      show (55 : ℕ) ≠ 54 by decide]
    congr 2
    omega
  | param j =>
    simp only [Formula.encode, List.cons_append, List.nil_append, List.append_assoc] at hd ⊢
    obtain ⟨hq, hc⟩ := field_nat hA hP hd (Abstract.dot_not_mem_binary j)
    have hX : cX.eval ![2 * P + 1, T, xA w (gsCode gs)] = 63 := by rw [cX_nat hA hP hd]; rfl
    simp only [trF, eval_ifEq_nat, hX, ↓reduceIte, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_one,
      hq, hc, tr, Formula.encode, List.cons_append, List.nil_append,
      show (63 : ℕ) ≠ 48 by decide, show (63 : ℕ) ≠ 49 by decide,
      show (63 : ℕ) ≠ 50 by decide, show (63 : ℕ) ≠ 51 by decide, show (63 : ℕ) ≠ 52 by decide,
      show (63 : ℕ) ≠ 53 by decide, show (63 : ℕ) ≠ 54 by decide, show (63 : ℕ) ≠ 55 by decide]

/-- **`tr gs` as a program.** -/
theorem trP_nat (g : Formula) :
    trP.eval ![wordnum g.encode, gsCode gs] = wordnum (tr gs g).encode := by
  have h := attr_table g.encode (fun t => wordnum (graph gs t).encode)
    (fun g => wordnum (tr gs g).encode) trStep sizeA (xA g.encode (gsCode gs)) (sizeA_nat _ _)
    (fun f T hL P t r hd hl => by
      have hs := (ctxA g.encode P 0 T (gsCode gs) (by norm_num)).2.2.2
      simp only [Nat.add_zero] at hs
      simp only [trStep, Fn.eval_ite, hs, ↓reduceIte]
      exact trT_nat gs hL hd hl)
    (fun f T hL P g' r hd hl => by
      have hs := (ctxA g.encode P 1 T (gsCode gs) (by norm_num)).2.2.2
      simp only [trStep, Fn.eval_ite, hs, Nat.one_ne_zero, ↓reduceIte]
      exact trF_nat gs hL hd hl) g rfl
  simp only [trP, lookP, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_call₂, Fn.eval_add,
    Fn.eval_len, Fn.eval_var, Fn.eval_pr, eval_num_nat, Matrix.cons_val_zero,
    Matrix.cons_val_one, wlen_wordnum, fsub_nat]
  rw [show pair (wordnum g.encode) (gsCode gs) = xA g.encode (gsCode gs) from rfl, h,
    Nat.add_sub_cancel, pi₂_pair]

end Nat

end TrProg

end CDEBot.Arith
