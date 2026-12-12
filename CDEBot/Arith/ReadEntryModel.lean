import CDEBot.Arith.EntryModel
import CDEBot.Arith.IterationModel
import CDEBot.Arith.NameProg
import CDEBot.Arith.PrintModel
import CDEBot.Arith.ReadProg
import CDEBot.Arith.StackModel

/-!
# Installed expression-table entries for model syntax (M22b)

The reader finds variables and ordinary constructor blocks in arbitrary word windows. Its
argument loop retains their endpoints, including when numerals or source names have
nonstandard length.
-/

namespace CDEBot.Arith.ReadProg

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open SubstProg (nthM)
open WireProg
open InstProg (eval_cast₁)
open TableProg (tableM sizeM)
open InstProg (eval_ifEq eval_ltP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def readerData (w : V) : V := pair w (pair 0 1)
private noncomputable def readerIndex (w p d s : V) : V := 2 * (p * (wlen w + 1) + d) + s

/-- A subexpression entry in the installed reader's table without declarations or parameters. -/
noncomputable def readEntryM (f w p d s : V) : V :=
  nthM (readerIndex w p d s) (tableM stepP sizeP f (readerData w))

private theorem readerIndex_bound {w p d s : V} (hp : p < wlen w)
    (hd : d < wlen w + 1) (hs : s < 2) : readerIndex w p d s < sizeM sizeP (readerData w) := by
  let D := wlen w + 1
  have hD : 0 < D := lt_of_le_of_lt zero_le (lt_add_one _)
  have hp' : p + 1 ≤ D := le_of_lt (add_lt_add_left hp 1)
  have hq : p * D + d < D * D := calc
    _ < p * D + D := (add_lt_add_iff_left _).mpr hd
    _ = (p + 1) * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp' zero_le
  have hq' := succ_le_iff_lt.mpr hq
  have h₂ : (0 : V) < 2 := by norm_num
  simp only [sizeM, sizeP, Fn.eval_mul, Fn.eval_add, Fn.eval_one, Fn.eval_fst, Fn.eval_len,
    Fn.eval_var, Fn.eval_num, Matrix.cons_val_zero, Nat.cast_ofNat, pi₁_pair, readerData]
  change 2 * (p * D + d) + s < 2 * (D * D)
  calc
    _ < 2 * (p * D + d) + 2 := (add_lt_add_iff_left _).mpr hs
    _ = 2 * (p * D + d + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq' zero_le

/-- A valid index in a successor table uses precisely the reader's installed step program. -/
theorem readEntryM_succ (f : V) {w p d s : V} (hp : p < wlen w)
    (hd : d < wlen w + 1) (hs : s < 2) :
    readEntryM (f + 1) w p d s =
      stepP.eval ![readerIndex w p d s, tableM stepP sizeP f (readerData w), readerData w] := by
  rw [readEntryM, TableProg.nthM_tableM_succ _ _ (readerIndex_bound hp hd hs)]
  rfl

private theorem readerContext_eq (w p d s T : V)
    (hd : d < wlen w + 1) (hs : s < 2) :
    let v := ![readerIndex w p d s, T, readerData w]
    xA.eval v = w ∧ xDS.eval v = 0 ∧ xPR.eval v = 1 ∧
      xD.eval v = wlen w + 1 ∧ xS.eval v = s ∧ xP.eval v = p ∧ xDp.eval v = d := by
  let D := wlen w + 1
  have hD : 0 < D := lt_of_le_of_lt zero_le (lt_add_one _)
  have h₂ : (0 : V) < 2 := by norm_num
  have hq : readerIndex w p d s / 2 = p * D + d := by
    unfold readerIndex
    rw [Arithmetic.div_mul_add_self' _ _ h₂, Arithmetic.div_eq_zero_of_lt _ hs, add_zero]
  have hz : readerIndex w p d s % 2 = s := by
    unfold readerIndex
    rw [mul_comm (2 : V), Arithmetic.mod_mul_add_of_lt _ _ hs]
  have hp : (p * D + d) / D = p := by
    rw [Arithmetic.div_mul_add_self _ _ hD, Arithmetic.div_eq_zero_of_lt _ hd, add_zero]
  have hd' : (p * D + d) % D = d := Arithmetic.mod_mul_add_of_lt _ _ hd
  simp only [xA, xDS, xPR, xD, xS, xP, xDp, readerData, Fn.eval_fst, Fn.eval_snd, Fn.eval_var,
    Fn.eval_num, Fn.eval_one, Nat.cast_ofNat, Fn.eval_add, Fn.eval_len, Fn.eval_mod, Fn.eval_div,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    pi₁_pair, pi₂_pair, hq, hz, show (p * D + d) / (wlen w + 1) = p from hp,
    show (p * D + d) % (wlen w + 1) = d from hd', true_and]

/-- Ordinary tagged nodes are evaluated by the installed argument loop. -/
theorem readEntryM_node (f : V) {w p d s : V} (hp : p < wlen w)
    (hd : d < wlen w + 1) (hs : s < 2)
    (hParam : byteM w p ≠ 63) (hDecl : byteM w p ≠ 126)
    (hVar : s ≠ 0 ∨ byteM w p ≠ 48) :
    readEntryM (f + 1) w p d s =
      nodeC.eval ![readerIndex w p d s, tableM stepP sizeP f (readerData w), readerData w] := by
  rw [readEntryM_succ f hp hd hs]
  let v := ![readerIndex w p d s, tableM stepP sizeP f (readerData w), readerData w]
  have hc : xA.eval v = w ∧ xDS.eval v = 0 ∧ xPR.eval v = 1 ∧
      xD.eval v = wlen w + 1 ∧ xS.eval v = s ∧ xP.eval v = p ∧ xDp.eval v = d :=
    readerContext_eq w p d s (tableM stepP sizeP f (readerData w)) hd hs
  obtain ⟨hw, -, -, -, hsort, hpos, -⟩ := hc
  have htag : xC.eval v = byteM w p := by
    change InstProg.byteP.eval ![xA.eval v, xP.eval v] = _
    rw [hw, hpos]
    rfl
  change stepP.eval v = nodeC.eval v
  rcases hVar with hS | hB
  · simp [stepP, hw, hsort, hpos, hp, htag, hParam, hDecl, hS]
  · simp [stepP, hw, hpos, hp, htag, hParam, hDecl, hB]

private noncomputable def argsState (p n S u : V) : V :=
  pair p (pair n (pair S u)) + 1

private theorem argsG_zero_model (T D sig p d : V) :
    argsG.eval ![0, T, pair D (pair sig (pair p d))] = argsState p 0 0 1 := by
  simp [argsG, argsState, pushP, InstProg.eval_wordC, wordnum]

private theorem argsG_step_model (j T D sig p d q n S C q' u s : V)
    (hacc : argsG.eval ![j, T, pair D (pair sig (pair p d))] = argsState q n S C)
    (hs : s = 0 ∨ s = 1)
    (htag : byteM sig j = if s = 0 then 84 else 70)
    (hent : nthM (2 * (q * D + d) + s) T = pair q' u + 1) :
    argsG.eval ![j + 1, T, pair D (pair sig (pair p d))] =
      argsState q' (n + 1) (pair (pair s u) S + 1) (wcat C u) := by
  have hnonzero (x : V) : x + 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp only [argsG, Fn.eval_prec_succ] at hacc ⊢
  rw [hacc]
  rcases hs with rfl | rfl
  · have hb : InstProg.byteP.eval ![sig, j] = 84 := by simpa [byteM] using htag
    simp only [add_zero] at hent
    simp [argsState, pushP, lookP, idxP, WireProg.byteAt, hb,
      nthP_eval_eq_nthM, hnonzero, hent]
  · have hb : InstProg.byteP.eval ![sig, j] = 70 := by simpa [byteM] using htag
    norm_num [argsState, pushP, lookP, idxP, WireProg.byteAt, hb, hent,
      nthP_eval_eq_nthM, hnonzero, show (1 : V) < 2 by norm_num]

private def readSigP : Fn 2 := .ite (.var 0) (sigFP (.var 1)) (sigTP (.var 1))

private theorem nodeSig_eval (v : Fin 3 → V) :
    nodeSig.eval v = readSigP.eval ![xS.eval v, xC.eval v] := by
  simp [nodeSig, readSigP, sigFP, sigTP, InstProg.tArityP, InstProg.eval_wordC]

private theorem nodeDep_eval (v : Fin 3 → V) :
    nodeDep.eval v = xDp.eval v +
      (if xS.eval v ≠ 0 ∧ (xC.eval v = 54 ∨ xC.eval v = 55) then 1 else 0) := by
  by_cases hs : xS.eval v = 0 <;> by_cases h₀ : xC.eval v = 54 <;>
    by_cases h₁ : xC.eval v = 55 <;> simp [nodeDep, hs, h₀, h₁]

private theorem readEntryM_tag_result (f : V) {w p d s c sig k q n S B : V}
    (hp : p < wlen w) (hd : d < wlen w + 1) (hs : s < 2)
    (htag : byteM w p = c) (hc : c ≠ 63 ∧ c ≠ 126 ∧ (s ≠ 0 ∨ c ≠ 48))
    (hsig : readSigP.eval ![s, c] = sig) (hn : sig ≠ 0)
    (hdepth : d + (if s ≠ 0 ∧ (c = 54 ∨ c = 55) then 1 else 0) = k)
    (hargs : argsP.eval ![tableM stepP sizeP f (readerData w),
        pair (wlen w + 1) (pair sig (pair (p + 1) k))] = argsState q n S B) :
    readEntryM (f + 1) w p d s = pair q (wcat (256 + c) B) + 1 := by
  rw [readEntryM_node f hp hd hs (htag ▸ hc.1) (htag ▸ hc.2.1) (htag ▸ hc.2.2)]
  let t := tableM stepP sizeP f (readerData w)
  let v := ![readerIndex w p d s, t, readerData w]
  have he : xA.eval v = w ∧ xDS.eval v = 0 ∧ xPR.eval v = 1 ∧
      xD.eval v = wlen w + 1 ∧ xS.eval v = s ∧ xP.eval v = p ∧ xDp.eval v = d :=
    readerContext_eq w p d s t hd hs
  obtain ⟨hw, -, -, hD, hsort, hpos, hdep⟩ := he
  have hbyte : xC.eval v = c := by
    change InstProg.byteP.eval ![xA.eval v, xP.eval v] = c
    rw [hw, hpos]
    exact htag
  have hsg : nodeSig.eval v = sig := by
    rw [nodeSig_eval, hsort, hbyte, hsig]
  have hdp : nodeDep.eval v = k := by
    rw [nodeDep_eval, hdep, hsort, hbyte, hdepth]
  have htbl : v 1 = t := rfl
  have hl : nodeLoop.eval v = argsState q n S B := by
    simp only [nodeLoop, Fn.eval_call₂, Fn.eval_pr, Fn.eval_add, Fn.eval_var, Fn.eval_one,
      htbl, hD, hsg, hpos, hdp]
    exact hargs
  have hnonzero (x : V) : x + 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  change nodeC.eval v = _
  simp [nodeC, hsg, hn, hl, argsState, pushP, hbyte, hnonzero, InstProg.eval_c256]

private theorem numFieldP_at_binary (n : ℕ) {w p : V}
    (h : HasAt w (wordnum (Term.binary n ++ [46]) : V) p) :
    numFieldP.eval ![w, p] = pair (p + ((Term.binary n).length : V) + 1) (n : V) + 1 := by
  let u := (wordnum (Term.binary n) : V)
  let dot := (wordnum [46] : V)
  have hu := isWord_cast (V := V) (Term.binary n)
  have hd := isWord_cast (V := V) [46]
  have hwd : wlen dot = 1 := by simpa only [dot, List.length_singleton, Nat.cast_one] using hd.2
  have hb : HasAt w (wcat u dot) p := by rw [wcat_cast]; exact h
  have hbin := hb.of_wcat_left hu.1 hd.1
  have hdot := hb.of_wcat_right hu.1 hd.1
  have hdp : p + wlen u < wlen w := by
    have he := hdot.lt (show (0 : V) < wlen dot by rw [hwd]; exact one_pos)
    rwa [add_zero] at he
  have hdr : byteM w (p + wlen u) = 46 := by
    have he := hdot.2 0 (show (0 : V) < wlen dot by rw [hwd]; exact one_pos)
    have hc : byteM dot 0 = 46 := by
      have hh := byteM_cast (V := V) [46] (i := 0) (by decide)
      simpa only [dot, Nat.cast_zero, List.getElem_cons_zero, show (46 : UInt8).toNat = 46 by rfl,
        Nat.cast_ofNat] using hh
    simpa only [add_zero, hc] using he
  have hclear (i : V) (hpi : p ≤ i) (hi : i < p + wlen u) : byteM w i ≠ 46 := by
    obtain ⟨j, rfl⟩ := le_iff_exists_add.mp hpi
    have hj : j < wlen u := (add_lt_add_iff_left p).mp hi
    have hu' : wlen u = ((Term.binary n).length : V) := hu.2
    rw [hu'] at hj
    obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hj
    have hj' : j < (Term.binary n).length := by exact_mod_cast hj
    have hj'' : (j : V) < wlen u := by rw [hu']; exact hj
    rw [hbin.2 (j : V) hj'', byteM_cast (V := V) _ hj']
    intro hc
    let bits := Term.binary n
    have he : bits[j]'hj' = (46 : UInt8) := UInt8.toNat_inj.mp (by exact_mod_cast hc)
    have hm := List.getElem_mem (l := bits) hj'
    exact Abstract.dot_not_mem_binary n (he ▸ hm)
  have hs : sepP.eval ![w, p, 46] = p + wlen u := sepM_eq le_self_add hdp hdr hclear
  have hslice : sliceP.eval ![w, p, p + wlen u] = u := sliceM_hasAt hu.1 hbin
  have hchunk : chunkP.eval ![w, p] = pair (p + wlen u + 1) u + 1 := by
    simp [chunkP, hs, hslice, ne_of_lt hdp]
  have hnum : numfieldP.eval ![u] = (n : V) + 1 := by
    dsimp only [u]
    rw [← eval_cast₁, numfieldP_nat, Abstract.numfield_binary]
    simp [optN]
  have hnonzero (x : V) : x + 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  simp [numFieldP, hchunk, hnum, hnonzero, show wlen u = ((Term.binary n).length : V) from hu.2]

private theorem readEntryM_variable (n : ℕ) {w p d fuel : V}
    (h : HasAt w (wordnum (Term.var n).encode : V) p) (hd : d < wlen w + 1) :
    readEntryM (fuel + 1) w p d 0 =
      pair (p + wlen (wordnum (Term.var n).encode : V)) (wordnum (Term.var n).encode : V) + 1 := by
  let u := (wordnum (Term.binary n ++ [46]) : V)
  have hu := isWord_cast (V := V) (Term.binary n ++ [46])
  have hc : HasAt w (wcat (wordnum [48] : V) u) p := by
    rw [wcat_cast]
    exact h
  obtain ⟨htag, hbin⟩ := CertProg.hasAt_tag hc hu.1
  have htag' : byteM w p = 48 := by simpa using htag
  have hp : p < wlen w := by
    have hl : (0 : V) < wlen (wordnum (Term.var n).encode : V) := by
      rw [(isWord_cast (V := V) _).2]
      change 0 < (((48 :: (Term.binary n ++ [46]) : Bytes).length : ℕ) : V)
      exact_mod_cast Nat.succ_pos _
    simpa only [add_zero] using h.lt hl
  rw [readEntryM_succ fuel hp hd (by norm_num : (0 : V) < 2)]
  let v := ![readerIndex w p d (0 : V), tableM stepP sizeP fuel (readerData w), readerData w]
  have he : xA.eval v = w ∧ xDS.eval v = 0 ∧ xPR.eval v = 1 ∧
      xD.eval v = wlen w + 1 ∧ xS.eval v = 0 ∧ xP.eval v = p ∧ xDp.eval v = d :=
    readerContext_eq w p d 0 (tableM stepP sizeP fuel (readerData w)) hd (by norm_num)
  obtain ⟨hw, -, -, -, hs, hpos, -⟩ := he
  have htagV : xC.eval v = 48 := by
    change InstProg.byteP.eval ![xA.eval v, xP.eval v] = 48
    rw [hw, hpos]
    exact htag'
  have hnf : nfP.eval v = pair (p + 1 + ((Term.binary n).length : V) + 1) (n : V) + 1 := by
    simp only [nfP, Fn.eval_call₂, Fn.eval_add, Fn.eval_one, hw, hpos]
    exact numFieldP_at_binary n hbin
  have hcode : InstProg.varCodeP.eval ![(n : V)] = (wordnum (Term.var n).encode : V) := by
    rw [← eval_cast₁, InstProg.varCodeP_nat]
  have hlen : wlen (wordnum (Term.var n).encode : V) =
      1 + ((Term.binary n).length : V) + 1 := by
    rw [(isWord_cast (V := V) _).2]
    change (((48 :: (Term.binary n ++ [46]) : Bytes).length : ℕ) : V) = _
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one]
    ring
  have hnonzero (x : V) : x + 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos le_add_self)
  change stepP.eval v = _
  simp [stepP, hw, hpos, hp, htagV, hs, varC, nfQ, nfJ, pushP, hnf, hcode,
    hnonzero, hlen, ← add_assoc]

/-- An installed reader entry for a complete syntax block in any word window. -/
def ReadBlock (s b : V) : Prop :=
  IsWord b ∧ 0 < wlen b ∧ ∀ w p d f, HasAt w b p → wlen b ≤ f →
    d + f ≤ wlen w + 1 → readEntryM f w p d s = pair (p + wlen b) b + 1

private theorem readBlock_variable (n : ℕ) :
    ReadBlock (0 : V) (wordnum (Term.var n).encode : V) := by
  have hw := isWord_cast (V := V) (Term.var n).encode
  have hl : 0 < wlen (wordnum (Term.var n).encode : V) := by
    rw [hw.2]
    change 0 < (((48 :: (Term.binary n ++ [46]) : Bytes).length : ℕ) : V)
    exact_mod_cast Nat.succ_pos _
  refine ⟨hw.1, hl, fun w p d f h hp hd => ?_⟩
  have hf : 1 ≤ f := by simpa only [zero_add] using (succ_le_iff_lt.mpr hl).trans hp
  obtain ⟨fuel, hfuel⟩ := le_iff_exists_add.mp hf
  have hf' : f = fuel + 1 := by rw [hfuel, add_comm]
  have hd' : d < wlen w + 1 := by
    apply lt_of_lt_of_le _ hd
    simpa only [add_zero] using (add_lt_add_iff_left d).mpr (lt_of_lt_of_le one_pos hf)
  rw [hf']
  exact readEntryM_variable n h hd'

private def sortM (b : Bool) : V := if b then 1 else 0

private def sortByte (b : Bool) : UInt8 := if b then 70 else 84

private noncomputable def argWords : List (Bool × V) → V
  | [] => 1
  | x :: xs => wcat x.2 (argWords xs)

private noncomputable def argStack (xs : List (Bool × V)) : V :=
  stackM (xs.reverse.map (fun x => pair (sortM x.1) x.2))

private theorem argWords_word : ∀ (xs : List (Bool × V)),
    (∀ x ∈ xs, IsWord x.2) → IsWord (argWords xs)
  | [], _ => isWord_one
  | x :: xs, h =>
    isWord_wcat (h x List.mem_cons_self)
      (argWords_word xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem argWords_append : ∀ (xs ys : List (Bool × V)),
    (∀ x ∈ xs ++ ys, IsWord x.2) → argWords (xs ++ ys) = wcat (argWords xs) (argWords ys)
  | [], ys, h => by
    change argWords ys = wcat 1 (argWords ys)
    rw [wcat_one_left (argWords_word ys (by simpa using h))]
  | x :: xs, ys, h => by
    have h' : ∀ y ∈ xs ++ ys, IsWord y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hw : IsWord x.2 := h x List.mem_cons_self
    have hx : IsWord (argWords xs) :=
      argWords_word xs (fun y hy => h' y (List.mem_append_left _ hy))
    have hy : IsWord (argWords ys) :=
      argWords_word ys (fun y hy => h' y (List.mem_append_right _ hy))
    simp only [List.cons_append, argWords, argWords_append xs ys h', wcat_assoc hw hx hy]

private theorem argWords_snoc (xs : List (Bool × V)) (y : Bool × V)
    (h : ∀ x ∈ xs ++ [y], IsWord x.2) :
    argWords (xs ++ [y]) = wcat (argWords xs) y.2 := by
  rw [argWords_append xs [y] h]
  simp only [argWords, wcat_one_right (h y (List.mem_append_right _ (by simp)))]

private theorem argsP_entries (f w p d : V) (xs : List (Bool × V))
    (hw : ∀ x ∈ xs, IsWord x.2)
    (hh : ∀ i (hi : i < xs.length),
      let a := argWords (xs.take i)
      let x := xs[i]
      readEntryM f w (p + wlen a) d (sortM x.1) =
        pair (p + wlen a + wlen x.2) x.2 + 1) :
    argsP.eval ![tableM stepP sizeP f (readerData w),
        pair (wlen w + 1) (pair (wordnum (xs.map (sortByte ·.1)) : V) (pair p d))] =
      argsState (p + wlen (argWords xs)) (xs.length : V) (argStack xs) (argWords xs) := by
  let T := tableM stepP sizeP f (readerData w)
  let D := wlen w + 1
  let sig := (wordnum (xs.map (sortByte ·.1)) : V)
  have hl : wlen sig = (xs.length : V) := by
    simpa [sig] using (isWord_cast (V := V) (xs.map (sortByte ·.1))).2
  have key : ∀ j ≤ xs.length, argsG.eval ![(j : V), T, pair D (pair sig (pair p d))] =
      argsState (p + wlen (argWords (xs.take j))) (j : V)
        (argStack (xs.take j)) (argWords (xs.take j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hw1 : wlen (1 : V) = 0 := by
        simpa [wordnum] using (isWord_cast (V := V) []).2
      simpa [argWords, argStack, hw1] using argsG_zero_model T D sig p d
    | succ j ih =>
      intro hj
      have hj' : j < xs.length := hj
      let x := xs[j]
      let ys := xs.take j
      let C := argWords ys
      have hTake : xs.take (j + 1) = ys ++ [x] := List.take_succ_eq_append_getElem hj'
      have hvalid (y : Bool × V) (hy : y ∈ ys ++ [x]) : IsWord y.2 := by
        rw [← hTake] at hy
        exact hw y (List.mem_of_mem_take hy)
      have hC : IsWord C := argWords_word ys (fun y hy => hvalid y (List.mem_append_left _ hy))
      have hx : IsWord x.2 := hw x (List.getElem_mem hj')
      have hcode : argWords (xs.take (j + 1)) = wcat C x.2 := by
        rw [hTake, argWords_snoc ys x hvalid]
      have hstack : argStack (xs.take (j + 1)) = pair (pair (sortM x.1) x.2) (argStack ys) + 1 := by
        rw [hTake]
        simp [argStack]
      have hpos : byteM sig (j : V) = if (sortM x.1 : V) = 0 then 84 else 70 := by
        dsimp [sig]
        rw [byteM_cast (V := V) _ (by simpa using hj'), List.getElem_map]
        change ((sortByte x.1).toNat : V) = _
        cases x.1 <;> simp [sortByte, sortM]
      have hxSort : (sortM x.1 : V) = 0 ∨ (sortM x.1 : V) = 1 := by
        cases x.1 <;> simp [sortM]
      have he := argsG_step_model (j : V) T D sig p d _ _ _ C _ x.2 (sortM x.1)
        (ih hj'.le) hxSort hpos (hh j hj')
      rw [Nat.cast_succ, hcode, wlen_wcat hC hx, hstack, ← add_assoc]
      exact he
  simp only [argsP, Fn.eval_call₃, Fn.eval_len, Fn.eval_var, Fn.eval_fst, Fn.eval_snd,
    Matrix.cons_val_zero, Matrix.cons_val_one, pi₁_pair, pi₂_pair]
  change argsG.eval ![wlen sig, T, pair D (pair sig (pair p d))] = _
  rw [hl, key _ le_rfl, List.take_length]

private theorem argWords_window {w p : V} {xs : List (Bool × V)} {i : ℕ} (hi : i < xs.length)
    (hw : ∀ x ∈ xs, IsWord x.2) (h : HasAt w (argWords xs) p) :
    HasAt w (xs[i]).2 (p + wlen (argWords (xs.take i))) := by
  let ys := xs.take i
  let zs := xs.drop (i + 1)
  let x := xs[i]
  have hd : xs.drop i = x :: zs := List.drop_eq_getElem_cons hi
  have e : argWords xs = wcat (argWords ys) (wcat x.2 (argWords zs)) := by
    have hsplit := List.take_append_drop i xs
    have h' : ∀ y ∈ ys ++ xs.drop i, IsWord y.2 := by simpa only [ys, hsplit] using hw
    calc
      argWords xs = argWords (ys ++ xs.drop i) := congrArg argWords hsplit.symm
      _ = wcat (argWords ys) (argWords (xs.drop i)) := argWords_append _ _ h'
      _ = _ := by rw [hd]; rfl
  have ht : IsWord (argWords ys) := argWords_word ys (fun y hy => hw y (List.mem_of_mem_take hy))
  have hx : IsWord x.2 := hw x (List.getElem_mem hi)
  have hz : IsWord (argWords zs) := argWords_word zs (fun y hy => hw y (List.mem_of_mem_drop hy))
  rw [e] at h
  exact (h.of_wcat_right ht (isWord_wcat hx hz)).of_wcat_left hx hz

private theorem argWords_len_le {xs : List (Bool × V)} {i : ℕ} (hi : i < xs.length)
    (hw : ∀ x ∈ xs, IsWord x.2) : wlen (xs[i]).2 ≤ wlen (argWords xs) := by
  have h := argWords_window hi hw (hasAt_self (argWords xs))
  exact (le_add_self (a := wlen (xs[i]).2) (b := wlen (argWords (xs.take i)))).trans
    (by simpa only [zero_add, add_comm] using h.1)

private def natSort (b : Bool) : ℕ := if b then 1 else 0

/-- An ordinary tagged node is read when each child in its signature is read. -/
theorem readBlock_tag (s : Bool) (b : UInt8) (xs : List (Bool × V))
    (hb : b ≠ 63 ∧ b ≠ 126 ∧ (s = true ∨ b ≠ 48))
    (hsig : readSigP.eval ![natSort s, b.toNat] = wordnum (xs.map (sortByte ·.1)))
    (hxs : ∀ x ∈ xs, ReadBlock (sortM x.1) x.2) :
    ReadBlock (sortM s) (wcat (wordnum [b] : V) (argWords xs)) := by
  let H := (wordnum [b] : V)
  let B := argWords xs
  let C := wcat H B
  let sort : V := sortM s
  let tag := (b.toNat : V)
  have hH := (isWord_cast (V := V) [b]).1
  have hHlen : wlen H = 1 := by simpa [H] using (isWord_cast (V := V) [b]).2
  have hw (x : Bool × V) (hx : x ∈ xs) : IsWord x.2 := (hxs x hx).1
  have hB : IsWord B := argWords_word xs hw
  have hC : IsWord C := isWord_wcat hH hB
  have hlen : wlen C = 1 + wlen B := by rw [show C = wcat H B from rfl, wlen_wcat hH hB, hHlen]
  have hpos : 0 < wlen C := by
    rw [hlen]
    exact lt_of_lt_of_le one_pos (by rw [add_comm]; exact le_add_self)
  refine ⟨hC, hpos, fun w p d f h hfuel hbound => ?_⟩
  have hp : p < wlen w := by simpa only [add_zero] using h.lt hpos
  obtain ⟨hbyte, hwindow⟩ := CertProg.hasAt_tag h hB
  change wlen C ≤ f at hfuel
  have hf : wlen B + 1 ≤ f := by simpa only [hlen, add_comm] using hfuel
  obtain ⟨g, he, hg⟩ := CertProg.exists_succ_of_succ_le hf
  let Δ : V := if sort ≠ 0 ∧ (tag = 54 ∨ tag = 55) then 1 else 0
  have hΔ : Δ ≤ 1 := by unfold Δ; split <;> norm_num
  have hsort : sort < 2 := by cases s <;> norm_num [sort, sortM]
  have hdb : d + Δ + g ≤ wlen w + 1 := by
    calc
      _ ≤ d + 1 + g := (add_le_add_iff_right g).mpr ((add_le_add_iff_left d).mpr hΔ)
      _ = d + f := by rw [he]; ring
      _ ≤ _ := hbound
  have hD : d < wlen w + 1 := by
    apply lt_of_lt_of_le _ hbound
    rw [he]
    have hg' : 0 < g + 1 := lt_of_lt_of_le one_pos le_add_self
    simpa only [add_zero] using (add_lt_add_iff_left d).mpr hg'
  have htag : tag ≠ 63 ∧ tag ≠ 126 ∧ (sort ≠ 0 ∨ tag ≠ 48) := by
    have discr (n : UInt8) (hn : b ≠ n) : (b.toNat : V) ≠ (n.toNat : V) := by
      intro h
      exact hn (UInt8.toNat_inj.mp (Nat.cast_injective h))
    have h63 : tag ≠ 63 := by simpa using discr 63 hb.1
    have h126 : tag ≠ 126 := by simpa using discr 126 hb.2.1
    refine ⟨h63, h126, ?_⟩
    rcases hb.2.2 with rfl | h48
    · left
      norm_num [sort, sortM]
    · right
      simpa using discr 48 h48
  let sig := (wordnum (xs.map (sortByte ·.1)) : V)
  have hsig' : readSigP.eval ![sort, tag] = sig := by
    have hn : sort = (natSort s : V) := by cases s <;> simp [sort, sortM, natSort]
    rw [hn, ← InstProg.eval_cast₂, hsig]
  have hs0 : sig ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le one_pos (one_le_of_isWord (isWord_cast _).1))
  have hentries (i : ℕ) (hi : i < xs.length) :
      let a := argWords (xs.take i)
      let x := xs[i]
      readEntryM g w (p + 1 + wlen a) (d + Δ) (sortM x.1) =
        pair (p + 1 + wlen a + wlen x.2) x.2 + 1 :=
    (hxs _ (List.getElem_mem hi)).2.2 _ _ _ _
      (argWords_window hi hw hwindow) ((argWords_len_le hi hw).trans hg) hdb
  have harr := argsP_entries g w (p + 1) (d + Δ) xs hw hentries
  have hnode := readEntryM_tag_result g hp hD hsort hbyte htag hsig' hs0 rfl harr
  have hbcode : (256 : V) + tag = H := by
    simp [H, tag, wordnum]
  rw [he, hnode, hbcode, hlen, add_assoc]

private def tagSignature (s : Bool) (b : UInt8) : ℕ :=
  if s then
    match ReadSyn.fSig b.toNat with
    | none => 0
    | some sig => wordnum sig
  else if Machine.tArity b.toNat < 5 then wordnum (List.replicate (Machine.tArity b.toNat) 84)
  else 0

private theorem readSigP_nat (s : Bool) (b : UInt8) :
    readSigP.eval ![natSort s, b.toNat] = tagSignature s b := by
  cases s
  · have h := sigTP_nat (.var 1 : Fn 2) ![0, b.toNat]
    simpa [readSigP, natSort, tagSignature] using h
  · have h := sigFP_nat (.var 1 : Fn 2) ![1, b.toNat]
    cases he : ReadSyn.fSig b.toNat <;> simpa [readSigP, natSort, tagSignature, he] using h

private theorem readBlock_tag0 (s : Bool) (b : UInt8)
    (hb : b ≠ 63 ∧ b ≠ 126 ∧ (s = true ∨ b ≠ 48))
    (hs : tagSignature s b = 1) :
    ReadBlock (sortM s) (wordnum [b] : V) := by
  have h := readBlock_tag (V := V) s b [] hb (by simpa [wordnum, readSigP_nat] using hs) (by simp)
  simpa only [argWords, wcat_one_right (isWord_cast (V := V) [b]).1] using h

private theorem readBlock_tag1 {u : V} (s t : Bool) (b : UInt8)
    (hb : b ≠ 63 ∧ b ≠ 126 ∧ (s = true ∨ b ≠ 48))
    (hs : tagSignature s b = wordnum [sortByte t]) (hu : ReadBlock (sortM t) u) :
    ReadBlock (sortM s) (wcat (wordnum [b] : V) u) := by
  have h := readBlock_tag (V := V) s b [(t, u)] hb (by simpa [readSigP_nat] using hs) (by simpa)
  simpa only [argWords, wcat_one_right hu.1] using h

private theorem readBlock_tag2 {u v : V} (s t t' : Bool) (b : UInt8)
    (hb : b ≠ 63 ∧ b ≠ 126 ∧ (s = true ∨ b ≠ 48))
    (hs : tagSignature s b = wordnum [sortByte t, sortByte t'])
    (hu : ReadBlock (sortM t) u) (hv : ReadBlock (sortM t') v) :
    ReadBlock (sortM s) (wcat (wordnum [b] : V) (wcat u v)) := by
  have h := readBlock_tag (V := V) s b [(t, u), (t', v)] hb
    (by simpa [readSigP_nat] using hs) (by simp [hu, hv])
  simpa only [argWords, wcat_one_right hv.1] using h

/-- A recognizer term is a single readable block after all four arguments are printed. -/
theorem readBlock_good {u v x y : V}
    (hu : ReadBlock 0 u) (hv : ReadBlock 0 v) (hx : ReadBlock 0 x) (hy : ReadBlock 0 y) :
    ReadBlock 0 (wcat (wordnum [99] : V) (wcat u (wcat v (wcat x y)))) := by
  have h := readBlock_tag (V := V) false 99 [(false, u), (false, v), (false, x), (false, y)]
    (by decide) (by
      rw [readSigP_nat]
      change tagSignature false 99 = wordnum [84, 84, 84, 84]
      decide) (by simp [sortM, hu, hv, hx, hy])
  simpa [sortM, argWords, wcat_one_right hy.1] using h

section SlotPrint

open InstProg (varM tPrintM fPrintM varM_lt varM_some varM_none)

/-- Each model word assigned to a slot is readable as a whole term. -/
def ReadSlots (L : List (Option V)) : Prop := ∀ j u, L.getD j none = some u → ReadBlock 0 u

private theorem readBlock_varM {L : List (Option V)} (hs : ReadSlots L) (n i : ℕ) :
    ReadBlock 0 (varM L n i) := by
  rcases lt_or_ge i n with hi | hi
  · rw [varM_lt hi]
    exact readBlock_variable i
  · cases he : L.getD (i - n) none with
    | none =>
      rw [varM_none hi he]
      exact readBlock_variable _
    | some u =>
      rw [varM_some hi he]
      exact hs _ u he

/-- The model term printer emits readable syntax when filled slots are term blocks. -/
theorem readBlock_tPrintM {L : List (Option V)} (hL : ReadSlots L) (n : ℕ)
    (t : Term) (ht : t.noParam = true) : ReadBlock 0 (tPrintM L n t) := by
  induction t with
  | var j => exact readBlock_varM hL n j
  | zero => exact readBlock_tag0 false 49 (by decide) (by decide)
  | succ t ih => exact readBlock_tag1 false false 50 (by decide) (by decide) (ih ht)
  | dec t ih => exact readBlock_tag1 false false 54 (by decide) (by decide) (ih ht)
  | len t ih => exact readBlock_tag1 false false 55 (by decide) (by decide) (ih ht)
  | d t ih => exact readBlock_tag1 false false 57 (by decide) (by decide) (ih ht)
  | beta t ih => exact readBlock_tag1 false false 98 (by decide) (by decide) (ih ht)
  | add t u iht ihu =>
    obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp ht
    exact readBlock_tag2 false false false 51 (by decide) (by decide) (iht ht) (ihu hu)
  | mul t u iht ihu =>
    obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp ht
    exact readBlock_tag2 false false false 52 (by decide) (by decide) (iht ht) (ihu hu)
  | cat t u iht ihu =>
    obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp ht
    exact readBlock_tag2 false false false 53 (by decide) (by decide) (iht ht) (ihu hu)
  | quot t u iht ihu =>
    obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp ht
    exact readBlock_tag2 false false false 56 (by decide) (by decide) (iht ht) (ihu hu)
  | inst t u iht ihu =>
    obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp ht
    exact readBlock_tag2 false false false 97 (by decide) (by decide) (iht ht) (ihu hu)
  | good t u v w iht ihu ihv ihw =>
    simp only [Term.noParam, Bool.and_eq_true] at ht
    exact readBlock_good (iht ht.1.1.1) (ihu ht.1.1.2) (ihv ht.1.2) (ihw ht.2)
  | param j => cases ht

/-- The model formula printer emits readable syntax, including below its quantifiers. -/
theorem readBlock_fPrintM {L : List (Option V)} (hL : ReadSlots L) (n : ℕ)
    (f : Formula) (hf : f.noParam = true) : ReadBlock 1 (fPrintM L n f) := by
  induction f generalizing n with
  | eq t u =>
    obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp hf
    exact readBlock_tag2 true false false 48 (by decide) (by decide)
      (readBlock_tPrintM hL n t ht) (readBlock_tPrintM hL n u hu)
  | lt t u =>
    obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp hf
    exact readBlock_tag2 true false false 49 (by decide) (by decide)
      (readBlock_tPrintM hL n t ht) (readBlock_tPrintM hL n u hu)
  | falsum => exact readBlock_tag0 true 50 (by decide) (by decide)
  | imp f g ihf ihg =>
    obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp hf
    exact readBlock_tag2 true true true 51 (by decide) (by decide) (ihf n hf) (ihg n hg)
  | and f g ihf ihg =>
    obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp hf
    exact readBlock_tag2 true true true 52 (by decide) (by decide) (ihf n hf) (ihg n hg)
  | or f g ihf ihg =>
    obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp hf
    exact readBlock_tag2 true true true 53 (by decide) (by decide) (ihf n hf) (ihg n hg)
  | all f ih => exact readBlock_tag1 true true 54 (by decide) (by decide) (ih (n + 1) hf)
  | ex f ih => exact readBlock_tag1 true true 55 (by decide) (by decide) (ih (n + 1) hf)
  | param j => cases hf

end SlotPrint

private instance readerTable_definable :
    𝚺ᴬ₁-Function₂ (tableM stepP sizeP : V → V → V) :=
  (Fn.defined₂ (TableProg.tableP stepP sizeP) (fun _ _ => rfl)).to_definable

private instance readBlock_definable : 𝚷ᴬ₁.DefinableRel (ReadBlock : V → V → Prop) := by
  unfold ReadBlock readEntryM readerIndex readerData
  definability

section NumeralNames

open InstProg (numcodeM numcodeM_zero numcodeM_horner)
open LadderProg (iterateM iterateM_zero iterateM_succ)

/-- Horner numerals are single term blocks at all model inputs. -/
theorem numcodeM_readBlock : ∀ n : V, ReadBlock 0 (numcodeM n) := by
  apply ISigma1.pi1_order_induction
  · definability
  intro n ih
  rcases eq_zero_or_pos n with rfl | hn
  · rw [numcodeM_zero]
    exact readBlock_tag0 false 49 (by decide) (by decide)
  have hhalf : n / 2 < n := Arithmetic.div_lt_of_pos_of_one_lt hn (by norm_num)
  have hzero : ReadBlock 0 (wordnum [49] : V) := readBlock_tag0 false 49 (by decide) (by decide)
  have hone : ReadBlock 0 (wcat (wordnum [50] : V) (wordnum [49] : V)) :=
    readBlock_tag1 false false 50 (by decide) (by decide) hzero
  have htwo := readBlock_tag1 false false 50 (by decide) (by decide) hone
  have hN := ih (n / 2) hhalf
  have hMul := readBlock_tag2 false false false 52 (by decide) (by decide) htwo hN
  have h2w : IsWord (wcat (wordnum [50] : V) (wcat (wordnum [50] : V) (wordnum [49] : V))) :=
    htwo.1
  let pre := (wordnum [51, 52, 50, 50, 49] : V)
  have hPrefix : wcat (wordnum [51] : V) (wcat (wordnum [52] : V)
      (wcat (wcat (wordnum [50] : V) (wcat (wordnum [50] : V) (wordnum [49] : V)))
        (numcodeM (n / 2)))) = wcat pre (numcodeM (n / 2)) := by
    rw [← wcat_assoc (isWord_cast _).1 h2w hN.1,
      ← wcat_assoc (isWord_cast _).1 (isWord_wcat (isWord_cast _).1 h2w) hN.1]
    simp only [wcat_cast]
    rfl
  have key {r : V} (hr : ReadBlock 0 r) :
      ReadBlock 0 (wcat (wcat pre (numcodeM (n / 2))) r) := by
    have hAdd := readBlock_tag2 false false false 51 (by decide) (by decide) hMul hr
    rw [← hPrefix, wcat_assoc (isWord_cast _).1 hMul.1 hr.1]
    exact hAdd
  rw [numcodeM_horner hn]
  split
  · exact key hzero
  · have he : wcat (wordnum [50] : V) (wordnum [49] : V) = (wordnum [50, 49] : V) :=
      wcat_cast [50] [49]
    exact key (he ▸ hone)

private theorem nameChunk_readBlock (w : V) : ReadBlock 0 (NameProg.nameChunkP.eval ![w]) := by
  let d := DecProg.canonP.eval ![w]
  have h : NameProg.nameChunkP.eval ![w] = if d = 0 then numcodeM w else
      wcat (wordnum [54] : V) (numcodeM (d - 1)) := by
    simp [NameProg.nameChunkP, d, numcodeM, InstProg.eval_wordC]
  rw [h]
  split
  · exact numcodeM_readBlock w
  · exact readBlock_tag1 false false 54 (by decide) (by decide) (numcodeM_readBlock _)

/-- Model-sized source names are single terms in the installed reader. -/
theorem nameM_readBlock (w : V) : ReadBlock 0 (NameProg.nameM w) := by
  let a := pair w (numcodeM (1 : V))
  have h : ∀ j : V, ReadBlock 0 (π₂ (iterateM NameProg.nameStepP j a)) := by
    intro j
    induction j using ISigma1.pi1_succ_induction
    · definability
    case zero => simpa [a] using numcodeM_readBlock (1 : V)
    case succ j ih =>
      rw [iterateM_succ]
      let r := iterateM NameProg.nameStepP j a
      change ReadBlock 0 (π₂ (NameProg.nameStepP.eval ![r]))
      by_cases hlen : wlen (π₁ r) = 0
      · have he : π₂ (NameProg.nameStepP.eval ![r]) = π₂ r := by
          simp [NameProg.nameStepP, hlen]
        rw [he]
        exact ih
      · have he : π₂ (NameProg.nameStepP.eval ![r]) =
            wcat (wordnum [53] : V) (wcat (π₂ r)
              (NameProg.nameChunkP.eval ![π₁ (NameProg.leadRunP.eval ![π₁ r])])) := by
          simp [NameProg.nameStepP, hlen, InstProg.eval_wordC]
        rw [he]
        exact readBlock_tag2 false false false 53 (by decide) (by decide) ih
          (nameChunk_readBlock _)
  have he := eval_cast₁ (V := V) InstProg.numcodeP 1
  rw [InstProg.numcodeP_nat, Nat.cast_one] at he
  simpa [a, NameProg.nameM, NameProg.nameP, iterateM, numcodeM, InstProg.eval_wordC, ← he]
    using h (wlen w)

end NumeralNames

/-- The installed expression table at binder depth zero. -/
theorem readEntryM_depth_zero (f w p s : V) :
    readEntryM f w p 0 s =
      nthM (2 * (p * (wlen w + 1)) + s) (tableM stepP sizeP f (pair w (pair 0 1))) := by
  simp [readEntryM, readerIndex, readerData]

end CDEBot.Arith.ReadProg
