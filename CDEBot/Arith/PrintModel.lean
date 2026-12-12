import CDEBot.Arith.HexProg
import CDEBot.Arith.WordModel
import CDEBot.Statements.Claims.Calculus

/-!
# Printed words inside a model (M20d)

The encoding of a fixed formula in a model of `IΣ₁`, with some of its free slots filled by words
of the model. This is how a certificate scheme prints an end `χ(k̄)` at a nonstandard budget `k`:
the encoding of `χ` with the code of `k̄` in its free slot.

* `fillFirst`, `openRank`, `firstOpen`: an assignment `L` of the free slots (`some c` fills the
  slot with the word `c`, `none` leaves it open; slots past the end of `L` are open). Open slots
  are renumbered among themselves.
* `tPrintM`, `fPrintM`: **the printed word** of a term or a formula under `n` binders.
* `fPrintM_nil`, `fPrintM_single_cast`: with nothing, or a standard word, in the slots, the
  printed word is the code of the encoding (of `fEncodeAt`).
* `fPrintM_succ`: one more binder is one more open slot in front: the body of `∀x H` is `H`
  printed with its bound variable as the first open slot.
* `fPrintM_append_of_scope`, `fPrintM_instantiate_var0`: slots past the scope do not matter, and
  `H(#0, #0)` printed with `c` in its slot is `H` printed with `c` in its first two slots.
* `printerM`, `printerM_formulaPrinter`, `printerM_cast`: printer expressions (Appendix B.2)
  evaluated in `V`; the printer of `χ(k̄)` evaluates to the printed word of `χ` with the numeral
  code in its slot, and at standard values printing commutes with the embedding of ℕ.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC

namespace InstProg

/-! ## Assignments of free slots -/

section Slots

variable {α : Type*}

/-- The number of open slots (`none`, or past the end of `L`) before the free slot `f`. -/
def openRank (L : List (Option α)) (f : ℕ) : ℕ :=
  ((List.range f).filter fun j => (L.getD j none).isNone).length

/-- The first open slot of `L`. -/
def firstOpen : List (Option α) → ℕ
  | [] => 0
  | none :: _ => 0
  | some _ :: L => firstOpen L + 1

/-- Fill the first open slot of `L` with `c`. -/
def fillFirst : List (Option α) → α → List (Option α)
  | [], c => [some c]
  | none :: L, c => some c :: L
  | some d :: L, c => some d :: fillFirst L c

theorem getD_firstOpen (L : List (Option α)) : L.getD (firstOpen L) none = none := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    cases o with
    | none => rfl
    | some c => simp only [firstOpen, List.getD_cons_succ, ih]

theorem getD_fillFirst (L : List (Option α)) (c : α) (j : ℕ) :
    (fillFirst L c).getD j none = if j = firstOpen L then some c else L.getD j none := by
  induction L generalizing j with
  | nil =>
    cases j with
    | zero => rfl
    | succ j => simp [fillFirst, firstOpen]
  | cons o L ih =>
    cases o with
    | none =>
      cases j with
      | zero => rfl
      | succ j => simp [fillFirst, firstOpen]
    | some d =>
      cases j with
      | zero =>
        have h : (0 : ℕ) ≠ firstOpen L + 1 := (Nat.succ_ne_zero _).symm
        simp only [fillFirst, firstOpen, List.getD_cons_zero, h, ↓reduceIte]
      | succ j =>
        simp only [fillFirst, firstOpen, List.getD_cons_succ, ih, Nat.add_right_cancel_iff]

/-- One slot in front: the rank grows by one if that slot is open. -/
theorem openRank_cons_succ (o : Option α) (L : List (Option α)) (f : ℕ) :
    openRank (o :: L) (f + 1) = openRank L f + (if o.isNone then 1 else 0) := by
  have e : ((fun j => ((o :: L).getD j none).isNone) ∘ Nat.succ) =
      fun j => (L.getD j none).isNone := by
    funext j
    simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]
  unfold openRank
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map, e]
  cases o <;> simp

theorem openRank_cons_none_zero (L : List (Option α)) : openRank (none :: L) 0 = 0 := rfl

theorem openRank_cons_none_succ (L : List (Option α)) (f : ℕ) :
    openRank (none :: L) (f + 1) = openRank L f + 1 := by
  rw [openRank_cons_succ]; simp

theorem openRank_cons_some_succ (c : α) (L : List (Option α)) (f : ℕ) :
    openRank (some c :: L) (f + 1) = openRank L f := by
  rw [openRank_cons_succ]; simp

theorem openRank_nil (f : ℕ) : openRank ([] : List (Option α)) f = f := by
  have h : (List.range f).filter (fun j => (([] : List (Option α)).getD j none).isNone) =
      List.range f := List.filter_eq_self.mpr (fun _ _ => rfl)
  unfold openRank
  rw [h, List.length_range]

theorem openRank_firstOpen (L : List (Option α)) : openRank L (firstOpen L) = 0 := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    cases o with
    | none => rfl
    | some c => simp only [firstOpen, openRank_cons_some_succ, ih]

theorem firstOpen_le_of_open {L : List (Option α)} {j : ℕ} (hj : L.getD j none = none) :
    firstOpen L ≤ j := by
  induction L generalizing j with
  | nil => exact Nat.zero_le _
  | cons o L ih =>
    cases o with
    | none => exact Nat.zero_le _
    | some c =>
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [List.getD_cons_succ] at hj
        simp only [firstOpen]
        exact Nat.succ_le_succ (ih (j := j) hj)

theorem openRank_pos {L : List (Option α)} {j : ℕ} (hj : L.getD j none = none)
    (hne : j ≠ firstOpen L) : 0 < openRank L j := by
  have hlt : firstOpen L < j := lt_of_le_of_ne (firstOpen_le_of_open hj) (Ne.symm hne)
  unfold openRank
  apply List.length_pos_of_mem (a := firstOpen L)
  rw [List.mem_filter]
  exact ⟨List.mem_range.mpr hlt, by simp only [getD_firstOpen, Option.isNone_none]⟩

theorem openRank_fillFirst {L : List (Option α)} {j : ℕ} (hj : L.getD j none = none)
    (hne : j ≠ firstOpen L) (c : α) : openRank (fillFirst L c) j = openRank L j - 1 := by
  induction L generalizing j with
  | nil =>
    cases j with
    | zero => exact absurd rfl hne
    | succ j =>
      simp only [fillFirst]
      rw [openRank_cons_some_succ, openRank_nil, openRank_nil, Nat.add_sub_cancel]
  | cons o L ih =>
    cases o with
    | none =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j =>
        simp only [fillFirst]
        rw [openRank_cons_some_succ, openRank_cons_none_succ, Nat.add_sub_cancel]
    | some d =>
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [List.getD_cons_succ] at hj
        have hne' : j ≠ firstOpen L := fun h => hne (by simp only [firstOpen, h])
        simp only [fillFirst]
        rw [openRank_cons_some_succ, openRank_cons_some_succ, ih (j := j) hj hne']

theorem openRank_append (L L' : List (Option α)) {f : ℕ} (hf : f ≤ L.length) :
    openRank (L ++ L') f = openRank L f := by
  unfold openRank
  congr 1
  apply List.filter_congr
  intro j hj
  have hlt : j < L.length := by rw [List.mem_range] at hj; omega
  simp only [List.getD_append _ _ _ _ hlt]

end Slots

/-! ## Printed words -/

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The variable `i` under `n` binders, with the free slots assigned by `L`: a bound variable is
itself, an assigned slot is its word, and an open slot is a variable renumbered among the open
slots. -/
noncomputable def varM (L : List (Option V)) (n i : ℕ) : V :=
  if i < n then ((wordnum (Term.var i).encode : ℕ) : V)
  else match L.getD (i - n) none with
    | some c => c
    | none => ((wordnum (Term.var (n + openRank L (i - n))).encode : ℕ) : V)

/-- **The printed word of a term** under `n` binders, with the free slots assigned by `L`
(`Machine.tEncodeAt` with words of `V` in the slots). -/
noncomputable def tPrintM (L : List (Option V)) (n : ℕ) : Term → V
  | .var i => varM L n i
  | .zero => ((wordnum b!"1" : ℕ) : V)
  | .succ t => wcat ((wordnum b!"2" : ℕ) : V) (tPrintM L n t)
  | .add t u => wcat ((wordnum b!"3" : ℕ) : V) (wcat (tPrintM L n t) (tPrintM L n u))
  | .mul t u => wcat ((wordnum b!"4" : ℕ) : V) (wcat (tPrintM L n t) (tPrintM L n u))
  | .cat t u => wcat ((wordnum b!"5" : ℕ) : V) (wcat (tPrintM L n t) (tPrintM L n u))
  | .dec t => wcat ((wordnum b!"6" : ℕ) : V) (tPrintM L n t)
  | .len t => wcat ((wordnum b!"7" : ℕ) : V) (tPrintM L n t)
  | .quot t u => wcat ((wordnum b!"8" : ℕ) : V) (wcat (tPrintM L n t) (tPrintM L n u))
  | .d t => wcat ((wordnum b!"9" : ℕ) : V) (tPrintM L n t)
  | .inst t u => wcat ((wordnum b!"a" : ℕ) : V) (wcat (tPrintM L n t) (tPrintM L n u))
  | .beta t => wcat ((wordnum b!"b" : ℕ) : V) (tPrintM L n t)
  | .good t u v w => wcat ((wordnum b!"c" : ℕ) : V) (wcat (tPrintM L n t)
      (wcat (tPrintM L n u) (wcat (tPrintM L n v) (tPrintM L n w))))
  | .param j => ((wordnum (Term.param j).encode : ℕ) : V)

/-- **The printed word of a formula** under `n` binders, with the free slots assigned by `L`
(`Machine.fEncodeAt` with words of `V` in the slots). -/
noncomputable def fPrintM (L : List (Option V)) : ℕ → Formula → V
  | n, .eq a b => wcat ((wordnum b!"0" : ℕ) : V) (wcat (tPrintM L n a) (tPrintM L n b))
  | n, .lt a b => wcat ((wordnum b!"1" : ℕ) : V) (wcat (tPrintM L n a) (tPrintM L n b))
  | _, .falsum => ((wordnum b!"2" : ℕ) : V)
  | n, .imp p q => wcat ((wordnum b!"3" : ℕ) : V) (wcat (fPrintM L n p) (fPrintM L n q))
  | n, .and p q => wcat ((wordnum b!"4" : ℕ) : V) (wcat (fPrintM L n p) (fPrintM L n q))
  | n, .or p q => wcat ((wordnum b!"5" : ℕ) : V) (wcat (fPrintM L n p) (fPrintM L n q))
  | n, .all p => wcat ((wordnum b!"6" : ℕ) : V) (fPrintM L (n + 1) p)
  | n, .ex p => wcat ((wordnum b!"7" : ℕ) : V) (fPrintM L (n + 1) p)
  | _, .param j => ((wordnum (Formula.param j).encode : ℕ) : V)

/-- Every assigned slot of `L` is a word. -/
def WordSlots (L : List (Option V)) : Prop := ∀ j c, L.getD j none = some c → IsWord c

/-! ### The three cases of a variable -/

theorem varM_lt {L : List (Option V)} {n i : ℕ} (h : i < n) :
    varM L n i = ((wordnum (Term.var i).encode : ℕ) : V) := by
  simp only [varM, h, ↓reduceIte]

theorem varM_some {L : List (Option V)} {n i : ℕ} (h : n ≤ i) {c : V}
    (hc : L.getD (i - n) none = some c) : varM L n i = c := by
  simp only [varM, Nat.not_lt.mpr h, ↓reduceIte, hc]

theorem varM_none {L : List (Option V)} {n i : ℕ} (h : n ≤ i)
    (hc : L.getD (i - n) none = none) :
    varM L n i = ((wordnum (Term.var (n + openRank L (i - n))).encode : ℕ) : V) := by
  simp only [varM, Nat.not_lt.mpr h, ↓reduceIte, hc]

theorem varM_add_some {L : List (Option V)} {n k : ℕ} {c : V} (hc : L.getD k none = some c) :
    varM L n (n + k) = c :=
  varM_some (Nat.le_add_right n k) (by rw [Nat.add_sub_cancel_left]; exact hc)

theorem varM_add_none {L : List (Option V)} {n k : ℕ} (hc : L.getD k none = none) :
    varM L n (n + k) = ((wordnum (Term.var (n + openRank L k)).encode : ℕ) : V) := by
  rw [varM_none (Nat.le_add_right n k) (by rw [Nat.add_sub_cancel_left]; exact hc),
    Nat.add_sub_cancel_left]

/-- One assigned slot: the slot itself is its word, later free variables move down. -/
theorem varM_single (c : V) (n i : ℕ) :
    varM [some c] n i =
      if i = n then c else ((wordnum (Term.var (if i < n then i else i - 1)).encode : ℕ) : V) := by
  rcases lt_trichotomy i n with h | h | h
  · rw [varM_lt h, ite_eq_right h.ne, ite_eq_left h]
  · rw [h, ite_eq_left (rfl : n = n)]
    exact varM_add_some (L := [some c]) (n := n) (k := 0) (c := c) rfl
  · obtain ⟨k, rfl⟩ : ∃ k, i = n + (k + 1) := ⟨i - n - 1, by omega⟩
    have h1 : n + (k + 1) ≠ n := by omega
    have h2 : ¬ n + (k + 1) < n := by omega
    have h3 : n + (k + 1) - 1 = n + k := by omega
    rw [ite_eq_right h1, ite_eq_right h2, h3,
      varM_add_none (L := [some c]) (n := n) (k := k + 1) rfl, openRank_cons_some_succ,
      openRank_nil]

theorem isWord_varM {L : List (Option V)} (hL : WordSlots L) (n i : ℕ) : IsWord (varM L n i) := by
  rcases lt_or_ge i n with h | h
  · rw [varM_lt h]; exact (isWord_cast _).1
  · cases hc : L.getD (i - n) none with
    | none => rw [varM_none h hc]; exact (isWord_cast _).1
    | some c => rw [varM_some h hc]; exact hL _ _ hc

theorem isWord_tPrintM {L : List (Option V)} (hL : WordSlots L) (n : ℕ) (t : Term) :
    IsWord (tPrintM L n t) := by
  induction t with
  | var i => exact isWord_varM hL n i
  | zero => exact (isWord_cast _).1
  | param j => exact (isWord_cast _).1
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    simp only [tPrintM]
    exact isWord_wcat (isWord_cast _).1 ih
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu
  | inst t u iht ihu =>
    simp only [tPrintM]
    exact isWord_wcat (isWord_cast _).1 (isWord_wcat iht ihu)
  | good t u v w iht ihu ihv ihw =>
    simp only [tPrintM]
    exact isWord_wcat (isWord_cast _).1 (isWord_wcat iht (isWord_wcat ihu (isWord_wcat ihv ihw)))

theorem isWord_fPrintM {L : List (Option V)} (hL : WordSlots L) (n : ℕ) (G : Formula) :
    IsWord (fPrintM L n G) := by
  induction G generalizing n with
  | eq a b | lt a b =>
    simp only [fPrintM]
    exact isWord_wcat (isWord_cast _).1
      (isWord_wcat (isWord_tPrintM hL n a) (isWord_tPrintM hL n b))
  | falsum => exact (isWord_cast _).1
  | param j => exact (isWord_cast _).1
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    simp only [fPrintM]
    exact isWord_wcat (isWord_cast _).1 (isWord_wcat (ihp n) (ihq n))
  | all p ih | ex p ih =>
    simp only [fPrintM]
    exact isWord_wcat (isWord_cast _).1 (ih (n + 1))

/-- With no slot assigned, the printed word of a term is the code of its encoding. -/
theorem tPrintM_nil (n : ℕ) (t : Term) :
    tPrintM ([] : List (Option V)) n t = ((wordnum t.encode : ℕ) : V) := by
  induction t with
  | var i =>
    simp only [tPrintM]
    rcases lt_or_ge i n with h | h
    · exact varM_lt h
    · rw [varM_none h List.getD_nil, openRank_nil, Nat.add_sub_of_le h]
  | param j => rfl
  | zero => simp only [tPrintM, Term.encode]
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    simp only [tPrintM, Term.encode, ih, wcat_cast]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu
  | inst t u iht ihu =>
    simp only [tPrintM, Term.encode, iht, ihu, wcat_cast]
  | good t u v w iht ihu ihv ihw =>
    simp only [tPrintM, Term.encode, iht, ihu, ihv, ihw, wcat_cast]

/-- With no slot assigned, the printed word of a formula is the code of its encoding. -/
theorem fPrintM_nil (n : ℕ) (G : Formula) :
    fPrintM ([] : List (Option V)) n G = ((wordnum G.encode : ℕ) : V) := by
  induction G generalizing n with
  | eq a b | lt a b => simp only [fPrintM, Formula.encode, tPrintM_nil, wcat_cast]
  | falsum => simp only [fPrintM, Formula.encode]
  | param j => rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    simp only [fPrintM, Formula.encode, ihp, ihq, wcat_cast]
  | all p ih | ex p ih => simp only [fPrintM, Formula.encode, ih, wcat_cast]

/-- A standard word in the slot: the variable prints as `Machine.varPiece`. -/
theorem varM_single_cast (C : Bytes) (n i : ℕ) :
    varM [some ((wordnum C : ℕ) : V)] n i =
      ((wordnum ((Machine.varPiece i n).getD C) : ℕ) : V) := by
  rw [varM_single]
  rcases lt_trichotomy i n with h | rfl | h
  · simp [Machine.varPiece, h, h.ne]
  · simp [Machine.varPiece]
  · simp [Machine.varPiece, h.ne', Nat.not_lt.mpr h.le]

theorem tPrintM_single_cast (C : Bytes) (n : ℕ) (t : Term) :
    tPrintM [some ((wordnum C : ℕ) : V)] n t = ((wordnum (Machine.tEncodeAt C n t) : ℕ) : V) := by
  induction t with
  | var i => simp only [tPrintM, Machine.tEncodeAt, varM_single_cast]
  | param j => simp only [tPrintM, Machine.tEncodeAt, Term.encode]
  | zero => simp only [tPrintM, Machine.tEncodeAt]
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    simp only [tPrintM, Machine.tEncodeAt, ih, wcat_cast]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu
  | inst t u iht ihu =>
    simp only [tPrintM, Machine.tEncodeAt, iht, ihu, wcat_cast]
  | good t u v w iht ihu ihv ihw =>
    simp only [tPrintM, Machine.tEncodeAt, iht, ihu, ihv, ihw, wcat_cast]

/-- A standard word in the first slot: the printed word is the code of `fEncodeAt`. -/
theorem fPrintM_single_cast (C : Bytes) (n : ℕ) (G : Formula) :
    fPrintM [some ((wordnum C : ℕ) : V)] n G = ((wordnum (Machine.fEncodeAt C n G) : ℕ) : V) := by
  induction G generalizing n with
  | eq a b | lt a b => simp only [fPrintM, Machine.fEncodeAt, tPrintM_single_cast, wcat_cast]
  | falsum => simp only [fPrintM, Machine.fEncodeAt]
  | param j => simp only [fPrintM, Machine.fEncodeAt, Formula.encode]
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    simp only [fPrintM, Machine.fEncodeAt, ihp, ihq, wcat_cast]
  | all p ih | ex p ih => simp only [fPrintM, Machine.fEncodeAt, ih, wcat_cast]

/-- One more binder is one more open slot in front, for a variable. -/
theorem varM_succ (L : List (Option V)) (n i : ℕ) : varM L (n + 1) i = varM (none :: L) n i := by
  rcases lt_trichotomy i n with h | h | h
  · rw [varM_lt (L := L) (n := n + 1) (i := i) (by omega), varM_lt h]
  · have e := varM_add_none (L := none :: L) (n := n) (k := 0) rfl
    rw [openRank_cons_none_zero, Nat.add_zero] at e
    rw [h, varM_lt (L := L) (n := n + 1) (i := n) (Nat.lt_succ_self n), e]
  · obtain ⟨k, rfl⟩ : ∃ k, i = n + 1 + k := ⟨i - n - 1, by omega⟩
    have e : n + 1 + k = n + (k + 1) := by omega
    cases hc : L.getD k none with
    | none =>
      have e2 : n + 1 + openRank L k = n + (openRank L k + 1) := by omega
      rw [varM_add_none hc, e, varM_add_none (L := none :: L) (n := n) (k := k + 1)
        (by rw [List.getD_cons_succ, hc]), openRank_cons_none_succ, e2]
    | some c =>
      rw [varM_add_some hc, e, varM_add_some (L := none :: L) (n := n) (k := k + 1)
        (by rw [List.getD_cons_succ, hc])]

theorem tPrintM_succ (L : List (Option V)) (n : ℕ) (t : Term) :
    tPrintM L (n + 1) t = tPrintM (none :: L) n t := by
  induction t with
  | var i =>
    simp only [tPrintM]
    exact varM_succ L n i
  | param j => rfl
  | zero => rfl
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih => simp only [tPrintM, ih]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu
  | inst t u iht ihu => simp only [tPrintM, iht, ihu]
  | good t u v w iht ihu ihv ihw => simp only [tPrintM, iht, ihu, ihv, ihw]

/-- **One more binder is one more open slot in front.** -/
theorem fPrintM_succ (L : List (Option V)) (n : ℕ) (G : Formula) :
    fPrintM L (n + 1) G = fPrintM (none :: L) n G := by
  induction G generalizing n with
  | eq a b | lt a b => simp only [fPrintM, tPrintM_succ L n]
  | falsum => rfl
  | param j => rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq => simp only [fPrintM, ihp n, ihq n]
  | all p ih | ex p ih => simp only [fPrintM, ih (n + 1)]

/-- Slots past the variable do not matter. -/
theorem varM_append (L L' : List (Option V)) {n i : ℕ} (hi : i < n + L.length) :
    varM (L ++ L') n i = varM L n i := by
  rcases lt_or_ge i n with h | h
  · rw [varM_lt h, varM_lt h]
  · have hlt : i - n < L.length := by omega
    have e := List.getD_append L L' none (i - n) hlt
    cases hc : L.getD (i - n) none with
    | none => rw [varM_none h (e.trans hc), varM_none h hc, openRank_append L L' hlt.le]
    | some c => rw [varM_some h (e.trans hc), varM_some h hc]

theorem tPrintM_append (L L' : List (Option V)) {n : ℕ} {t : Term}
    (ht : t.scope ≤ n + L.length) : tPrintM (L ++ L') n t = tPrintM L n t := by
  induction t with
  | var i =>
    simp only [Term.scope] at ht
    simp only [tPrintM]
    exact varM_append L L' (by omega)
  | param j => rfl
  | zero => rfl
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    simp only [Term.scope] at ht
    simp only [tPrintM, ih ht]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu
  | inst t u iht ihu =>
    simp only [Term.scope, max_le_iff] at ht
    simp only [tPrintM, iht ht.1, ihu ht.2]
  | good t u v w iht ihu ihv ihw =>
    simp only [Term.scope, max_le_iff] at ht
    simp only [tPrintM, iht ht.1.1, ihu ht.1.2, ihv ht.2.1, ihw ht.2.2]

/-- **Slots past the scope do not matter.** -/
theorem fPrintM_append_of_scope (L L' : List (Option V)) {n : ℕ} {G : Formula}
    (hG : G.scope ≤ n + L.length) : fPrintM (L ++ L') n G = fPrintM L n G := by
  induction G generalizing n with
  | eq a b | lt a b =>
    simp only [Formula.scope, max_le_iff] at hG
    simp only [fPrintM, tPrintM_append L L' hG.1, tPrintM_append L L' hG.2]
  | falsum => rfl
  | param j => rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    simp only [Formula.scope, max_le_iff] at hG
    simp only [fPrintM, ihp (n := n) hG.1, ihq (n := n) hG.2]
  | all p ih | ex p ih =>
    simp only [Formula.scope] at hG
    simp only [fPrintM, ih (n := n + 1) (by omega)]

/-- The replacement of `H(#0, #0)` at depth `n`, printed with `c` in its slot, is the variable
printed with `c` in the first two slots. -/
theorem tPrintM_substVar (c : V) (n q : ℕ) :
    tPrintM [some c] n (Formula.substVar 0 (.var 0) 1 n q) = varM [some c, some c] n q := by
  rcases lt_trichotomy q n with h | h | h
  · have e : Formula.substVar 0 (.var 0) 1 n q = .var q := by
      rw [Formula.substVar, ite_eq_left h]
    rw [e]
    simp only [tPrintM]
    rw [varM_lt h, varM_lt h]
  · have h1 : ¬ n < n := Nat.lt_irrefl n
    have h2 : n = n + 0 := rfl
    have h3 : ¬ ((1 : ℕ) = 2) := by omega
    have e : Formula.substVar 0 (.var 0) 1 n n = .var n := by
      rw [Formula.substVar, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
      simp [Term.shift, Term.bind]
    have e1 := varM_add_some (L := [some c]) (n := n) (k := 0) (c := c) rfl
    have e2 := varM_add_some (L := [some c, some c]) (n := n) (k := 0) (c := c) rfl
    rw [Nat.add_zero] at e1 e2
    rw [h, e]
    simp only [tPrintM]
    rw [e1, e2]
  · obtain ⟨k, rfl⟩ : ∃ k, q = n + (k + 1) := ⟨q - n - 1, by omega⟩
    have h1 : ¬ n + (k + 1) < n := by omega
    have h2 : ¬ n + (k + 1) = n + 0 := by omega
    have h3 : ¬ ((1 : ℕ) = 2) := by omega
    have h4 : (1 : ℕ) = 1 ∧ n + 0 < n + (k + 1) := ⟨rfl, by omega⟩
    have h5 : n + (k + 1) - 1 = n + k := by omega
    have e : Formula.substVar 0 (.var 0) 1 n (n + (k + 1)) = .var (n + k) := by
      rw [Formula.substVar, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, h5]
    rw [e]
    simp only [tPrintM]
    rcases k with _ | k
    · rw [varM_add_some (L := [some c]) (n := n) (k := 0) (c := c) rfl,
        varM_add_some (L := [some c, some c]) (n := n) (k := 0 + 1) (c := c) rfl]
    · rw [varM_add_none (L := [some c]) (n := n) (k := k + 1) rfl,
        varM_add_none (L := [some c, some c]) (n := n) (k := k + 1 + 1) rfl]
      simp only [openRank_cons_some_succ, openRank_nil]

/-- `fPrintM_inst` on terms. -/
theorem tPrintM_inst (c : V) (n : ℕ) (a : Term) :
    tPrintM [some c] n (a.bind (Formula.substVar 0 (.var 0) 1 n) fun j => .param j) =
      tPrintM [some c, some c] n a := by
  induction a with
  | var q => simp only [Term.bind, tPrintM, tPrintM_substVar]
  | param j => rfl
  | zero => rfl
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih => simp only [Term.bind, tPrintM, ih]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu
  | inst t u iht ihu => simp only [Term.bind, tPrintM, iht, ihu]
  | good t u v w iht ihu ihv ihw => simp only [Term.bind, tPrintM, iht, ihu, ihv, ihw]

/-- `fPrintM_instantiate_var0` under `n` binders. -/
theorem fPrintM_inst (c : V) (H : Formula) (n : ℕ) :
    fPrintM [some c] n (H.bind (Formula.substVar 0 (.var 0) 1) (fun _ j => .param j)
      (fun _ j => .param j) n) = fPrintM [some c, some c] n H := by
  induction H generalizing n with
  | eq a b | lt a b => simp only [Formula.bind, fPrintM, tPrintM_inst]
  | falsum => rfl
  | param j => rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    simp only [Formula.bind, fPrintM, ihp n, ihq n]
  | all p ih | ex p ih => simp only [Formula.bind, fPrintM, ih (n + 1)]

/-- **Specialization at the budget slot**: `H(#0, #0)` printed with `c` in its slot is `H`
printed with `c` in its first two slots. -/
theorem fPrintM_instantiate_var0 (c : V) (H : Formula) :
    fPrintM [some c] 0 (H.instantiate (.var 0)) = fPrintM [some c, some c] 0 H :=
  fPrintM_inst c H 0

/-! ## Printers in a model -/

/-- **A printer expression evaluated in `V`**, at the code `c` of the budget numeral and the input
word `w`; hexadecimal fields are printed by `xfieldP`. -/
noncomputable def printerM (c w : V) : Claims.Printer → V
  | .str s => ((wordnum s : ℕ) : V)
  | .numeral => c
  | .hole => w
  | .cat U U' => wcat (printerM c w U) (printerM c w U')
  | .hex U => HexProg.xfieldP.eval ![printerM c w U]

theorem printerM_termPrinter (c w : V) (n : ℕ) (t : Term) :
    printerM c w (Claims.termPrinter n t) = tPrintM [some c] n t := by
  induction t with
  | var i =>
    simp only [Claims.termPrinter, tPrintM, varM_single]
    split_ifs <;> rfl
  | param j => rfl
  | zero => rfl
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    simp only [Claims.termPrinter, printerM, tPrintM, ih]
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu
  | inst t u iht ihu => simp only [Claims.termPrinter, printerM, tPrintM, iht, ihu]
  | good t u v w iht ihu ihv ihw =>
    simp only [Claims.termPrinter, printerM, tPrintM, iht, ihu, ihv, ihw]

/-- **The printer of `χ(k̄)`** evaluates to `χ` printed with the numeral code in its slot. -/
theorem printerM_formulaPrinter (c w : V) (n : ℕ) (G : Formula) :
    printerM c w (Claims.formulaPrinter n G) = fPrintM [some c] n G := by
  induction G generalizing n with
  | eq a b | lt a b =>
    simp only [Claims.formulaPrinter, printerM, fPrintM, printerM_termPrinter]
  | falsum => rfl
  | param j => rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    simp only [Claims.formulaPrinter, printerM, fPrintM, ihp n, ihq n]
  | all p ih | ex p ih => simp only [Claims.formulaPrinter, printerM, fPrintM, ih (n + 1)]

/-- At standard values, printing commutes with the embedding of ℕ. -/
theorem printerM_cast (k : ℕ) (w : Bytes) (P : Claims.Printer) :
    printerM ((wordnum (Term.num k).encode : ℕ) : V) ((wordnum w : ℕ) : V) P =
      ((wordnum (P.eval k w) : ℕ) : V) := by
  induction P with
  | str s => rfl
  | numeral => rfl
  | hole => rfl
  | cat U U' ih ih' => simp only [printerM, Claims.Printer.eval, ih, ih', wcat_cast]
  | hex U ih =>
    simp only [printerM, Claims.Printer.eval, ih]
    rw [← eval_cast₁, HexProg.xfieldP_nat]

end Model

end InstProg

end CDEBot.Arith
