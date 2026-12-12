import CDEBot.Arith.Machine

/-!
# The generic syntax scanner (M20a)

The reading machine of `Arith/Machine.lean` reads a formula without template arguments and prints
it with its outermost free slot replaced. This file generalizes it, so that one machine and one
proof serve the whole substitution family of the checker (`shift`, `plug`, `subst`, `many`,
`instantiate`, `general`):

* it also reads template arguments `?j.`, in term and in formula position;
* at the end of each binary field it emits a **hole** `(k, i, n)`, where the kind `k` is `0` for
  the variable `i`, `1` for the term template argument `i` and `2` for the formula template
  argument `i`, and `n` is the binder depth; a caller renders the holes by any function `h`;
* it keeps two flags: whether every tag so far is ordinary, and whether no template argument has
  occurred.

Main results:

* `run_term`, `run_formula` (soundness): on the encoding of a term or a formula the machine ends
  in the expected state, its flags are `ordinary` and `noParam`, and its rendered output is
  `tEnc h n t` or `fEnc h n f`;
* `fEnc_bind`: when `h` prints the replacements of `Formula.bind σ πt πf`, `fEnc h n f` is the
  encoding of `f.bind σ πt πf n`.

Completeness, the machine accepts only encodings, is in `Arith/ScanComplete.lean`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire

namespace Scan

/-! ## The machine -/

/-- The state of the scanner. -/
structure St where
  /-- The word has been rejected. -/
  err : Bool
  /-- The number of pending terms. -/
  tc : ℕ
  /-- The binder depth of the pending terms, and of the binary field being read. -/
  td : ℕ
  /-- The binder depths of the pending formulas, innermost first. -/
  fs : List ℕ
  /-- Inside a binary field. -/
  iv : Bool
  /-- The kind of the binary field: `0` variable, `1` term argument, `2` formula argument. -/
  ik : ℕ
  /-- The value of the digits read. -/
  va : ℕ
  /-- The number of digits read. -/
  vl : ℕ
  /-- The first digit read. -/
  vf : ℕ
  /-- Every tag so far is ordinary. -/
  ord : Bool
  /-- No template argument so far. -/
  np : Bool
  deriving DecidableEq

/-- A piece of output: a fixed word, or a hole `(kind, index, depth)`. -/
inductive Piece where
  | lit (b : Bytes)
  | hole (k i n : ℕ)

/-- The word a piece stands for, with the holes rendered by `h`. -/
def Piece.out (h : ℕ → ℕ → ℕ → Bytes) : Piece → Bytes
  | .lit b => b
  | .hole k i n => h k i n

/-- Reject. -/
def St.fail (s : St) : St := { s with err := true }

/-- Whether a term tag other than a variable or a template argument is ordinary: `0`, `S`, `+`,
`·`. -/
def tOrd (x : ℕ) : Bool := decide (x = 49 ∨ x = 50 ∨ x = 51 ∨ x = 52)

/-- **One step** on the byte `b`: the next state and the piece of output. -/
def step (s : St) (b : UInt8) : St × Piece :=
  if s.err then (s, .lit [])
  else if s.iv then
    if b.toNat = 46 then
      if s.vl = 0 then (s.fail, .lit [])
      else ({ s with iv := false, ik := 0, va := 0, vl := 0, vf := 0 }, .hole s.ik s.va s.td)
    else if b.toNat = 48 ∨ b.toNat = 49 then
      if 0 < s.vl ∧ s.vf = 0 then (s.fail, .lit [])
      else ({ s with
                va := 2 * s.va + (b.toNat - 48)
                vl := s.vl + 1
                vf := if s.vl = 0 then b.toNat - 48 else s.vf }, .lit [])
    else (s.fail, .lit [])
  else if 0 < s.tc then
    if b.toNat = 48 then
      ({ s with tc := s.tc - 1, iv := true, ik := 0, va := 0, vl := 0, vf := 0 }, .lit [])
    else if b.toNat = 63 then
      ({ s with
          tc := s.tc - 1
          iv := true
          ik := 1
          va := 0
          vl := 0
          vf := 0
          ord := false
          np := false }, .lit [])
    else if Machine.tArity b.toNat < 5 then
      ({ s with tc := s.tc - 1 + Machine.tArity b.toNat, ord := s.ord && tOrd b.toNat },
        .lit [b])
    else (s.fail, .lit [])
  else match s.fs with
    | [] => (s.fail, .lit [])
    | n :: S =>
      if b.toNat = 48 then ({ s with tc := 2, td := n, fs := S }, .lit [b])
      else if b.toNat = 49 then ({ s with tc := 2, td := n, fs := S, ord := false }, .lit [b])
      else if b.toNat = 50 then ({ s with fs := S }, .lit [b])
      else if b.toNat = 51 then ({ s with fs := n :: n :: S }, .lit [b])
      else if b.toNat = 52 ∨ b.toNat = 53 then
        ({ s with fs := n :: n :: S, ord := false }, .lit [b])
      else if b.toNat = 54 then ({ s with fs := (n + 1) :: S }, .lit [b])
      else if b.toNat = 55 then ({ s with fs := (n + 1) :: S, ord := false }, .lit [b])
      else if b.toNat = 63 then
        ({ s with
            fs := S
            td := n
            iv := true
            ik := 2
            va := 0
            vl := 0
            vf := 0
            ord := false
            np := false }, .lit [])
      else (s.fail, .lit [])

/-- The state after reading `w`. -/
def runS (s : St) (w : Bytes) : St := w.foldl (fun s b => (step s b).1) s

/-- The pieces emitted while reading `w`. -/
def runP : St → Bytes → List Piece
  | _, [] => []
  | s, b :: w => (step s b).2 :: runP (step s b).1 w

/-- Acceptance at the end of the word. -/
def accepts (s : St) : Prop := s.err = false ∧ s.iv = false ∧ s.tc = 0 ∧ s.fs = []

instance (s : St) : Decidable (accepts s) := inferInstanceAs (Decidable (_ ∧ _))

/-- The output word, with the holes rendered by `h`. -/
def render (h : ℕ → ℕ → ℕ → Bytes) (ps : List Piece) : Bytes := (ps.map (Piece.out h)).flatten

/-- A state outside a binary field, with the field registers cleared. -/
abbrev N (tc td : ℕ) (fs : List ℕ) (ord np : Bool) : St :=
  ⟨false, tc, td, fs, false, 0, 0, 0, 0, ord, np⟩

/-- The initial state for a formula at binder depth `n`. -/
def initF (n : ℕ) : St := N 0 0 [n] true true

/-- The initial state for a term at binder depth `n`. -/
def initT (n : ℕ) : St := N 1 n [] true true

@[simp] theorem runS_nil (s : St) : runS s [] = s := rfl
@[simp] theorem runS_cons (s : St) (b : UInt8) (w : Bytes) :
    runS s (b :: w) = runS (step s b).1 w := rfl
theorem runS_append (s : St) (w v : Bytes) : runS s (w ++ v) = runS (runS s w) v := by
  simp [runS, List.foldl_append]

@[simp] theorem runP_nil (s : St) : runP s [] = [] := rfl
@[simp] theorem runP_cons (s : St) (b : UInt8) (w : Bytes) :
    runP s (b :: w) = (step s b).2 :: runP (step s b).1 w := rfl
theorem runP_append : ∀ (s : St) (w v : Bytes), runP s (w ++ v) = runP s w ++ runP (runS s w) v
  | s, [], v => rfl
  | s, b :: w, v => by simp [runP_append (step s b).1 w v]

@[simp] theorem render_nil (h : ℕ → ℕ → ℕ → Bytes) : render h [] = [] := rfl
@[simp] theorem render_cons (h : ℕ → ℕ → ℕ → Bytes) (p : Piece) (ps : List Piece) :
    render h (p :: ps) = p.out h ++ render h ps := rfl
theorem render_append (h : ℕ → ℕ → ℕ → Bytes) (ps qs : List Piece) :
    render h (ps ++ qs) = render h ps ++ render h qs := by simp [render]

theorem step_err {s : St} (he : s.err = true) (b : UInt8) : step s b = (s, .lit []) := by
  simp [step, he]

theorem runS_err : ∀ (w : Bytes) {s : St}, s.err = true → runS s w = s
  | [], _, _ => rfl
  | b :: w, s, h => by rw [runS_cons, step_err h, runS_err w h]

/-! ## Printing with holes -/

/-- The encoding of a term under `n` binders with its variables and template arguments printed
by `h`. -/
def tEnc (h : ℕ → ℕ → ℕ → Bytes) (n : ℕ) : Term → Bytes
  | .var i => h 0 i n
  | .param j => h 1 j n
  | .zero => b!"1"
  | .succ t => b!"2" ++ tEnc h n t
  | .add t u => b!"3" ++ (tEnc h n t ++ tEnc h n u)
  | .mul t u => b!"4" ++ (tEnc h n t ++ tEnc h n u)
  | .cat t u => b!"5" ++ (tEnc h n t ++ tEnc h n u)
  | .dec t => b!"6" ++ tEnc h n t
  | .len t => b!"7" ++ tEnc h n t
  | .quot t u => b!"8" ++ (tEnc h n t ++ tEnc h n u)
  | .d t => b!"9" ++ tEnc h n t
  | .inst t u => b!"a" ++ (tEnc h n t ++ tEnc h n u)
  | .beta t => b!"b" ++ tEnc h n t
  | .good t u v w => b!"c" ++ (tEnc h n t ++ (tEnc h n u ++ (tEnc h n v ++ tEnc h n w)))

/-- The encoding of a formula under `n` binders with its variables and template arguments
printed by `h`. -/
def fEnc (h : ℕ → ℕ → ℕ → Bytes) : ℕ → Formula → Bytes
  | n, .eq a b => b!"0" ++ (tEnc h n a ++ tEnc h n b)
  | n, .lt a b => b!"1" ++ (tEnc h n a ++ tEnc h n b)
  | _, .falsum => b!"2"
  | n, .imp p q => b!"3" ++ (fEnc h n p ++ fEnc h n q)
  | n, .and p q => b!"4" ++ (fEnc h n p ++ fEnc h n q)
  | n, .or p q => b!"5" ++ (fEnc h n p ++ fEnc h n q)
  | n, .all p => b!"6" ++ fEnc h (n + 1) p
  | n, .ex p => b!"7" ++ fEnc h (n + 1) p
  | n, .param j => h 2 j n

/-- **Holes printing the replacements of `Term.bind`.** -/
theorem tEnc_bind {h : ℕ → ℕ → ℕ → Bytes} {σ πt : ℕ → ℕ → Term} {n : ℕ}
    (hv : ∀ i, h 0 i n = (σ n i).encode) (ht : ∀ j, h 1 j n = (πt n j).encode) :
    ∀ t : Term, (t.bind (σ n) (πt n)).encode = tEnc h n t := by
  intro t
  induction t with
  | var i => exact (hv i).symm
  | param j => exact (ht j).symm
  | _ => simp_all [Term.bind, Term.encode, tEnc]

/-- **Holes printing the replacements of `Formula.bind`.** -/
theorem fEnc_bind {h : ℕ → ℕ → ℕ → Bytes} {σ πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula}
    (hv : ∀ n i, h 0 i n = (σ n i).encode) (ht : ∀ n j, h 1 j n = (πt n j).encode)
    (hf : ∀ n j, h 2 j n = (πf n j).encode) :
    ∀ (f : Formula) (n : ℕ), (f.bind σ πt πf n).encode = fEnc h n f := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n
    simp [Formula.bind, Formula.encode, fEnc, tEnc_bind (hv n) (ht n)]
  | falsum => intro n; rfl
  | param j => intro n; exact (hf n j).symm
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n
    simp [Formula.bind, Formula.encode, fEnc, ihp, ihq]
  | all p ih | ex p ih =>
    intro n
    simp [Formula.bind, Formula.encode, fEnc, ih]

/-! ## Soundness: the machine reads encodings -/

/-- A state inside a binary field of kind `k`, before its first digit. -/
abbrev F (tc td : ℕ) (fs : List ℕ) (k : ℕ) (ord np : Bool) : St :=
  ⟨false, tc, td, fs, true, k, 0, 0, 0, ord, np⟩

theorem step_digit (s : St) {d : ℕ} (hd : d < 2) (he : s.err = false) (hi : s.iv = true)
    (hok : ¬ (0 < s.vl ∧ s.vf = 0)) :
    step s (UInt8.ofNat (48 + d)) = ({ s with
      va := 2 * s.va + d
      vl := s.vl + 1
      vf := if s.vl = 0 then d else s.vf }, .lit []) := by
  have ht := Machine.toNat_digit hd
  have h46 : ¬ (48 + d = 46) := by omega
  have hb : 48 + d = 48 ∨ 48 + d = 49 := by omega
  simp only [step, he, hi, ht, h46, hb, hok, ↓reduceIte, Bool.false_eq_true,
    Nat.add_sub_cancel_left]

theorem run_binary : ∀ (i tc td : ℕ) (fs : List ℕ) (k : ℕ) (ord np : Bool),
    runS (F tc td fs k ord np) (Term.binary i) =
      ⟨false, tc, td, fs, true, k, i, (Term.binary i).length, if i = 0 then 0 else 1, ord, np⟩ ∧
      runP (F tc td fs k ord np) (Term.binary i) =
        List.replicate (Term.binary i).length (.lit [])
  | i, tc, td, fs, k, ord, np => by
    rw [Abstract.binary_eq]
    by_cases h2 : i < 2
    · simp only [h2, ↓reduceIte]
      rw [runS_cons, runS_nil, runP_cons, runP_nil, step_digit _ h2 rfl rfl (by simp)]
      refine ⟨?_, rfl⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
    · simp only [h2, ↓reduceIte]
      rw [runS_append, runP_append]
      obtain ⟨ih1, ih2⟩ := run_binary (i / 2) tc td fs k ord np
      rw [ih1, ih2]
      have hpos : 0 < (Term.binary (i / 2)).length :=
        List.length_pos_of_ne_nil (Abstract.binary_ne_nil _)
      have hi2 : i / 2 ≠ 0 := by omega
      rw [runS_cons, runS_nil, runP_cons, runP_nil,
        step_digit _ (Nat.mod_lt i (by omega : 0 < 2)) rfl rfl (by simp [hi2])]
      refine ⟨?_, ?_⟩
      · simp only [hi2, ↓reduceIte, Nat.pos_iff_ne_zero.mp hpos, show i ≠ 0 by omega,
          List.length_append, List.length_singleton, St.mk.injEq, true_and, and_true]
        omega
      · simp [List.replicate_succ']

theorem render_replicate (h : ℕ → ℕ → ℕ → Bytes) (n : ℕ) :
    render h (List.replicate n (.lit [])) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Piece.out]

/-- **The machine reads a binary field and its dot**, and emits one hole. -/
theorem run_field (h : ℕ → ℕ → ℕ → Bytes) (i tc td : ℕ) (fs : List ℕ) (k : ℕ) (ord np : Bool) :
    runS (F tc td fs k ord np) (Term.binary i ++ [46]) = N tc td fs ord np ∧
      render h (runP (F tc td fs k ord np) (Term.binary i ++ [46])) = h k i td := by
  obtain ⟨hb1, hb2⟩ := run_binary i tc td fs k ord np
  have hlen : (Term.binary i).length ≠ 0 := by
    have := List.length_pos_of_ne_nil (Abstract.binary_ne_nil i); omega
  have hdot : step ⟨false, tc, td, fs, true, k, i, (Term.binary i).length,
      if i = 0 then 0 else 1, ord, np⟩ 46 = (N tc td fs ord np, .hole k i td) := by
    have h46 : (46 : UInt8).toNat = 46 := rfl
    simp only [step, h46, hlen, ↓reduceIte, Bool.false_eq_true]
  rw [runS_append, hb1, runP_append, hb1, hb2, runS_cons, runS_nil, runP_cons, runP_nil, hdot]
  exact ⟨rfl, by simp [render_append, render_replicate, Piece.out]⟩

theorem step_term (x : UInt8) {tc : ℕ} (htc : 0 < tc) (td : ℕ) (fs : List ℕ) (ord np : Bool)
    (h48 : x.toNat ≠ 48) (h63 : x.toNat ≠ 63) (hx : Machine.tArity x.toNat < 5) :
    step (N tc td fs ord np) x =
      (N (tc - 1 + Machine.tArity x.toNat) td fs (ord && tOrd x.toNat) np, .lit [x]) := by
  simp [step, htc, h48, h63, hx]

/-- **The machine reads a term.** -/
theorem run_term (h : ℕ → ℕ → ℕ → Bytes) : ∀ (t : Term) (tc td : ℕ) (fs : List ℕ) (ord np : Bool),
    0 < tc → runS (N tc td fs ord np) t.encode =
        N (tc - 1) td fs (ord && t.ordinary) (np && t.noParam) ∧
      render h (runP (N tc td fs ord np) t.encode) = tEnc h td t := by
  intro t
  induction t with
  | var i =>
    intro tc td fs ord np htc
    have e : (Term.var i).encode = 48 :: (Term.binary i ++ [46]) := rfl
    have h1 : step (N tc td fs ord np) 48 = (F (tc - 1) td fs 0 ord np, .lit []) := by
      simp [step, htc]
    obtain ⟨r1, r2⟩ := run_field h i (tc - 1) td fs 0 ord np
    rw [e, runS_cons, h1, r1, runP_cons, h1, render_cons, r2]
    simp [Term.ordinary, Term.noParam, Piece.out, tEnc]
  | param j =>
    intro tc td fs ord np htc
    have e : (Term.param j).encode = 63 :: (Term.binary j ++ [46]) := rfl
    have h1 : step (N tc td fs ord np) 63 = (F (tc - 1) td fs 1 false false, .lit []) := by
      simp [step, htc]
    obtain ⟨r1, r2⟩ := run_field h j (tc - 1) td fs 1 false false
    rw [e, runS_cons, h1, r1, runP_cons, h1, render_cons, r2]
    simp [Term.ordinary, Term.noParam, Piece.out, tEnc]
  | zero =>
    intro tc td fs ord np htc
    have hs := step_term 49 htc td fs ord np (by decide) (by decide) (by decide)
    simp only [Term.encode, tEnc]
    rw [show (b!"1" : Bytes) = [49] from rfl, runS_cons, runS_nil, runP_cons, runP_nil, hs]
    refine ⟨?_, rfl⟩
    simp [Term.ordinary, Term.noParam, tOrd, show Machine.tArity 49 = 0 from rfl]
  | succ a iha | dec a iha | len a iha | d a iha | beta a iha =>
    intro tc td fs ord np htc
    simp only [Term.encode, tEnc]
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, runS_cons]
      rw [step_term _ htc td fs ord np (by decide) (by decide) (by decide)]
      erw [(iha _ td fs _ np (by omega : 0 < tc - 1 + 1)).1]
      simp [Term.ordinary, Term.noParam, tOrd]
    · simp only [List.cons_append, List.nil_append, runP_cons]
      rw [step_term _ htc td fs ord np (by decide) (by decide) (by decide), render_cons]
      erw [(iha _ td fs _ np (by omega : 0 < tc - 1 + 1)).2]
      rfl
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    intro tc td fs ord np htc
    obtain ⟨r1, r2⟩ := iha (tc - 1 + 2) td fs (ord && tOrd _) np (by omega)
    obtain ⟨q1, q2⟩ := ihb (tc - 1 + 2 - 1) td fs (ord && tOrd _ && a.ordinary)
      (np && a.noParam) (by omega)
    simp only [Term.encode, tEnc]
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, runS_cons, runS_append]
      rw [step_term _ htc td fs ord np (by decide) (by decide) (by decide)]
      erw [r1, q1]
      simp [Term.ordinary, Term.noParam, tOrd, Bool.and_assoc]
    · simp only [List.cons_append, List.nil_append, runP_cons, runP_append]
      rw [step_term _ htc td fs ord np (by decide) (by decide) (by decide), render_cons,
        render_append]
      erw [r2, r1, q2]
      rfl
  | good a b c' e iha ihb ihc ihe =>
    intro tc td fs ord np htc
    obtain ⟨r1, r2⟩ := iha (tc - 1 + 4) td fs (ord && tOrd 99) np (by omega)
    obtain ⟨q1, q2⟩ := ihb (tc - 1 + 4 - 1) td fs (ord && tOrd 99 && a.ordinary)
      (np && a.noParam) (by omega)
    obtain ⟨p1, p2⟩ := ihc (tc - 1 + 4 - 1 - 1) td fs (ord && tOrd 99 && a.ordinary && b.ordinary)
      (np && a.noParam && b.noParam) (by omega)
    obtain ⟨o1, o2⟩ := ihe (tc - 1 + 4 - 1 - 1 - 1) td fs
      (ord && tOrd 99 && a.ordinary && b.ordinary && c'.ordinary)
      (np && a.noParam && b.noParam && c'.noParam) (by omega)
    simp only [Term.encode, tEnc]
    rw [show (b!"c" : Bytes) = [99] from rfl]
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, runS_cons, runS_append]
      rw [step_term _ htc td fs ord np (by decide) (by decide) (by decide)]
      erw [r1, q1, p1, o1]
      simp [Term.ordinary, Term.noParam, tOrd, Bool.and_assoc]
    · simp only [List.cons_append, List.nil_append, runP_cons, runP_append]
      rw [step_term _ htc td fs ord np (by decide) (by decide) (by decide), render_cons,
        render_append, render_append, render_append]
      erw [r2, r1, q2, q1, p2, p1, o2]
      rfl

theorem step_formula (x : UInt8) (td n : ℕ) (S : List ℕ) (ord np : Bool) :
    step (N 0 td (n :: S) ord np) x =
      if x.toNat = 48 then (N 2 n S ord np, .lit [x])
      else if x.toNat = 49 then (N 2 n S false np, .lit [x])
      else if x.toNat = 50 then (N 0 td S ord np, .lit [x])
      else if x.toNat = 51 then (N 0 td (n :: n :: S) ord np, .lit [x])
      else if x.toNat = 52 ∨ x.toNat = 53 then (N 0 td (n :: n :: S) false np, .lit [x])
      else if x.toNat = 54 then (N 0 td ((n + 1) :: S) ord np, .lit [x])
      else if x.toNat = 55 then (N 0 td ((n + 1) :: S) false np, .lit [x])
      else if x.toNat = 63 then (F 0 n S 2 false false, .lit [])
      else ((N 0 td (n :: S) ord np).fail, .lit []) := by
  simp only [step, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false]

theorem run_atom (h : ℕ → ℕ → ℕ → Bytes) {x : UInt8} {td n : ℕ} {S : List ℕ} {ord np o : Bool}
    (hs : step (N 0 td (n :: S) ord np) x = (N 2 n S o np, .lit [x])) (a b : Term) :
    runS (N 0 td (n :: S) ord np) ([x] ++ (a.encode ++ b.encode)) =
        N 0 n S (o && a.ordinary && b.ordinary) (np && a.noParam && b.noParam) ∧
      render h (runP (N 0 td (n :: S) ord np) ([x] ++ (a.encode ++ b.encode))) =
        [x] ++ (tEnc h n a ++ tEnc h n b) := by
  obtain ⟨r1, r2⟩ := run_term h a 2 n S o np (by omega)
  obtain ⟨q1, q2⟩ := run_term h b 1 n S (o && a.ordinary) (np && a.noParam) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, runS_cons, runS_append, hs]
    erw [r1, q1]
  · simp only [List.cons_append, List.nil_append, runP_cons, runP_append, hs, render_cons,
      render_append]
    erw [r2, r1, q2]
    rfl

theorem run_bin (h : ℕ → ℕ → ℕ → Bytes) {x : UInt8} {td n : ℕ} {S : List ℕ} {ord np o : Bool}
    (hs : step (N 0 td (n :: S) ord np) x = (N 0 td (n :: n :: S) o np, .lit [x]))
    (p q : Formula)
    (ihp : ∀ (td n : ℕ) (S : List ℕ) (ord np : Bool), ∃ td',
      runS (N 0 td (n :: S) ord np) p.encode = N 0 td' S (ord && p.ordinary) (np && p.noParam) ∧
        render h (runP (N 0 td (n :: S) ord np) p.encode) = fEnc h n p)
    (ihq : ∀ (td n : ℕ) (S : List ℕ) (ord np : Bool), ∃ td',
      runS (N 0 td (n :: S) ord np) q.encode = N 0 td' S (ord && q.ordinary) (np && q.noParam) ∧
        render h (runP (N 0 td (n :: S) ord np) q.encode) = fEnc h n q) :
    ∃ td', runS (N 0 td (n :: S) ord np) ([x] ++ (p.encode ++ q.encode)) =
        N 0 td' S (o && p.ordinary && q.ordinary) (np && p.noParam && q.noParam) ∧
      render h (runP (N 0 td (n :: S) ord np) ([x] ++ (p.encode ++ q.encode))) =
        [x] ++ (fEnc h n p ++ fEnc h n q) := by
  obtain ⟨td1, r1, r2⟩ := ihp td n (n :: S) o np
  obtain ⟨td2, q1, q2⟩ := ihq td1 n S (o && p.ordinary) (np && p.noParam)
  refine ⟨td2, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, runS_cons, runS_append, hs]
    erw [r1, q1]
  · simp only [List.cons_append, List.nil_append, runP_cons, runP_append, hs, render_cons,
      render_append]
    erw [r2, r1, q2]
    rfl

theorem run_quant (h : ℕ → ℕ → ℕ → Bytes) {x : UInt8} {td n : ℕ} {S : List ℕ} {ord np o : Bool}
    (hs : step (N 0 td (n :: S) ord np) x = (N 0 td ((n + 1) :: S) o np, .lit [x]))
    (p : Formula)
    (ih : ∀ (td n : ℕ) (S : List ℕ) (ord np : Bool), ∃ td',
      runS (N 0 td (n :: S) ord np) p.encode = N 0 td' S (ord && p.ordinary) (np && p.noParam) ∧
        render h (runP (N 0 td (n :: S) ord np) p.encode) = fEnc h n p) :
    ∃ td', runS (N 0 td (n :: S) ord np) ([x] ++ p.encode) =
        N 0 td' S (o && p.ordinary) (np && p.noParam) ∧
      render h (runP (N 0 td (n :: S) ord np) ([x] ++ p.encode)) = [x] ++ fEnc h (n + 1) p := by
  obtain ⟨td1, r1, r2⟩ := ih td (n + 1) S o np
  refine ⟨td1, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, runS_cons, hs]
    erw [r1]
  · simp only [List.cons_append, List.nil_append, runP_cons, hs, render_cons]
    erw [r2]
    rfl

/-- **The machine reads a formula.** -/
theorem run_formula (h : ℕ → ℕ → ℕ → Bytes) : ∀ (f : Formula) (td n : ℕ) (S : List ℕ)
    (ord np : Bool), ∃ td', runS (N 0 td (n :: S) ord np) f.encode =
        N 0 td' S (ord && f.ordinary) (np && f.noParam) ∧
      render h (runP (N 0 td (n :: S) ord np) f.encode) = fEnc h n f := by
  intro f
  induction f with
  | param j =>
    intro td n S ord np
    have e : (Formula.param j).encode = 63 :: (Term.binary j ++ [46]) := rfl
    have h1 := step_formula 63 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    obtain ⟨r1, r2⟩ := run_field h j 0 n S 2 false false
    refine ⟨n, ?_, ?_⟩
    · rw [e, runS_cons, h1, r1]
      simp [Formula.ordinary, Formula.noParam]
    · rw [e, runP_cons, h1, render_cons, r2]
      simp [Piece.out, fEnc]
  | eq a b =>
    intro td n S ord np
    have h1 := step_formula 48 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    obtain ⟨r1, r2⟩ := run_atom h h1 a b
    exact ⟨n, by erw [r1]; simp [Formula.ordinary, Formula.noParam, Bool.and_assoc], r2⟩
  | lt a b =>
    intro td n S ord np
    have h1 := step_formula 49 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    obtain ⟨r1, r2⟩ := run_atom h h1 a b
    exact ⟨n, by erw [r1]; simp [Formula.ordinary, Formula.noParam, Bool.and_assoc], r2⟩
  | falsum =>
    intro td n S ord np
    have h1 := step_formula 50 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    refine ⟨td, ?_, ?_⟩
    · simp only [Formula.encode]
      rw [show (b!"2" : Bytes) = [50] from rfl, runS_cons, runS_nil, h1]
      simp [Formula.ordinary, Formula.noParam]
    · simp only [Formula.encode, fEnc]
      rw [show (b!"2" : Bytes) = [50] from rfl, runP_cons, runP_nil, h1]
      rfl
  | imp p q ihp ihq =>
    intro td n S ord np
    have h1 := step_formula 51 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    obtain ⟨td', r1, r2⟩ := run_bin h h1 p q ihp ihq
    exact ⟨td', by erw [r1]; simp [Formula.ordinary, Formula.noParam, Bool.and_assoc], r2⟩
  | and p q ihp ihq =>
    intro td n S ord np
    have h1 := step_formula 52 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    obtain ⟨td', r1, r2⟩ := run_bin h h1 p q ihp ihq
    exact ⟨td', by erw [r1]; simp [Formula.ordinary, Formula.noParam, Bool.and_assoc], r2⟩
  | or p q ihp ihq =>
    intro td n S ord np
    have h1 := step_formula 53 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    obtain ⟨td', r1, r2⟩ := run_bin h h1 p q ihp ihq
    exact ⟨td', by erw [r1]; simp [Formula.ordinary, Formula.noParam, Bool.and_assoc], r2⟩
  | all p ih =>
    intro td n S ord np
    have h1 := step_formula 54 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    obtain ⟨td', r1, r2⟩ := run_quant h h1 p ih
    exact ⟨td', by erw [r1]; simp [Formula.ordinary, Formula.noParam], r2⟩
  | ex p ih =>
    intro td n S ord np
    have h1 := step_formula 55 td n S ord np
    simp (config := { decide := true }) only [↓reduceIte] at h1
    obtain ⟨td', r1, r2⟩ := run_quant h h1 p ih
    exact ⟨td', by erw [r1]; simp [Formula.ordinary, Formula.noParam], r2⟩

/-- **A formula from the initial state**: the machine accepts, with the flags of the formula. -/
theorem run_initF (h : ℕ → ℕ → ℕ → Bytes) (f : Formula) (n : ℕ) :
    accepts (runS (initF n) f.encode) ∧ (runS (initF n) f.encode).ord = f.ordinary ∧
      (runS (initF n) f.encode).np = f.noParam ∧
      render h (runP (initF n) f.encode) = fEnc h n f := by
  obtain ⟨td, h1, h2⟩ := run_formula h f 0 n [] true true
  rw [initF, h1]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, by simp, by simp, h2⟩

/-- **A term from the initial state**: the machine accepts, with the flags of the term. -/
theorem run_initT (h : ℕ → ℕ → ℕ → Bytes) (t : Term) (n : ℕ) :
    accepts (runS (initT n) t.encode) ∧ (runS (initT n) t.encode).ord = t.ordinary ∧
      (runS (initT n) t.encode).np = t.noParam ∧
      render h (runP (initT n) t.encode) = tEnc h n t := by
  obtain ⟨h1, h2⟩ := run_term h t 1 n [] true true (by omega)
  rw [initT, h1]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, by simp, by simp, h2⟩

end Scan

end CDEBot.Arith
