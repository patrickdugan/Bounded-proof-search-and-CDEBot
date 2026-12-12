import CDEBot.Arith.WireExact
import CDEBot.Arith.Syntax

/-!
# The reading machine for numeral instantiation (M18)

`instcode u k` parses the word coded by `u` as a formula, instantiates its outermost free slot by
the numeral `k̄` and encodes the result. This file computes it by a machine that reads the word
once, left to right, one byte per step, with a state of a few numbers and a stack of numbers. Such
a machine is easy to arithmetize (`Arith/Inst.lean`).

* `St`, `step`: the state and one step. The state counts the pending terms (`tc`), records the
  binder depth of the pending terms (`td`) and of each pending formula (`fs`), and reads the
  binary field of a variable (`iv`, `va`, `vl`, `vf`). Each step emits a piece of output: a fixed
  word, or the substituted term (`none`).
* `fEncodeAt c n f`: the encoding of `f` under `n` binders with its outermost free slot printed as
  the word `c`; `(f.instantiate t).encode = fEncodeAt t.encode 0 f` for a closed term `t`.
* `run_formula` (soundness): on the encoding of a formula the machine accepts and emits that
  encoding with the free slot printed as `c`.

Completeness and `instcode_eq` are in `Arith/MachineComplete.lean`.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire

namespace Machine

/-! ## The machine -/

/-- The state of the machine. -/
structure St where
  /-- The word has been rejected. -/
  err : Bool
  /-- The number of pending terms. -/
  tc : ℕ
  /-- The binder depth of the pending terms. -/
  td : ℕ
  /-- The binder depths of the pending formulas, innermost first. -/
  fs : List ℕ
  /-- Inside the binary field of a variable. -/
  iv : Bool
  /-- The value of the digits read. -/
  va : ℕ
  /-- The number of digits read. -/
  vl : ℕ
  /-- The first digit read. -/
  vf : ℕ
  deriving DecidableEq

/-- The initial state: one pending formula, under no binder. -/
def init : St := ⟨false, 0, 0, [0], false, 0, 0, 0⟩

/-- A piece of output: a fixed word, or the substituted term (`none`). -/
abbrev Piece := Option Bytes

/-- The output for variable `i` under `n` binders when the outermost free slot is instantiated:
bound variables stay, the slot itself is replaced, later free variables move down. -/
def varPiece (i n : ℕ) : Piece :=
  if i < n then some (Term.var i).encode
  else if i = n then none
  else some (Term.var (i - 1)).encode

/-- The number of children of a term tag other than a variable, `5` for an invalid byte. -/
def tArity (x : ℕ) : ℕ :=
  if x = 49 then 0
  else if x = 50 ∨ x = 54 ∨ x = 55 ∨ x = 57 ∨ x = 98 then 1
  else if x = 51 ∨ x = 52 ∨ x = 53 ∨ x = 56 ∨ x = 97 then 2
  else if x = 99 then 4
  else 5

/-- Reject. -/
def St.fail (s : St) : St := { s with err := true }

/-- **One step** on the byte `b`: the next state and the piece of output. -/
def step (s : St) (b : UInt8) : St × Piece :=
  if s.err then (s, some [])
  else if s.iv then
    if b.toNat = 46 then
      if s.vl = 0 then (s.fail, some [])
      else ({ s with iv := false, va := 0, vl := 0, vf := 0 }, varPiece s.va s.td)
    else if b.toNat = 48 ∨ b.toNat = 49 then
      if 0 < s.vl ∧ s.vf = 0 then (s.fail, some [])
      else ({ s with
                va := 2 * s.va + (b.toNat - 48)
                vl := s.vl + 1
                vf := if s.vl = 0 then b.toNat - 48 else s.vf }, some [])
    else (s.fail, some [])
  else if 0 < s.tc then
    if b.toNat = 48 then
      ({ s with tc := s.tc - 1, iv := true, va := 0, vl := 0, vf := 0 }, some [])
    else if tArity b.toNat < 5 then ({ s with tc := s.tc - 1 + tArity b.toNat }, some [b])
    else (s.fail, some [])
  else match s.fs with
    | [] => (s.fail, some [])
    | n :: S =>
      if b.toNat = 48 ∨ b.toNat = 49 then ({ s with tc := 2, td := n, fs := S }, some [b])
      else if b.toNat = 50 then ({ s with fs := S }, some [b])
      else if b.toNat = 51 ∨ b.toNat = 52 ∨ b.toNat = 53 then
        ({ s with fs := n :: n :: S }, some [b])
      else if b.toNat = 54 ∨ b.toNat = 55 then ({ s with fs := (n + 1) :: S }, some [b])
      else (s.fail, some [])

/-- The state after reading `w`. -/
def runS (s : St) (w : Bytes) : St := w.foldl (fun s b => (step s b).1) s

/-- The pieces emitted while reading `w`. -/
def runP : St → Bytes → List Piece
  | _, [] => []
  | s, b :: w => (step s b).2 :: runP (step s b).1 w

/-- Acceptance at the end of the word. -/
def accepts (s : St) : Prop := s.err = false ∧ s.iv = false ∧ s.tc = 0 ∧ s.fs = []

instance (s : St) : Decidable (accepts s) := inferInstanceAs (Decidable (_ ∧ _))

/-- The output word, with the substituted term printed as `c`. -/
def render (c : Bytes) (ps : List Piece) : Bytes := (ps.map fun p => p.getD c).flatten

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

@[simp] theorem render_nil (c : Bytes) : render c [] = [] := rfl
@[simp] theorem render_cons (c : Bytes) (p : Piece) (ps : List Piece) :
    render c (p :: ps) = p.getD c ++ render c ps := rfl
theorem render_append (c : Bytes) (ps qs : List Piece) :
    render c (ps ++ qs) = render c ps ++ render c qs := by simp [render]

theorem step_err {s : St} (h : s.err = true) (b : UInt8) : step s b = (s, some []) := by
  simp [step, h]

theorem runS_err : ∀ (w : Bytes) {s : St}, s.err = true → runS s w = s
  | [], _, _ => rfl
  | b :: w, s, h => by rw [runS_cons, step_err h, runS_err w h]

/-! ## Printing with a substituted slot -/

/-- The encoding of a term under `n` binders with the outermost free slot printed as `c`. -/
def tEncodeAt (c : Bytes) (n : ℕ) : Term → Bytes
  | .var i => (varPiece i n).getD c
  | .zero => b!"1"
  | .succ t => b!"2" ++ tEncodeAt c n t
  | .add t u => b!"3" ++ (tEncodeAt c n t ++ tEncodeAt c n u)
  | .mul t u => b!"4" ++ (tEncodeAt c n t ++ tEncodeAt c n u)
  | .cat t u => b!"5" ++ (tEncodeAt c n t ++ tEncodeAt c n u)
  | .dec t => b!"6" ++ tEncodeAt c n t
  | .len t => b!"7" ++ tEncodeAt c n t
  | .quot t u => b!"8" ++ (tEncodeAt c n t ++ tEncodeAt c n u)
  | .d t => b!"9" ++ tEncodeAt c n t
  | .inst t u => b!"a" ++ (tEncodeAt c n t ++ tEncodeAt c n u)
  | .beta t => b!"b" ++ tEncodeAt c n t
  | .good t u v w => b!"c" ++ (tEncodeAt c n t ++ (tEncodeAt c n u ++
      (tEncodeAt c n v ++ tEncodeAt c n w)))
  | .param j => b!"?" ++ (Term.binary j ++ b!".")

/-- The encoding of a formula under `n` binders with the outermost free slot printed as `c`. -/
def fEncodeAt (c : Bytes) : ℕ → Formula → Bytes
  | n, .eq a b => b!"0" ++ (tEncodeAt c n a ++ tEncodeAt c n b)
  | n, .lt a b => b!"1" ++ (tEncodeAt c n a ++ tEncodeAt c n b)
  | _, .falsum => b!"2"
  | n, .imp p q => b!"3" ++ (fEncodeAt c n p ++ fEncodeAt c n q)
  | n, .and p q => b!"4" ++ (fEncodeAt c n p ++ fEncodeAt c n q)
  | n, .or p q => b!"5" ++ (fEncodeAt c n p ++ fEncodeAt c n q)
  | n, .all p => b!"6" ++ fEncodeAt c (n + 1) p
  | n, .ex p => b!"7" ++ fEncodeAt c (n + 1) p
  | _, .param j => b!"?" ++ (Term.binary j ++ b!".")

theorem bind_closed {σ : ℕ → Term} : ∀ t : Term, t.scope = 0 → t.bind σ .param = t := by
  intro t ht
  induction t <;> simp_all [Term.bind, Term.scope]

theorem tEncodeAt_subst {t : Term} (ht : t.scope = 0) (n : ℕ) :
    ∀ a : Term, (a.bind (Formula.substVar 0 t 1 n) .param).encode = tEncodeAt t.encode n a := by
  intro a
  induction a with
  | var q =>
    simp only [Term.bind, Formula.substVar, tEncodeAt, varPiece, Nat.add_zero]
    by_cases h1 : q < n
    · simp [h1]
    · by_cases h2 : q = n
      · subst h2
        simp [Term.shift, bind_closed t ht]
      · have h3 : n < q := by omega
        simp [h1, h2, h3]
  | param j => rfl
  | _ => simp_all [Term.bind, Term.encode, tEncodeAt]

theorem fEncodeAt_subst {t : Term} (ht : t.scope = 0) :
    ∀ (f : Formula) (n : ℕ), (f.bind (Formula.substVar 0 t 1) (fun _ j => .param j)
      (fun _ j => .param j) n).encode = fEncodeAt t.encode n f := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n
    simp [Formula.bind, Formula.encode, fEncodeAt, tEncodeAt_subst ht]
  | falsum | param j => intro n; rfl
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n
    simp [Formula.bind, Formula.encode, fEncodeAt, ihp, ihq]
  | all p ih | ex p ih =>
    intro n
    simp [Formula.bind, Formula.encode, fEncodeAt, ih]

/-- **Instantiation by a closed term prints the term into the slot.** -/
theorem instantiate_encode {t : Term} (ht : t.scope = 0) (f : Formula) :
    (f.instantiate t).encode = fEncodeAt t.encode 0 f :=
  fEncodeAt_subst ht f 0

/-! ## Soundness: the machine reads encodings -/

/-- A state outside a variable field, with the variable registers cleared. -/
abbrev N (tc td : ℕ) (fs : List ℕ) : St := ⟨false, tc, td, fs, false, 0, 0, 0⟩

theorem toNat_digit {d : ℕ} (hd : d < 2) : (UInt8.ofNat (48 + d)).toNat = 48 + d := by
  rw [UInt8.toNat_ofNat']; omega

theorem step_digit (s : St) {d : ℕ} (hd : d < 2) (he : s.err = false) (hi : s.iv = true)
    (hok : ¬ (0 < s.vl ∧ s.vf = 0)) :
    step s (UInt8.ofNat (48 + d)) = ({ s with
      va := 2 * s.va + d
      vl := s.vl + 1
      vf := if s.vl = 0 then d else s.vf }, some []) := by
  have ht := toNat_digit hd
  have h46 : ¬ (48 + d = 46) := by omega
  have hb : 48 + d = 48 ∨ 48 + d = 49 := by omega
  simp only [step, he, hi, ht, h46, hb, hok, ↓reduceIte, Bool.false_eq_true,
    Nat.add_sub_cancel_left]

theorem step_dot (s : St) (he : s.err = false) (hi : s.iv = true) (hl : s.vl ≠ 0) :
    step s 46 = ({ s with iv := false, va := 0, vl := 0, vf := 0 }, varPiece s.va s.td) := by
  have h46 : (46 : UInt8).toNat = 46 := rfl
  simp only [step, he, hi, h46, hl, ↓reduceIte, Bool.false_eq_true]

theorem run_binary : ∀ (i tc td : ℕ) (fs : List ℕ),
    runS ⟨false, tc, td, fs, true, 0, 0, 0⟩ (Term.binary i) =
      ⟨false, tc, td, fs, true, i, (Term.binary i).length, if i = 0 then 0 else 1⟩ ∧
      runP ⟨false, tc, td, fs, true, 0, 0, 0⟩ (Term.binary i) =
        List.replicate (Term.binary i).length (some [])
  | i, tc, td, fs => by
    rw [Abstract.binary_eq]
    by_cases h2 : i < 2
    · simp only [h2, ↓reduceIte]
      rw [runS_cons, runS_nil, runP_cons, runP_nil, step_digit _ h2 rfl rfl (by simp)]
      refine ⟨?_, rfl⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
    · simp only [h2, ↓reduceIte]
      rw [runS_append, runP_append]
      obtain ⟨ih1, ih2⟩ := run_binary (i / 2) tc td fs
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

theorem render_replicate (c : Bytes) (n : ℕ) : render c (List.replicate n (some [])) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- **The machine reads a variable.** -/
theorem run_var (i : ℕ) (c : Bytes) {tc : ℕ} (htc : 0 < tc) (td : ℕ) (fs : List ℕ) :
    runS (N tc td fs) (Term.var i).encode = N (tc - 1) td fs ∧
      render c (runP (N tc td fs) (Term.var i).encode) = (varPiece i td).getD c := by
  have e : (Term.var i).encode = 48 :: (Term.binary i ++ [46]) := rfl
  have h1 : step (N tc td fs) 48 = (⟨false, tc - 1, td, fs, true, 0, 0, 0⟩, some []) := by
    simp [step, htc]
  obtain ⟨hb1, hb2⟩ := run_binary i (tc - 1) td fs
  have hlen : (Term.binary i).length ≠ 0 := by
    have := List.length_pos_of_ne_nil (Abstract.binary_ne_nil i); omega
  rw [e, runS_cons, h1, runS_append, hb1, runP_cons, h1, runP_append, hb1, hb2, runS_cons,
    runS_nil, runP_cons, runP_nil, step_dot _ rfl rfl hlen]
  exact ⟨rfl, by simp [render_append, render_replicate]⟩

theorem step_term (x : UInt8) {tc : ℕ} (htc : 0 < tc) (td : ℕ) (fs : List ℕ)
    (h48 : x.toNat ≠ 48) (hx : tArity x.toNat < 5) :
    step (N tc td fs) x = (N (tc - 1 + tArity x.toNat) td fs, some [x]) := by
  simp [step, htc, h48, hx]

/-- **The machine reads a term.** -/
theorem run_term (c : Bytes) : ∀ t : Term, Abstract.tNoParam t → ∀ (tc td : ℕ) (fs : List ℕ),
    0 < tc → runS (N tc td fs) t.encode = N (tc - 1) td fs ∧
      render c (runP (N tc td fs) t.encode) = tEncodeAt c td t := by
  intro t ht
  induction t with
  | var i => intro tc td fs htc; exact run_var i c htc td fs
  | param j => exact absurd ht id
  | zero =>
    intro tc td fs htc
    have hs := step_term 49 htc td fs (by decide) (by decide)
    simp only [Term.encode, tEncodeAt]
    rw [show (b!"1" : Bytes) = [49] from rfl, runS_cons, runS_nil, runP_cons, runP_nil, hs]
    exact ⟨rfl, rfl⟩
  | succ a iha | dec a iha | len a iha | d a iha | beta a iha =>
    intro tc td fs htc
    obtain ⟨r1, r2⟩ := iha ht (tc - 1 + 1) td fs (by omega)
    simp only [Term.encode, tEncodeAt]
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, runS_cons]
      rw [step_term _ htc td fs (by decide) (by decide)]
      erw [r1]
      congr 1
    · simp only [List.cons_append, List.nil_append, runP_cons]
      rw [step_term _ htc td fs (by decide) (by decide), render_cons]
      erw [r2]
      rfl
  | add a b iha ihb | mul a b iha ihb | cat a b iha ihb | quot a b iha ihb | inst a b iha ihb =>
    intro tc td fs htc
    obtain ⟨ht1, ht2⟩ := ht
    obtain ⟨r1, r2⟩ := iha ht1 (tc - 1 + 2) td fs (by omega)
    obtain ⟨q1, q2⟩ := ihb ht2 (tc - 1 + 2 - 1) td fs (by omega)
    simp only [Term.encode, tEncodeAt]
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, runS_cons, runS_append]
      rw [step_term _ htc td fs (by decide) (by decide)]
      erw [r1, q1]
      congr 1
    · simp only [List.cons_append, List.nil_append, runP_cons, runP_append]
      rw [step_term _ htc td fs (by decide) (by decide), render_cons, render_append]
      erw [r2, r1, q2]
      rfl
  | good a b c' e iha ihb ihc ihe =>
    intro tc td fs htc
    obtain ⟨ht1, ht2, ht3, ht4⟩ := ht
    obtain ⟨r1, r2⟩ := iha ht1 (tc - 1 + 4) td fs (by omega)
    obtain ⟨q1, q2⟩ := ihb ht2 (tc - 1 + 4 - 1) td fs (by omega)
    obtain ⟨p1, p2⟩ := ihc ht3 (tc - 1 + 4 - 1 - 1) td fs (by omega)
    obtain ⟨o1, o2⟩ := ihe ht4 (tc - 1 + 4 - 1 - 1 - 1) td fs (by omega)
    simp only [Term.encode, tEncodeAt]
    rw [show (b!"c" : Bytes) = [99] from rfl]
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, runS_cons, runS_append]
      rw [step_term _ htc td fs (by decide) (by decide)]
      erw [r1, q1, p1, o1]
      congr 1
    · simp only [List.cons_append, List.nil_append, runP_cons, runP_append]
      rw [step_term _ htc td fs (by decide) (by decide), render_cons, render_append,
        render_append, render_append]
      erw [r2, r1, q2, q1, p2, p1, o2]
      rfl

theorem step_formula (x : UInt8) (td n : ℕ) (S : List ℕ) :
    step (N 0 td (n :: S)) x =
      if x.toNat = 48 ∨ x.toNat = 49 then (N 2 n S, some [x])
      else if x.toNat = 50 then (N 0 td S, some [x])
      else if x.toNat = 51 ∨ x.toNat = 52 ∨ x.toNat = 53 then (N 0 td (n :: n :: S), some [x])
      else if x.toNat = 54 ∨ x.toNat = 55 then (N 0 td ((n + 1) :: S), some [x])
      else ((N 0 td (n :: S)).fail, some []) := by
  simp only [step, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false]

/-- **The machine reads a formula.** -/
theorem run_formula (c : Bytes) : ∀ f : Formula, Abstract.fNoParam f → ∀ (td n : ℕ)
    (S : List ℕ), ∃ td', runS (N 0 td (n :: S)) f.encode = N 0 td' S ∧
      render c (runP (N 0 td (n :: S)) f.encode) = fEncodeAt c n f := by
  intro f hf
  induction f with
  | param j => exact absurd hf id
  | eq a b | lt a b =>
    intro td n S
    obtain ⟨ht1, ht2⟩ := hf
    obtain ⟨r1, r2⟩ := run_term c a ht1 2 n S (by omega)
    obtain ⟨q1, q2⟩ := run_term c b ht2 1 n S (by omega)
    refine ⟨n, ?_, ?_⟩
    · simp only [Formula.encode]
      first
      | rw [show (b!"0" : Bytes) = [48] from rfl]
      | rw [show (b!"1" : Bytes) = [49] from rfl]
      simp only [List.cons_append, List.nil_append, runS_cons, runS_append, step_formula]
      simp only [show ((48 : UInt8).toNat = 48 ∨ (48 : UInt8).toNat = 49) by decide,
        show ((49 : UInt8).toNat = 48 ∨ (49 : UInt8).toNat = 49) by decide, ↓reduceIte]
      rw [r1, q1]
    · simp only [Formula.encode, fEncodeAt]
      first
      | rw [show (b!"0" : Bytes) = [48] from rfl]
      | rw [show (b!"1" : Bytes) = [49] from rfl]
      simp only [List.cons_append, List.nil_append, runP_cons, runP_append, step_formula]
      simp only [show ((48 : UInt8).toNat = 48 ∨ (48 : UInt8).toNat = 49) by decide,
        show ((49 : UInt8).toNat = 48 ∨ (49 : UInt8).toNat = 49) by decide, ↓reduceIte,
        render_cons, render_append]
      rw [r2, r1, q2]
      rfl
  | falsum =>
    intro td n S
    refine ⟨td, ?_, ?_⟩ <;>
    · simp only [Formula.encode, fEncodeAt]
      rw [show (b!"2" : Bytes) = [50] from rfl]
      simp [step_formula]
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro td n S
    obtain ⟨hp, hq⟩ := hf
    obtain ⟨td1, r1, r2⟩ := ihp hp td n (n :: S)
    obtain ⟨td2, q1, q2⟩ := ihq hq td1 n S
    refine ⟨td2, ?_, ?_⟩
    · simp only [Formula.encode]
      first
      | rw [show (b!"3" : Bytes) = [51] from rfl]
      | rw [show (b!"4" : Bytes) = [52] from rfl]
      | rw [show (b!"5" : Bytes) = [53] from rfl]
      simp only [List.cons_append, List.nil_append, runS_cons, runS_append, step_formula]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [r1, q1]
    · simp only [Formula.encode, fEncodeAt]
      first
      | rw [show (b!"3" : Bytes) = [51] from rfl]
      | rw [show (b!"4" : Bytes) = [52] from rfl]
      | rw [show (b!"5" : Bytes) = [53] from rfl]
      simp only [List.cons_append, List.nil_append, runP_cons, runP_append, step_formula]
      simp (config := { decide := true }) only [↓reduceIte, render_cons, render_append]
      rw [r2, r1, q2]
      rfl
  | all p ih | ex p ih =>
    intro td n S
    obtain ⟨td1, r1, r2⟩ := ih hf td (n + 1) S
    refine ⟨td1, ?_, ?_⟩
    · simp only [Formula.encode]
      first
      | rw [show (b!"6" : Bytes) = [54] from rfl]
      | rw [show (b!"7" : Bytes) = [55] from rfl]
      simp only [List.cons_append, List.nil_append, runS_cons, step_formula]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [r1]
    · simp only [Formula.encode, fEncodeAt]
      first
      | rw [show (b!"6" : Bytes) = [54] from rfl]
      | rw [show (b!"7" : Bytes) = [55] from rfl]
      simp only [List.cons_append, List.nil_append, runP_cons, step_formula]
      simp (config := { decide := true }) only [↓reduceIte, render_cons]
      rw [r2]
      rfl

end Machine

end CDEBot.Arith
