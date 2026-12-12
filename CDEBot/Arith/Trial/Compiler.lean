import CDEBot.Arith.Trial.HandWritten

/-!
# M17a trial, approach A: a small first-order language with a generic compiler to graphs

The second candidate of decision 2. Programs are terms of a small first-order language `Fn k`
(`k` inputs): arithmetic, Foundation's division, remainder, truncated subtraction, `exp` and
`log`, a zero test, calls of closed programs of arity one to three, and primitive recursion on the
first input. M18 added Foundation's pairing and its projections, and the concatenation and length
of word codes of `Trial/HandWritten.lean`. One generic construction gives, in every model `V` of
`IΣ₁`,

* the value `Fn.eval e : (Fin k → V) → V`, and
* the Σ₁ graph `Fn.graph e` with `𝚺ᴬ₁.DefinedFunction (Fn.eval e) (Fn.graph e)`,

so a function written as a program needs no hand-written formula and no definability proof.

The benchmark functions of `Trial/HandWritten.lean` are written as programs and identified with
the hand-written ones, so that the internal round trip and the agreement in ℕ carry over.
-/

namespace CDEBot.Arith.TrialA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Programs with `k` inputs. -/
inductive Fn : ℕ → Type
  | zero {k : ℕ} : Fn k
  | one {k : ℕ} : Fn k
  | var {k : ℕ} (i : Fin k) : Fn k
  | add {k : ℕ} (f g : Fn k) : Fn k
  | mul {k : ℕ} (f g : Fn k) : Fn k
  | sub {k : ℕ} (f g : Fn k) : Fn k
  | div {k : ℕ} (f g : Fn k) : Fn k
  | mod {k : ℕ} (f g : Fn k) : Fn k
  /-- `2^f` (Foundation's `exp`). -/
  | pow2 {k : ℕ} (f : Fn k) : Fn k
  /-- The binary logarithm (Foundation's `log`). -/
  | log2 {k : ℕ} (f : Fn k) : Fn k
  /-- `f` if the value of `c` is not zero, else `g`. -/
  | ite {k : ℕ} (c f g : Fn k) : Fn k
  /-- A call of a closed program of arity one. -/
  | call₁ {k : ℕ} (p : Fn 1) (a : Fn k) : Fn k
  /-- A call of a closed program of arity two. -/
  | call₂ {k : ℕ} (p : Fn 2) (a b : Fn k) : Fn k
  /-- A call of a closed program of arity three. -/
  | call₃ {k : ℕ} (p : Fn 3) (a b c : Fn k) : Fn k
  /-- Primitive recursion on the first input: `z` at `0`, and `s (prev, i, inputs)` at `i + 1`. -/
  | prec {k : ℕ} (z : Fn k) (s : Fn (k + 2)) : Fn (k + 1)
  /-- Foundation's pairing `⟪f, g⟫` (M18). -/
  | pr {k : ℕ} (f g : Fn k) : Fn k
  /-- The first projection `π₁` of Foundation's pairing (M18). -/
  | fst {k : ℕ} (f : Fn k) : Fn k
  /-- The second projection `π₂` of Foundation's pairing (M18). -/
  | snd {k : ℕ} (f : Fn k) : Fn k
  /-- Concatenation of word codes, `TrialC.wcat` (M18). -/
  | cat {k : ℕ} (f g : Fn k) : Fn k
  /-- The length of a word code, `TrialC.wlen` (M18). -/
  | len {k : ℕ} (f : Fn k) : Fn k

namespace Fn

/-- The Σ₁ graph of a program: slot `0` is the value, slot `i + 1` the input `i`. -/
def graph : {k : ℕ} → Fn k → 𝚺ᴬ₁.Semisentence (k + 1)
  | _, zero => .mkSigma “y. y = 0”
  | _, one => .mkSigma “y. y = 1”
  | _, var i => .mkSigma “y. y = !!(#i.succ)”
  | _, add f g => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ ∃ b, !g.graph b ⋯ ∧ y = a + b”
  | _, mul f g => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ ∃ b, !g.graph b ⋯ ∧ y = a * b”
  | _, sub f g => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ ∃ b, !g.graph b ⋯ ∧ !subDef y a b”
  | _, div f g => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ ∃ b, !g.graph b ⋯ ∧ !divDef y a b”
  | _, mod f g => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ ∃ b, !g.graph b ⋯ ∧ !remDef y a b”
  | _, pow2 f => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ !expDef y a”
  | _, log2 f => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ !logDef y a”
  | _, ite c f g => .mkSigma
      “y. ∃ a, !c.graph a ⋯ ∧ ((a = 0 ∧ !g.graph y ⋯) ∨ (0 < a ∧ !f.graph y ⋯))”
  | _, call₁ p a => .mkSigma “y. ∃ x, !a.graph x ⋯ ∧ !p.graph y x”
  | _, call₂ p a b => .mkSigma “y. ∃ x, !a.graph x ⋯ ∧ ∃ x', !b.graph x' ⋯ ∧ !p.graph y x x'”
  | _, call₃ p a b c => .mkSigma
      “y. ∃ x, !a.graph x ⋯ ∧ ∃ x', !b.graph x' ⋯ ∧ ∃ x'', !c.graph x'' ⋯ ∧ !p.graph y x x' x''”
  | _, prec z s => (PR.Blueprint.mk z.graph s.graph).resultDef
  | _, pr f g => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ ∃ b, !g.graph b ⋯ ∧ !pairDef y a b”
  | _, fst f => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ !pi₁Def y a”
  | _, snd f => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ !pi₂Def y a”
  | _, cat f g => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ ∃ b, !g.graph b ⋯ ∧ !TrialC.wcatDef y a b”
  | _, len f => .mkSigma “y. ∃ a, !f.graph a ⋯ ∧ !TrialC.wlenDef y a”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The value of a program in `V`, together with the definability of its graph. -/
noncomputable def interp : {k : ℕ} → (e : Fn k) →
    {f : (Fin k → V) → V // 𝚺ᴬ₁.DefinedFunction f e.graph}
  | _, zero => ⟨fun _ ↦ 0, .mk fun v ↦ by simp [graph]⟩
  | _, one => ⟨fun _ ↦ 1, .mk fun v ↦ by simp [graph]⟩
  | _, var i => ⟨fun v ↦ v i, .mk fun v ↦ by simp [graph]⟩
  | _, add f g => ⟨fun v ↦ (f.interp).1 v + (g.interp).1 v, .mk fun v ↦ by
      simp [graph, (f.interp).2.iff, (g.interp).2.iff]⟩
  | _, mul f g => ⟨fun v ↦ (f.interp).1 v * (g.interp).1 v, .mk fun v ↦ by
      simp [graph, (f.interp).2.iff, (g.interp).2.iff]⟩
  | _, sub f g => ⟨fun v ↦ (f.interp).1 v - (g.interp).1 v, .mk fun v ↦ by
      simp [graph, (f.interp).2.iff, (g.interp).2.iff]⟩
  | _, div f g => ⟨fun v ↦ (f.interp).1 v / (g.interp).1 v, .mk fun v ↦ by
      simp [graph, (f.interp).2.iff, (g.interp).2.iff]⟩
  | _, mod f g => ⟨fun v ↦ (f.interp).1 v % (g.interp).1 v, .mk fun v ↦ by
      simp [graph, (f.interp).2.iff, (g.interp).2.iff]⟩
  | _, pow2 f => ⟨fun v ↦ Exp.exp ((f.interp).1 v), .mk fun v ↦ by
      simp [graph, (f.interp).2.iff]⟩
  | _, log2 f => ⟨fun v ↦ Arithmetic.log ((f.interp).1 v), .mk fun v ↦ by
      simp [graph, (f.interp).2.iff]⟩
  | _, ite c f g =>
    ⟨fun v ↦ if (c.interp).1 v = 0 then (g.interp).1 v else (f.interp).1 v, .mk fun v ↦ by
      by_cases h : (c.interp).1 (v ·.succ) = 0
      · simp [graph, (c.interp).2.iff, (f.interp).2.iff, (g.interp).2.iff, h]
      · simp [graph, (c.interp).2.iff, (f.interp).2.iff, (g.interp).2.iff, h,
          pos_iff_ne_zero.mpr h]⟩
  | _, call₁ p a => ⟨fun v ↦ (p.interp).1 ![(a.interp).1 v], .mk fun v ↦ by
      simp [graph, (p.interp).2.iff, (a.interp).2.iff, Matrix.constant_eq_singleton]⟩
  | _, call₂ p a b => ⟨fun v ↦ (p.interp).1 ![(a.interp).1 v, (b.interp).1 v], .mk fun v ↦ by
      simp [graph, (p.interp).2.iff, (a.interp).2.iff, (b.interp).2.iff]⟩
  | _, call₃ p a b c =>
    ⟨fun v ↦ (p.interp).1 ![(a.interp).1 v, (b.interp).1 v, (c.interp).1 v], .mk fun v ↦ by
      simp [graph, (p.interp).2.iff, (a.interp).2.iff, (b.interp).2.iff, (c.interp).2.iff]⟩
  | _, prec z s =>
    let c : PR.Construction V (PR.Blueprint.mk z.graph s.graph) :=
      { zero := (z.interp).1
        succ := fun v i p ↦ (s.interp).1 (p :> i :> v)
        zero_defined := (z.interp).2
        succ_defined := .mk fun v ↦ by
          rw [(s.interp).2.iff]
          have e : (fun i ↦ v i.succ) = (v 1 :> v 2 :> fun i ↦ v i.succ.succ.succ) := by
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i => rfl
          rw [e]
          exact Iff.rfl }
    ⟨fun v ↦ c.result (v ·.succ) (v 0), c.result_defined⟩
  | _, pr f g => ⟨fun v ↦ Arithmetic.pair ((f.interp).1 v) ((g.interp).1 v), .mk fun v ↦ by
      simp [graph, (f.interp).2.iff, (g.interp).2.iff]⟩
  | _, fst f => ⟨fun v ↦ π₁ ((f.interp).1 v), .mk fun v ↦ by
      simp [graph, (f.interp).2.iff]⟩
  | _, snd f => ⟨fun v ↦ π₂ ((f.interp).1 v), .mk fun v ↦ by
      simp [graph, (f.interp).2.iff]⟩
  | _, cat f g => ⟨fun v ↦ TrialC.wcat ((f.interp).1 v) ((g.interp).1 v), .mk fun v ↦ by
      simp [graph, (f.interp).2.iff, (g.interp).2.iff]⟩
  | _, len f => ⟨fun v ↦ TrialC.wlen ((f.interp).1 v), .mk fun v ↦ by
      simp [graph, (f.interp).2.iff]⟩

/-- The value of a program in `V`. -/
noncomputable def eval {k : ℕ} (e : Fn k) (v : Fin k → V) : V := (e.interp).1 v

set_option linter.unusedSectionVars false in
/-- **The generic compiler theorem**: the graph of every program defines its value. -/
theorem eval_defined {k : ℕ} (e : Fn k) :
    𝚺ᴬ₁.DefinedFunction (e.eval : (Fin k → V) → V) e.graph :=
  (e.interp).2

/-! ### Equations -/

variable {k : ℕ}

@[simp] lemma eval_zero (v : Fin k → V) : (zero : Fn k).eval v = 0 := rfl
@[simp] lemma eval_one (v : Fin k → V) : (one : Fn k).eval v = 1 := rfl
@[simp] lemma eval_var (i : Fin k) (v : Fin k → V) : (var i).eval v = v i := rfl
@[simp] lemma eval_add (f g : Fn k) (v : Fin k → V) : (add f g).eval v = f.eval v + g.eval v := rfl
@[simp] lemma eval_mul (f g : Fn k) (v : Fin k → V) : (mul f g).eval v = f.eval v * g.eval v := rfl
@[simp] lemma eval_sub (f g : Fn k) (v : Fin k → V) : (sub f g).eval v = f.eval v - g.eval v := rfl
@[simp] lemma eval_div (f g : Fn k) (v : Fin k → V) : (div f g).eval v = f.eval v / g.eval v := rfl
@[simp] lemma eval_mod (f g : Fn k) (v : Fin k → V) : (mod f g).eval v = f.eval v % g.eval v := rfl
@[simp] lemma eval_pow2 (f : Fn k) (v : Fin k → V) : (pow2 f).eval v = Exp.exp (f.eval v) := rfl
@[simp] lemma eval_log2 (f : Fn k) (v : Fin k → V) :
    (log2 f).eval v = Arithmetic.log (f.eval v) := rfl
@[simp] lemma eval_ite (c f g : Fn k) (v : Fin k → V) :
    (ite c f g).eval v = if c.eval v = 0 then g.eval v else f.eval v := rfl
@[simp] lemma eval_call₁ (p : Fn 1) (a : Fn k) (v : Fin k → V) :
    (call₁ p a).eval v = p.eval ![a.eval v] := rfl
@[simp] lemma eval_call₂ (p : Fn 2) (a b : Fn k) (v : Fin k → V) :
    (call₂ p a b).eval v = p.eval ![a.eval v, b.eval v] := rfl

@[simp] lemma eval_call₃ (p : Fn 3) (a b c : Fn k) (v : Fin k → V) :
    (call₃ p a b c).eval v = p.eval ![a.eval v, b.eval v, c.eval v] := rfl
@[simp] lemma eval_pr (f g : Fn k) (v : Fin k → V) :
    (pr f g).eval v = Arithmetic.pair (f.eval v) (g.eval v) := rfl
@[simp] lemma eval_fst (f : Fn k) (v : Fin k → V) : (fst f).eval v = π₁ (f.eval v) := rfl
@[simp] lemma eval_snd (f : Fn k) (v : Fin k → V) : (snd f).eval v = π₂ (f.eval v) := rfl
@[simp] lemma eval_cat (f g : Fn k) (v : Fin k → V) :
    (cat f g).eval v = TrialC.wcat (f.eval v) (g.eval v) := rfl
@[simp] lemma eval_len (f : Fn k) (v : Fin k → V) : (len f).eval v = TrialC.wlen (f.eval v) := rfl

@[simp] lemma eval_prec_zero (z : Fn k) (s : Fn (k + 2)) (v : Fin k → V) :
    (prec z s).eval (0 :> v) = z.eval v := by
  simp [eval, interp]

@[simp] lemma eval_prec_succ (z : Fn k) (s : Fn (k + 2)) (v : Fin k → V) (u : V) :
    (prec z s).eval ((u + 1) :> v) = s.eval ((prec z s).eval (u :> v) :> u :> v) := by
  simp [eval, interp]

/-- The numeral `n`. -/
def num : ℕ → Fn k
  | 0 => zero
  | n + 1 => add (num n) one

@[simp] lemma eval_num (n : ℕ) (v : Fin k → V) : (num n).eval v = (n : V) := by
  induction n with
  | zero => simp [num]
  | succ n ih => simp [num, ih]

end Fn

/-! ## The benchmark as programs -/

open Fn TrialC

/-- `10^i`. -/
def pow10P : Fn 1 := prec one (mul (num 10) (var 0))

/-- `256^i`. -/
def pow256P : Fn 1 := pow2 (mul (num 8) (var 0))

/-- `decPre n i`, inputs `(i, n)`. -/
def decPreP : Fn 2 :=
  prec one (add (var 0)
    (mul (add (num 303) (mod (div (var 2) (call₁ pow10P (var 1))) (num 10)))
      (call₁ pow256P (var 1))))

/-- `rdig x j`, inputs `(x, j)`. -/
def rdigP : Fn 2 := mod (div (var 0) (call₁ pow256P (var 1))) (num 256)

/-- `digSum x i`, inputs `(i, x)`. -/
def digSumP : Fn 2 :=
  prec zero (add (var 0) (mul (sub (call₂ rdigP (var 2) (var 1)) (num 48)) (call₁ pow10P (var 1))))

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The graphs come with the compiler: no formula is written by hand. -/
example : 𝚺ᴬ₁.DefinedFunction (decPreP.eval : (Fin 2 → V) → V) decPreP.graph := eval_defined _

/-! ### Named functions from programs

A program of arity one or two gives a named function of `V` with its definability instance. -/

@[simp] lemma Fn.graph_iff {k : ℕ} (p : Fn k) (v : Fin (k + 1) → V) :
    p.graph.val.Evalb v ↔ v 0 = p.eval (v ·.succ) := (eval_defined p).iff

lemma Fn.defined₁ (p : Fn 1) {f : V → V} (h : ∀ x, p.eval ![x] = f x) :
    𝚺ᴬ₁-Function₁ f via p.graph := .mk fun v ↦ by
  simp [← h, Matrix.constant_eq_singleton]

/-- A program with inputs `(y, x)` as the function `f x y` (recursion index second). -/
lemma Fn.defined₂' (p : Fn 2) {f : V → V → V} (h : ∀ x y, p.eval ![y, x] = f x y) :
    𝚺ᴬ₁-Function₂ f via (p.graph.rew (Rew.subst ![#0, #2, #1])) := .mk fun v ↦ by
  simp [← h]

/-- `10^i` from its program. -/
noncomputable def pow10A (i : V) : V := pow10P.eval ![i]

instance pow10A_defined : 𝚺ᴬ₁-Function₁ (pow10A : V → V) via pow10P.graph :=
  pow10P.defined₁ fun _ ↦ rfl

instance pow10A_definable : 𝚺ᴬ₁-Function₁ (pow10A : V → V) := pow10A_defined.to_definable

/-- `256^i` from its program. -/
noncomputable def pow256A (i : V) : V := pow256P.eval ![i]

/-- `decPre n i` from its program. -/
noncomputable def decPreA (n i : V) : V := decPreP.eval ![i, n]

instance decPreA_defined :
    𝚺ᴬ₁-Function₂ (decPreA : V → V → V) via (decPreP.graph.rew (Rew.subst ![#0, #2, #1])) :=
  decPreP.defined₂' fun _ _ ↦ rfl

instance decPreA_definable : 𝚺ᴬ₁-Function₂ (decPreA : V → V → V) := decPreA_defined.to_definable

/-- `rdig x j` from its program. -/
noncomputable def rdigA (x j : V) : V := rdigP.eval ![x, j]

/-- `digSum x i` from its program. -/
noncomputable def digSumA (x i : V) : V := digSumP.eval ![i, x]

instance digSumA_defined :
    𝚺ᴬ₁-Function₂ (digSumA : V → V → V) via (digSumP.graph.rew (Rew.subst ![#0, #2, #1])) :=
  digSumP.defined₂' fun _ _ ↦ rfl

instance digSumA_definable : 𝚺ᴬ₁-Function₂ (digSumA : V → V → V) := digSumA_defined.to_definable

/-! ### The programs compute the hand-written functions -/

lemma pow10A_eq (i : V) : pow10A i = pow10 i := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [pow10A, pow10P]
  case succ i ih =>
    have : pow10A (i + 1) = 10 * pow10A i := by
      simp [pow10A, pow10P]
    rw [this, ih, pow10_succ]

lemma pow256A_eq (i : V) : pow256A i = pow256 i := by
  simp [pow256A, pow256P, pow256]

lemma rdigA_eq (x j : V) : rdigA x j = rdig x j := by
  simp [rdigA, rdigP, rdig, ← pow256A_eq, pow256A]

lemma decPreA_eq (n i : V) : decPreA n i = decPre n i := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [decPreA, decPreP]
  case succ i ih =>
    have : decPreA n (i + 1) =
        decPreA n i + (303 + (n / pow10A i) % 10) * pow256A i := by
      simp [decPreA, decPreP, pow10A, pow256A]
    rw [this, ih, pow10A_eq, pow256A_eq, decPre_succ]

lemma digSumA_eq (x i : V) : digSumA x i = digSum x i := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [digSumA, digSumP]
  case succ i ih =>
    have : digSumA x (i + 1) = digSumA x i + (rdigA x i - 48) * pow10A i := by
      simp [digSumA, digSumP, rdigA, pow10A]
    rw [this, ih, rdigA_eq, pow10A_eq, digSum_succ]

/-- The internal reasoning of approach C transfers to the programs: reading back the digits of a
printed prefix. -/
theorem digSumA_decPreA (n D i : V) (hi : i ≤ D) : digSumA (decPreA n D) i = n % pow10A i := by
  rw [digSumA_eq, decPreA_eq, pow10A_eq, digSum_decPre n D i hi]

end CDEBot.Arith.TrialA
