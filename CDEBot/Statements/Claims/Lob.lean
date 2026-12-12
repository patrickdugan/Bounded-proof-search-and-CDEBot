import CDEBot.Statements.Claims.Support
import Foundation.FirstOrder.Syntax

/-!
# The setting of the Phase 3 statements (M6)

Phase 3 proves bounded Löb over an abstract certificate calculus with provability as a parameter
(decision D5: Foundation's formula syntax, never its provability). This file fixes the setting in
which the Phase 3 statements are written:

* `toSemiterm`, `toSemiformula`: the ordinary surface syntax (`=`, `⊥`, `→`, `∀` over `0`, `S`,
  `+`, `·`) as Foundation's `Semiformula ℒₒᵣ Empty n`, with `S t` read as `t + 1`;
* `LobData`: a provability predicate on Foundation sentences together with the formulas of an
  installation (verifier, registry, the two installed return formulas);
* `LobData.Thm d F`: the theory proves the surface sentence `F`, through the graph translation and
  the logical lowering (`F°` of Appendix B);
* the surface forms of the displays: the closed boxes `□*_{⌊k/D⌋} F(k)` (`boxDiv`, and
  `boxHalf` at `D = 2`), tails `∀k (K < k → F(k))` (`tailForm`), and the premise (8) of Lemma 16
  (`Premise8`).

The interface laws that make Lemma 17 provable are the structure `CertLaws` of
`Claims/Calculus.lean` (M13).
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter
open FFL.FirstOrder

/-! ## Ordinary surface syntax as Foundation syntax -/

/-- An ordinary surface term with free slots below `n` as a Foundation term. -/
def toSemiterm (n : ℕ) : Term → Option (Semiterm ℒₒᵣ Empty n)
  | .var i => if h : i < n then some (.bvar ⟨i, h⟩) else none
  | .zero => some (.func Language.ORing.Func.zero ![])
  | .succ a => do
    let a ← toSemiterm n a
    pure (.func Language.ORing.Func.add ![a, .func Language.ORing.Func.one ![]])
  | .add a b => do
    let a ← toSemiterm n a
    let b ← toSemiterm n b
    pure (.func Language.ORing.Func.add ![a, b])
  | .mul a b => do
    let a ← toSemiterm n a
    let b ← toSemiterm n b
    pure (.func Language.ORing.Func.mul ![a, b])
  | _ => none

/-- An ordinary surface formula with free slots below `n` as a Foundation formula; anything
outside the ordinary signature gives `none`. -/
def toSemiformula : (n : ℕ) → Formula → Option (Semisentence ℒₒᵣ n)
  | n, .eq a b => do
    let a ← toSemiterm n a
    let b ← toSemiterm n b
    pure (.rel Language.ORing.Rel.eq ![a, b])
  | _, .falsum => some .falsum
  | n, .imp p q => do
    let p ← toSemiformula n p
    let q ← toSemiformula n q
    pure (.or (Semiformula.neg p) q)
  | n, .all p => do
    let p ← toSemiformula (n + 1) p
    pure (.all p)
  | _, _ => none

/-! ## The data of a bounded-Löb installation -/

/-- A theory's provability on Foundation sentences (instantiated by PA in Phase 5) together with
the formulas of an installation: the verifier `V`, the ground registry, and the installed return
formulas `R_{S_*}` and `R_loc`. -/
structure LobData where
  prov : Sentence ℒₒᵣ → Prop
  vf : Formula
  gs : List Formula
  ret : Formula
  retLoc : Formula

namespace LobData

/-- The theory proves the surface sentence `F`: it proves the Foundation sentence of the lowered
graph translation `F°`. -/
def Thm (d : LobData) (F : Formula) : Prop :=
  ∃ σ, toSemiformula 0 (Formula.lower (tr d.gs F)) = some σ ∧ d.prov σ

/-- The closed installation `S_*` of the data. -/
def closedI (d : LobData) : Installation := .closed d.vf d.gs d.ret

/-- The contextual installation `D_loc` of the data. -/
def contextualI (d : LobData) : Installation := .contextual d.vf d.gs d.retLoc

end LobData

/-! ## Surface forms of the displays -/

/-- The closed box `□*_{⌊k/D⌋} F(k) = ∃z (len z < S⌊k/D⌋ ∧ V(z, inst(⌜F⌝, k)))` with `k` the free
slot `0`: the bounded-quotation end `B^V_{t,F}` of Appendix B at `t(k) = ⌊k/D⌋`, whose instance at
`k̄` is `boxend vf F k (quot(k̄, D̄))`. -/
def boxDiv (vf F : Formula) (D : ℕ) : Formula :=
  .ex (.and (.lt (.len (.var 0)) (.succ (.quot (.var 1) (Term.num D))))
    (vf.many [.var 0, .inst (Term.num (wordnum F.encode)) (.var 1)]))

/-- The closed box at half budget, `□*_{⌊k/2⌋} F(k)`. -/
def boxHalf (vf F : Formula) : Formula := boxDiv vf F 2

/-- The tail `∀k (K < k → F(k))`. -/
def tailForm (K : ℕ) (F : Formula) : Formula := .all (.imp (.lt (Term.num K) (.var 0)) F)

/-- `F` has the closed instances `G k` at every budget: `F(k̄) = G(k)` literally. -/
def Uniform (F : Formula) (G : ℕ → Formula) : Prop :=
  F.scope ≤ 1 ∧ ∀ k, F.instantiate (Term.num k) = G k

/-- **The premise (8)** for the joint goal at the frames `x k`: a formula `P(k)` whose closed
instances are the joint queries `J_a(x_k)`, and a cutoff `K₀` with
`⊢ ∀k > K₀ (□*_{⌊k/2⌋} P(k) → P(k))`. -/
def Premise8 (d : LobData) (R : Formula) (x : ℕ → Frame) (a : Bytes) : Prop :=
  ∃ P K₀, Uniform P (fun k => queryJ R (x k) (Installed.aid a)) ∧
    d.Thm (tailForm K₀ (.imp (boxHalf d.vf P) P))

/-- `J_i(k, z) = R_loc(U(k), z, a_i) ∧ R_loc(z, U(k), a_i)` and
`F_i(k) = ∀z (g_i(k, z) = 1 → J_i(k, z))` of Section 9.2, as a formula in the budget slot whose
instances are the stated sentences. -/
def ContextualGoal (d : LobData) (m : List Bytes) (i : ℕ) (F : Formula) : Prop :=
  F.scope ≤ 1 ∧ ∀ k, F.instantiate (Term.num k) =
    .all (.imp (.eq (.good (Term.num (Installed.menucode m)) (Term.num i) (Term.num k) (.var 0))
        (Term.num 1))
      (.and (d.retLoc.many [name (ladder k m), .var 0, Term.num (Installed.aid (act m i))])
        (d.retLoc.many [.var 0, name (ladder k m), Term.num (Installed.aid (act m i))])))

/-- **The contextual premise** of Theorem 27: `⊢ ∀k ≥ 8 (□*_{⌊k/2⌋} F_i(k) → F_i(k))`, which the
manuscript derives from Lemma 25 and the first-accepting-rank construction. -/
def ContextualPremise (d : LobData) (m : List Bytes) (i : ℕ) : Prop :=
  ∃ F, ContextualGoal d m i F ∧ d.Thm (tailForm 7 (.imp (boxHalf d.vf F) F))

end CDEBot.Claims
