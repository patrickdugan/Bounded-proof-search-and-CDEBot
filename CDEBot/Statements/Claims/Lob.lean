import CDEBot.Statements.Claims.Support
import Foundation.FirstOrder.Syntax

/-!
# The setting for abstract bounded Löb

The abstract certificate calculus uses Foundation's formula syntax and a parameter for
provability. The following definitions express its proof and budget statements.

* `toSemiterm`, `toSemiformula`: the ordinary surface syntax (`=`, `⊥`, `→`, `∀` over `0`, `S`,
  `+`, `·`) as Foundation's `Semiformula ℒₒᵣ Empty n`, with `S t` read as `t + 1`;
* `LobData`: a provability predicate on Foundation sentences together with the formulas of an
  installation (verifier, registry, closed return formula, and contextual return formula);
* `LobData.Thm d F`: the theory proves the surface sentence `F`, through the graph translation
  `F°` (the translation `θ ↦ θ†` of Appendix A) and the logical lowering;
* the surface forms of the displays: bounded provability (1) at the bound `⌊k/D⌋`, the closed box
  `□*_{⌊k/D⌋} F(k)` (`boxDiv`, and `boxHalf` at `D = 2`), tails `∀k (K < k → F(k))` (`tailForm`),
  and the half-budget premise (4) for a joint target (`HalfBudgetPremise`).

The interface laws that make Lemma 3.1 provable are the structure `CertLaws` of
`Claims/Calculus.lean`.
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

/-- An installation's provability predicate on Foundation sentences, verifier formula `vf`, ground
registry `gs`, and return formulas: `ret` for the closed installation `S_*` and `retLoc` for the
contextual one. Provability in PA is `paProv` of `Claims/Phase5.lean`. -/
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

end LobData

/-! ## Surface forms of the displays -/

/-- The closed box `□*_{⌊k/D⌋} F(k) = ∃z (len z < S⌊k/D⌋ ∧ V(z, inst(⌜F⌝, k)))` with `k` the free
slot `0`: bounded provability (1) at the bound `β(k) = ⌊k/D⌋`. Its instance at `k̄` is the end
`boxend vf F k (quot(k̄, D̄))` of a bounded quotation. -/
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

/-- **The half-budget premise (4)** for the joint target at the frames `x k`: a formula `P(k)`
whose closed instances are the joint targets `J_a(x_k)`, and a cutoff `K₀` with
`⊢ ∀k > K₀ (□*_{⌊k/2⌋} P(k) → P(k))`. -/
def HalfBudgetPremise (d : LobData) (R : Formula) (x : ℕ → Frame) (a : Bytes) : Prop :=
  ∃ P K₀, Uniform P (fun k => queryJ R (x k) (Installed.aid a)) ∧
    d.Thm (tailForm K₀ (.imp (boxHalf d.vf P) P))

end CDEBot.Claims
