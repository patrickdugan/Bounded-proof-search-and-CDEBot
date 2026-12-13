import CDEBot.Statements.Claims.Phase2
import CDEBot.Statements.Claims.Phase3
import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Statements for a concrete PA installation

`paThm` expresses provability of a surface sentence in Foundation's PA. `GraphProvider`
specifies the ground-symbol registry used in Appendix A, including totality, single-valuedness
and correctness at numeral inputs.
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Provability in PA of surface sentences -/

/-- Provability in Peano arithmetic, on Foundation sentences. -/
def paProv (σ : Sentence ℒₒᵣ) : Prop := 𝗣𝗔 ⊢ σ

/-- PA proves the ordinary surface sentence `F`: its logical lowering is a Foundation sentence that
PA proves. For `F = tr gs G` this is `LobData.Thm` at provability `paProv`. -/
def paThm (F : Formula) : Prop := ∃ σ, toSemiformula 0 F.lower = some σ ∧ paProv σ

/-- `∀x₁ … ∀xₖ F`. -/
def foralln : ℕ → Formula → Formula
  | 0, f => f
  | n + 1, f => foralln n (.all f)

/-! ## The graph provider -/

/-- The number of inputs of registry entry `n` (its slots, less the value). -/
def graphInputs (n : ℕ) : ℕ := graphArity.getD n 0 - 1

/-- `∀x⃗ ∃y (G(x⃗, y) ∧ ∀y' (G(x⃗, y') → y' = y))` for a graph `G` with `k` inputs in slots
`0, …, k - 1` and its value in slot `k`. Under the `k + 1` binders the input `xᵢ` is the variable
`k - i` and `y` the variable `0`; under the `k + 2` binders `xᵢ` is `k + 1 - i`, `y'` is `0` and
`y` is `1`. -/
def totalForm (G : Formula) (k : ℕ) : Formula :=
  foralln k (.ex (.and (G.many ((List.range k).map (fun i => .var (k - i)) ++ [.var 0]))
    (.all (.imp (G.many ((List.range k).map (fun i => .var (k + 1 - i)) ++ [.var 0]))
      (.eq (.var 0) (.var 1))))))

/-- **A graph provider**: the registry `gs` consists of eight ordinary formulas without
template arguments, correct in ℕ (`GroundSpec`). PA proves each of them total and single-valued in
its inputs, and proves each of its true closed instances (Σ₁-completeness gives this for Σ₁
graphs). The last law ensures that the numerical values of a PA-provably total graph agree
across models of PA. -/
structure GraphProvider (gs : List Formula) : Prop where
  spec : GroundSpec gs
  noParam : ∀ n < 8, (graphAt gs n).noParam = true
  ordinary : ∀ n < 8, ∃ σ, toSemiformula (graphArity.getD n 0) (graphAt gs n).lower = some σ
  total : ∀ n < 8, paThm (totalForm (graphAt gs n) (graphInputs n))
  numerals : ∀ n < 8, ∀ ns : List ℕ, ns.length = graphArity.getD n 0 →
    (graphAt gs n).Holds (env ns) → paThm ((graphAt gs n).many (ns.map Term.num))

end CDEBot.Claims
