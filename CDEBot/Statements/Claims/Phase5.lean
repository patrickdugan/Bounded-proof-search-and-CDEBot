import CDEBot.Statements.Claims.Main
import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# The statements of Phase 5 (M17a)

Phase 3 proved bounded Löb over an abstract installation (`LobData`) whose provability is a
parameter (decision D5). Phase 5 installs it concretely: provability is Foundation's `𝗣𝗔 ⊢`, and
the formulas are arithmetic graphs built by the toolkit of Phase 4 (decision 2: programs of a
generic first-order language compiled to Σ₁ graphs). This file states what Phase 5 proves. It is
the one statement file allowed to import Foundation's arithmetic theories (`Schemata`, where `𝗣𝗔`
is defined): it names the theory and nothing of Foundation's proof machinery beyond `⊢`.

* **The graph provider** (M17b): eight ordinary graph formulas that are correct in ℕ
  (`GroundSpec`), that PA proves total and single-valued, and whose true closed instances PA
  proves (`GraphProvider`). Phase 5 implements
  it with compiled graphs; the optional Phase 6 would implement it with the manuscript's
  compiler-generated graphs.
* **The definitional extension** (M17b, Appendix B): PA proves `∃!v D_S(v)` for every ground
  term (`ValueGraphUnique`) and the translation identity (15),
  `PA ⊢ (F[S/x])° ↔ F°[n̄/x]` (`Translation15`), for every provider.
* **The concrete installation** (M20–M22c): for every installed menu there is an installation
  over PA satisfying the certificate-calculus interface, the standard-model readings of (14) and
  (16) for both principal installations, Lemma 16 and Lemma 25 (`ConcreteInstallation`,
  `ConcreteExists`).
* **Theorem 2 over PA** (M23): the conclusions of the G2 theorem for that installation
  (`Theorem2PA`), which follows from `ConcreteExists` and `Theorem2`.

Not stated here (decision 9, revised at M17a): the PA-internal intermediate statements of M22a
(the range identity (4) with the budget free) and M22d, and the statements of M24 (Appendix C)
and M25 (Corollary 28). Each is frozen when its milestone starts.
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

/-- **A graph provider** (M17b): the registry `gs` consists of eight ordinary formulas without
template arguments, correct in ℕ (`GroundSpec`). PA proves each of them total and single-valued in
its inputs, and proves each of its true closed instances (Σ₁-completeness gives this for Σ₁
graphs). Without the last law (15) can fail: a graph that PA proves total can take another value
at numerals in some model of PA. -/
structure GraphProvider (gs : List Formula) : Prop where
  spec : GroundSpec gs
  noParam : ∀ n < 8, (graphAt gs n).noParam = true
  ordinary : ∀ n < 8, ∃ σ, toSemiformula (graphArity.getD n 0) (graphAt gs n).lower = some σ
  total : ∀ n < 8, paThm (totalForm (graphAt gs n) (graphInputs n))
  numerals : ∀ n < 8, ∀ ns : List ℕ, ns.length = graphArity.getD n 0 →
    (graphAt gs n).Holds (env ns) → paThm ((graphAt gs n).many (ns.map Term.num))

/-! ## The definitional extension (Appendix B) -/

/-- **PA proves `∃!v D_S(v)`** for the value graph of every ground term (M17b). -/
def ValueGraphUnique : Prop :=
  ∀ gs, GraphProvider gs → ∀ S : Term, S.ground = true →
    paThm (.ex (.and (graph gs S) (.all (.imp (graph gs S) (.eq (.var 0) (.var 1))))))

/-- **The translation identity (15)** (M17b): for a formula `F` in the slot `x` and a ground term
`S` with value `n`, `PA ⊢ (F[S/x])° ↔ F°[n̄/x]`. -/
def Translation15 : Prop :=
  ∀ gs, GraphProvider gs → ∀ (F : Formula) (S : Term), F.scope ≤ 1 → F.noParam = true →
    S.ground = true →
    paThm (iff (tr gs (F.instantiate S)) ((tr gs F).instantiate (Term.num (teval S))))

/-! ## The concrete installation -/

/-- **A concrete installation for the menu `m`** (M20–M22c): the data `d` proves with PA, its
registry is a graph provider, it satisfies the certificate-calculus interface (M20), the
standard-model readings of (14) and (16) hold for the closed and the contextual installation
(M20, M21), and Lemma 16 (M22c) and Lemma 25 (M22b) hold. -/
structure ConcreteInstallation (m : List Bytes) (d : LobData) : Prop where
  pa : d.prov = paProv
  provider : GraphProvider d.gs
  laws : CertLaws d
  closed : StandardModel m false d.vf d.gs d.closedI
  contextual : StandardModel m false d.vf d.gs d.contextualI
  lemma16 : Lemma16 d m
  lemma25 : Lemma25 d m

/-- **Every installed menu has a concrete installation over PA** (M20–M22c). -/
def ConcreteExists : Prop :=
  ∀ m : List Bytes, Installed.menugood m = true → ∃ d, ConcreteInstallation m d

/-- **Theorem 2 over PA** (M23): for every installed menu, a concrete installation over PA in which
the four conclusions of Theorem 2 hold (protection; coordination of each recognized template with
words of length `Θ(ℓ(k))` and a common cutoff for finite collections; finitely many exceptions at
each budget and unbounded comb cutoffs; one contextual cutoff with a fixed pair of words per
priority). The conclusions are those of `Theorem2`, verbatim. -/
def Theorem2PA : Prop :=
  ∀ m : List Bytes, Installed.menugood m = true → ∃ d, ConcreteInstallation m d ∧
    (∀ I ∈ [d.closedI, d.contextualI], ∀ k q a, a ∈ m.dropLast →
      a ∈ returnSet I m (ladder k m, q) → a ∈ returnSet I m (q, ladder k m)) ∧
    (∀ p i T, Recognized m p i T → ∃ K c C : ℕ, 0 < c ∧ ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      Coordinates d.closedI m x.1 x.2 (act m i) ∧
      ∃ w₁ w₂, search d.closedI x k (queryJ d.ret x (Installed.aid (act m i))) = some w₁ ∧
        search d.closedI x.swap k (queryY d.ret x.swap (Installed.aid (act m i))) = some w₂ ∧
        ell k ≤ c * w₁.length ∧ w₁.length ≤ C * ell k ∧
        ell k ≤ c * w₂.length ∧ w₂.length ≤ C * ell k) ∧
    (∀ S : List (Bytes × ℕ × Tree Bytes Bytes), (∀ c ∈ S, Recognized m c.1 c.2.1 c.2.2) →
      ∃ K, ∀ k, K < k → ∀ c ∈ S,
        Coordinates d.closedI m (ladder k m) (opponent c.1 (act m c.2.1) c.2.2 k) (act m c.2.1)) ∧
    (∀ k, (exceptions d.closedI m k).Finite) ∧
    (2 ≤ m.length → ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
      ∀ K, ∃ u, ∃ j, K < j ∧
        ¬ Coordinates d.closedI m (ladder j m) (combText p j (act m i) (dflt m) u) (act m i)) ∧
    (∃ K : ℕ, ∃ w₁ w₂ : ℕ → Bytes, ∀ k, K < k → ∀ i p T, Recognized m p i T →
      let x := (ladder k m, opponent p (act m i) T k)
      d.contextualI.decode x (w₁ i) = some (queryJ d.retLoc x (Installed.aid (act m i))) ∧
      d.contextualI.decode x.swap (w₂ i) =
        some (queryY d.retLoc x.swap (Installed.aid (act m i))) ∧
      Coordinates d.contextualI m (ladder k m) (opponent p (act m i) T k) (act m i))

end CDEBot.Claims
