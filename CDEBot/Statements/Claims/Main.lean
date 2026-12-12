import CDEBot.Statements.Claims.Phase2
import CDEBot.Statements.Claims.Phase3

/-!
# Theorem 2 for an arbitrary installation (M16, gate G2)

The conditional main theorem of gate G2: Theorem 2 holds for the data `d` of any installation
(verifier, registry, the two installed return formulas, and a provability predicate on Foundation
sentences) that satisfies the named hypotheses:

* the certificate-calculus interface `CertLaws d` (M13);
* the standard-model readings of (14) and (16) and correct ground graphs for the closed and the
  contextual installation (`StandardModel`, Phase 2);
* **Lemma 16** (`Lemma16`): the premise (8) of every recognized template;
* **Lemma 25** with the first-accepting-rank construction (`Lemma25`): the contextual premise of
  every priority.

Gate G2 must always be quoted with the last two hypotheses: most of the PA-internal work of the
manuscript sits in Lemmas 16 and 25, which M22b and M22c prove. Effectivity of the cutoffs is
stated once, as `DovetailPrinter` (decision 9, M13).
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-- **Lemma 16** (positive branches) as a hypothesis on the data `d` and the menu: the premise (8)
holds for every recognized template. -/
def Lemma16 (d : LobData) (m : List Bytes) : Prop :=
  ∀ p i T, Recognized m p i T → Premise8 d d.ret (templateFrame m p (act m i) T) (act m i)

/-- **Lemma 25** (uniform access to the two local calls), with the first-accepting-rank
construction, as a hypothesis on the data `d` and the menu: the contextual premise holds for every
priority `i < r`. -/
def Lemma25 (d : LobData) (m : List Bytes) : Prop :=
  ∀ i, 1 ≤ i → i < m.length → ContextualPremise d m i

/-- **Theorem 2** (ordered coordination, protection and uniformity) for an arbitrary installation,
from named interface hypotheses with Lemmas 16 and 25 among them (gate G2). The family is
`L_k = ladder k m`.

1. Protection, in both principal installations.
2. In `S_*`, each recognized template coordinates at `a_i` beyond a cutoff, where the first
   successful word at each of the two calls has length `Θ(ℓ(k))`; a finite collection of
   templates has a common cutoff.
3. In `S_*`, only finitely many literal inputs give a nondefault return at each budget; for
   `r ≥ 2` the least cutoffs of the combs are unbounded.
4. In the contextual installation, one cutoff `K_A` and a fixed pair of words per priority work
   for every recognized tree of the menu. -/
def Theorem2 : Prop :=
  ∀ (d : LobData) (m : List Bytes), CertLaws d →
    StandardModel m false d.vf d.gs d.closedI → StandardModel m false d.vf d.gs d.contextualI →
    Lemma16 d m → Lemma25 d m →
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
