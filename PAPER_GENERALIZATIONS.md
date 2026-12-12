# Ordered-menu extension for the CDEBot paper

Draft a short LaTeX proposition and proof for the end of “From certificates to actions”
in Section 3 of *A bounded proof-search solution to the CDEBot problem*. Keep Theorem 1.4
as the headline result. The ordered-menu proposition extends the same proof and explains
which property of the benchmark makes the return-label ladder work.

## Proposed proposition

Fix a finite ordered menu $m=(a_1,\ldots,a_r)$ of distinct actions, with $r\ge2$ and
default $a_r$. The ladder returns the first $a_j$ with $j<r$ that belongs to $\mathsf{Ret}(t)$
and has a joint certificate within budget. It returns $a_r$ on exhaustion. Use a fixed
admissible encoding of the menu. Lean supports every finite size through the labels `act_1` through
`act_r` and uses a return-predicate installation for the chosen menu. [Menu encoding](CDEBot/Statements/Menu.lean) · [Ladder search](CDEBot/Statements/Interpreter/Ladder.lean)

Fix a canonically printed benchmark template at priority $1\le i<r$. Its root searches for
a certificate that the ladder returns $a_i$, its success branch returns $a_i$, and every
leaf in its fallback tree is in $\{a_{i+1},\ldots,a_r\}$. Fix the source identifier and tree
shape, and print the common budget $k$ in each test. Then for all $k$ above a computable
cutoff depending on the menu and template, both programs return $a_i$. In the repo’s
encoding, each of the two searches has minimum certificate length $\Theta(\log(k+1))$
on that tail. Lean expresses the template hypothesis as `Recognized` and the conclusions
as `closed_tail_dC` and `corollary19_dC`. [Benchmark template](CDEBot/Statements/Claims/Support.lean) · [Outcome and length theorems](CDEBot/Install/Theorems.lean)

## Proof to adapt

1. The fallback restriction makes $a_i$ the first eligible ladder action. The canonical
   prints and isolated decimal budget fields give literal unary targets $X$ and
   $P=X\land Y$ uniformly in PA. [Target matching](CDEBot/Arith/JointPrintModel.lean)
2. A half-budget certificate for $P$ fits the ladder’s joint search. Its projection to
   $X$ fits the benchmark’s individual search above the projection cutoff. PA verifies
   the two success traces and hence the half-budget premise for $P$. [Projection](CDEBot/Lob/BoundedTransform.lean) · [Benchmark traces](CDEBot/Install/OpponentReturn.lean)
3. Apply half-budget lifting. For effectivity, use the dovetailing search for a verified
   proof of a tail theorem and the explicit character-length thresholds. Both exact ends
   contain the ladder’s budget numeral, which gives the matching lower bound. A finite
   family of fixed templates shares a cutoff by taking the maximum of the individual
   cutoffs. [Effective printer](CDEBot/Lob/Dovetail.lean) · [Length bounds and finite families](CDEBot/Lob/Logarithmic.lean)

The two original encounters use $m=(\mathsf C,\mathsf D,\mathsf E)$, with a fallback leaf
$\mathsf D$ for DUPOC and $\mathsf E$ for EUPOD. CUPOD’s cooperative fallback lies above
its defection test in this menu. Section 4’s certified response is the mechanism for
that encounter.

## Optional additions supported by the Lean sources

- **Protection at every budget.** Whenever the ladder returns a nondefault action,
  its opponent actually returns the same action. This holds for arbitrary opponent
  sources under the installed semantics and follows by erasing the successful joint
  certificate. [Protection theorem](CDEBot/Abstract/Protection.lean)
- **Projection as a certificate transformation.** State the argument of Lemma 2.2 for
  fixed unary templates $P,Q$ with a fixed proof of $\forall x\,(P(x)\to Q(x))$. Specialization
  and modus ponens use the input word once with $O(\ell(k))$ extra characters. The exact
  Lean theorem `bounded_transform` takes a propositional tautology as its hypothesis.
  [Bounded transformation](CDEBot/Lob/BoundedTransform.lean)
- **Ladders with a common first action.** Two orderings of the same installed menu that
  share their first action eventually coordinate there. The certificate transformation
  exchanges the conjunction’s two factors, because each ladder puts its own return first
  in its exact joint target. One cutoff serves all such pairs of orders of a fixed menu.
  [Exchange premise](CDEBot/Install/LadderExchange.lean) · [Coordination theorem](CDEBot/Install/Theorems.lean)
- **Limits of a common cutoff.** The repo’s comb examples give an admissible opponent
  that receives the default action at each positive budget when the opponent may vary
  with that budget. Each fixed comb eventually coordinates at its root action. This
  makes the per-template quantifier in the proposition substantive. [Comb theorem](CDEBot/Install/Theorems.lean)
