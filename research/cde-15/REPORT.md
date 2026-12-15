# CDE-15: sparse-dual arithmetic compiler and rational homogenization

Experimental source pinned at 88cda1e86a2572120c83258d4c25b2d01e6c845e. CDE-14 base faa4eb9a4c42aacf168ced91fb34b0d67d7f6daf. Upstream Sheridan pin 10d28d81e67c5d8907b804326211042880934c62. Closeout performed during CDE-16: all five final-source profiles replay exactly after adding the empty rationalChecks array to four older receipts; this schema-only normalization changed no numerical result or proof digest. No upstream files changed. Root/research/target/CDEBot AGENTS.md checked and absent. Status PASS_RESTRICTED for the source-derived JS checker, native Lean decoder acceptance unqualified.

## 1. Positive-factor cancellation

The compiler proves the natural-domain implication (k+1)x <= (k+1)y -> x <= y. Ordinary <= is encoded as a < S(b), and strict order as an existential slack equation. The complement of <= is established inductively over the natural domain. If x>y, take a strict slack witness x=y+S(v); multiplying by the successor k+1 and distributing produces a positive successor slack between the scaled terms. Combining with the assumed opposite weak scaled inequality, additive cancellation produces a successor equal to zero, contradicting PA scheme 8. The derivation uses only existing PA schemes, MP, generalization and scoped assumption discharge; the graph lift produces the exact translated conclusion. The certificate has 941565 bytes and 4383 live Hilbert records. The 8- and 128-bit nonvacuous specializations pass.

## 2. Generic signed linear compiler

For x in N^n, split each row into natural terms L_i<=R_i, with L_i-R_i=a_i·x-b_i. The goal is CL<=CR with CL-CR=c·x-cap. For positive integer row weights p_i and D>0, compute coefficientwise surplus U=sum_i p_i(L_i-R_i)-D(CL-CR), including the constant coordinate. Require U to have nonnegative coefficients. This is exactly the dual coverage and cap inequality in the nonnegative domain. Obtain row slack witnesses w_i. Multiply their equalities L_i+w_i=R_i by p_i and add. Choose common and padding nonnegative coefficient vectors so that sum_i p_i R_i + padding = D CR + common. Then the left is D CL + sum_i p_i w_i + U + common. Normalize explicit bounded integer products and sums with PA equational proofs, cancel the common addend, introduce the nonnegative slack and cancel D (or omit the unit factor). Discharge the row premises and generalize.

The result is an actual closed universal implication encoded in the upstream wire syntax, not a list of scalar comparisons. Coefficients and RHS magnitude <=16, 1..4 variables, at most 4 supported rows, denominator and positive multipliers <=4, intermediate coefficient expansion <=32 and additional numeral/proof/byte caps apply. Empty support is allowed for a zero-bound proof. There is no completeness or efficiency claim for arbitrary LPs. Inputs are synthetic arithmetic examples with supplied witnesses.

| Rule or fixture | Bytes | Live Hilbert records |
|---|---:|---:|
| positive-factor-cancel | 941565 | 4383 |
| signed-objective | 434811 | 2296 |
| negative-rhs | 409397 | 2176 |
| surplus-generic | 779251 | 3959 |
| padding | 524839 | 2759 |
| empty-zero | 64581 | 512 |
| three-var | 1262247 | 5878 |
| fractional-generic | 2922511 | 12586 |
| signed-generic | 2026093 | 9067 |
| weighted | 1411269 | 6453 |
| homogeneous-signed | 389377 | 2075 |
| homogeneous-fractional | 3561891 | 15376 |

The fractional-generic target bytes equal the CDE-14 fixed-cap theorem; the general derivation needs 2922511 bytes versus 3411811. Its complete nonvacuous MP proof at (1,2) is 3115795 bytes, including 192962 bytes of separately generated premise proofs. The original 2 MB base cap remains UNKNOWN; expanded profiles use 4 MB base and 8 MB combined caps.

## 3. Rational semantics

If x_i=n_i/q with q>0 and n_i natural, then Ax<=b iff An<=bq and c·x<=cap iff c·n<=cap q, by multiplication by positive q in the rationals. Homogenize the integer row vector by appending -b and the objective by appending -cap, replacing the RHS and cap by zero. The same dual numerator and denominator satisfy the extended coordinate conditions. The compiler proves the homogeneous natural implication even for q=0, but its rational interpretation is only for q>0. Every finite vector of nonnegative rationals admits such a common positive denominator. Two actual homogeneous universal words are generated, including the fractional example at (n1,n2,q)=(5,5,3). This is a paper-level representation argument, not a mechanized Lean theorem relating the natural certificate to a rational model.

## 4. Verification and reproduction

12 universal words, 13 specialized ground implications (2 cancellation, 9 natural fixture, 2 homogeneous), one actual MP composition. Natural grid 444 cases; rational grid 360 cases, 540 row comparisons, all feasible points satisfy the goal. 6 malformed/unsupported sparse witnesses refused. 26 exact length-boundary checks; 85 negative controls. All final-source result/manifest replays passed, with the schema-only changes noted above. Native Lean/lake/elan unavailable and shell GitHub DNS failure prevents installation. All execution uses the source-derived restricted JS checker and shared syntax/axiom implementation; upstream parity and full arbitrary LP erasure remain open.

Run node research/cde-15/run.mjs <core|small|fractional|rational|capped>. Each committed results.json omits the regenerated word objects but contains their exact target strings and SHA-256 manifests. The CDE-16 exporter and native replay harness use compressed descendants of these same proofs; the prior CDE-15 source and receipts are retained.
