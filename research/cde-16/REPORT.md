# CDE-16: exact-formula sharing and typed PA declarations

> Historical report at CDE-16. See [CDE-FINAL](../cde-final/REPORT.md) for successful Lean replay, resource limits and the revised reproduction procedure.

Base CDE-15 88cda1e86a2572120c83258d4c25b2d01e6c845e. Frozen final comparison source 9c35f42158bdcfbb969474d78d60df3c14ca04a5; results commit 11a70ea19566e3ce35853c8772c8eeadb054c0b7. Upstream Sheridan pin 10d28d81e67c5d8907b804326211042880934c62. Status: **PASS_RESTRICTED for all selected proofs at the original 2,000,000-byte base cap.** The two legacy capped controls remain UNKNOWN. Native Lean parity remains unqualified. No upstream files changed. Root/research/CDE-15/CDE-16/CDEBot AGENTS.md checked and absent. This is matched development replay on existing formulas, not independent generalization.

## 1. Proof sharing without changing inference rules

Input is a finite ordinary Hilbert derivation with no remaining assumptions. For each line, retain the earliest established line with exactly the same ordinary formula. Rewrite later MP/generalization references to that line. Stop at the first establishment of the intended final formula and remove unreachable records, preserving the relative order of all retained records.

Soundness follows by induction over retained line order: an axiom is unchanged; each MP or G record refers to earlier lines with precisely the same formulas as before. The exact final formula is unchanged, including free-index structure. This argument requires unconditional Hilbert lines, as supplied by CDE-14/15 liveness and dependency checks; the algorithm is not applied to un-discharged hypotheses. No new theorem-reference instruction is added. All retained records are paid for in the upstream payload.

This pass is especially effective when an implication is already derivable early through ordinary propositional logic. The signed-objective and homogeneous-signed examples repeat the desired inequality as their sole premise; sharing finds a short early proof and discards most of the subsequent arithmetic derivation. Report them separately from the nontrivial fractional examples.

## 2. Parameterized declarations

Upstream Surface/Reader.lean supports declaration record D with a result sort and argument sorts, placeholder ?j. and application ~i. followed by the raw arguments. Surface/Formula.lean shifts a declaration body by binder depth, then plugs the argument syntax with the appropriate shifts at internal binder depth. The new encoder uses a restricted bank of typed, binder-free ordinary templates, with no free variables in their bodies. Examples:

- K(P,Q) = P -> Q -> P;
- S(P,Q,R) = (P -> Q -> R) -> (P -> Q) -> P -> R;
- reflexive equality E(t,t), equality replacement/congruence patterns, addition associativity and commutativity.

These are syntax abbreviations, not extra axioms. An application under an enclosing quantifier passes the actual arguments parsed at that depth; the fixed template body has no internal binders or free variables, so inserting an argument needs no further shift. Existing open nullary declarations still shift free indices by actual binder depth. The reader supports exactly this typed template subset; declarations with binders, free variables, or references inside parameterized template bodies remain unsupported. All ordinary expanded Hilbert lines are checked against the same PA schemes and previous line formulas. The producer and port share syntax and scheme code, so serialized replay is not an independently verified equivalence to upstream Lean.

Build the prior nullary declaration plan, prepend a deterministic bank of templates (deduplicating identical patterns), match repeated typed holes syntactically, and choose a template application only if shorter than the alternative for that occurrence. Every argument is serialized; no uncharged references to proof words. Remove unreachable declaration definitions and renumber all declaration references; numerical Hilbert line IDs are separate. All record prefixes, actual argument and end fields, declaration definitions and the outer base certificate are included in the byte count. The encoder uses a greedy local choice, not an optimal grammar compressor. It evaluates five fully serialized variants and chooses the shortest, with first variant winning ties. Four positive and eight negative template grammar/expansion controls pass.

## 3. Matched-goal comparison

All 14 legacy byte lengths and exact target strings match the respective CDE-14/15 stored manifests. Five variants of each same underlying derivation are printed and parsed against the identical surface goal. Diagnostic variants are allowed to exceed the selected 2 MB base limit so their true byte lengths can be compared. The chosen proof must fit the 2 MB base/4 MB combined caps. The explicit legacy-only controls apply the original cap and report UNKNOWN.

| Rule/fixture | Legacy bytes | Shared + pruned | Templates + pruned | Shared + templates | Selected bytes | Reduction |
|---|---:|---:|---:|---:|---:|---:|
| eq-sym | 81561 | 43631 | 80281 | 43103 | 43103 | 47.15% |
| eq-add-cong | 103135 | 64643 | 101327 | 62491 | 62491 | 39.41% |
| positive-factor-cancel | 941565 | 577243 | 914041 | 556387 | 556387 | 40.91% |
| signed-objective | 434811 | 3157 | 423771 | 2457 | 2457 | 99.43% |
| negative-rhs | 409397 | 233073 | 397309 | 225973 | 225973 | 44.80% |
| surplus-generic | 779251 | 499741 | 755027 | 477993 | 477993 | 38.66% |
| padding | 524839 | 301435 | 511367 | 290691 | 290691 | 44.61% |
| empty-zero | 64581 | 12311 | 63637 | 12531 | 12311 | 80.94% |
| three-var | 1262247 | 731585 | 1226951 | 703261 | 703261 | 44.28% |
| fractional-generic | 2922511 | 1786829 | 2823303 | 1705213 | 1705213 | 41.65% |
| signed-generic | 2026093 | 1243801 | 1957753 | 1191785 | 1191785 | 41.18% |
| weighted | 1411269 | 907669 | 1365809 | 870365 | 870365 | 38.33% |
| homogeneous-signed | 389377 | 3849 | 379269 | 2809 | 2809 | 99.28% |
| homogeneous-fractional | 3561891 | 2058827 | 3446795 | 1961859 | 1961859 | 44.92% |

Pruning alone leaves the legacy lengths unchanged in this sample. Aggregate over the matched 14 fixed words:

| Variant | Bytes | Hilbert records |
|---|---:|---:|
| legacy | 14912528 | 68618 |
| pruned | 14912528 | 68618 |
| shared-pruned | 8467794 | 34583 |
| templates-pruned | 14446640 | 68618 |
| shared-templates | 8106918 | 34583 |
| Shortest selected per word | 8106698 | 34583 |

Selected words use 45.64% fewer bytes and 49.60% fewer Hilbert records than legacy. Sharing plus pruning alone reduces aggregate bytes by 43.22%; choosing templates after sharing reduces the shared-only aggregate by a further 4.26%. Templates without sharing reduce legacy bytes by 3.12%. Thirteen selected words use parameterized templates; the empty-zero proof is smaller with sharing alone. Selected words contain 128 parameterized declarations and 11031 direct template references in printed bodies/fields, counted across all words. These are encoded references, not the number of expanded runtime calls.

The nontrivial natural fractional theorem has exactly the same formula as CDE-14 and CDE-15:

    forall x y : Nat, 2x+y<=5 -> x+2y<=5 -> x+y<=4.

It now occupies 1705213 bytes (CDE-15 2922511, reduction 41.65%; CDE-14 3411811, reduction 50.02%). The homogeneous counterpart quantifies the common denominator and occupies 1961859 bytes, just 38141 bytes below the 2 MB cap. Both legacy-only cap controls return UNKNOWN; both selected certificates pass. The natural fractional complete MP composition at (1,2) is 1835669 bytes, including 130134 bytes for the two independently generated premise words. These lengths include the whole proof tree, not just a cache reference.

## 4. Qualification

70 printed variant replays, 14 selected universal words, 17 ground specializations including two homogeneous nonzero-denominator instances, 1 actual MP composition. 32 exact length-boundary checks, 103 negative controls (including invalid sparse witnesses and wrong MP); 4 positive and 8 negative template grammar controls. 444 finite natural assignments and 360 homogeneous rational assignments, 540 row correspondence checks, all inherited fixture semantics agree. The finite tests are supplementary and do not prove the universal theorem independently. The source-derived parser checks the full printed ordinary proof; no native acceptance is claimed.

The comparisons do not measure CPU time, process RSS, expanded formula work, or PA shortlex search cost. The multi-variant optimization can take more discovery time; shorter printed bytes do not automatically reduce decoder cost, particularly when parameterized declarations expand repeated arguments. The current resource caps remain proof length/unique AST/value/byte caps and the same small signed coefficient domain from CDE-15. Arbitrary LP instances, signed/rational encoding theorems in Lean, and quotation/padded modes remain unqualified.

## 5. Reproduce, native qualification, closeout

From repository root:
    node research/cde-16/run.mjs core
    node research/cde-16/run.mjs small
    node research/cde-16/run.mjs fractional
    node research/cde-16/run.mjs rational
    node research/cde-16/run.mjs legacyCapped
    node research/cde-16/export-words.mjs
    LEAN_NUM_THREADS=1 lake build
    LEAN_NUM_THREADS=1 lake env lean -j 1 research/cde-16/Smoke.lean
    LEAN_NUM_THREADS=1 lake env lean -j 1 research/cde-16/Replay.lean

The exporter verifies exact stored JSON and native Node SHA-256 before writing the generated .word/.formula pairs. Smoke.lean uses the committed small template-bearing words; Replay.lean checks all generated words with actual upstream Surface.decode, unpadded, ordinary tags 0–2. Dummy verifier and empty registry are used only because these ordinary branches never consult the verifier or ground-symbol registry. Harnesses are candidates, unrun locally. Current environment check: Node v22.16.0 available, lean/lake/elan absent; shell git ls-remote to GitHub fails "Could not resolve host: github.com". Experiments executed in the connector runtime. Native Lean qualification is the first unresolved gate; do not infer native parity from the JS port.

CDE-15 closeout report is included in this branch. Its four earlier receipts gained an empty rationalChecks field after the later homogeneous campaign. Final-source replays matched all prior data and manifests before that schema-only normalization. The next research step should prioritize actual upstream decoder parity, with small template smoke words first and capped native runs for larger words. Only then investigate more aggressive parameterized proof compression or general LP input scaling.
