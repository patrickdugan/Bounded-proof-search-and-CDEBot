# CDE-FINAL

**COMPLETE_NATIVE_QUALIFIED** for the fixed CDE-16 selection. Sheridan’s unmodified Lean decoder returned all 15 expected formulas. The 14 universal certificates and the complete MP composition include the four principal results below. All three committed smoke words also passed. No compiler discrepancy was found on these inputs.

[Manuscript](MANUSCRIPT.md) · [Theorem inventory](THEOREM_INVENTORY.md) · [Qualification JSON](QUALIFICATION.json) · [Reproduction](REPRODUCE.md) · [Limits](LIMITATIONS.md) · [Source pins](source_pins.json)

| Certificate | Bytes | Lines | Declarations | Generation s | Lean decode s | Lean peak MiB |
|---|---:|---:|---:|---:|---:|---:|
| Positive-factor cancellation | 556,387 | 2,516 | 1,304 | 3.068 | 18.623 | 1,353 |
| Natural fractional implication | 1,705,213 | 6,936 | 3,646 | 8.072 | 460.949 | 2,067 |
| Homogeneous fractional implication | 1,961,859 | 7,694 | 4,260 | 11.671 | 465.420 | 2,180 |
| Complete MP at (1,2) | 1,835,669 | 7,644 | 3,956 | 14.934 | 378.973 | 2,074 |

The natural theorem derives x+y ≤ 4 from 2x+y ≤ 5 and x+2y ≤ 5. The homogeneous version multiplies the right sides by q. Its rational interpretation requires q > 0. Both universal words fit the original 2,000,000-byte base limit. The MP word includes its premises. The legacy capped controls remain UNKNOWN.

## Evidence

* The upstream [build](receipts/build.txt) and [124-declaration audit](receipts/audit.txt) passed after bounded retries. All 34 new declarations passed the upstream axiom filter. The verified fragment covers the mathematical correspondence, four literal ends, sharing, typed expansion, and conditional PA erasure.
* The [smoke](receipts/smoke.txt), [batch](receipts/replay.txt), [negative controls](receipts/Controls.txt) and [individual runs](receipts/measure.txt) use the pinned Lean evaluator. Three larger inputs required more interpreter stack. The complete successful batch took 822.916 seconds. Individual timings were separate, partly concurrent runs.
* [Matched results](receipts/sizes.json) show a reduction from 14,912,528 to 8,106,698 bytes and 68,618 to 34,583 proof records. Sharing materially reduced verification time for both measured goals. Templates produced smaller text with mixed timing effects. No additional optimization campaign was needed.
* [Historical replay](receipts/history.txt) reproduced all bounded solver decision totals and all 12,320 paired CDE-11 decisions. Fitted weights and work counters showed small differences. Under a shared 96k allowance the adaptive solver resolved 874/880 and the primary restart portfolio 860/880.

The program closes at concrete acceptance plus verified fragment theorems. The evaluator calls are empirical tests. PA erasure is a conditional kernel theorem with explicit registry and tree requirements. No claim is made for arbitrary LP compilation, complete compiler verification, practical exhaustive discovery or live authorization. [SHA256SUMS](SHA256SUMS) covers the committed research tree except itself. [GENERATED.sha256](GENERATED.sha256) covers regenerated comparison and selected files.
