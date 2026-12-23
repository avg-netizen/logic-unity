## Test run of 23 December 2026, 50 cases

50 cases, 0 failed, 228 s. One run on the shared machine; about 3 s of each wall time is loading. The questions of a case are in the order asked: for each tape the
recursive class, shortest tape, `OrdZ`, `OrdK`, `OrdP`, canonical tape, as far as needed; then names, comparison, covering, or the written tape. The last column is the wall time of the same case at commit c93b0c8 (fewer questions).

| case | result | wall s | questions, ms | before, wall s |
|---|---|---|---|---|
| base | pass | 2.5 | 0 0 | 4.2 |
| notvalid-row | pass | 2.5 | - | 3.4 |
| notvalid-step | pass | 2.4 | - | 3.8 |
| step-missing | pass | 2.3 | - | 3.5 |
| three | pass | 2.4 | 1 0 | 4.5 |
| omega | pass | 2.4 | 0 1 | 3.6 |
| omega-omega | pass | 2.4 | 0 1 | 3.6 |
| eps0 | pass | 2.5 | 3 1 | 3.7 |
| T3 | pass | 2.3 | 1 2 0 | 3.9 |
| T4 | pass | 2.8 | 0 264 1 | 3.3 |
| low | pass | 2.5 | 4 0 | 3.0 |
| over | pass | 2.6 | 68 0 | 3.4 |
| lit-eps0 | pass | 2.5 | 3 0 1 0 0 | 3.6 |
| eps0-C | pass | 2.5 | 4 0 1 0 0 | 3.5 |
| mix-let | pass | 3.7 | 65 1 1098 1 0 1 1 | 4.8 |
| mix-rowOne | pass | 2.6 | 65 0 17 0 0 1 1 | 3.7 |
| three-pos | pass | 3.4 | 345 1 558 2 0 | 5.2 |
| three-let | pass | 5.3 | 353 1 2374 1 0 | 6.9 |
| out-bet | pass | 3.5 | 492 0 457 1 1 | 5.2 |
| C | pass | 2.4 | 1 0 | 3.6 |
| small | pass | 2.6 | 38 0 | 2.9 |
| C-cut | pass | 2.7 | 11 112 1 10 | 3.0 |
| N4 | pass | 2.3 | 1 0 1 0 | 2.6 |
| C-sum | pass | 2.5 | 1 0 8 14 0 0 | 3.0 |
| sum-ptr | pass | 2.6 | 10 14 1 8 25 1 0 | 3.5 |
| C-ptr | pass | 2.6 | 1 0 8 25 0 0 | 3.4 |
| abs-C | pass | 2.6 | 7 7 0 1 0 0 | 3.2 |
| epsT | pass | 3.3 | 197 359 1 194 | 5.7 |
| sum-epsT | pass | 3.3 | 11 16 1 193 355 2 16 194 1 | 6.3 |
| innT | pass | 2.8 | 33 35 96 37 | 6.5 |
| let-nest | pass | 4.9 | 1110 1 1286 2 0 | 27.3 |
| limit | pass | 16.7 | (limit reached) | 8.9 |
| big | pass | 11.1 | 8403 1 | - |
| canon-four | pass | 3.6 | 4 2 0 | - |
| sum-C | pass | 3.7 | 4 0 1 0 0 | - |
| prod-fin | pass | 3.7 | 1 0 1 0 0 | - |
| prod-C | pass | 3.7 | 2 0 0 1 0 | - |
| power | pass | 3.8 | 1 0 1 0 0 | - |
| power-C | pass | 3.8 | 2 1 1 0 1 | - |
| op-out | pass | 6.9 | 1 0 391 750 2 748 | - |
| write | pass | 4.7 | 2 | - |
| write-out | pass | 4.8 | 2 | - |
| write-bad | pass | 4.8 | - | - |
| write-form | pass | 4.5 | 3 | - |
| memory | pass | 40.7 | (limit reached) | - |
| batch | pass | 4.4 | 1 4 0 | - |
| mixP | pass | 4.4 | 16 22 38 64 1 | - |
| mixP-C | pass | 4.8 | 16 23 38 64 1 1 0 1 | - |
| mixP-epsT | pass | 5.3 | 12 13 24 62 0 389 707 2 | - |
| square | pass | 4.8 | 16 23 38 63 0 11 23 39 61 1 1 | - |

In `limit` (`--limit 1`) and `memory` the expected outcome is that no answer is printed. All other cases run without a limit of time.