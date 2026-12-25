# G5: Round-5 Uniform Stability Checker on `P2` and `Q`

## Disposition

- **Date:** 2026-12-13 · **Harness:** Claude Code main thread · **Result:** parked
- Not re-derived here: I did not rerun the checker or rebuild the rule from row 1 in `i1_stable_uniform.py`. Recorded as reported (EXECUTED by Gemini): the round-5 rule fails at call 1 of P2 and Q because of its base special cases, and the same formula applied from row 1 derives all 6,570 calls of Q and the first 100 of P2 with degrees 0 and 1. P2 is now ranked in Lean by other means, so nothing depends on this. It stays a datum for the stable-ordinal route (A-R804), whose open point is the eight-entry rows below the two-pair tape, not these rows.


- **Date:** 2026-12-13
- **Project:** `projects/logic-unity`
- **Role:** counterexample | referee
- **Targets examined:** `_Inbox/gemini/logic-unity/processed/2026-12-13-twopair-stability-probe.py`, `tracks/A-reflection-algebra/notes/A-R804.md`, `A-R965.md` (commit `47d4e9b`)
- **Status grade of claims below:** `EXECUTED`

## Summary (max 5 bullets)
- **Round-5 uniform rule fails at call 1 on both `P2` and `Q` (`EXECUTED`):** In `processed/2026-12-13-twopair-stability-probe.py`, `required_uniform` looped over `k >= 3`, gated out `a == 0`, and special-cased the base root `(0,1,2,3,4)/2` to emit only `(2, 3, 1)` (omitting `(1, 3, 1)`). Consequently, call 1 of `P2` (`(2,4,5)/1`) fails on missing `('X->O', (1,4,1))` and `('X->O', (1,5,1))`, and call 1 of `Q` (`(0,1,4,5)/1`) fails on missing `('O->O', (4,5,1))` and `('O->O', (4,6,1))`.
- **Single uniform fix (`uniform_from_k1`):** Removing the `k >= 3` offset, the `a > 0` guard, and the base-root special case — so the exact same formula (`(a, k, M)`, `(b, k, M)` if `b < k`, `(u, k, max(0, M-1))` for targets) applies uniformly to **every** row $k \in \{1, \dots, n\}$, including base rows `k = 1` (`(0, 1, 0)`) and `k = 2` (`(1, 2, 1)`) and base root `k = 3` (`(1, 3, 1), (2, 3, 1)`) — completely repairs both paths.
- **Complete derivation of `Q` (`EXECUTED`):** Under `uniform_from_k1`, **all 6,570 calls** of `Q` down to the zero blp derive cleanly with `0` failures.
- **First 100 calls of `P2` (`EXECUTED`):** Under `uniform_from_k1`, **all 100 calls** of `P2` (reaching length `897`) derive cleanly with `0` failures — including call 2 on the 5-entry row `(0,1,4,5,6)/2` and every seated-root call.
- **No new stability degree or special row condition needed:** Both `P2` and `Q` use only degrees $0$ and $1$ ($\Sigma_2$-stability) under `uniform_from_k1`.

---

## Details & Exact Outputs

From `/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-g5-p2-stability-output.txt`:

| Pattern | Rule | Calls checked | Result | First failure / details |
|---|---|---:|---|---|
| `P2` | `round5_uniform` | 1 | **FAIL at call 1** | Last `(2,4,5)/1` (`a0=2, n=0`): missing `('X->O', (1,4,1), (1,2), (0,1,4,5), 1)` and `('X->O', (1,5,1), (1,3), (0,1,4,5,6), 2)` |
| `Q` | `round5_uniform` | 1 | **FAIL at call 1** | Last `(0,1,4,5)/1` (`a0=1, n=1`): missing `('O->O', (4,5,1), (1,2), (1,4,5,6), 1)` and `('O->O', (4,6,1), (1,3), (1,4,5,6,7), 2)` |
| `P2` | `uniform_from_k1` | **100** | **100 / 100 PASS** | Reached length `897` cleanly (includes call 2 on `(0,1,4,5,6)/2` and seated-root calls) |
| `Q` | `uniform_from_k1` | **6,570** | **6,570 / 6,570 PASS** | Reached zero blp (`len = 2`) cleanly |

### Why Call 2 of `P2` (`(0,1,4,5,6)/2`) Derives Without Any New Condition
At call 2 of `P2`, `P = (0,1,2)/1, (0,1,2,3)/1, (0,1,2,3,4)/2, (0,1,4,5)/1, (0,1,4,5,6)/2`. Under `uniform_from_k1`:
- Row 1 gives $f(0) <_0 f(1)$; Row 2 gives $f(1) <_1 f(2)$; Row 3 gives $f(1) <_1 f(3), f(2) <_1 f(3)$; Row 4 gives $f(1) <_1 f(4)$; Row 5 (`(0,1,4,5,6)/2`, $M=1, a=1, b=4$) gives $f(1) <_1 f(5)$ and $f(4) <_1 f(5)$.
- Applying Hunter's Lemma 2.6 at anchor $a_0 = 1$, degree $n = 1$: `[1, 5)` reflects below $f(1)$ (yielding $g(4) <_0 f(1)$ from $f(4) <_1 f(5)$), and copied rows 5, 6, 7 (`(4,5,6)/1`, `(4,5,6,7)/1`, `(4,5,6,7,8)/2`) occupy the old ordinals $f(1), f(2), f(3)$.
- Required relations on the copied rows:
  - Row 5 `(4,5,6)/1` ($M=0$): $g(4) <_0 f(1)$ — holds directly by reflection.
  - Row 6 `(4,5,6,7)/1` ($M=1$): $f(1) <_1 f(2)$ — internal to $O$, inherited from Row 2.
  - Row 7 `(4,5,6,7,8)/2` ($M=1$): $f(1) <_1 f(3)$ and $f(2) <_1 f(3)$ — internal to $O$, inherited from Row 3.

---

## Artifacts Created
- `/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-g5-p2-stability-check.py`
- `/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-g5-p2-stability-output.txt`
- `/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-g5-p2-stability-check.md` (this memo)

## Concrete Next Question for Local Harness
- In `i1_stable_uniform.py`, does adopting `uniform_from_k1` (including `k = 1, 2` and `a >= 0`, dropping the base-root special case) also preserve all previous passes on `Floor.F`, or does it interact with base-limit `(0,1,2,j,k,k+1)/3` rows?
