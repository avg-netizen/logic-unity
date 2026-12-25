# Memo: RANK (W) `wide-side` — Resolution of 11 of 23 Open 5-Row Width-6 Tapes and Reduction of the Remaining 12 to 9 Limit Tapes

- **Date:** 2026-12-24
- **Target:** Row 3 of `lanes/main/BLOCKED-OPUS56.md` / Active target **RANK (W)** — the 23 open 5-row valid stable tapes of width 6 listed in `lanes/main/agents-2026-12-23/wide-side/NOTE.md` (`hard.txt`).
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2108-gemini-rank-wide-side-five-rows.md`
- **Lean module:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWideSideFiveRows.lean` (`LogicUnity.CrossRepo.GeminiRankWideSideFiveRows`)
- **Build command:** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWideSideFiveRows.lean` (exit code 0, zero errors, zero warnings, zero `sorry`, zero `native_decide`).

---

## 1. Executive Summary

All 23 open 5-row valid stable width-6 tapes extend `S5 = (0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2` by either `U2 = S5 ++ [(0,1,2,3,4,5)/2]` (rank $\omega^\omega = \text{startRank } 1$, 11 tapes `#1–#11`) or `U3 = S5 ++ [(0,1,2,3,4,5)/3]` (rank $\omega$, 12 tapes `#12–#23`), followed by one 5th row.

We partition all 23 tapes into three groups:

1. **Group A (5 tapes — `#14, #15, #18, #21, #22`) — Lean-checked, unconditionally ranked strictly below `narrowSup 5`:**
   - `#18, #22`: exact rank $\omega^\omega = \text{startRank } 1 < \text{narrowSup } 5$ (`tape18_rank`, `tape22_rank`).
   - `#15, #21`: exact rank $\omega^2 < \omega^\omega < \text{narrowSup } 5$ (`tape15_rank`, `tape21_rank`; `#21` is literally `ReflectionCertificates.Converse.twoLeaf`).
   - `#14`: unconditionally ranked with rank $\le \omega^2 < \text{narrowSup } 5$ (`tape14_rank_le`, via the $m = 0$ call of `#21`).

2. **Group B (6 tapes — `#1, #2, #5, #12, #13, #16`, the entire "budget-exceeded" group) — Lean-checked isolated-tail rank collapse strictly below `narrowSup 5` (conditional on `HasRankRaw`):**
   - We prove a general **Isolated-Tail Rank Collapse** theorem (`tailAvoid234_rank_collapse`): for any valid tape $P$ extending a 4-row base $U$ (`GoodBase4 U`, covering both `U2` and `U3`) such that every row in $P.\text{drop } 4$ uses only entries in $\{0, 1\} \cup [5, \infty)$, the invariant `TailAvoid234 U P` is preserved by `.del` and `M` (including all `fullcomp` calls) and forbids `.successor`/`.limit` above length 4. Consequently, `HasRankRaw P α → HasRankRaw U α`.
   - Applying this directly to `#1, #5, #12, #16` and after one rule-5 step to `#2, #13` yields:
     - `#1, #2, #5`: `HasRankRaw T α → α = ω ^ ω` (`< narrowSup 5`).
     - `#12, #13, #16`: `HasRankRaw T α → α = ω` (`< narrowSup 5`).
   - **Honest scope caveat:** This result is strictly weaker than unconditional `Ranked T`: it does **not** prove that any Group B tape has a rank. Python simulation (`rules.py`) shows all 6 tapes execute 200+ consecutive rule-5 steps (growing to length ~1600) without hitting rules 2, 3, or 4, because their shifted tails simulate `U2`/`U3` without ever triggering rules 3 or 4; they may well be unranked (`¬ Ranked T`). Either way, none of the 6 can witness any rank $\ge \text{narrowSup } 5$ in `narrowRanks 6`.

3. **Group C (12 tapes — `#3, #4, #6, #7, #8, #9, #10, #11, #17, #19, #20, #23`) — Lean-checked reduction to 9 distinct limit tapes and partial order:**
   - Exact rank equivalences (via rule 5 and rule 2): `#4 ↔ #6 ↔ #8 ↔ lim4` (`tape4_iff_lim4`, `tape6_iff_lim4`, `tape8_iff_lim4`), `#17 ↔ #20 ↔ lim17` (`tape17_iff_lim17`, `tape20_iff_lim17`), `#7 ↔ lim7`, `#19 ↔ lim19`, `#23 ↔ lim23`.
   - Ordering and lower bounds (Lean-checked):
     - Every tape in `{#3, #4, #6, #7, #8, #9, #10, #11}` has `HasRankRaw T α → ω ^ ω ≤ α` (`groupC_u2_ge_omega_pow_omega`), and `#19` has `HasRankRaw tape19 α → ω ^ ω ≤ α` (`tape19_ge_omega_pow_omega`).
     - `#9 ≤ #4 = #6 = #8 ≤ #10 ≤ #7` (`tape4_ge_tape9`, `tape10_ge_tape8`, `tape7_ge_tape10`).
     - In addition (computation via `rules.py`, not formalized in Lean): `#3` reduces in 14 rule-5 steps to a 15-row limit tape reached from `#9`'s $m = 0$ call (`#3 ≤ #9`), and `#11` reduces in 13 rule-5/rule-2 steps to an 8-row limit tape reaching `#4` and `#9`.
   - **Helper lemmas (`wide-side/NOTE.md` §4) — Lean-checked:** `del_iff` (rule 2 preserves rank) and `limit_le_bound` / `limit_le_narrowSup_five` (if every call of a limit tape has rank $\le \text{narrowSup } 5$, so does the limit tape).

---

## 2. Complete Table of the 23 Open 5-Row Width-6 Tapes

All rows below are prefixed by `S5 = (0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2`.

| # | 4th row | 5th row | Group | Result | Grade |
|---|---|---|---|---|---|
| 1 | `(0,1,2,3,4,5)/2` | `(1,5,6)/1` | B | `HasRankRaw → α = ω^ω < narrowSup 5` (`TailAvoid234 U2`, 0 steps) | **Lean-checked** (conditional on `HasRankRaw`) |
| 2 | `(0,1,2,3,4,5)/2` | `(2,5,6)/1` | B | `HasRankRaw → α = ω^ω < narrowSup 5` (`TailAvoid234 U2`, 1 step) | **Lean-checked** (conditional on `HasRankRaw`) |
| 3 | `(0,1,2,3,4,5)/2` | `(3,5,6)/1` | C | `ω^ω ≤ α` (14 rule-5 steps to 15-row limit; `#3 ≤ #9` by computation) | **Lean-checked** lower bound; upper bound **open** |
| 4 | `(0,1,2,3,4,5)/2` | `(4,5,6)/1` | C | `↔ #6 ↔ #8 ↔ lim4` (6-row limit); `ω^ω ≤ #9 ≤ #4 ≤ #10` | **Lean-checked** equiv & bounds; upper bound **open** |
| 5 | `(0,1,2,3,4,5)/2` | `(0,1,5,6)/1` | B | `HasRankRaw → α = ω^ω < narrowSup 5` (`TailAvoid234 U2`, 0 steps) | **Lean-checked** (conditional on `HasRankRaw`) |
| 6 | `(0,1,2,3,4,5)/2` | `(2,3,5,6)/1` | C | `↔ #4 ↔ #8 ↔ lim4` | **Lean-checked** equiv & bounds; upper bound **open** |
| 7 | `(0,1,2,3,4,5)/2` | `(2,3,4,5,6)/2` | C | `↔ lim7` (width-6 analogue of `AboveStarts.top`); `ω^ω ≤ #10 ≤ #7` | **Lean-checked** equiv & bounds; upper bound **open** |
| 8 | `(0,1,2,3,4,5)/2` | `(0,1,2,3,5,6)/2` | C | `↔ #4 ↔ #6 ↔ lim4` | **Lean-checked** equiv & bounds; upper bound **open** |
| 9 | `(0,1,2,3,4,5)/2` | `(0,1,2,3,5,6)/3` | C | 5-row limit (`a = 3`); `ω^ω ≤ #9 ≤ #4` | **Lean-checked** bounds; upper bound **open** |
| 10 | `(0,1,2,3,4,5)/2` | `(0,1,2,4,5,6)/3` | C | 5-row limit (`a = 4`); `ω^ω ≤ #8 ≤ #10 ≤ #7` | **Lean-checked** bounds; upper bound **open** |
| 11 | `(0,1,2,3,4,5)/2` | `(0,1,3,4,5,6)/3` | C | `ω^ω ≤ α` (13 steps to 8-row limit by computation) | **Lean-checked** lower bound; upper bound **open** |
| 12 | `(0,1,2,3,4,5)/3` | `(1,5,6)/1` | B | `HasRankRaw → α = ω < narrowSup 5` (`TailAvoid234 U3`, 0 steps) | **Lean-checked** (conditional on `HasRankRaw`) |
| 13 | `(0,1,2,3,4,5)/3` | `(2,5,6)/1` | B | `HasRankRaw → α = ω < narrowSup 5` (`TailAvoid234 U3`, 1 step) | **Lean-checked** (conditional on `HasRankRaw`) |
| 14 | `(0,1,2,3,4,5)/3` | `(3,5,6)/1` | A | Unconditionally ranked, `α ≤ ω^2 < narrowSup 5` (`m = 0` call of `#21`) | **Lean-checked** (unconditional) |
| 15 | `(0,1,2,3,4,5)/3` | `(4,5,6)/1` | A | Exact rank `ω^2 < narrowSup 5` (1 rule-5 step to `#21`) | **Lean-checked** (unconditional) |
| 16 | `(0,1,2,3,4,5)/3` | `(0,1,5,6)/1` | B | `HasRankRaw → α = ω < narrowSup 5` (`TailAvoid234 U3`, 0 steps) | **Lean-checked** (conditional on `HasRankRaw`) |
| 17 | `(0,1,2,3,4,5)/3` | `(2,3,5,6)/1` | C | `↔ #20 ↔ lim17` (11-row limit extending `#21`) | **Lean-checked** equiv; rank **open** |
| 18 | `(0,1,2,3,4,5)/3` | `(3,4,5,6)/1` | A | Exact rank `ω^ω = startRank 1 < narrowSup 5` (from `startTape 1`) | **Lean-checked** (unconditional) |
| 19 | `(0,1,2,3,4,5)/3` | `(2,3,4,5,6)/2` | C | `↔ lim19` (width-6 analogue of `AboveStarts.top`); `ω^ω ≤ #19` | **Lean-checked** equiv & lower bound; upper bound **open** |
| 20 | `(0,1,2,3,4,5)/3` | `(0,1,2,3,5,6)/2` | C | `↔ #17 ↔ lim17` | **Lean-checked** equiv; rank **open** |
| 21 | `(0,1,2,3,4,5)/3` | `(0,1,2,3,5,6)/3` | A | Exact rank `ω^2 < narrowSup 5` (`= ReflectionCertificates.Converse.twoLeaf`) | **Lean-checked** (unconditional) |
| 22 | `(0,1,2,3,4,5)/3` | `(0,1,2,4,5,6)/3` | A | Exact rank `ω^ω = startRank 1 < narrowSup 5` (1 step from `#18`) | **Lean-checked** (unconditional) |
| 23 | `(0,1,2,3,4,5)/3` | `(0,1,3,4,5,6)/3` | C | `↔ lim23` (7-row limit) | **Lean-checked** equiv; rank **open** |

---

## 3. Structural Obstruction for the Remaining 9 Limit Tapes (Group C)

Why did the `rules.py` reachability search from `startTape k`, `above = S(2,3,4,5)(2,3,4,5,6)`, and `link` fail on all 9 limit tapes of Group C?

- **Prefix lock at row 4 (hand proof):** Every tape in Group C has row 4 equal to `(0,1,2,3,4,5)/2` or `(0,1,2,3,4,5)/3` (length 6). By contrast, `startTape k`, `above`, `floor`, and `link` all have row 4 equal to `(2,3,4,5)/1` (length 4, not suitable). No `copied` or `fullcomp` step on a tape of length $> 4$ starting with `S5 ++ [(2,3,4,5)/1]` can modify row 4 without first cutting down to `startTape 1 = S5 ++ [(2,3,4,5)/1]`, whose rank is only $\omega^\omega$. Therefore, **literal reachability from `S(2,3,4,5)/1`-prefixed width-5 tapes can never bound any Group C tape of rank $> \omega^\omega$**.
- **Mirror of `AboveStarts.top`:** `lim7` and `lim19` are identical to `AboveStarts.top` on rows 0, 1, 2, 4, 5, 6 and differ only at row 3 (`(0,1,2,3,4,5)/2` or `/3` instead of `(2,3,4,5)/1`). Bounding the 9 Group C limit tapes by `narrowSup 5` therefore requires either:
  1. a direct rank calculation / order-preserving simulation (comparing `(0,1,2,3,4,5)/2` or `/3` at row 3 against `(2,3,4,5)/1` at row 3, e.g. showing `rank(lim7)` and `rank(lim19)` are $\le \text{rank}(\text{above}) < \text{narrowSup } 5$), or
  2. a width-5 ancestor whose `M`-reduction enters the `S5 ++ [(0,1,2,3,4,5)/2 or /3]` branch at a higher rank than `ribbonTape` / `startTape 1`.

---

## 4. Verbatim `#print axioms` Output

From `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWideSideFiveRows.lean` (exit code 0, zero warnings):

```text
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.del_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.limit_le_narrowSup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.groupA_all_lt_narrowSup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tailAvoid234_rank_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.groupB_all_lt_narrowSup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape4_iff_lim4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape17_iff_lim17' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape7_iff_lim7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape19_iff_lim19' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape23_iff_lim23' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape10_ge_tape8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape7_ge_tape10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape4_ge_tape9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape19_ge_omega_pow_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.groupC_u2_ge_omega_pow_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
