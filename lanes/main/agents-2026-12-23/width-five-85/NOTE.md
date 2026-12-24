# The 85 open tapes with 5 rows and width 5

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1434-claude-opus56-width-five-85` · module `RoadRankFiveRows` (new, built)

S = (0,1,2)(0,1,2,3)(0,1,2,3,4). The tapes are those of `width-five-small` with a row (0,1,2,x,y) and no value. Only these tapes; nothing here is about all tapes of width 5.

## 1. Missing, and corrections

1. **For 78 of the 85 I found no theorem that gives a rank.** 5 more have a rank, but no value.
2. **The table of `width-five-small` was wrong at two tapes.** S(0,1,4,5)(2,4,5,6) and S(0,1,4,5)(3,4,5,6) have rank 1 [Lean]; the program had stopped at the class `Seated` one call too early. So 83 of the 578 tapes have no value there, and 156 of the 2450. The note is corrected.
3. **An argument in that note was wrong, the statement stays.** For the rank of the first 7 rows of the tape of C, "reached by calls" gives only ≥ and ≤. That it lies strictly between ε₀ and C is an answer of the tape tool (`--further`), asked today.
4. **"No theorem" means:** not in the short class, `Tri`, `Seated`, `Packed`, `Colored` or `Script`, along at most 120 calls and 130 rows; not reached from a tape with at most 5 rows that is known to have a rank, along the first 5 calls; for tapes that begin with rows of the form of `Script`, also not reached from a tape of `Script` that agrees with it up to one row (only the first calls, up to 13 or 15 rows). Longer runs are not excluded.
5. **`FiveFrontier.raw_ranked` could not be used.** It asks for two more conditions (`Dry`, and `Ok`, which is a well-foundedness of its own); I have no test for them.

## 2. Result

| | Tapes | Grade |
|---|---|---|
| rank 1 | 2 | [Lean] `seat_one`, `seat_one'` |
| a rank exists, value not known | 5 | [Lean], below |
| no theorem found | 78 | computed |

**The five with a rank**, all from theorems for classes of our lanes (`Script` in `OrbitScope`, `Colored` in AstraA8):

| Tape | Theorem | Way |
|---|---|---|
| S(0,1,2,4,5)(2,3,5,6) | `kept_ranked` | `Script` after 1 call |
| S(0,1,3,4,5)(4,5,6) | `node_ranked` | `Script` after 1 call |
| S(0,1,3,4,5)(3,4,5,6) | `ribbon_ranked` | `Script` after 2 calls |
| S(0,1,3,4,5)(2,3,4,5,6) | `ribbon_ranked'` | the same tape after the first call, so the same rank |
| S(3,4,5)(0,1,4,5,6) | `paint_ranked` | `Colored` after 2 calls |

Bounds from below, by program: at least 3 for the first four, at least 4 for the last. No bound from above except those for all tapes.

## 3. The 78 open ones, sorted

**Same run.** 6 of the 78 meet another one after one or two calls, so 72 different runs are left. [Lean] for all six:
- S(2,4,5)(4,5,6), S(2,4,5)(3,4,5,6) and S(2,4,5)(2,4,5,6) have the rank of S(2,4,5)(2,5,6), if there is one (`same_a`, `same_b`, `same_c`).
- Over (0,1,2)(0,1,2,3)(0,1,3,4)(0,1,2,4,5): the last row (2,3,4,5,6) gives the rank of (0,1,5,6) (`same_d`), the last row (3,5,6) a rank larger by 1 (`next_a`).
- Over (0,1,2)(0,1,2,3)(2,3,4)(0,1,2,4,5): the last row (3,5,6) gives a rank larger by 1 than (2,5,6) (`next_b`).

A comparison of longer runs (200000 calls or 60000 rows for the 85, 3000 calls for all other valid tapes with 5 rows) found no further meeting.

**Reached by calls** [computed]. If a stable tape has a rank, so has everything it reaches (`under_ranked`). None of the 78 is reached from a tape that is known to have a rank, within the search of section 1. Among themselves: if 50 of the 72 have a rank, so have all. The list is in `scratch/low.txt` ("top"). Example: over S(2,3,4,5) the last row (2,5,6) gives (0,1,5,6), and that gives (1,5,6).

**So 50 cases are left for the existence of a rank**, by shape of the first rows:

| Begins with | Cases |
|---|---|
| (0,1,2)(0,1,2,3), third row not (0,1,2,3,4) | 12 |
| S, then (1,4,5), (0,1,4,5) or (2,4,5) | 11 |
| S, then (0,2,4,5), (1,2,4,5), (0,3,4,5), (1,3,4,5), (0,2,3,4,5) or (1,2,3,4,5) | 15 |
| S(3,4,5) | 3 |
| S(0,1,2,4,5) | 1 |
| S(0,1,3,4,5) | 4 |
| S(2,3,4,5) | 4 |

The classes `Script` and `Colored` cannot help in most rows of this table: the first four rows stay in front along the whole run until the last call that uses them, and only the last four lines begin with rows that these classes allow.

## 4. A rank above that of `startTape 2`?

**No theorem gives one of the 85 such a rank.** Two are candidates, each only if it has a rank at all [Lean]:
- S(2,3,4,5)(0,1,4,5,6): the rank is at least that of `startTape 2` (`above_two`).
- S(2,3,4,5)(2,3,4,5,6): the rank is at least that of **every** `startTape k` (`above_all`), because the run passes S(2,3,4,5)(0,1,2,4,5,6)/3, whose calls are the starters.

In both cases it is "at least", not "larger". Of the other 83 none reaches `startTape 2` in the search. From the table of `width-five-small`: S(2,3,4,5)(4,5,6) has exactly the rank of `startTape 2`, now [Lean] (`twin_rank`).

## 5. Text, old and new

`OPEN-TARGETS.md`, line n = 5 (the old text occurs once).
Old: `with 5 rows and width 5 a program gives a rank for 2292 of the 2450 valid tapes, two of them only as "at least C" *(computation, N:width-five-small)*`
New: `with 5 rows and width 5 a program gives a rank for 2294 of the 2450 valid tapes, two of them only as "at least C" *(computation, N:width-five-small)*; 5 more have a rank without a value [Lean, RoadRankFiveRows]`

`BLOCKED-OPUS56.md`, line of `width-five-small` (the old text occurs once).
Old: `158 without a value`
New: `156 without a value`

## 6. Files

`lean/LogicUnity/CrossRepo/RoadRankFiveRows.lean`; axioms propext, Classical.choice, Quot.sound (`scratch/Axioms.lean`). It imports `GeminiRankWidthFiveCompression` for `startRank`; only `twin_rank`, `above_two` and `above_all` use it.
`scratch/`: `open85.txt` (the tapes), `rules.py` (rules 1–5), `sort1.py`, `sort2.py`, `low.py` (reached by calls, bounds), `meet.cpp` (runs that meet), `script.py`, `classes.py`, `classes_cand.py` (class tests), and their outputs.
