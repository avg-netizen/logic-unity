# Tapes of width 5 with few rows: a table of ranks

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1401-claude-opus56-width-five-small`

**Computation, not a theorem.** Width 5: all rows have at most 5 entries. Only tapes with at most 5 rows; nothing here is about all tapes of width 5 or about U.

## 1. Missing, and corrections

1. **156 of the 2450 valid tapes with 5 rows and width 5 have no value here** (corrected; first 158, see `width-five-85`): 83 of the 578 with a row (0,1,2,x,y), and 73 of the 1872 without one. For the 73 only the existence of a rank is missing: if there is one, it is 0 (`GeminiRankNoSuccCollapse.noSuccRow_rank_zero`, Gemini; statement read, proof not).
2. **Two ranks have only a bound** (≥ C), and two only a name (section 3).
3. **Six rows were not run** (100450 tapes).
4. **The shape of the open tapes in `check-rank-width/NOTE.md`, section 4, has one condition too many.** In a valid tape a row of length 5 always has step 2. So "a row of length 5 with step at least 1" follows from "a row (0,1,2,x,y)". What is open at width 5 are the tapes with a row (0,1,2,x,y); for those without one the value is settled (0), the existence of a rank is not.
5. The run program and the reading of its output are not proved. The ranks taken from the tape tool are proved for the end tape; the step back to the first tape (rank = rank of the end + uses of rule 3) is by the program.

## 2. What was there before

No table of ranks by width was found. With at most 4 rows everything is settled by a theorem: `four_ranks` (note `least-eps0`), the ranks are 0, 1, 2, 4, ω, ω^ω. So the first open tapes have 5 rows. `census/` has all tapes with up to 6 rows by class, not by rank or width.

## 3. Table: 5 rows, width 5, with a row (0,1,2,x,y)

S = (0,1,2)(0,1,2,3)(0,1,2,3,4).

| Rank | Tapes | From | Example (all of them if at most 2) |
|---|---|---|---|
| 1 | 348 | 260 `rank_low`, 67 `Tri.rank_one`/`Tri.ranked`, 19 run, 2 `RoadRankFiveRows` | |
| 2 | 70 | 64 `rank_low`, 5 `Tri`, 1 run | |
| 3 | 4 | `rank_low` | |
| 4 | 28 | 26 `rank_low`, 1 `Tri`, 1 run | |
| 5 | 1 | `rank_low` | |
| 8 | 3 | `rank_low` | |
| 16 | 1 | `rank_low` | |
| 256 | 2 | run | (0,1,2)(0,1,2,3)(2,3,4)(0,1,2,4,5)(0,1,4,5,6), and with (0,1,3,4) as third row |
| 257 | 1 | run | S(0,1,2,4,5)(0,1,4,5,6) |
| ω^ω | 26 | tool | |
| ω^ω + 1 | 1 | tool | S(2,3,4,5)(0,1,2,5,6) |
| ω^ω·2 | 1 | tool | (0,1,2)(0,1,2,3)(0,3,4)(0,1,2,4,5)(2,4,5,6) |
| ω^(ω·2) | 1 | tool | the same with (1,3,4) as third row |
| ω^(ω^ω) | 2 | tool | the same with (0,1,3,4) or (2,3,4) as third row |
| ε₀ | 2 | tool | S(0,1,2,4,5)(2,3,4,5,6) (known: `seed_rank`), S(0,1,2,4,5)(2,4,5,6) |
| the rank of the first 7 rows of the tape of C | 2 | tool, as the name "chain 0, cut 7" | S(2,3,4,5)(3,5,6), S(0,1,3,4,5)(3,5,6) |
| ≥ C, value not known | 2 | `two_ranked`, `coreBound_le_startRank` | S(2,3,4,5)(2,3,5,6), S(2,3,4,5)(4,5,6) |
| no value | 83 | | 60 run too long, 23 end at a limit tape without an answer of the tool; 5 of the 83 have a rank (`width-five-85`) |

Without such a row: 1799 have rank 0 (1764 `rank_low`, 28 run, 7 tool), 73 no value.

"Run": the program follows the calls to the base. "Tool": the run ends at a limit tape, and `tape-tool` gives the rank of that tape. `rank_low` and `Tri` are in `RoadCrossRootLeastFour`, `RoadCrossRootLeastFourTri`; the program checks that the tape, or one on its run, is in the class.

The rank of the first 7 rows of the tape of C lies strictly between ε₀ and C: the first 6 rows have rank ε₀, the 8 rows rank C, and the tape tool answers "greater" and "less" (`--further`). (An earlier version argued by calls only; that gives ≥ and ≤, not more.) No closed form was found in the notes.

S(2,3,4,5)(2,3,5,6) is `startTape 2`. S(2,3,4,5)(4,5,6) runs to the same limit tape without use of rule 3, so by the program it has the same rank.

## 4. Largest rank and smallest open tape

**Largest rank found:** that of `startTape 2`, at least C (known before; its value is open). Among the tapes with a rank given exactly: "chain 0, cut 7", between ε₀ and C.

**Smallest tape without an answer** (fewest rows, then fewest entries, then rows in alphabetical order; 18 entries, 13 tapes of this shape have as many):

    (0,1,2)(0,1,2,3)(0,1,2,3,4)(1,4,5)(2,5,6)

- *The run does not end within the budget.* After 264345 calls it has more than 6 million rows; no limit tape, no use of rule 3 and no repetition so far. This does not say that it never ends.
- *Classes.* It is not in the recursive class (tool). For `OrdZ`, `OrdK`, `OrdP`, `OrdW` and `OrdA` the tool has not decided it (limit 200 s and 6 GB for each class). It is not in the classes `Tri`, `Seated`, `Packed`, `Colored`, and not one with only short rows before the last (checked by program or by reading the definition); at the calls where the program tested, the run had not entered `Tri`, `Seated` or the short class.
- *Existence.* I found no theorem that gives it a rank. It contains (0,1,2,x,y), so the collapse to 0 does not apply. Not excluded: that it is reached by calls from some tape known to have a rank.
- So what is missing first is that a rank exists at all; a value would need this and a class that contains the tape or a limit tape on its run.

## 5. Checks

- Width 4, runs without class tests: 3 to 6 rows, all 8162 runs that end give rank 0; the others stop at the budget. The theorem says 0 or 1 (`short_prefix_rank_le_one`).
- Width 5, 5 rows, with and without class tests: 1926 runs end at the base without them, no different rank.
- Against the run of the census (other program state, same source): no different rank where both end.
- Known tapes: S(2,3,4,5) gives ω^ω (`four_ranks`), S(0,1,2,4,5)(2,3,4,5,6) gives ε₀ (`seed_rank`); the finite ranks for 4 rows are 0, 1, 2, 4.
- Larger budgets (87 tapes to at least 1.5 million rows, 17 tapes to 10^8 calls) gave no further answer.

## 6. Files

`scratch/w5.cpp` (from `census/scratch/fast.cpp`), `e3.txt`, `e4.txt`, `e5.txt` (runs), `lim5.txt`, `lim5.out` (questions to the tool and answers), `one.out` (the tool on the tape of section 4), `table.py`, `table5.txt` (one line per tape: with such a row or not, rank, source, tape; `N7` is the name above), `under.py` (rules 1–5 written again; which limit tapes are reached from the starters), `cross.py`.

## 7. Text, old and new

`check-rank-width/NOTE.md`, section 4, "Shape" (the old text occurs once).
Old: `a tape of infinite rank has a row of length 5 with step at least 1`
New: `a tape of infinite rank has a row of length 5 (in a valid tape its step is always 2, so this adds nothing to the first condition)`
