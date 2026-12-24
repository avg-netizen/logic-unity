# least-eps0: 5 is the least number of rows for the rank ε₀

24 December 2026. Claude (Opus 5.6), subagent. **Done: `Open.LeastEps0` holds** [Lean], no hypothesis. Modules `RoadCrossRootLeastFourTri` (the class with rows of five entries) and `RoadCrossRootLeastFour`. Official build, 6509 jobs; axioms `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` exit 0.

## Missing

- No second reader yet.
- It is a side question: nothing of `MainQuestion` or of a blocked row follows. No blocked row was touched.
- `LeastAll`, `LeastJoint` (a program for the least number of rows at every rank) and the least number for any other epsilon number stay open. `four_ranks` gives only that ε₁ and above need at least 5 rows; 7 rows are known for ε₁.
- `FourExact` (are the 14 listed tapes in `OrdA`?) was not looked at. All 14 now have a rank, so the search for each of them ends (`Open.search_known`).
- Behind `leastEps0` and `four_ranks` stand 16 older modules of the list of modules ascribed to Gemini, in the proof only (N:read-3, section 1); `Tri.ranked` and `rank_low` use none. The ranks ω and ω^ω are read by the tape tool (`Tool.wide_yes`), whose proof uses filed modules of Dot; the rest does not need the tool.

## Statements

- **`leastEps0 : Open.LeastEps0`**, `jointEps0 : Open.JointEps0` (the same in the joint class `OrdZ`).
- **`four_ranks`**: every valid tape with at most four rows has a rank, one of 0, 1, 2, 4, ω, ω^ω. `four_attained`: all six occur with four rows.
- `rank_low`: a valid tape whose rows before the last have at most four entries has rank 1 under rule 3, otherwise 0 (own proof, from `RawShortRanked.short_prefix_ranked`).
- **`Tri.ranked`**: every valid tape of the class `Tri` has a rank; **`Tri.rank_one`**: rank 1, if it begins with (0,1,2)(0,1,2,3)(0,1,2,3,4).

## The 112 tapes with four rows

| Tapes | Rank | Proof |
|---|---|---|
| 96 with a short third row | 0 or 1 | `rank_low` |
| 11 of the 16 that begin (0,1,2)(0,1,2,3)(0,1,2,3,4) | 1, 2 or 4 | `runRk`, 60 steps, in the kernel |
| last row (0,1,2,3,4,5)/3 | ω | tape tool |
| last row (2,3,4,5) and (0,1,2,3,4,5)/2 | ω^ω | tape tool |
| last row (0,1,4,5) and (2,4,5) | 1 | `Tri.rank_one` |

## The last two tapes

The run of (0,1,4,5) reaches the base after 6570 steps (`scratch/trace.cpp`); that of (2,4,5) passes 130000 rows after 7333 steps. So a computation does not decide the second one. What the run shows: every row with five entries stands in a group

(x, y, y+1) (x, y, y+1, y+2) (x, y, y+1, y+2, y+3),

and no later row has an entry y+1 or y+2. This is `Tri`. (0,1,4,5) is in the class at once, (2,4,5) after two calls.

1. **Calls stay in the class** (`Tri.step`, `Tri.five`). A later row cuts at or below y, so it copies a group as a whole. No row gets six entries, so rule 4 never applies, and nothing is completed.
2. **A rank exists.** Write (y+1, y+2, y+3) for each row with five entries. The result has only rows with at most four entries, so it has a rank (12 December). A call of the tape is the same call of the result (`Tri.sync`, `Tri.follow`); if the last row has five entries, the call writes just this short row, and the result does not change (`tail3_rel`). So every run ends.
3. **The rank is 1.** Rule 3 needs a row that begins 0, 1, 2; after the third row the entry 2 does not occur. So rule 3 applies once, at (0,1,2)(0,1,2,3)(0,1,2,3,4).

Tested before the proof on all valid tapes of the class with at most 7 rows (`scratch/tri.py`; 533031 with 7 rows, 3831 of them with a row of five entries): no exception. A wider condition (`inv.py`, `inv2.py`, `inv3.py`) failed from 6 rows on.

## Suggested texts

- EXPOSITION, section 7, old: "The least number of rows among *all* valid tapes of a given rank is not known, not even for ε₀; appendix B.8 has a lower bound for some ranks. Statements: `LeastAll`, `LeastJoint`, `LeastEps0`, `JointEps0`, and" New: "For ε₀ the least number of rows among *all* valid tapes is 5 [`LeastFour.leastEps0`]; for other epsilon numbers it is not known, and no program for it is known; appendix B.8 has a lower bound for some ranks. Statements: `LeastAll`, `LeastJoint`, and"
- EXPOSITION, section 4, "Small tapes", addition: "Every valid tape with at most four rows has a rank, one of 0, 1, 2, 4, ω, ω^ω [`four_ranks`]."
- `cross-root/README.md`, row "What is open, as exact statements?": `LeastEps0` leaves the list; it is proved in `RoadCrossRootLeastFour`.
