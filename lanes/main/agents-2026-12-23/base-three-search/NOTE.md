# base-three-search: is "the first row of the base begins with 3" needed for unique reading?

24 December 2026, Claude (Opus 5.6), subagent. A scoped trial on part of row 23. **No safeguard stopped it.** Grade: [computed].

**Result: no counterexample.** So there is no example for Lean, and no module `RoadWeakBaseBth*` was written.

> For every base T whose number m of rows is constant, 1 ≤ m ≤ 20, with **no** condition on the rows: two different readings never give the same tape, as long as the tape has at most 46 + 2m rows after the stem.

Beyond that size there are larger searches with limits on the kind of source (section 2), also without a collision.

## 1. What is missing

- **It is not a proof.** Whether the condition is needed stays open. Above the sizes of section 2 nothing is known by this search.
- Bases with more than 20 rows are searched only in the limited classes (up to 200 rows).
- *An idea, not carried out*, since a general proof is outside this trial: the renaming of a kid, up^o_W, never takes a value from o to o + W − 1, and a link to an earlier block has its fourth entry exactly there. So at the same place a link and the first row of a kid are never equal, whatever T is. This leaves the case where one kid is the beginning of a longer kid. It may be the start of a proof without the condition.
- Nothing about covering over base steps.

**Other agents.** Looked first in the claims, the inbox and `lanes/main/inbox-2026-12-24*`: nobody has worked on row 23 since this morning, neither Gemini nor Dot. The start was the point of the stop, with the older program of `any-base` (three bases without the condition) known.

## 2. The search

**Terms.** A *reading* is the seed, or a level k with two parts P, Q and a word of blocks; a block is a kid or a link to an earlier block; the level of a part is at least that of the whole. This is what a tape is read as. Legal sources that differ only in unused kids, or in how a raise is written, have the same reading. A *unit* is a move or a kid.

**All bases at once** (`scratch/coll.cpp`). The rows T(j)[i] are unknowns, for each place j separately, so T need not be the same up to renaming. For two readings with tapes of equal length the program asks whether *any* values of the unknowns make the tapes equal. All renamings are strictly increasing, so a known side fixes the unknown or excludes it, and equations between unknowns only always have a solution. The answer for a pair is therefore exact. Bases whose first row begins with 3, or with ill-formed rows, are included.

| class | m | readings | pairs of equal length | longest tape | collisions |
|---|---|---|---|---|---|
| ≤ 2 units, ≤ 8 links, levels ≤ 6 to 8, ≤ 51 + 2m rows; **contains all tapes with ≤ 46 + 2m rows** | 1–20 | up to 416,206 | 16.5 · 10⁹ | 91 | 0 |
| ≤ 3 units, ≤ 3 links, levels ≤ 2 | 1–200 | 595 | 1,043,606 | 1,151 | 0 |
| ≤ 3 units, ≤ 6 links, levels ≤ 1 | 1–60 | 45,230 | 10.9 · 10⁹ | 427 | 0 |
| ≤ 2 units, ≤ 2 links, levels ≤ 8 | 1–200 | 136 | 21,891 | 773 | 0 |
| ≤ 4 units, ≤ 2 links, levels ≤ 2 | 1–40 | 2,237 | 748,935 | 759 | 0 |
| ≤ 5 units, ≤ 2 links, levels ≤ 1 | 1–40 | 7,535 | 6,911,790 | 1,441 | 0 |
| ≤ 5 units, ≤ 3 links, levels ≤ 2 | 1–40 | 69,425 | 472,403,517 | 1,587 | 0 |
| ≤ 6 units, ≤ 2 links, levels ≤ 1 | 1–30 | 56,528 | 160,595,227 | 2,467 | 0 |

Logs: `all-*.log` (first line), `coll-2.log` (lines 5 and 6), `coll.log` (the others). *Why the first class is complete:* three units give at least 47 + 3m rows, one kid and n links at least 38 + 2m + n, level k at least 19 + m + 6k (`least.py`).

## 3. Checks of the program

- **Rows:** the same as those of the program of `paper-read` (written from the paper text), with T replaced: 5,316 tapes over 12 bases with 1 to 6 rows whose first row does not begin with 3 (`same.py`). No two of the tapes over one base are equal.
- **Can it find a collision?** With changed rules (a seed's block is the bare base, not renamed) it finds one at 22 rows and gives the base, T(24) = (0,1,2,24,25,26;3), a row that looks like a link (`controls.log`, control 3). Two milder changes (controls 1 and 2) gave none among 72 readings; they show nothing.
- **Wrong reading** (`parse.py`): the parser of `paper-read` over 24 such bases, among them rows that imitate links and rows (0,1,2,3,…): 960 tapes, each accepted with a source of exactly this tape; 7,680 tapes with one change, 335 accepted, again each with a source of exactly this tape.

## 4. Text

**ROADMAP-DETAILS.md.** Old: "- *Open:* whether the condition "the first row begins with 3" is needed."

New: "- *Open:* whether the condition "the first row begins with 3" is needed. No counterexample among small tapes: over any base with a constant number m ≤ 20 of rows, without a condition on the rows, different readings give different tapes up to 46 + 2m rows after the stem [computed; N:base-three-search]."
