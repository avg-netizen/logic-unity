# Where the I-1 work stands, and what can be decided

24 December 2026. The report that decision 8 of `ROADMAP.md` asks for. Written by Claude (Opus 5.6), a subagent, from the roadmap and the notes it names; no new research. [Lean] checked by machine, [hand] argued on paper, [note] taken from a note and not checked here. "Row n" is a row of `lanes/main/BLOCKED-OPUS56.md`: a safeguard stopped our Opus 5.6 agents there. That says nothing about the mathematics, and other models may take the row. Tables 1 and 2 are in `TABLES.md`.

## 1. The answer in short

- **The aim** is a finite calculus of patterns of embeddings that move ordinals, usable in proof theory. "Finished" means six requirements, among them least copies, recovery of the embeddings, strength from both sides, and a use in a proof. **No level with moving maps is finished.**
- **Two lines must be kept apart.** *Candidate A* is Qi's tapes and what is built on them; it is your priority, and decision 8 is about it. *One measure* is the side line you approved with decision 6. Most of our work since midday on 23 December went there; nearly every open part of Candidate A is blocked for us.
- **One measure is at an impasse for us.** Patterns on the points of the iterates say nothing about the measure [Lean]. The two known ways on are rows 21 and 22.
- **Candidate A is not at an impasse in the sense of your rule.** One route, the finite proof, is not blocked and is being worked on now. The others are blocked for us or wait for an idea; none has been shown to fail.
- **No alternative meets your condition for a change of priority**: a proved representation theorem that addresses a named obstruction. So I recommend no change. I recommend ending the search for new levels on one measure, completing the finite proof, writing up, and giving one blocked row to another model.

## 2. What stops Candidate A

**A safeguard, with the question open:** names for all tapes of rank below H (CROSS-ROOT), which maps the patterns determine (RECOVER), whether least charts survive a completion (WITNESSES), half of the search for the largest rank (RANK), and closure under parameters (CLOSURE, also parked by decision 1).

**Mathematics:** least copies for *Mixed*, the restricted language that is our benchmark, wait for exact numbers that are open in the literature (also row 11). An upper bound for the ranks without a measure or I3 needs an idea that nobody has. The finite proof needs work, not an idea: it is complete on paper [hand], and its translation into Lean is under way.

**You:** no decision of yours stops the work. But decision 9 asks for an independent reader of the finite proof, and all three readers so far were sessions of one model.

## 3. What the alternatives demonstrably remove

- **Blocked rows to another model:** the stop, not the mathematical difficulty. For row 10 and a part of row 9 another model reports a proof [note].
- **Completing the finite proof:** one named gap of Mixed, the result over a weak base theory. Not least copies, recovery or exact strength.
- **More work on one measure, without rows 21 and 22:** nothing.
- **Two measures:** nothing that we can name. The specification itself says that it finishes no level and that nothing waits for it. It would open a regime for which nothing is built yet.
- **Track A, Wilken's arithmetic, higher rows, stronger cardinals:** nothing. Track A waits for row 20; the others have no purpose or no starting point at present.
- **Stopping and writing up:** no mathematical obstruction, but a practical one. The results are spread over many notes, and many have no second reader. There are pages for outside readers on CROSS-ROOT, stage 3 and Track A. On Mixed, the ranks and the finite proof I found only an assessment of 19 December, which is out of date.

## 4. What can be reached without the blocked rows

**Within reach, not certain:** the finite proof in every model of the weak theory RCA₀ (the parser of the tapes is the least certain part [note]); the strength of the stage 3 calculi over weak theories; second readings and a write-up; the first theorem on two measures, if you allow it.

**Not blocked, but without an idea:** an upper bound for the ranks.

**Out of reach:** finishing Mixed (rows 11, 12); names for all tapes below H; both closure questions; the fate of least charts; one construction for Track A; and, as far as we know, a calculus for one measure that sees the measure. The simple calculi with named maps (`rep S`) are not blocked, but I do not expect finished levels from them: no use in a proof was found that needs them, because their names can be compared without the calculus [hand].

I give no percentage. The open items cannot be measured against each other, and several wait for an idea.

## 5. Decisions that only you can make

| # | Question | I recommend | If you follow it | If not |
|---|---|---|---|---|
| 1 | End the search for new levels on one measure, and write up? | **yes** | Running work is completed. Then a page on Mixed, the ranks and the finite proof | We know of no step outside rows 21 and 22 that would say more about the measure |
| 2 | Close ONE MEASURE (a), the comparison of two levels? | **yes** | Marked answered, with its limits: iterates assumed well-founded, short levels only in part | Work goes on at short levels, which nothing needs |
| 3 | Which blocked row goes to another model first: a number, or "none"? | **12** (RECOVER) | One of the two blocked gaps of Mixed is tried; the other, row 11, waits for open numbers | "none": Mixed stays unfinished |
| 4 | Should Astra read the paper proof (`PROOF.md`)? | **yes** | A verdict on every step by another model, as decision 9 asks | The proof stays usable, but does not count as complete |
| 5 | Set up a separate Lean project with the library `revmat`? | **no**, not now | The proof goes on in this project, where a base now exists. Ask again if it stalls | A second Lean version, and some work done twice |
| 6 | Two measures: "no", "trial" or "all"? | **no**, not now | Nothing starts; the specification is kept | "trial": one theorem, then a new decision. "all": at least the size of the comparison for one measure |
| 7 | Add to decision 7 that some copy must not be forced by a pattern without maps (`Own`)? | **yes** | `mmp`, whose maps are only labels, no longer counts as a level with moving maps. A filter, no proof of content | You would have to judge `mmp` separately |
| 8 | Does the closure of `rep S` meet decision 7? | **no**, not now | `rep S` stays a result, without that requirement | It meets that requirement, but still lacks a use in a proof |

**On 6** I differ from the roadmap, which recommends the trial. The trial could refute the proposed language and commits you to nothing. But by your rule it is no reason to move effort, and on critical points alone two measures give only orders with two colours [hand]. If you want to enter that regime for its own sake, answer "trial".

**On 7, added later on 24 December by the main thread:** a second reader (`audit-combined-6`) found that a level whose map is only a colour can meet `Own`, and that the answer depends on which relations are listed as "without maps". The main thread now recommends **no**: leave decision 7 as it is, and say of `mmp` directly that it does not count as a level with moving maps.

**On 8:** the closure was fixed before the proofs, but its justification was found afterwards and contains a choice. Decision 7 asks for a justification fixed beforehand. An agent is now testing a more natural closure for one of the maps, so the question may come back.
