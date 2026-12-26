# Foothills, 26 December 2026: what to do next, and what to pass on

Written by the coordinator at the end of the working time (04:51 to 13:06). Nothing here touches the systems E and I, the tapes, or orders 2 and 3; those stay as listed in `lanes/main/BLOCKED-OPUS56.md`.
[Lean] = in Lean, statement and axioms looked at by the coordinator; [hand] = proof on paper; [tested] = by program only.

## 1. Ideas for the stalled summits, ranked by expected use

| | Idea | For which summit | Where | State |
|---|---|---|---|---|
| 1 | **Medians and clean cuts.** (a) If the pointwise median of three copies is again a copy, tuples of 2r+1 points decide S = K. (b) If S is a clean cut (the picture of points on both sides depends on the upper ones through finitely many views, composed in a finite semigroup), then S = K. First question for E and I: does (a) or (b) hold there? | E, I | `E/NOTE-4.md`; `RoadFoothillTest.{par_iff_small,par_iff_few,bound_median}`, `RoadFoothillCuts.par_of_cuts` | theorems [Lean]; not tried on E or I |
| 2 | **Ranks without ordinals.** Three facts about normal elements give the exact rank: a normal element is at most itself; a step from something at most t leads to something at most some r < t; each s < t is passed by steps. Used for the hydra with any labels, for words without limits (first form) and, by hand, for the table {1}/{0}. | ranks of tapes, RANK (W) | `N/PASSING.md`; `RoadCrossRootFoothillPass`, `…PassValue` | [Lean] |
| 3 | **Compare by translation, one step at a time.** Do not compare finished values. Guess a translation T of words; test only that steps go down and that nothing is left out. The first failing word shows which clause is wrong. | any two systems, one with unknown strength | `Q/NOTE-8.md` to `NOTE-11.md`; `Q/rows/totest.py` | method; three uses [Lean] |
| 4 | **A finite certificate in place of a search.** Compare structures by finitely many types, not up to isomorphism; the number of steps until the types stop changing is at most N², pure algebra. | decidability of patterns of higher order | `U/HYPOTHESES.md` (check A, D, G first); `RoadFoothillsRun`, `RoadFoothillsMonadicMod` | [Lean] for order alone; sums [hand] |
| 5 | **What gives strength is names that last.** Order and resemblance alone show no strength. Codes that keep one label at every later point, with larger and larger labels, give the first collapse. So look first for lasting names. | moving levels, lower bounds | `U/PROGRAMME.md`, sentences 6 and 10; `RoadFoothillsPersist` | second [Lean], first [hand, each part read once] |
| 6 | **Carry the construction inside the order.** If an order between two systems fails only for words that the construction never makes, compare w with u through the picture of u. And: compare a changed part with everything up to the place where the call lands, not with itself before the change. | simulations that fail on odd cases | `B/NOTE-17.md`; `R/NOTE.md`, section 36 | [Lean] in both uses |
| 7 | **Two warnings.** Passing all small cases is weak evidence (one candidate failed first at 7 points, another at 17). Limits on what may be copied save nothing by themselves. | all | `N/NOTE.md`, sections 29 and 35 | [tested]; second [Lean] |

## 2. Open outposts, ranked

1. **Lists of 0, 1 and "none" in any order**: the rank of each single word. A translation is written down and [tested] on short words; first proof (0, none), by the method of the ninth and tenth climbs. `Q/NOTE-11.md`. Medium.
2. **Rule M over the ordinals themselves, "at most", in Lean.** Plan for two more kinds of points; the plan is not checked. `T/NOTE-5.md`, section 4. Medium.
3. **Does 0 → 1 → 2 → 0 end?** On the rows from 3 3 … 3: is the order "as written" a well-order? `N/NOTE.md`, section 35. Hard; the statement is short.
4. **Single words with limits ≥ 2** next to 0 or 1. The sizes of the starts are known for every list (`RoadFootTwoOnes.table_all`). Untouched. Medium to hard.
5. **n nestings in Lean**: `R/PROGRAMME.md`, outpost 25. Large.
6. **Other labels at the ground** in the rank theorem for hydras: outpost 28, rest. Small.
7. **Which ordinals are places of a rule?** `T/PROGRAMME.md`, outpost 5. Middle.

## 3. What is not done

* The Lean modules of the foothills (230 with "RoadFoot" or "RoadCrossRootFoothill" in the name) load together; a scan of their 20,009 constants found no axiom of their own, no `sorry` and no native evaluation. They are in no root file, and there was no full rebuild from nothing.
* Hand proofs were read once at most. Not read by a second reader: `U/HYPOTHESES.md`, `U/NOTE-13.md`, `N/NOTE.md` section 34, `L/NOTE-7.md`.
