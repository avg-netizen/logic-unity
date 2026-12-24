# mixed-closed: what decision 7 asks of Mixed

24 December 2026, Claude (Opus 5.6), subagent. No second reader. Modules `RoadMixedDse{Tab,Charts,Dia,Clo,Pts}` in `lean/LogicUnity/CrossRepo/`. Points are the critical names, written as numbers, unless "arbitrary points" is said. A *row* is a list of points with a step; it *holds* if some word acts on it in this way.

## 0. Corrections after the second reading (24 December, `audit-closed/NOTE.md`)

The modules stay as they are. The text below is to be read with these corrections:

1. "A table alone does not describe such a set" (sections 3 and 5) is proved for valid tapes in general (`valid_typesC_no`). For the tapes of Mixed it is open, as section 1 says.
2. The diagram (`SameRows`) is complete only for rows of the kind that tapes use: at least three points and an allowed step. It does not contain all movements (`differ`, `other_step` in `audit-closed/scratch/Aud.lean`).
3. "No tape and no word is mentioned" (section 3) should be: no single tape is mentioned; the kinds of rows are those of tapes, and a row holds if some word acts so.
4. "Closure" is a condition on sets, not an operation: closed sets are not closed under union, and a name need not have a least closed superset.
5. Missing below: `valid_not_least` (`RoadCrossRootMainBenchMixed`), by which least copies already fail for valid tapes as patterns under total F; the definition is for all valid tapes, and none is given for Mixed alone; no reason is given for the embeddings of `cld`.

## 1. Weak or missing, first

1. **For Mixed tapes one question of part (a) stays open:** whether a chart of a Mixed tape has some Mixed tape that determines it (`TypesC` below). For all valid tapes the answer is no. For Mixed tapes `no_type` turns it into a comparison: it is enough to have two Mixed tapes of equal length with a common chart up to the last point and different least last points. Such charts have at least ten points and begin with a chart of the stem, so their values lie from 256 upward, where the exact values are open. That is row 11, and I stopped there. (That the shortest Mixed tape has eight rows is not proved here: the parser accepts none with 4 or 5 rows [computed, `Ev.log`], and the term `seed` gives eight.)
2. **I have a definition of closed sets, but no representation theorem, and the definition has a known gap:** the points 0, 2, 3 lie together in no closed set. So a theorem about arbitrary finite sets of names is impossible with it. It can speak only about subsets of closed sets.
3. Two simpler definitions failed. One is refuted in Lean, one only by computation (section 4).
4. The definition was fixed after these computations on small numbers, but before any theorem on least copies. I did not test it on least copies in earnest: below 14 there are only six closed sets with five points, all of the form 0, 1, 2, 4, d (`charts-test.txt`); charts with six points need larger tables, which I did not compute, and from the stem on it is row 11.
5. On arbitrary points only `Few` and the two negative answers are carried over. The negative ones use critical names as counterexamples and say nothing on other points (row 12 not touched).

## 2. Part (a): the answers

`charts K E` is the level of `RoadCrossRootMainBenchMixed`: patterns are the valid tapes in the class K, copies their charts. All answers hold for every K, so for Mixed tapes and for all valid tapes, **without total F, `Leveled` or a measure**, unless K is named.

| Question | Answer | Theorem |
|---|---|---|
| `Types`, n points | **no for every n > 0** | `charts_types_no` |
| `Lies` (each finite set lies in a copy whose pattern determines it) | no | `charts_lies_no` |
| `Few` | **yes** | `charts_few` |
| `TypesC`: `Types` asked only of tuples that are charts; K = all valid tapes | **no**, at the five points 0, 1, 2, 4, 8 | `valid_typesC_no` |
| `TypesC`; K = Mixed tapes | open, see 1.1 | (`no_type`) |
| Arbitrary points of an embedding algebra: `Few`; `Types`; `TypesC` for all valid tapes | yes; no for every n > 0; no | `ptc_few`; `ptc_types_no`; `ptc_typesC_no` |

**Why `Types` fails.** With fewer than four points there is no tape. With four or more, 0, 1, …, n−1 is no chart, because no chart contains 0, 2 and 3 (`apart`): 2 and 3 are neighbours in it, so they would end a row, and the only candidates 0→2→3, 1→2→3 and 0→1→2→3 do not hold. This is again a reason about which sets are charts. The next answer is about content.

**Why a tape does not determine its charts.** The last point of a chart can be moved up as far as one likes (`raise_top`), and new rows become true on the way. The tape base + [0,3,4] has the chart 0, 1, 2, 4, 8, hence also 0, 1, 2, 4, 256. The second is a chart of the stem, the first is not, since every chart of the stem ends at 256 or later (`chart_all`). The argument works for whatever tape one takes for 0, 1, 2, 4, 8. A tape has one row for each place and says nothing about rows that fail.

**Why `Few` holds.** There are finitely many valid tapes of each length (`valid_finite`).

## 3. Part (b): the definition

**Structure.** The critical names with their order and the rows that hold. No tape and no word is mentioned. Which rows hold on given names is decidable from the tables (`witness_iff`).

**Closed set (`Clo`).** A finite set of names, increasingly listed, is closed if its first four points lie on one orbit (the two rows of the base hold), and each later pair of neighbours ends a row with at least one smaller point of the set in it and with an allowed step.

**Pattern.** The complete diagram of a closed set: for all places and all allowed steps, whether the row holds or not. **Copy:** an increasing tuple with the same diagram. **Embedding:** an increasing map that keeps and reflects all rows.

**Closure under what, and why.** Under origins: a set with a point also has the smaller points from which some word brings this point and its left neighbour. This is Qi's condition for well-formed tapes, read on points; the choice of the row is left open, so it is a condition on sets and not an operation. The complete diagram is needed because a tape does not determine its charts (section 2).

**What holds [Lean, no hypothesis].**

- The closed sets are exactly the charts of valid tapes (`closed_iff`).
- A copy of a closed set is closed, so the pattern shows it (`Clo.copy`).
- `Few` (`cld_few`) and `TypesC` (`cld_typesC`) hold for the level `cld`.
- `Types` and `Lies` fail (`cld_not_types`, `cld_not_lies`), because of 0, 2, 3.

**What would be asked, and is not proved.**

1. *Representation:* under total F each diagram of a closed set has a least copy (`CldLeast`, stated as a proposition only).
2. *Restriction:* for a finite set inside a closed set, and for a tape: its minimal charts are among the least copies of finitely many closed diagrams. Given 1, this follows for tapes [hand]: a chart is closed, there are finitely many diagrams of its length, and a tuple with the diagram of a chart of P is a chart of P.
3. *Mixed:* which closed diagrams come from Mixed tapes, said on points and not through the parser.

**Where it stops.** Question 1 for diagrams of charts of Mixed tapes begins at the stem, 0, 1, 2, 4, 256, and then needs exact values or comparisons of values above it: **row 11**. For arbitrary points in place of names: **row 12**. Rows 4 to 6 were not reached.

## 4. Definitions that do not work

- **Every finite set is closed; pattern = complete diagram (`dia`).** `Types` and `Few` hold (`dia_types`, `dia_few`), so the first form of decision 7 is met. **Least copies fail** (`dia_not_least`, no hypothesis): 0, 2, 3, 5, 6, 7 and 1, 2, 3, 4, 6, 7 have the same diagram, and no copy lies below both. So for tapes the two conditions are cheap, and a closure is really needed for least copies.
- **Closed under least continuations:** with s also the least d for which s followed by d is a row, as long as d is not above the largest point. Every finite set has a finite closed superset with the same largest point. But [computed, `closure-test.txt`, sets of at most five numbers below 11] of 36 diagrams 28 have both a closed and a not closed copy, and the closed sets 0, 5, 6, 7, 8 and 1, 4, 6, 7, 8 have the same diagram and no common lower copy.
- **Closed under all words, cut off at the largest point** [hand]: then the closed sets are the beginnings 0, …, m. Least copies and representation hold and say nothing, because each pattern is only a name for m.

So the closure has to lie strictly between: with none, least copies fail; with all, the theorem is empty.

## 5. Part (c): for the user

> **What a finished Mixed would have to prove.** The tapes of Mixed are finite tables, and each describes finite sets of points that certain maps move in a prescribed way. We now know that a table alone does not describe such a set completely: two sets can fit the same table and still differ in other movements. A finished Mixed therefore needs three theorems. First: if a set is described completely, by all movements that occur in it and all that do not, then among all sets with this description there is one that is lowest at every place. Second: the sets that belong to Mixed can be recognized from the points and movements themselves, not only from the way the table was written. Third: a statement of what remains true for parts of such sets; it cannot cover every finite set, because already the points number 0, 2 and 3 never occur together. The second and third are not started. The first needs exact sizes of very large critical points, which are not known; it is the blocked question of row 11. The simplest repair, to allow every finite set, does not work: then lowest sets fail to exist, already for six points below 8.

## 6. Exact definitions

`Level.TypesC` (`Charts`:285): for each copy x of a pattern there is a pattern q of the same size with x as a copy, and all copies of q are `Same` as x. `Clo` (`Charts`:321). `SameRows` (`Dia`:29): equal length, and for increasing places s, at least three, and an allowed step the row holds on both or on neither. `dia` (`Dia`:37), `cld` (`Clo`:45), `CldLeast` (`Clo`:84), `ptc` (`Pts`:40): copies are increasing tuples of points of the algebra on which each row is realized by a word in j; on names these are the charts (`ptc_names`, `Pts`:56).

In `dia` and `cld` a pattern is given by an example, a list of names. So "it occurs" is trivial for them. With a bare table of yes and no as pattern, whether it occurs is a question of its own, not treated here.

| Module | Theorems with line |
|---|---|
| `RoadMixedDseTab` | `row8` 120 (rows on names below 8 are computed by a checked table of A₈) |
| `RoadMixedDseCharts` | `raise_row` 39, `raise_top` 108, `apart` 147, `charts_types_no` 225, `charts_lies_no` 233, `valid_finite` 248, `charts_few` 270, `no_type` 296, `valid_typesC_no` 312, `closed_iff` 324 |
| `RoadMixedDseDia` | `dia_types` 91, `dia_few` 100, `two_copies` 140, `no_common` 167, `dia_not_least` 191 |
| `RoadMixedDseClo` | `Clo.copy` 33, `cld_closed` 50, `cld_few` 53, `cld_typesC` 61, `cld_not_lies` 67, `cld_not_types` 75 |
| `RoadMixedDsePts` | `ptc_names` 56, `ptc_few` 75, `ptc_types_no` 87, `ptc_typesC_no` 92 |

## 7. Checks

Official build of the five modules without error (`build.log`). `Ax.log`: 184 declarations, only `propext`, `Classical.choice`, `Quot.sound`. Kernel replay: `kernel.log`. The finite facts are decided by the kernel (`decide +kernel`), no `native_decide`. A separate program in Python agrees on the finite facts used here (`lav.py`, `lav5.py`, `clo.py`, `dia.py`, outputs `charts-test.txt`, `closure-test.txt`).

## 8. Suggested text

**`ROADMAP-DETAILS.md`.** Old: "For Mixed the level meant is the one with charts as copies, where least copies are open."
New: "For Mixed the level meant is the one with charts as copies, where least copies are open. It meets `Few` (`charts_few`) and fails `Types` for every number of points, since no chart contains the names 0, 2 and 3 (`charts_types_no`, `apart`). Among all valid tapes no tape determines the chart 0, 1, 2, 4, 8 (`valid_typesC_no`); for Mixed tapes this is open and leads to row 11. A definition of closed sets is fixed: the charts of valid tapes, with all rows that hold and all that fail as pattern (`Clo`, `closed_iff`, `cld`); whether these patterns have least copies is open (`CldLeast`; row 11 for Mixed). If every finite set counts as closed, `Types` and `Few` hold and least copies fail (`dia_types`, `dia_few`, `dia_not_least`) [Lean, no hypothesis on F, no second reader; N:mixed-closed]."

**`ROADMAP.md`.** Old: "(4) what decision 7 asks of Mixed;"
New: "(4) done as far as row 11: what decision 7 asks of Mixed; charts meet `Few` and not `Types`, a definition of closed sets is fixed, its representation theorem is open (N:mixed-closed, section 5 in plain words; no second reader);"
