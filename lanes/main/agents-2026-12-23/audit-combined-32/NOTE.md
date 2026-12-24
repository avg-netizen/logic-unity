# audit-combined-32: second reading of `mixed-sets`

24 December 2026, Claude (Opus 5.6), subagent; not the author of any module read here. Read: `RoadMixedSet{Link,Def,Fit,Beg}` (136f44f), `mixed-sets/NOTE.md`, the texts of 8dd4236. Own checks: `scratch/AudSet.lean`, exit 0, standard axioms.

## 1. Result

**No error in a definition, a statement or a proof idea.** Two theorems say less than their place in the texts suggests, and one text lacks a hypothesis:

1. **`no_local` is `beginning` in other words.** For any class S of lists there is a common property Q of all beginnings that describes S exactly if S is closed under beginnings (with at least four points) [`AudSet.local_iff`]. So the content is: a Mixed set can begin with a closed set that is not Mixed. The sentence "no property of the beginnings of a list describes the charts" is too broad: the whole list is one of its beginnings, and a condition on that one alone describes them trivially [`last_one`].
2. **`mixedSet_same` is not about Mixed.** It holds for the charts of every class of tapes [`any_same`], because a chart is defined by rows. It is right and useful, but no information on Mixed.
3. **ROADMAP.md, "a chart does not show its tape, not even its rank":** this needs that charts exist, which is known only from total F. Without it there may be no chart, and the sentence says nothing. DETAILS and the page name the hypothesis.

## 2. The points asked

- **`MixedSet`** is what is meant: some U that is Mixed over the base ε has the chart xs. The base is fixed in the definition; the header and the note say so. The tape is not part of the statement.
- **`link`.** The proof was followed with the three words k, f, g and p = g·k: p has critical place e, sends e to n and n to n'; p·f sends x₀, x₁ to c, n and x₂ to p(e'), with n < p(e') ≤ n'. The last point is then raised to n'. c > x₂ is not needed in `link`; `link_tape` has it because the row must have an increasing list of places.
- **Use on tapes.** `swap_row` changes one row and keeps validity and all other rows of the chart. `link_tape` asks e < place of the later link, and the case e' = n and the case e' < n are both covered. It speaks of rows with (0,1,2) in front and step 3 only.
- **`outside`: is U valid?** The theorem has "valid if U is", since it is about any base. Over ε every Mixed tape is valid by `mixed_valid` (`RoadCrossRootMainBenchOcc`), without a hypothesis; the two together are `AudSet.outside_eps`. So the sentence of the page is right. V is Mixed over *no* base, which is more than the page says. Whether V has a rank is not said.
- **`fit_sub`, `fit_rank`: the direction is right.** Each chart of `M [0,1,2]` is a chart of `M [0,1,1]`, and `M [0,1,2]` has the larger rank. `fit_rank` says "there are ranks x < y"; as ranks are unique, it holds for all [`fit_all`]. With total F some list is a chart of both [`two`].
- **The tables of the page:** both have 47 rows, agree in the first 46, and end as printed; the fifth row is `(3,4,5,6)` [`tables`, by the kernel].
- **`no_local`** excludes only what point 1 says. It does not exclude conditions that use the number of points or later points, as the note says.
- **`mixedSetB`** goes through all tables with the right number of rows whose places and steps are in range; `mem_allRows` shows that no valid table is left out.

Not touched: least copies and values (row 11). Not repeated: builds and replays of the author. The older modules under `mixed_length` (`beyond`) and `raise_row` were used as stated, not read again.

## 3. Suggested texts

**ROADMAP.md.** Old: `a chart does not show its tape, not even its rank (N:mixed-sets, no second reader)` New: `a chart does not show its tape, not even its rank (total F gives such charts; N:mixed-sets, second reader N:audit-combined-32)`

**ROADMAP-DETAILS.md.** Old: ``and no property of the beginnings of a list describes the charts of Mixed tapes (`no_local`), as one does for the closed sets (`clo_local`) [Lean, no hypothesis on F except where named, no second reader; N:mixed-sets]`` New: ``and one of them begins with a closed set that is no chart of a Mixed tape (`beginning`), while every beginning of a closed set with at least four points is closed (`Clo.take`); so no property common to all beginnings describes the charts of Mixed tapes (`no_local`) [Lean, no hypothesis on F except where named; N:mixed-sets, second reader N:audit-combined-32]``

**lanes/main/mixed/EXPOSITION.md.** Old: ``*(Lean: `agents-2026-12-23/mixed-sets`; no second reader.)*`` New: ``*(Lean: `agents-2026-12-23/mixed-sets`; second reader `audit-combined-32`.)*``
