# movers-sums: moving maps and sums for one measure

Date 2026-12-23. Lane `movers-sums`. Modules `lean/LogicUnity/CrossRepo/RoadCrossRootMainMeasBoth{Gap,Fill,Bench,Pat}.lean`, namespace `MainMeasBoth`.

## Weak points and what is open

1. Question 2 of the target is open: nothing is proved here on whether occurrence along ω is decidable for all patterns with sums and movers, or whether
   their minimal copies along ω can be listed by a program. A safety classifier stopped the lane after part 1 and part 3 were checked. The lane did not go on.
2. No benchmark level is defined for the patterns with sums and movers. Only the level for order and movers (`closedMovers`) is shown to pass the test.
3. A closed pattern for a copy depends on the copy. A pattern itself still need not have a least copy (`one_mover` stands).
4. Along orders longer than ω the closure adds new movers, not only new points. Whether this can be avoided is not examined.
5. With sums, "closed" means "given by seeds and names" (`gen D v N` with D closed). It is not a test on an arbitrary list of facts. For order and movers alone
   `Closed` is a primitive recursive test.
6. The embeddings of the level `closedMovers` are the maps that follow the shifts (`Follows`), not all increasing maps. For all increasing maps recovery is false
   (`oneMover_not_recover`).
7. `gen_in` is for index orders that are nonempty ordinals. The normal measure is the club filter with its order and sum, as in `MeasSum*`.

## Order and movers [Lean]

- `Closed D`: there is a list e of exponents, one for each gap between neighbouring seeds, with two properties. The pattern forces each gap to be at least ω^(e i):
  the exponent is 0, or it is one more than an earlier one and one mover shows it, by moving a seed to seed i and fixing seed i+1. And the places
  `pl e i` (the sums of the gaps from 0) satisfy the inequalities of the movers.
- `closed_least`: along every ordinal α that carries a copy of a closed pattern, the places `pl e i` are a copy and lie below all copies. They do not depend on α.
- `closed_along`, `closed_high`: along which α a closed pattern occurs; from ω^ω on always.
- `fill`: every copy of any pattern along any α is part of a copy along α of a closed pattern that contains the pattern.
- `below_fill`: below each copy lies the restriction of the least copy of a closed pattern.
- `one_both`: for the pattern of `one_mover` two closed patterns, on 11 and on 10 seeds, both containing it. The first adds a seed between 4 and 5 and one before the last,
  the second adds a seed between 3 and 4. These belong to the two copies in the proof of `one_mover`.
- `closed_primrec`: `Closed` is primitive recursive.
- `closedMovers_passes`: the level of the closed patterns with movers, along all infinite ordinals, passes all five parts of `Level.Passes`. The comparison is one program for
  all worlds (`closedMovers_uniform`).
- `follows_iff`: the maps that carry copies of closed patterns to copies are the maps that follow the shifts. `follows_nat`: from ω to ω these are the increasing maps
  whose gaps do not decrease.

## Order, sums and movers [Lean]

- `JPat`, `JCop`: signed facts (order, sum, closed, 1, indecomposable, x·ω^(ω^j) = y) and movers with signed facts "x a goes to x b". The movers are the shifts of the iterate
  along J into itself, given by the increasing maps J → J. This is the right notion because of `recover_facts` (measure-calculus): a map between iterates is a
  shift iff it keeps the true facts of all finite tuples.
- `gen_copy`: the copies of `gen D v N` are the renamings of its names by the copies of D.
- `gen_least`: if D is closed, `gen D v N` has a least copy along every nonempty α that carries a copy, with the same names for all α.
- `gen_along`: it occurs along α iff D does.
- `gen_in`: every copy of a pattern with sums and movers lies in a copy of some `gen D v N` with D closed that contains the pattern, with all signs.

## Suggested text for ROADMAP.md

> Moving maps, one measure: patterns with moving maps have no least copy in general, but closed ones have (`MeasBoth*`). Closed is a primitive recursive condition;
> every copy of a pattern lies in a copy of a closed one (`fill`); the level of closed patterns passes the whole benchmark test along all infinite ordinals
> (`closedMovers_passes`), with the maps that follow the shifts as embeddings. With sums the least copy and the closure hold too (`gen_least`, `gen_in`).
> Open: decidability of occurrence and the list of minimal copies along ω for all patterns with sums and movers; a benchmark level with sums and movers.
