# What the E horizon argument gives signed I

23 December 2026 · Codex · Read-only review of the I line. The observations below are hand arguments from the cited Lean results. No new I theorem is claimed.

**The useful transfer is a way to locate a finite failure in the linked last-cut arrays.** Neither [A-R2458](../../../tracks/A-reflection-algebra/notes/A-R2458.md) nor [A-R2459](../../../tracks/A-reflection-algebra/notes/A-R2459.md) proves a branch of signed closure. In E, reach is itself a positive row of width zero. A copy preserves that row on its two endpoints. In I, [reach](../../../lean/LogicUnity/CrossRepo/ImageCoreReachIntervals.lean) quantifies over all finite sets below an endpoint. [Copy](../../../lean/LogicUnity/CrossRepo/ImageCore.lean) preserves and reflects the native facts on the specified support. There is no corresponding two-endpoint clause for reach in that definition.

## The last-cut case

Use [EdgeColumn and EdgePair](../../../lean/LogicUnity/CrossRepo/ImageCoreCrossingRootArray.lean) from the initial parameter failure b = a. Fix a linked column j with at least one predecessor. Write v for its root, Y,Z for the images of the original adjacent pair, and u for any earlier root. Write T(u,Y,Z) for the stride-one fact on [u,Y,Z]. We have

    u < v < Y < Z,   Pin(u,v),   T(v,Y,Z),   ¬T(u,Y,Z).

Two consequences sharpen the place to look for a contradiction.

1. **Every finite witness to the last failure has a fresh point in (Y,Z).** By [pin transitivity and the finite pin test](../../../lean/LogicUnity/CrossRepo/ImageCoreCofinalLiftPins.lean), u pins Y. Every finite set bounded by Y therefore admits a positive u-copy sending Y to u with all images at most u. A witness against [the triple test](../../../lean/LogicUnity/CrossRepo/ImageCoreCofinalLift.lean) at Z must contain a label strictly between Y and Z. No such label can belong to the image of the original ordered support containing the adjacent pair. This is stronger than the bare assertion that the copied pair stretches. In E the intermediate test point was available before copying.
2. **A single finite challenge works simultaneously against all the earlier roots of the column.** Take the union of one failed test for each earlier u, including Y, and call it F. Restriction preserves failure. For every positive v-copy h on F sending Y to v and with image below Z, the image h(F) fails the positive u-copy test sending v to u below Z, for every earlier u. Otherwise composition would fix the part below u, send Y to u, preserve positive facts, and stay below Z, contradicting the chosen test. Such h exist by T(v,Y,Z). In particular T(u,v,Z) fails although Pin(u,v) holds. The size of F can depend on the column and the array.

**A possible next test.** In a sufficiently long linked array, look for one column in which every finite F below Z containing Y admits some such h whose image can be lowered once more to some earlier u at that same roof. The choice of u can depend on h and F. This would contradict the simultaneous challenge. The point is to seek the second copy only on images of the first one. There is no established bound on the challenge size or guarantee of a second copy. The original cut a itself is sparse, so demanding a long triple at a across a stretched pair would contradict `Sparse.triple_covBy` immediately.

For unlinked columns the endpoint argument changes. The original cut a does not pin v. Since v pins Y, [Pin.tree](../../../lean/LogicUnity/CrossRepo/ImageCoreCofinalLiftTree.lean) implies that a does not pin Y either. A witness against the original root can already occur at the immediate successor of Y. The gap argument uses precisely the linkage absent here. Even excluding both root arrays would address only the first parameter. [LastCut.all_steps](../../../lean/LogicUnity/CrossRepo/ImageCoreCrossingFullStep.lean) still requires the signed repair for every eligible b.

## Cofinal cuts

[ReplyMatrix.survives](../../../lean/LogicUnity/CrossRepo/ImageCoreExchangeAllRoofs.lean) places a sharp constraint on any application of E’s finite tests. For every fixed low pool P, allowance N of extra low vertices, and depth D, all sufficiently late least replies survive those tests at every roof below S in the indicated range. They still fail the completed row from the next test height on. The index can depend on the budget. The reflection tests already permit arbitrarily many labels at or above q.

The useful analogue would be a uniform reduction of the **first** lost row to bounded low data and bounded completion depth, or a strictly decreasing invariant when that reduction fails. [A-R2396](../../../tracks/A-reflection-algebra/notes/A-R2396.md) already localizes the first loss. [A-R2397](../../../tracks/A-reflection-algebra/notes/A-R2397.md) gives the precise bounded comparison. The E proof provides no such uniform reduction for native completion. Merely taking a larger fixed support leaves the same quantifier order.

The two decision tests and their falsifiers remain those in the [signed residual](../full-i1-2026-12-20/I-SIGNED-RESIDUAL.md) and [signed_gap_tested](../../../lean/LogicUnity/CrossRepo/ImageCoreExchangeCriterion.lean).
