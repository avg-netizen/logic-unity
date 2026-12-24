# mul-movers: stops made with the maps that respect ω·ξ

## 0. Fixed beforehand (2026-12-24, committed before any proof in Lean)

**The maps.** The world is any ordinal α, the points are the ordinals below α. A map is a strictly increasing σ from **all** points of the world to the ordinals with

  σ(ω·x) = ω·σ(x) **whenever x and ω·x are both points**.

Values may lie outside the world. In Lean this is `ByMov (fun x => ω * x)` of `RoadCrossRootMainBenchRpcMov`, unchanged. Choices and their reasons:
- *All points, not a part*: as for `Cl`. A partial map might exist only because it leaves out the point that forbids it.
- *Every α*: no world is singled out. Where ω·x is no point, S says nothing about x inside the world, so nothing is asked.
- *Equality, also where ω·x = x*: the patterns of `rep S` record S x = x as they record S x = y.

**The closure.** "x can go to z while y stays": some map has σ(x) = z, σ(y) = y. The *stop* of x < y is the first z with x ≤ z ≤ y to which x cannot go. A set of points is *closed* if it contains 0 and with x < y their stop.

**The reason**, fixed here and not to be changed. The structure whose finite parts are to be described is (points, <, S). A stop is to say how far x can move in this structure when y is held. A map that does not respect S does not move points of this structure, it destroys it; so the stops of `rep S`, made with all strictly increasing maps, answer a question about (points, <) only (weak point 3 of `rep-complete`). 0 is included since it is the least point, as in `rep S`.

**Success**: every finite set of points, in every world, has a finite closed superset. Then: comparison with the closed sets of `rep S`, representation, least copies.
**Failure**: some finite set in some world has none. Then this closure is out as a closure for the level, whatever holds in small worlds. A result for small worlds only, or for another class of maps, is reported as such and not as success.

**What I knew when writing this.** Before writing I had thought the question through by hand. I expect **failure**: a point with ω·x = x can go only to such points, and no other point can go to such a point. So a finite closed set around {0, ω^(ω+1)} would contain ω^ω, ω^ω·2, ω^ω·3, … I expect finite hulls exactly below ω^(ω+1). The definition is the one of `rep-complete` 1.7 and of the task; it was not chosen with this in view.

**A weaker class, named now, for the case of failure.** Ask σ(ω·x) = ω·σ(x) only where ω·x ≠ x ("loops are free"). It is chosen *after* seeing the probable counterexample and because of it, and it ignores the facts S x = x that patterns record. So it can at best show where the trouble lies; it cannot count as success.
