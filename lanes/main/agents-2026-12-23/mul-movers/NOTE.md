# mul-movers: stops made with the maps that respect ω·ξ

**Answer: failure, in the sense fixed beforehand.** The single point ω^(ω+1) has no finite closed superset, in any world that has it. Below ω^(ω+1) every finite set has one. So this closure does not repair weak point 3 of `rep-complete`; that point stays.

Section 0 is the text committed before the proofs (`54651e3`), unchanged. Section 1 weak and missing, 2 to 5 the answers, 6 checks, 7 suggested texts, 8 next target.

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

## 1. Weak and missing, first

1. **The question is answered negatively**, and the definition was not changed afterwards.
2. The positive result for all worlds (`loop_hull`) is for **another class of maps**, chosen because of the counterexample (section 0). It ignores the facts S x = x, which patterns record. It is a diagnosis, not a repair.
3. Also with that class **no calculus with the embeddings of `rep S`** has these closed sets as its copies (`no_calculus`). A calculus with other, fewer embeddings is not excluded and was not looked for. No level was built, so no part of the interface was checked for the new closure.
4. In the region where all hulls are finite, worlds up to ω^(ω+1), a pattern of `rep S` has at most one copy (`low_unique`). So a success there would say little: least copies are the only copies.
5. The hulls are not computed; the proofs give some finite closed superset. The least one exists then, since intersections of closed sets are closed [hand; as for `Cl`].
6. That the stop of x < y does not depend on the world above y is [hand]. The theorems are proved for every world separately, so nothing rests on it.
7. No second reader.

## 2. Finite hulls: no (all [Lean], no large cardinals)

Modules `lean/LogicUnity/CrossRepo/RoadCrossRootMainBenchMms{No,Map,Hul,Rep}.lean`, namespace `LogicUnity.CrossRepo.MainBenchMrp`. `GoE` is the class of section 0, `ClM GoE A` says that A is closed. Call x a *loop* if ω·x = x; these are the multiples of ω^ω (`fix_iff`).

- `fixed_mem`: a finite closed set contains **every** loop up to its last point.
- `no_hull`: a closed set with a point ≥ ω^(ω+1) is infinite. `no_hull_pair`: {0, ω^(ω+1)}, in every world that has this point.
- Idea. A multiple of ω goes only to multiples of ω, so its stop is the next point. A point that is no loop cannot go to a loop w: ω·x would have to go to ω·w = w as well (`no_go_fixed`). So let m be the last point of A below a loop w. If m is a loop, m + 1 is in A and still below w. If not, the stop of m is at most w. Either way m was not the last.
- Points like ω^ω + ω make no trouble of their own; only the number of loops below counts.

## 3. Smallest counterexample: ω^(ω+1)

- `hull_low`: every finite set of points below ω^(ω+1) has a finite closed superset, in every world. `hull_iff`: a finite set has one **iff** all its points are below ω^(ω+1).
- `far`, `go_far`: how far a point can go. Let x be no multiple of ω and x ≤ z. If no loop lies between x and z, and no point that y *keeps*, then x can go to z while y stays. Kept by y are: y; with k + 1 also k; with ω·p also p; with f also ω·f (`Hld`; `held_fix`: every map that keeps y keeps them; `held_finite`: finitely many up to y).
- The map is built by recursion (`bld`): first a map that takes the floor q + 1 of x to that of z, then x + j to z + j, and ω·p + i to ω·τ(p) + i above.
- So the stops are (`stop_succ`, `stop_far`): x + 1 for a multiple of ω and for a kept point; else the next kept point or loop.

## 4. A weaker class: loops free

- `GoL`: σ(ω·x) = ω·σ(x) is asked only for ω·x ≠ x. `loop_pair`: {0, ω^(ω+1)} is then closed itself. `loop_hull`: **every finite set has a finite closed superset, in every world.**
- `loop_go`: a loop then goes as far as with all strictly increasing maps, up to its usual stop towards the last loop below y. So the whole trouble comes from S x = x.

## 5. Comparison with `rep S`

- `closed_clS`: for both classes a finite closed set is closed for `rep S`. `more_points`: {0, 1, ω} is closed for `rep S` and not for the new classes, 2 is missing. **So the new hulls are larger, or do not exist.**
- `not_kept`: the embeddings of `rep S` do not keep the new closed sets, for both classes. {0, 1, ω^ω} and {0, 1, ω^(ω+1)} are copies of one pattern; the first is closed, the second is not: 1 cannot go to ω^ω. Hence `no_calculus`. The representation theorem therefore fails in the form "copies = finite closed sets" for every set of patterns of `rep S`, and with it the question of least copies has no object.
- `low_unique`: see 1.4.

**What this means for weak point 3 ("the stops ignore S").** It stays.
- The natural closure whose stops respect S has no finite hulls. The class that has them looks away at loops, and its closed sets are not kept by the embeddings.
- The stops of `rep S` are not arbitrary beside it: every finite set that is closed for the S-respecting stops is closed for them (`closed_clS`).
- One can say why the stricter stops are too strict. They tell where the loops lie (ω^ω is the first point to which 1 cannot go), and the embeddings of `rep S` move loops.
- So the stops of `rep S` still need their own reason, and the only one I have is `abs_iff`, with *tight* read by all strictly increasing maps.

## 6. Checks

- Official build: four modules, EXIT 0, 4056 jobs, no warning in them. Axioms: 115 declarations, only `propext`, `Classical.choice`, `Quot.sound`; 33 theorems printed. `leanchecker`: exit 0 on all four. No `sorry`, no `native_decide`.
- Not empty: `no_hull` is about closed sets that exist (the set of all points); `far` and `go_far` are used in `hull_low`; the embedding in `tri_move` is given.
- No existing module was changed. No sums in patterns, no lists of functions, no strength. No safeguard stop. No claim of novelty; no literature search.

## 7. Suggested texts

**ROADMAP.md (short).** "Stops that respect S (`mul-movers`, Lean, no second reader; definition, reason and criterion fixed before the proofs): **negative.** With the strictly increasing maps that satisfy σ(ω·x) = ω·σ(x) a finite set has a finite closed superset iff all its points are below ω^(ω+1). If this is not asked at the points with ω·x = x, all finite sets have one, but the embeddings of `rep S` do not keep these closed sets, for either class. So the stops of `rep S` still ignore S; this weak point of requirement 6 stays."

**ROADMAP-DETAILS.md (full).** "`mul-movers` (modules `RoadCrossRootMainBenchMms{No,Map,Hul,Rep}`; note in `lanes/main/agents-2026-12-23/mul-movers`, section 0 committed before the proofs). Maps: strictly increasing σ from all points of a world to the ordinals with σ(ω·x) = ω·σ(x) whenever x and ω·x are points; closed: 0 and, with x < y, the first point to which x cannot go while y stays. (1) `fixed_mem`, `no_hull`, `no_hull_pair`: a finite closed set contains all points with ω·x = x up to its last point; so {0, ω^(ω+1)} has no finite closed superset. (2) `hull_low`, `hull_iff`: finite sets below ω^(ω+1) have one; `go_far`, `stop_far`, `stop_succ` give the stops. (3) `loop_hull`: if nothing is asked where ω·x = x, every finite set has one, in every world; this class was named beforehand as a diagnosis, not as a success. (4) `closed_clS`, `more_points`: for both classes finite closed sets are closed for `rep S`, not conversely ({0, 1, ω} lacks 2). `not_kept`, `no_calculus`: {0, 1, ω^ω} and {0, 1, ω^(ω+1)} are copies of one pattern, only the first is closed; so no property kept by the embeddings of `rep S` describes these closed sets. `low_unique`: in worlds up to ω^(ω+1) a pattern of `rep S` has at most one copy. Consequence: weak point 3 of `rep-complete` stays. Lean, three standard axioms, leanchecker; no second reader."

## 8. Next target

1. I would not look for a third class of maps: it would be chosen by its result.
2. Useful instead: a second reader for `hull_iff` and `no_calculus` together with the planned audit of `abs_iff`, `mul_det`, `add_undet`.
3. If the closure question is to go on: does *tight* have a reason inside (points, <, S) that needs no maps, for example "y − x is not a sum of two smaller ordinals"? That is a fact about order alone, so it would explain why the stops ignore S; it would not make them see S.
