# content-test: do the maps of a level carry information of their own?

Date 2026-12-23, finished 24 December. Modules in `lean/LogicUnity/CrossRepo/`: `RoadCrossRootMainBenchCtt{Def,Tab,Trick,Zero,Named}.lean`, namespace `MainBenchCtt`. Additive; no definition of the library and no decision is changed. Grades: [Lean] library module, [hand] argued here only, [open] not known to me.

**Answer.** There is a condition that catches `mmp` and is met by the levels of movers and by the new level with a named map (`named-mover`): some copy is not *forced* by a finite pattern without maps (`Own`). A stronger one asks that the maps give a new point a name (`News`). Both are necessary signs, not a measure of content: a level I made up, whose map says no more than a colour, meets both, passes the five parts, and has `Types` and `Few` (`blk`) [Lean]. I found no condition of this kind that a trivial level cannot meet, so I propose the first condition as a filter and leave the judgement on content to strength bounds and use in a proof.

## Weak, missing, open

1. **Both conditions can be cheated** (`blk_passes`, `blk_types`, `blk_few`, `blk_own`, `blk_news`). See "The cheat".
2. **Both depend on what is called the part without maps.** Over `mrp` the level `mmp` fails both; over order alone it meets both along every α > ω (`mmp_own_ord`, `mmp_news_ord`). Somebody has to say which relations belong to the part without maps. The rule I propose: everything a pattern says that is not about a map, also constants and relations defined from maps. A constant is easily overlooked: the patterns of `named-mover` also say that the first point is 0, and `mrp` does not, so the part without the map is not `mrp` there (I first took `mrp`).
3. `Own` is a weak condition. Order with the map n ↦ n + 1 meets it along ω [hand].
4. They do not replace `Types`, `Few` or a closure: constants and the trail meet `News` on long orders (`tups_news`, `trail_news`), although they have no maps.
5. They do not judge `mrp`. Its patterns contain no maps, and over order alone it meets both. That it amounts to weak orders is seen from `weak_orders`, not from these conditions.
6. Not examined: `closedMovers` over `mrp`; whether `Own` for a level with maps can hold only because the part without maps has too weak patterns. `nam` and `named-mover` with the rule h = id by hand only; `closure-fixed` had no result to test when I finished.
7. `decomp`, `fin`, `order`, `clos`, charts: nothing in Lean here; they have no moving maps. No second reader. No comparison with the literature.

## 1. The conditions

**In plain words.** The maps carry information of their own if what they say about some points does not already follow from finitely many facts without maps, about these points and finitely many others.

L is the level with maps, L₀ a calculus on the same worlds and points, the patterns without the maps (`Part L₀ L`).

- **Forced** (`Forced`): a copy c of a pattern q of L in the world v is forced if it is part of a copy of some pattern p of L₀ such that in v every copy of p has a copy of q at the same places.
- **Condition 1** (`Own`, in the world v): some copy in v is not forced.
- **Condition 2** (`News`, in v): some point of a least copy of L is no point of a least copy of L₀.

General theorems [Lean], for all levels:
- `News.own`: if L₀ has least copies in v, condition 2 implies condition 1.
- `least_of_forced`, `named_of_not_own`: if condition 1 fails, the least copies of L consist of points that L₀ names already.
- `carries_of_forced`: if all copies are forced, also from world to world, then every map that keeps the copies of L₀ keeps those of L. So the maps then add no patterns, no names and no condition on embeddings.

"Finitely many others" matters: for `mrp` the points 0, k say little, the closed set around them says all. A condition on the points of the copy alone would call maps informative that are not.

## 2. The levels

"Order" as L₀ is order alone on the same worlds (`ordOf`).

| Level | L₀ | Condition 1 | Condition 2 | Grade |
|---|---|---|---|---|
| `mmp` | `mrp` | **no**, in no world | **no**, in no world | [Lean] `mmp_not_own`, `mmp_not_news` |
| `mmp` | order | yes, along α > ω | yes, along α > ω | [Lean] `mmp_own_ord`, `mmp_news_ord` |
| `mrp` (no maps) | order | yes, along α > ω | yes, along α > ω | [Lean] `mrp_own_ord`, `mrp_news` |
| `closedMovers`, `oneMover`, `allMovers` | order | yes, along every infinite α | yes along every α > ω; no along ω | [Lean] `closedMovers_own`, `closedMovers_news`, `closedMovers_om`, `not_news_om`, and the same for the other two |
| stage 0 (relations in place of maps) | order | yes, if some a ≤₁ b with a < b | exactly if some a ≤₁ b with a < b; such worlds exist | [Lean] `zero_news`, `zero_none`, `zero_somewhere` |
| constants `tups`, trail | order | yes, if condition 2 | yes, if some x m has infinitely many points below it | [Lean] `tups_news`, `trail_news` for condition 2 |
| colours `col`, filled patterns, along ℕ | order | yes, if the relation is not constant [hand] | no | [Lean] `not_news_om` for condition 2 |
| `blk`, made up here | order | **yes, in every world** | **yes, in every world** | [Lean] `blk_own`, `blk_news` |
| `named-mover` (`nmv b h`), h not the identity | `still`: `mrp` with first point 0 | yes, along every α > ω^ω | yes, along every α > ω^ω | [Lean] `nmv_news`, `still_named` |
| `named-mover`, h the identity, map ξ ↦ β + ξ, β > 0 | `still` | yes, along ω^ω | no, in no world | [hand] |
| `order`, `clos`, `decomp`, `fin` | none | no moving maps in the patterns; the question does not arise | | [hand] |
| Mixed | none fixed | for orientation only: the part without moving maps would have to be named first; condition 2 needs least copies, which are open (row 11) | | [open] |

**Levels of other lanes.**
- `named-mover` (committed `ea45203`): one map for all worlds, ω^a + ω^c + … ↦ β + ω^(h a) + ω^(h c) + …, exponents from ω on fixed. If h is not the identity, the pattern 0, 1, ω, …, ω^n with "the map fixes the last point" has its least copy beyond ω^ω, where nothing has a name without the map (`nmv_news`). So ξ ↦ ω·ξ gives ω^ω a name. The level passes the five parts iff h is computable (`nmv_passes_iff`, there). **It meets both conditions, but what the map tells is the function h, which was put in by hand.** The conditions do not see this difference.
- `nam` (the map belongs to the world): with z ↦ z + 1 along ω^ω condition 1 holds over `mrp`, since all steps can be taken one exponent higher, and then z + 1 is not the next point of the pattern [hand]. But `nam` does not pass (`nam_not_passes`).
- `closure-fixed`: L₀ is the calculus with its relations and without maps. If its patterns contain no maps, it is judged by itself, like `mrp`.
- For any level over `mrp` there is an exact criterion: along α the points with a name in `mrp` are exactly those below ω^ω (`mrp_named`), so condition 2 holds iff a point from ω^ω on has a name (`news_mrp`) [Lean].

## 3. The cheat

`blk`: a world is a linear order that begins with ω blocks of type ω, with an increasing map σ. On the blocks 0, 2, 4, … σ is the identity, on the blocks 1, 3, 5, … the next point, and on all later points one of the two, at will. A pattern says exactly which of its points σ sends to which. So σ is a colour: "stays" or "moves by one".

[Lean]: `Passes` for all worlds, `Types`, `Few`, conditions 1 and 2 over order in every world. Also σ is an embedding of its world into itself (`blk_self`), and two worlds with the same order can have different σ (`blk_free`). The names have type ω², those of order alone type ω [hand].

It works because the first ω² points are laid out by hand so that every pattern finds its least copy there.

**Conditions I tried and dropped:**

| Condition | Why not |
|---|---|
| "The copies of a pattern with maps are not those of its part without maps" | depends on the points of the copy only; see section 1 |
| "The order of a world does not decide which tuples are copies" | `blk` meets it (`blk_free`); `closedMovers` fails it, because its worlds are ordinals [hand] |
| "The map is an embedding of its world into itself" | `blk` meets it (`blk_self`) |
| "What is above a point of a world is again a world", against beginnings laid out by hand | excludes `blk` and colours, but stage 0 too: above a point with a ≤₁ a + 2 the pattern "two points without a relation" can lose its least copy [hand] |
| "Not interpretable in finite orders" | excludes too much: x ≤₁ y says that y lies between x and the end of the reach of x, so ≤₁ alone is a matter of the order of twice as many points [hand], and its core still reaches ε₀ (`categoricity_orderOne`, as its module states it; not checked again here) |
| Number of kinds of patterns with n points | says nothing about strength; weak orders have many kinds and little content [hand] |

What does differ is the **order type of the points with a name**: ω for order alone, ω² for `blk` [hand], ω^ω for `mrp` and `mmp` along α ≥ ω^ω [Lean], at most ω^ω for `closedMovers` (from `least_copy`), more than ω^ω for `named-mover` with h not the identity along long α, the height of the core for stage 0. The trail can make this number large, but `Types` or a justified closure excludes the trail. Whether some level with `Passes`, `Types` and `Few` reaches a large number by a trick is [open] (also in `test-content`, section 2, point 5).

## 4. Proposal to the user (not decided)

**Wording, to be added to decision 7:**

> A level whose patterns contain moving maps names the calculus of its patterns without the maps, on the same worlds. Everything its patterns say that is not about a map belongs to it, also constants and relations defined from maps. The level counts as one with moving maps only if some copy is not forced by a finite pattern without maps (`Own`), in every world above some size. If every copy is forced, the result is credited to the calculus without the maps, which is judged by itself. Beside the score we report whether the maps give new names (`News`), and the order type of the points with a name, with and without the maps. These entries are no proof of content. That is judged by strength bounds from both sides and by a use in a proof, as before.

**What would change:**
- `mmp`: no longer a level with moving maps; its theorems count for `mrp`. This would answer the open question about `mmp` with no.
- `mrp`: stays a calculus of two relations defined from maps, with a representation theorem, and with the entry "weak orders, names up to ω^ω". It would not be the level with moving maps that the programme asks for.
- `closedMovers`, `oneMover`, `allMovers`: meet the new condition over order alone. Nothing else changes: `closedMovers` still fails decision 7, the other two still fail the first score.
- `named-mover` with h not the identity: meets the condition along every α > ω^ω. Whether a map with a rule chosen by hand is the kind of map that is meant stays a judgement, and the rest of decision 7 is for its own lane to report.
- Stage 0, `order`, `clos`, `decomp`, `fin`: no change, no moving maps.
- Mixed: no change now. The part without maps would have to be fixed before it is judged.
- So no level becomes finished, and none that was finished is lost.

**Against a change:**
- The condition can be met by a trivial level (`blk`), and by a map whose rule is chosen by hand (`named-mover`). It catches `mmp`, not every empty level, and could give false confidence.
- It needs a judgement, the choice of the part without maps, as the closure already does.
- It adds one more item to a long test. The same effect could be had without a new rule, by answering the question about `mmp` with no and keeping strength and use as the real requirement.

**My recommendation:** take the condition as a filter, report the two other entries, and set no threshold for the order type.

## Checks

Official build of the five modules: exit 0, 6953 jobs (`scratch/build-summary.log`). Axioms: 94 declarations, at most propext, Classical.choice, Quot.sound (`scratch/AxCtt.lean`, `AxCtt.log`). leanchecker: all five modules, exit 0 (`scratch/kernel2.log`, `kernel3.log`). No `sorry`, no `native_decide`. No existing module changed.

## Suggested text

`ROADMAP.md`, "Still to be asked", in place of the question on `mmp`: whether decision 7 gets a condition for levels with moving maps: some copy is not forced by a finite pattern without maps (`Own`). `mmp` fails it, the levels of movers and `named-mover` (rule not the identity, along α > ω^ω) meet it, and a trivial level can meet it too (N:content-test, section 4).

`ROADMAP-DETAILS.md`, after the text on `mmp`: Two conditions compare a level with its patterns without maps [Lean, not audited; `lanes/main/agents-2026-12-23/content-test/NOTE.md`]. `Own`: some copy is not forced by a finite pattern without maps in the same world. `News`: some point of a least copy has no name without the maps; it implies `Own` if least copies exist without the maps (`News.own`). `mmp` over `mrp` meets neither, in no world (`mmp_not_own`, `mmp_not_news`). `closedMovers`, `oneMover` and `allMovers` over order alone meet `Own` along every infinite α and `News` along every α > ω. Along α the names of `mrp` are the points below ω^ω (`mrp_named`). `nmv b h` with h not the identity meets both along every α > ω^ω, over `mrp` with first point 0 (`nmv_news`). The conditions do not measure content: the made-up level `blk`, whose map is a colour, meets both, passes the five parts, and has `Types` and `Few`.

## Next target

If the user takes the condition: test `closure-fixed` when it reports. Otherwise the open question behind the cheat: can a level with `Passes`, `Types` and `Few` whose relations are finitely many colours name points of type ω^ω or more?
