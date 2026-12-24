# mover-maps: patterns that contain the maps, iterates and stages, a program for the minimal copies

Date 2026-12-23. Continues `../mover-rep/NOTE.md` (level `mrp`, closure `Cl`). Modules in `lean/LogicUnity/CrossRepo/`: `RoadCrossRootMainBenchMmp{Act,Map,Prog,Iter}.lean`, namespace `MainBenchMrp`. Order and moving maps only. A mover of α is an increasing map from α into the ordinals.

**Answer.** There is a level `mmp` whose patterns contain the maps, and everything goes over from `mrp`, with a representation theorem that includes the maps. But it is a definitional expansion: the maps add no condition, and the pattern without maps already decides how its maps act, also after any number of applications. So the user's question whether `mrp` "contains" maps has no mathematical content left: both levels have the same copies. Along iterates only the order of the indices matters. `min_parts` has a program.

## Weak, missing, open

1. **`mmp` is `mrp` with more names** (`mmp_expand`). It passes because `mrp` passes. It does not answer the wish for a calculus in which moving maps carry information of their own.
2. **Where the maps would carry information, the test fails.** If the mover belongs to the world and the pattern names it (`nam`), not all worlds agree (`nam_not_agree`: two movers on ω + 2; on the ordinal 1 any two worlds agree). Occurrence and least copies for `nam` were not examined.
3. **The comparison under iteration is trivial** (`iter_copy`): the patterns see the order of the indices and nothing of the measure. So no strength can come from the measure through these patterns.
4. The program (`min_program`) is only for maps that **must** belong to movers. For diagrams that also forbid maps, the finite set exists (`min_parts`), a program is open.
5. The program is computable, not shown to be primitive recursive: it is a search with a proof that it ends, on top of the list of `MainMfr.front`, which itself is a search through a large box. It was not run on an example. That list comes from `movers-front` (not audited).
6. `words_known` is about the least movers of the partial maps. An arbitrary mover with the same pairs can act differently on other points; then these values have to be named as points of their own.
7. Only critical points of iterates, not their other points. `stage_points` needs a level (L_δ[V], ∈, V) with a normal measure and ω·δ = δ, so a large cardinal; nothing else here does.
8. `Types` fails for `mmp` as for `mrp`. No strength bounds, no use in a proof, no second reader, no comparison with the literature, no novelty claimed.

## The questions

**1. Patterns with maps.** A pattern of `mmp` is a structure with the eight laws and a finite list of partial maps between its places; the test `Fit` for a map looks at two pairs at a time. In a copy each map has to belong to a mover.
- Five parts, `Few`, `Lies`, `Common` go over (`mmp_passes`, `mmp_few`, `mmp_lies`, `mmp_common`), with the same embeddings `Scales`. `Types` fails (`mmp_not_types`).
- **Representation** (`mmp_rep`): the copies are exactly the finite closed sets with finitely many partial maps between their points, each belonging to a mover; two of them are copies of one pattern iff they are isomorphic with the maps; every pattern occurs in every α ≥ ω^ω.
- **Composition** asks for no larger closure: composites of partial maps that belong to movers belong to movers (`comp_has`), and on finitely many places there are finitely many.
- **Application** does: a finite set that is closed under a mover is fixed by it, point by point (`app_fixed`). So no finite set with a point that moves is closed under application. What remains is one application, or any fixed number: finitely many points with finitely many movers, defined everywhere, lie in a copy together with the images and the pairs (`mmp_part`).
- **Nothing new comes from application.** Each partial map that belongs to a mover belongs to a least one, given by a formula (`act_least`); embeddings commute with least movers (`scales_act`); and **each copy of a pattern is the image of its least copy under an embedding of ω^ω** (`from_least`). So the points that one gets by any words of least movers are, up to one embedding, the same in all copies (`words_known`), and their order is decided by the pattern (`words_order`).

**2. Iteration.** M is any measured structure, M_α its iterate along α.
- The relations of the patterns can be defined from the maps M_α → M_γ and the critical points. The copies in M_α are then the images of the copies in the world α, for every M (`iter_copy`).
- The map M_α → M_β of an increasing σ keeps the patterns iff σ is an embedding (`iter_maps`). Not every σ is one: 0 ↦ 0, n ↦ n + 1 is not (`not_scales`).
- **A stage of a stage gives the same patterns.** The iterate of the stage M_α along β is M_{α+β}, and its critical point j has the index α + j (`stage_points`). j ↦ α + j is an embedding (`stage_scales`), and a tuple is a copy iff its shift is (`stage_copy`). If only the maps are allowed that fix all indices below α, the same partial maps belong to movers (`stage_movers`).

**3. The program.** `min_program`: from a diagram D of m points and finitely many partial maps, `prog D` is a finite list of patterns with places such that in every world the minimal copies of D are exactly these parts of the least copies, these parts of all copies are copies of D, and each copy of D lies above such a part. `prog_computable`, `prog_valid`.
Along ω^ω movers into longer orders and movers into ω^ω give the same copies (`ext_high`), so the bound and the list of `movers-front` can be used there. From ω^ω the result goes to all worlds (`parts_all`).
Difference to α → α: there the list depends on α (`exD_least` in `movers-front`); for movers into longer orders one list serves all worlds.

**4. Table.**

| requirement | `mrp` | `mmp` |
|---|---|---|
| `Passes`, all ordinals | met (`mrp_passes`) | met (`mmp_passes`) |
| `Few` | met | met (`mmp_few`) |
| `Types` | not met; met for closed sets | not met (`mmp_not_types`) |
| closure from the intended structure | met, if accepted (`Cl`, `exists_hull`) | the same; closed under composition (`comp_has`), closure under application impossible (`app_fixed`) |
| finite closed diagrams represented | met (`mrp_rep`) | met, with the maps (`mmp_rep`) |
| the patterns contain the maps | no; they decide them | yes, without new information (`mmp_expand`) |
| what restriction preserves | met (`min_parts`) | the same |
| a program for the minimal copies | met for maps that must belong to movers (`min_program`); open with forbidden maps | the same |
| embeddings with a description of their own | met (`scales_iff`) | the same |
| comparison under iteration | met, trivially (`iter_copy`, `iter_maps`, `stage_points`, `stage_copy`) | the same for the structure and for which maps belong to movers; not written out as a level |
| strength bounds from both sides | open | open |
| use in a proof | open | open |

## Proof ideas

- `act x y z` is the largest of z and y i + (z − x i), x i ≤ z. Each mover with the pairs is at least that, and it is a mover itself.
- `from_least`: write the points below ω^ω as sums of powers ω^k and replace each k by the k-th exponent of the copy. The order of two sums depends only on the order of the exponents, so the map is well defined, and it takes steps ω^k to steps.
- `app_fixed`: take the largest point of the set that moves; its image is a larger point of the set, so it is fixed, and two points have the same image.
- `nam_not_agree`: worlds ω + 2 with z ↦ z + 1, and with the mover that is the identity below ω. The least pair x, σ x is 0, 1 in the first and ω, ω + 1 in the second; the point 2 has a name without the mover and lies above 0 but below ω.
- `min_program`: for each minimal copy along ω^ω search a structure with the laws and places in it whose least copy gives the minimal copy and does not go above it. `part_below` of `mover-rep` says that there is one.

## Checks

Official build of the four modules: EXIT 0, 4171 jobs (`scratch/build-summary.log`). Axioms: 115 declarations, only propext, Classical.choice, Quot.sound (`scratch/AxMmp.lean`, `AxMmp.log`). leanchecker: all four modules, exit 0 (`scratch/kernel-summary.log`). No `sorry`, no `native_decide`. No existing module changed.

## Suggested text for ROADMAP.md

After the text on `mrp`: The level `mmp` has the maps in its patterns: closed sets with finitely many partial maps, each belonging to a mover, with the five parts and a representation theorem with the maps (`mmp_passes`, `mmp_rep`). It is a definitional expansion of `mrp` (`mmp_expand`): the pattern decides which partial maps belong to movers, and also the order of all points that one gets by applying their least movers any number of times (`words_order`), because each copy is the image of the least copy under an embedding (`from_least`). A finite set closed under a mover is fixed by it (`app_fixed`); if the mover itself belongs to the world and is named, not all worlds agree (`nam_not_agree`). Along the iterates of one measure the patterns see only the order of the indices (`iter_copy`), and the iterate of a stage gives the same patterns (`stage_points`, `stage_copy`). A program computes the finite set of `min_parts`, for maps that must belong to movers (`min_program`). Open: strength bounds, use in a proof, a program for diagrams with forbidden maps [Lean, not audited; `lanes/main/agents-2026-12-23/mover-maps/NOTE.md`].

In "Still to be asked": the question on `mrp` can be put more simply. With and without the maps in the patterns the copies are the same (`mmp_expand`). What is left to decide is whether a level in which the copies are the same with and without the named maps is what decision 7 is meant to accept.

## Next target

A second reading of `mover-rep` and `mover-maps` by another agent, before ROADMAP.md builds on them; above all of the claim that `Cl` is the right closure. For me: the program with forbidden maps. The levels of `movers-front` can be kept there as they are, since they seem to keep the outcome of each comparison [hand, read only in the note]; what is missing is a bound for the coefficients, where cutting at 2^t is not enough, because a forbidden map can require a gap to be large.
