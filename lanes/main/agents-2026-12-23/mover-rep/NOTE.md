# mover-rep: closed patterns with moving maps against decision 7

Date 2026-12-23. Modules in `lean/LogicUnity/CrossRepo/`: `RoadCrossRootMainBenchMrp{Def,Pat,Level,Sub,Old}.lean`, namespace `MainBenchMrp`. No large cardinal is used; `shift_iff` holds for every measured structure.

**Answer.** `closedMovers` meets `Few`, but its condition `Closed` is no closure of sets. There is a closure defined from the maps M_α → M_γ and the points κ_i alone. Its finite closed sets have a calculus with a representation theorem and a restriction theorem, for all ordinals α, with new patterns above ω. This is a new level, `mrp`; `closedMovers` itself is not finished by it. Whether `mrp` counts as a level "whose patterns contain moving maps" is for the user to judge (point 1).

## Weak, missing, open

1. **The patterns of `mrp` contain no maps.** They contain two relations defined from movers: "x, x' is as easy to move as y, y'" (`Easier`) and "y is tight over x" (`Tight`). Which partial maps between the places belong to a mover is then a consequence of the pattern (`moves_pattern`). In numbers the relations say x' − x ≤ y' − y (`easier_iff`) and y = x + ω^ε (`tight_iff`), so the level can also be described without movers.
2. **The calculus is small.** A pattern with n + 1 points is a weak order of n steps (`weak_orders`); this is Cantor's normal form. All least copies lie below ω^ω. Along ω there is one pattern of each size, up to having the same copies (`along_om`), so nothing is said there.
3. `Easier` has a quantifier over maps with values outside the set. Facts about partial maps between the points alone are weaker: 0, 1, ω², ω² + 1 and 0, 1, ω², ω² + ω are both closed and have the same such facts, but different patterns [hand].
4. Movers here go from α into longer orders (M_α → M_γ). In `closedMovers` they go from α to α, which adds a condition on the end of α. With that condition worlds disagree: 0 can go to ω in ω^ω, not in ω·2 [hand]. No theorem compares `mrp` with `closedMovers`, or their embeddings.
5. Only the critical points κ_i of an iterate are treated, not its other points. The worlds are orders without a measure.
6. The finite list in `min_parts` is shown to exist; no program for it is given.
7. The closure was chosen and checked before the patterns were written, but both are in one commit, so the order cannot be seen from git. That it is the right closure is an argument (question 2), not a theorem.
8. No strength bounds, no use in a proof, no second reader, no comparison with the literature, no novelty claimed.

## The four questions

**1. `Few` for `closedMovers`: true** (`closedMovers_few`). A copy depends only on the set of partial maps of the pattern, and on n points there are finitely many such sets.

**2. The closure.** A mover of α is an increasing map from α into the ordinals. These are the maps between iterates that follow an increasing map of the indices, seen on the points κ_i: finitely or infinitely many pairs of indices belong to a mover iff some map M_α → M_γ that follows an increasing map of the indices takes the points κ_x to the points κ_y (`shift_iff`).
For x < y let the stop of x, y be the first point z, x ≤ z ≤ y, to which x cannot be moved while y stays fixed. A set is closed (`Cl`) if it contains the stops of its points. The stop is x + ω^ε, with ω^ε the leading term of y − x (`stop_iff`). Patterns and copies do not occur in this definition.
- Every finite set lies in a least closed set, and that set is finite (`exists_hull`). A finite set is closed iff each of its points is tight over the one before (`cl_tuple`).
- **`Closed` is not this closure.** It is a condition on patterns. Every finite set of points is a copy of a `Closed` pattern, the one without maps (`old_all`). And every pattern with movers that has the copy 0, ω, ω + 1 has the copy 0, 1, 2 (`old_blind`), so no pattern of the older level describes the closed set 0, ω, ω + 1.
- **That the closed set depends on the copy is unavoidable for this closure.** All pairs of points have the same facts about movers (`facts_two`), but the closed set around 0, k has more than k points (`hull_large`). So no finite list of closed patterns covers all copies of a pattern. It can be done for the minimal copies (`min_parts`). For other closures nothing is shown.

**3. The calculus** (`mrp`). A pattern is a finite structure with eight laws (`Laws`), which speak only of the places and are decided by a primitive recursive test (`good_primrec`). The worlds are all ordinals.
- **Representation** (`mrp_rep`): the copies are exactly the finite closed sets; two finite closed sets, also in different worlds, are copies of one pattern iff they are isomorphic for order, `Easier` and `Tight`; every finite structure with the laws has a copy in every α ≥ ω^ω.
- **Embeddings** (`Scales`, without patterns): g takes each step x, x + ω^ε to a step by ω^(h ε), with one increasing h. These are the maps that carry copies to copies (`scales_iff`), and they keep and reflect which finite partial maps belong to a mover (`emb_moves`).
- **Restriction** (`min_parts`): take any diagram of m points, partial maps that must belong to movers and partial maps that must not. There is one finite set of patterns with places, for all worlds, such that the minimal copies of the diagram are exactly these parts of the least copies of these patterns, and below each copy there is such a part. Not preserved: the pattern of the closed set around an arbitrary copy (`facts_two`, `hull_large`).
- **Above ω** (`above_om`): a pattern with three points occurs in every α ≥ ω + 2 and not along ω.

**4. Table.**

| requirement | `closedMovers` | `mrp` |
|---|---|---|
| occurrence decidable, least copies, one program for the comparison, agreement of worlds, embeddings (`Passes`) | met, infinite α (`closedMovers_passes`) | met, all α (`mrp_passes`) |
| `Few` | met (`closedMovers_few`) | met (`mrp_few`) |
| `Types` | not met (`closedMovers_not_types`) | not met (`mrp_not_types`); met for closed sets (`mrp_types_closed`) |
| closure from the intended structure | not met by `Closed` (`old_all`, `old_blind`) | met (`Cl`, `shift_iff`, `exists_hull`), if the user accepts the closure |
| all finite closed diagrams represented, with the intended copies | not met: no such closure | met (`mrp_rep`) |
| what restriction to finite observations preserves | open | met (`min_parts`, `moves_pattern`); a program for the list is open |
| embeddings with a description of their own | `Follows`: weak (audit 33) | met (`scales_iff`) |
| every finite set lies in a copy, pattern determines its copies (`Lies`) | not treated | met (`mrp_lies`) |
| leaving out points gives a pattern (`Omit`) | not treated | not met (`mrp_not_omit`) |
| any two worlds embed in one | not treated | met (`mrp_common`) |
| the patterns contain the maps themselves | yes | no; they decide them (`moves_pattern`) |
| comparison under iteration | not treated | not treated, beyond `shift_iff` |
| strength bounds from both sides | open | open |
| use in a proof | open | open |

So `mrp` meets the second way of decision 7 in place of `Types`, if closure and embeddings are accepted. It is not finished: the last three rows are missing.
`closedMovers` cannot be finished by `Types` (it fails), nor by taking `Closed` as the closure (`old_all`).

## Proof ideas

- Finitely many pairs belong to a mover iff no point goes down and no distance shrinks, which is seen on two pairs at a time (`move_iff`). So all facts are about differences.
- Between consecutive points of a finite closed set the steps are powers of ω. The laws hold for such points (`laws_real`), and a structure with the laws is determined by the comparison of its steps (`laws_unique`, induction on the lengths of the two pairs). So a tuple is a copy iff its steps are powers whose exponents are ordered as the pattern says (`copy_iff`).
- Numbering the steps without gaps (`exists_rank`) gives the smallest possible exponents, so the least copy, with the same places in every world (`copy_least`).
- `min_parts`: the minimal copies in ω^ω are finitely many; the closed set around each stays below its last point. Its pattern decides which of its parts are copies of the diagram (`obs_copy`), so its least copy gives the same minimal copy in every world with room.

## Checks

Official build of the five modules: EXIT 0, 4029 jobs, no warnings in them (`scratch/build-summary.log`). Axioms: 144 declarations, only propext, Classical.choice, Quot.sound (`scratch/AxMrp.lean`, `AxMrp.log`). leanchecker: all five modules, exit 0 (`scratch/kernel-summary.log`). No `sorry`, no `native_decide`. No existing module changed. Hypotheses can be satisfied: patterns with copies above ω exist (`above_om`, `weak_orders`).

## Suggested text for ROADMAP.md

After "`closedMovers_passes` … [Lean, audit 33]": This level has finitely many kinds of patterns for each size (`closedMovers_few`), but `Types` fails, and its condition `Closed` is no closure of sets: every finite set is a copy of a `Closed` pattern (`old_all`). From the maps between iterates alone one gets a closure: add to x < y the first point to which x cannot move while y stays. Its finite closed sets have a calculus `mrp` that passes the five parts for all ordinals (`mrp_passes`), with a representation theorem (`mrp_rep`), embeddings described without patterns (`scales_iff`), and one finite set of closed patterns for the minimal copies of any finite diagram of points and maps (`min_parts`). Limits: the patterns contain two relations defined from movers, not the maps themselves, which they decide (`moves_pattern`); they amount to weak orders of steps ω^ε (`weak_orders`), with nothing to say along ω. Open: comparison under iteration, strength bounds, use in a proof [Lean, not audited; `lanes/main/agents-2026-12-23/mover-rep/NOTE.md`].

For the user to decide: does a level count as one "whose patterns contain moving maps" if its patterns decide the maps but do not contain them?

## Next target

A program for `min_parts`: from a finite diagram of points and maps compute the finite set of closed patterns with places. It would give every pattern with movers the second score of decision 3 in all worlds, through closed patterns. A bound on the exponents and on the number of points in the closed set around a minimal copy would be enough.
