# stage-3-final: second reading of beyond-steps, and the stage 3 page

24 December 2026, Claude (Opus 5.6), subagent; a session of the same model as the authors. Grades: [Lean] in a library module, [hand] argued here.

## 1. Wrong, missing, or said too strongly

1. **ROADMAP.md: "a calculus on the points κ_x alone cannot see the measure" is right for the first half of its reason and misleading for the second.** Bounded formulas with parameters from L_δ[V] do depend on V: for A ⊆ κ in L_δ[V], κ_x is in the image of A for every x if A ∈ V and for no x otherwise (`param_iff` [Lean, new]).
   So the list of true formulas contains V ∩ L_δ[V], and one formula tells apart two measures that disagree on a common set (`param_differ` [Lean, new]). What is proved is that the answer is the same for all tuples of one order, so no new relation between points arises. beyond-steps says this in section 3 ("The measure decides which formulas are true"); the roadmap dropped it.
2. **`rf_core` is about maps of the indices.** `Rf T` is defined on the ordinals; the maps between iterates do not occur in it. The passage is `points_only` in words [hand]. The core may also be small, for T = {id} for example.
3. The old page still had results as unread that have a second reader now, and it asked ω^δ = δ for Σ₁-elementary maps, where any limit δ is enough (`Dir.Ale.map_sigma`). Both are changed.
4. Found and changed in `STATE.md`: several outdated "not audited" (closed lengths, all limits, `CoitGap`, `mrp`, `mmp`), and `short_to_measure` without two of its hypotheses.

## 2. Second reading of beyond-steps

**Verdict: no definition or theorem is wrong.** All four modules read completely; the library theorems they cite only by statement.

| Item | Reading |
| --- | --- |
| `Dep`, `dep_iff` | right; `Dep` speaks about copies in all ordinals, `dep_iff` brings it back to embeddings of γ |
| `Steps`, `Steps.below`, `first`, `not_steps` | right. "Does not break up" only means: seen by no stage of this one ladder |
| `steps_add`, `steps_const`, `steps_mul`, `steps_shift`, `steps_indec` | right; `steps_shift` fails for β ≥ ε₀ only because β itself is a value |
| `not_steps_pow`, `one_not_steps`, `two_not_steps`, `row_one_not_steps` | right; the last two for every presentation `rows` of the first two relations, which is a hypothesis |
| `Its`, `red`, `redIso` | right. In `Its` there is one map for each increasing map of the indices, so "the maps" means these and no others |
| `Inv`, `points_only` | right. `Inv`: invariant under isomorphism of such systems. The theorem is applied to `red M`, so quantifiers run over points only |
| `same_truth`, `def_dep` | right, for all limits δ, also for ill-founded iterates |
| `rfHier`, `rf_core` | right, for every class of increasing maps with the identity and closed under composition |

**What a reader may conclude from `points_only`:** patterns made of points, order and these maps are patterns of ordinals, and no such calculus can be a statement about κ, δ or V. He may not conclude that such a calculus is poor (≤₁ and ≤₂ are of this kind), nor that the measure is invisible as soon as other data are allowed.

**What escapes:**
- elements of the iterates that are not points, for example values f(κ_x);
- parameters: the truth values, but not a relation between points (point 1);
- unbounded formulas over L_δ[V];
- κ_x = x, which depends on κ, δ and V; its solutions below θ contain a closed unbounded set;
- maps between iterates that are not given by a map of the indices. By `over_unique` a map that keeps bounded formulas, fixes the images of L_δ[V] and takes points to points as an increasing map of the indices does is the given one; other maps were not examined;
- several measures.

**Without parameters nothing is seen** [hand]. In a bounded formula about points all quantifiers run over ordinals below the largest point, and no such ordinal and no point is in the measure of the iterate. So the formula is a first-order statement about (κ_y, <) with the points below κ_y. By `kappa_form` κ = ω^(ω^a), a > 0, a multiple of ω^ω. By Łoś's theorem for bounded formulas the type of κ_x in κ_y is that of almost all ξ < κ in κ, and almost all ξ are multiples of ω^ω. The first-order theory of ω^ω·ζ, ζ > 0, does not depend on ζ. So the same formulas hold for all κ, δ and V.

## 3. The page

`lanes/main/stage-3/EXPOSITION.md` is rewritten: 3 700 words, as before. New: section 0 (question and answer), the table of levels with moving maps, section 4 "What this cannot show", section 5 with the partition property and what a further calculus would need. Shortened: iterates (now for all limits δ only), small levels, products, axioms, order type of the names. Left out: order alone and decomposed points in the table, lengths of the form ω^(ω^a), iterates along other linear orders, J-levels, ideals and games except one sentence; they stand in `STATE.md` or ROADMAP-DETAILS.md.
Dagger now means "no second reader". By that rule daggers fell where an audit note covers the lane.
What is standard is quoted from close-a, section 6, *from memory*; nothing was looked up.

The work of the lanes still running is left open: strength of named maps in models, derivations in RCA₀, finite models, `mul-movers`. `rep-complete` is cited as not audited.

`STATE.md`: new section "Moving maps", corrected audit marks, new list of open points; the clause on `rep-complete` that the main thread added is kept.

## 4. Checks

- Names on the page: 92, all found; statements and axioms printed (`scratch/Names.log`, `Names2.log`): propext, Classical.choice, Quot.sound at most.
- New module `RoadCrossRootMainBenchBysSee`: official build exit 0 (`scratch/build-end.log`), kernel replay exit 0, also for the four modules `BenchBys{Test,Refl,Its,Map}` (`scratch/kernel.log`). No existing module changed.
- Names in `STATE.md`: each occurs as a declaration in the library (by text search).
- **Not checked:** the library theorems under `Refl` and `Map` (`categoricity_orderOne`, first pair of ≤₂, `endpoint_semantic`) beyond their statements; the notes use-in-proof, named-strength and rep-complete, which the page cites with a dagger or as hand; whether the page is clear to a mathematician outside the project.

## 5. Corrections for the roadmap, each old text occurs once in its file (`scratch/corr.py` counts)

1. `ROADMAP.md`
   - Old: For one measure, a calculus on the points κ_x alone cannot see the measure: what is defined from points, order and maps applied to points is a statement about the indices (`points_only`), and a bounded formula with parameters from L_δ[V] cannot tell apart two tuples of points of the same order (`same_truth`). One reflection relation defined by the maps between iterates has as core an initial segment of (ε₀, ≤₁) (`rf_core`) [Lean, not audited, N:beyond-steps]. So no level on the points alone is planned. Calculi with other elements of the iterates are not covered.
   - New: For one measure: what is defined from the points κ_x, their order and the maps given by increasing maps of the indices is a statement about the indices, the same for all κ, δ and V (`points_only`; close to a tautology). A bounded formula with parameters from L_δ[V] cannot tell apart two tuples of points of the same order (`same_truth`), so it gives no relation on the points beyond order; which formulas hold does depend on V: κ_x is in the image of A iff A ∈ V (`param_iff`). One reflection relation defined by increasing maps of the indices has as core an initial segment of (ε₀, ≤₁) (`rf_core`) [Lean, second reader N:stage-3-final; N:beyond-steps; `param_iff`: `RoadCrossRootMainBenchBysSee`, not audited]. So patterns on the points alone say nothing about the measure, and no such level is planned. Not covered: other elements of the iterates, unbounded formulas, κ_x compared with x, maps between iterates that do not come from the indices, several measures.

2. `ROADMAP-DETAILS.md`
   - Old: two tuples of points of the same order satisfy the same bounded formulas with parameters from L_δ[V] (`same_truth`, `def_dep`); reflection of one relation by maps between iterates,
   - New: two tuples of points of the same order satisfy the same bounded formulas with parameters from L_δ[V] (`same_truth`, `def_dep`), but which formulas hold depends on V: for A ⊆ κ in L_δ[V], κ_x is in the image of A for all x if A ∈ V and for no x otherwise (`param_iff`; so one formula tells apart two measures that disagree on a common set, `param_differ`) [Lean, `RoadCrossRootMainBenchBysSee`, not audited]; without parameters the same formulas hold for all κ, δ and V [hand, N:stage-3-final]; reflection of one relation by increasing maps of the indices,

3. `ROADMAP-DETAILS.md`
   - Old: Not covered: elements of the iterates that are not points [Lean, not audited; `lanes/main/agents-2026-12-23/beyond-steps/NOTE.md`].
   - New: Not covered: elements of the iterates that are not points, unbounded formulas, κ_x compared with x, maps between iterates that do not come from the indices [Lean, second reader: `lanes/main/agents-2026-12-23/stage-3-final/NOTE.md`; `lanes/main/agents-2026-12-23/beyond-steps/NOTE.md`].
