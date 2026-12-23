# Test-content: a condition against patterns that name their points

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [Lean, scratch] is checked in a scratch folder, [hand] is argued here only, [open] is not known to me. `Level.Passes`, `RoadCrossRootMainBenchDef` and ROADMAP.md are not changed.

## 1. Result

No single condition from the list does it. Two together do, and stage 0 meets both:

- **B (`Level.Types`).** Every finite set of points of a world is a copy of a pattern with as many points, and the pattern determines what its copies look like: any two copies of it, also in different worlds, are copies of the same patterns, also after a choice of places.
- **F (`Level.Few`).** For each n there are only finitely many patterns with n points, up to having the same copies in all worlds.

Neither speaks of names. Together they say that the patterns are exactly the finite substructures of the worlds. Every trick of audits 26, 28 and 33 fails one of them, and with both, in an infinite world some pattern with n points has infinitely many copies, for every n > 0 (`many_copies`, `names_out`) [Lean].

## 2. Weak points

1. **B and F do not say that a level has content.** Order alone passes `Passes`, B and F on ω followed by the rationals, which is not even a well-order (`line_rat`). ℕ with its order and any computable set of numbers as a colour (infinite, with infinite complement) passes too (`col_passes`, `col_types`, `col_few`) [Lean]. B and F exclude patterns made to fit; strength and use have to be judged separately.
2. **They are strict.** Of the levels in ROADMAP.md that pass, only stage 0 meets both. `order`, `decomp`, `fin` and `closedMovers` lose. Asked for as a condition, they would leave no level above stage 0 with the first score.
3. `order` fails B for a small reason: a pattern may have seeds that no point uses (`order_not_types`). I expect B to hold if such patterns are left out [hand, not checked in detail]. F fails in any case, because of the names without seeds.
4. The charts fail B because no chart has fewer than two points (`charts_not_types`). This says nothing about Mixed. I did not look at B for two or more points, nor at F for the charts.
5. I do not know whether some level with B, F and `Passes` names all points of a long well-order by a trick with more relations [open]. The obvious trick fails, see section 5.
6. Stage 0 meets B and F almost by definition: its copies are exact and its language has three relations. The one step with work is a code for every finite set of points (`exact_code`).

## 3. Conditions and levels

Yes and no are [Lean] unless marked. W is the weak form of B: every finite set of points lies in a copy of a pattern that determines its copies. C: leaving out points of a pattern gives a pattern.

| Level | `Passes` | B | F | C |
|---|---|---|---|---|
| stage 0 (`zero`) | yes | **yes** `zero_types` | **yes** `zero_few` | yes `zero_omit` |
| order and addition (`sums`) | no: `Least` fails; second score along ω | **yes** `sums_types` | **yes** `sums_few` | not checked |
| order calculus (`order`) | yes | no `order_not_types` | no `order_not_few` | yes [hand] |
| one or all movers (`oneMover`, `allMovers`) | no: `Least` fails | no `oneMover_not_types`, `allMovers_not_types` | not checked | not checked |
| `closedMovers` | yes | no `closedMovers_not_types` | not checked | yes [hand] |
| `decomp` | yes | no [hand] | no `decomp_not_few` | not checked |
| `fin` | yes | no [hand] | yes [hand, from `fin_lang`] | not checked |
| charts (`valid`) | no under total F: `Least` fails; second score | no `charts_not_types`, trivial | not checked | not checked |
| one constant per pattern (`consts`) | yes, if the order is computable | no `consts_not_types` | no `consts_not_few` | yes [hand], trivial |
| lists of constants (`tups`, new) | yes `tups_passes` | yes `tups_types` | **no** `tups_not_few` | yes `tups_omit` |
| the trail (`trail`) | yes | **no** `trail_not_types` | yes `trail_few` | no `trail_not_omit` |
| filled patterns (`filledLevel R`) | yes `filled_passes` | **no**, unless R is the same for all pairs x < y (`filled_types`) | yes `filled_few` | yes `filled_omit` |
| order alone (`line`, new) | yes `line_passes` | yes | yes | yes [hand] |
| order and a computable set (`col`, new) | yes `col_passes` | yes | yes | yes [hand] |

The results for `consts`, `tups` and `trail` assume that the numbering has no repetition, and for B of `tups` that every point has a number. The proofs marked [hand]:

- `decomp`, B: a pattern with one point is closed only if the point is 0 or indecomposable, so the point 2 alone is no copy. `fin`, B: the first point of every pattern is 1, so no other point alone is a copy.
- `closedMovers` and `consts`, C: the pattern with k points and no movers is closed; for `consts` nothing can be left out.
- `order`, `line`, `col`, C: take the shorter list or the smaller number.

Neither B nor F can be dropped: `tups` meets B and not F, `trail` meets F and not B.

## 4. The other candidates

- **"Lies in a copy of a pattern" (W) is too weak.** The trail meets it, with patterns that determine their copies, if every point has a number (`trail_lies`) [Lean].
- **Closed under leaving out points (C)** excludes only the trail. The filled patterns meet it with the pattern that says nothing.
- **Many copies, or a point that is moved.** If some pattern must have infinitely many copies, or some point must move, constants alone and the trail are excluded, but `order` and `decomp` meet it and still have a constant for every point without a seed (`const_named`) [Lean for the constants, hand for the rest]. If every pattern must have copies above every bound, `sums` is excluded too, because of the point 1, and the filled patterns for y = x + 1 are not [hand]. For stage 0 I do not know it [open].
- **Agreement between worlds that are not beginnings of each other** excludes nothing: constants pass with two such worlds (`not_initial`, `audit-26/scratch`) [Lean, scratch].

## 5. Why B is the right half against restricted patterns

With B no finite set of points can be left out, so `Least` becomes a statement about the worlds and cannot be arranged by the choice of patterns. This is what goes wrong for `closedMovers` along ω: 0, 1, 2 are moved by one step and 0, 2, 3 are not, but every pattern with the copy 0, 2, 3 has the copy 0, 1, 2 too (`ext_023`). Movers say what is possible, never what is impossible. And with B, maps that keep copies also reflect them (`Types.reflect`) [Lean].

The obvious way to name the points of a well-order Y with B and F fails [hand]. Take the points ℕ followed by Y, with the relations <, "is a number" and y = v n for a numbering v of Y without repetition, and all exact patterns. If least copies exist, v is increasing, so Y has type ω. Proof: the pattern n, v n has a least copy, and n = 0 occurs in one, so v 0 is the first element of Y. If v 0, …, v (k−1) are the first k elements in order, take the pattern of k + 1 numbers with increasing values. The numbers 0, …, k−1, m with any m ≥ k are a copy of it. So the last number of the least copy is k, and its value v k is below all v m with m > k.

With colours only, the named points should have a type bounded in terms of the number of colours, by Higman's lemma [conj]. Long orders would then need relations between points, as in stage 0.

## 6. Recommendation, for the user to decide

1. Leave `Level.Passes` as it is: five formal parts, no judgement on content.
2. Add one label to a level, "all finite sets of points are patterns, in finitely many kinds": B and F.
3. Ask for the label whenever a level is counted as finished; without it a pass says only that some calculus with five properties exists.
4. Report it next to the score, not inside it, so that `order`, `decomp`, `fin` and `closedMovers` keep their results and lose only the label.
5. With the label today: stage 0 with the first score, order and addition of one measure with the second score along ω, where recovery fails.
6. So for levels with addition or moving maps, B and F together with the second score is the realistic aim: with all patterns allowed, least copies already fail for order and addition.
7. Do not use "finite language", "closed under leaving out points", "lies in a pattern" or "many copies" alone: each is met by an artificial level or excludes a good one.
8. The label does not measure content. Keep strength bounds from both sides and a use in a proof as separate requirements.
9. A useful number beside the label is the order type of the named points: ω for the artificial `line` and `col`, the height of the core for stage 0.
10. If only one of the two is wanted, take B: it excludes the filled patterns, the trail and `closedMovers`. Of the known tricks only lists of constants remain, and these are easy to see.

## 7. Modules

- `RoadCrossRootMainBenchContMov`: `closed_om`, `contains_om`, `least_om`, `gapD_least`, `towD_least`, `filled_passes`, `closedMovers_common`. `RoadCrossRootMainBenchContExp`: `const_named`, `empty_world`. `RoadCrossRootMainBenchContStage`: `met`. These are the theorems of audit 33, unchanged, in the namespace `MainBenchCont`.
- `RoadCrossRootMainBenchContDef`: the conditions, the general theorems, stage 0, order and addition, the order calculus, constants, trail, `tups`, `line`.
- `RoadCrossRootMainBenchContTab`: movers, filled patterns, `decomp`, charts, `col`.

Official builds with exit 0: `scratch/build-summary-1.log` to `-3.log`; the last one has all five modules. `scratch/Ax.lean`, `Ax.log`: 146 declarations, no `sorry`, at most `propext`, `Classical.choice`, `Quot.sound`; no clash of names when imported together with all `RoadCrossRootMainBench*` modules.

## 8. Proposed text for ROADMAP.md

1. Paragraph on `Level.Passes`: replace "(`closed_om`, `filled_passes`, `audit-33/scratch`)" by "(`closed_om`, `filled_passes`, `RoadCrossRootMainBenchContMov`)". Where `const_named` or `met` are cited: `RoadCrossRootMainBenchContExp`, `RoadCrossRootMainBenchContStage`.

2. The same paragraph, after "also with exact copies (`trail_exact`, `audit-28/scratch`).":

> Two conditions together exclude the known tricks, and stage 0 meets both: every finite set of points is a copy of a pattern that determines what its copies look like (`Level.Types`), and for each n there are finitely many patterns with n points up to having the same copies (`Level.Few`) [Lean, `RoadCrossRootMainBenchContDef`, `ContTab`, not audited]. With both, not all patterns can be names (`names_out`). Order with addition meets them too; the order calculus, `decomp` and `closedMovers` do not. They do not measure content: order alone passes with both (`line_rat`). Whether they become part of the test is open (`lanes/main/agents-2026-12-23/test-content/NOTE.md`, section 6).
