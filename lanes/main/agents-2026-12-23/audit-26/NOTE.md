# Audit 26: the completion test as one statement; patterns with addition

23 December 2026, Claude (Opus 5.6). Read: `RoadCrossRootMainBench*` (513f9f7) with `benchmark-test/NOTE.md`; `RoadCrossRootMainMeasPat*` (9b49fad, 439fd8c) with `measure-calculus-3/NOTE.md`; the sentences on both in ROADMAP.md. Definitions and statements were read in full, proofs in part. No module and not ROADMAP.md was changed. The official builds were not repeated. No theorem and no definition is wrong. Checks: `scratch/Tag.lean`, `scratch/Sum.lean`, with logs; the usual three axioms.

## Wrong or misleading

1. **`Passes` depends on which tuples are called copies, and nothing in it checks that.** The note says that names as pointed patterns keep out the case "any computable presentation of the order would pass". They do not. Take constants as patterns: one point, one copy, its value. Then every linear order with a computable presentation passes, also the rationals (`tag_passes`, `rat_passes`) [Lean]. This goes beyond `point_passes`: such a level can have infinitely many points, in any order type with a computable presentation. Consequences [Lean]:
   - `mixed_tag`: **if `MixedOcc` is proved, Mixed passes all five parts with the ranks as points**, each tape being one constant. So "Mixed passes" means nothing without the copies. The level meant is `charts`, where least copies are open.
   - `of_front`: if a world with a point has the second score, the entries of its lists, taken as constants, give a level that passes on the same points and names every point of every minimal copy. `oneMover_tag` is the case of one mover along ω. So the two scores of decision 3 differ only for copies that are fixed beforehand.
2. **ROADMAP.md, "No level whose patterns contain moving maps passes this test yet"**, is right only for the copies meant (seeds that the movers fit; dyadic charts). Text below.
3. **The order calculus passes in a weaker sense than stage 0.** In stage 0 a pattern contains relations only, and the names are computed from it. In `order` a pattern is a list of names, and a copy is by definition its image under a shift. So comparison of names compares names that are already in the patterns, and least copies come from the first m indices. The labels cannot be left out: a map can keep the order, the seeds and the constants and be no shift (`marks_do_not_recover`).
4. **Note, "What is weak", 2**, contrasts `zero_recover` (close to the definition) with `order_recover` (a theorem). The difference is small, see section 2.
5. **`measure-calculus-3/NOTE.md`, section 9:** "If leastness is to be kept, it needs another order than the pointwise one, or patterns without sums." There is a third way, patterns closed under decomposition; section 5.

Points 1 and 5 were sent to the coordinator during the audit, because two lanes build on these modules.

## 1. The five parts against their words

| Part | Against ROADMAP.md |
|---|---|
| `Occ` | As the words, for each world separately. The program may depend on the world. |
| `Least` | As the words. The points need not be well-ordered. |
| `Compare` | Contains `Least`. The program may depend on the world. `zero` and `order` have one program for all worlds (`Uniform`), which is stronger. |
| `Agree` | As the words, "agreement on the patterns they share"; contains `Least` for shared patterns. **Weaker than the source theorem:** `categoricity_orderTwo` says that a core is isomorphic to an initial segment, with both relations. `Agree` allows a new point between two shared ones (`not_initial`) [Lean]. |
| `Recover` | An equivalence, so stronger than one direction. But for given copies exactly one choice of `Emb` satisfies it, the maps that carry copies (`recover_iff`) [Lean]. It says something only if `Emb` is described independently. |
| `Front` | As decision 3, with the additional demand that the names of the entries have a computable order; that demand is needed (`hidden_guard`). |
| `Passes` | The conjunction. A level without worlds passes; the note says so. |

Not in the definition, and said so there: comparison under iteration, strength, use.

**Names as pointed patterns** agree with the library: `PointedPattern` in `RnCarlson313` is a pattern with one of its points, and its value is the place of that point in the least copy (`lowCore_label`). The choice is right as a reading of Carlson. It is only not a protection against point 1. I know of no formal condition that would be; the copies have to be judged by a reader. Carlson's papers were not opened.

## 2. The two levels that pass

**`zero`.** The worlds are all sound order-two hierarchies on well-orders, with reflection in one direction only. This is the general class of the categoricity theorem and not chosen to make the test easy. The copies are exact; the least one is also the least covering (`low_exact`, `low_least`). The language is without zero and sum. A world where every pattern occurs exists (`zero_full`).

**How close `zero_recover` is to the definition.** An embedding is a map that keeps and reflects <, ≤₁ and ≤₂. These are relations between two points, so a map carries all copies iff it carries the copies of the patterns with two points. The only content beyond this is that each of the three possible cases for a pair is a pattern (`pairCode_spec`). It is no theorem about Carlson's hierarchies: no reflection is used.

**`order`.** The worlds are as meant: any regular uncountable θ, any well-order of indices. The points are those with a name, as the note says; for the others `Recover` could not hold. `order_recover` uses patterns with at most two seeds and at most two points. Its content is that the shifts found for single points fit together. That is a short step, since a copy is by definition a shift of the pattern.

A small difference from the theory: `RoadCrossRootMainMeasCalcPat` calls a tuple a pattern if all its seeds are used (`Full`); `order` does not ask this. So (2 seeds; the point "seed 0") does not occur along an order with one element, though the point is there (`order_unused`) [Lean]. This does no harm to the five parts.

## 3. The negative cells and the guards

- `oneMover_not_least` is the real statement, for every index order from ω on. `oneMover_not_compare` and `oneMover_not_agree` follow from it alone, as the note says. The same holds for `valid_not_compare`; there is only one world there, so agreement says nothing beyond leastness.
- `valid_not_*` need total F, and the table says so.
- `oneMover_not_recover` shows that the increasing maps are the wrong embeddings along ω. It is no defect of the level, since the right set exists for every level (`recover_iff`). In the table "fails" should read "not these maps".
- `movers` is about seeds in an index order, `order` about points of an iterate. The two rows do not have the same points.
- The guards are right, and each fails the part it is meant for. `fork` also fails 3 and 4, `hidden` also the second score; both are stated. What was missing is a guard for point 1.

## 4. Patterns with addition: definitions

`Ft`, `holds`, `Copy`, `IsThree`, `IsMin`, `Fact` are as the note describes, and can be built on.

- `Copy`: signed facts; a list may be incomplete or contradictory. `IsThree` fixes every fact, also sums with repeated points and absorption (x + y = y).
- `IsMin` is `Minimal` (`isMin_iff`) [Lean].
- `Fact` holds for every property that depends on the facts only, so for every `Copy` (`copy_fact`).
- `three_no_least` holds along every index order; `positive_no_least` for positive facts. Both rest on natural numbers and have nothing to do with the measure.
- `same_infinite`, `occurs_iff`: as stated, one program for all θ.
- `least_without_sums`: the index order lies in the same universe as θ. The docstring says "every well-order".
- `minCopies_iff`: the list is right, but one copy can stand in it several times. It contains every tuple of names from the search space that names a minimal copy (`all_names`) [Lean], and names are not in normal form there: ω and 1 + ω are both allowed. So its length is not the number of minimal copies.
- `sums_needed`: as stated. It answers the open condition of `recover_plus`.

## 5. Least copies with sums: closed patterns [hand]

Call a pattern closed if all facts about its points are fixed and every point other than 0 is, by sum facts of the pattern, a sum of points that are marked as indecomposable (powers of ω). Then a pattern that has a copy along a well-order has a least one.

Reason: the indecomposable points of a copy are ω^e with exponents e. All facts depend only on the order of these exponents and on their kind: 0 (the point 1), a seed (closed), or neither. So the copies correspond to the choices of exponents in the given order and of the given kinds. The pointwise minimum of two such choices is one again, and sums grow with the exponents. The rest is the argument of `least_without_sums`.

The three points of `three_no_least` are not closed in this sense. `Ft` has no fact "indecomposable", and the facts about the listed points do not express it, so it would have to be added. As I remember, Carlson's patterns with addition are closed in a similar way; the source was not opened. Not examined: whether this survives the facts for x·ω^(ω^j), which relate the exponents to each other.

[computation] The point 1 alone does not close a pattern: 1 < x < y < z without sums among them has exactly one minimal copy among numbers below 12, (1,3,5,7), and there 3, 5 and 7 are not sums of points of the pattern.

## 6. Text for ROADMAP.md

"Where this is going", last two sentences of the second paragraph:

> **With the copies that are meant (seeds that fit the movers, dyadic charts), no level whose patterns contain moving maps passes this test yet.** The order calculus of stage 3 passes the part that is stated in Lean; its patterns are lists of names of points, without moving maps, and strength bounds from both sides are missing.

In the next paragraph, "not audited" becomes "audit 26", "Stage 0 passes" becomes "Stage 0 passes, in the language without zero and sum", and the sentence on what is not in the definition becomes:

> Comparison under iteration, strength and use are not in the definition. Nor does it check that the copies are the intended ones: with constants as patterns every computable presentation of a linear order passes, and Mixed would pass with ranks as points as soon as `MixedOcc` is proved (`audit-26/scratch/Tag.lean`). So a pass counts only for copies fixed beforehand. `Agree` is weaker than Carlson's categoricity, which gives an initial segment.

Stage 3 row, patterns with sums: "[Lean, not audited]" becomes "[Lean, audit 26]", and after `three_no_least`:

> (the three points are not closed under decomposition; for closed patterns with a mark for indecomposable points a least copy exists [hand, audit 26])
