# Track A: which maps, supports and repeated witnesses the common construction must preserve

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-1149-claude-opus56-track-a`. Five new modules, no existing module and not ROADMAP.md changed.

| Module (`lean/LogicUnity/CrossRepo/`) | Content |
|---|---|
| `RoadCrossRootMainTrack` | the statement: `Family`, `Laws`, `IsMap`, `Common`, `Same`; `laws_iff`, `common_iff` |
| `RoadCrossRootMainTrackFamilies` | the families: `points`, `pins`, `ordinals`, `tables`, `idempotents` (`critical` is in the first module) |
| `RoadCrossRootMainTrackTapes` | what every common construction carries over: the realized tapes |
| `RoadCrossRootMainTrackTests` | five stronger readings refuted; one normal measure; fragments |
| `RoadCrossRootMainTrackStatement` | the four families: `four_common`, `three_same`, `four_same_iff`; tests of weakness; product tails |

"Total F" is the hypothesis `Leveled` (Laver's F is total). It is open without large cardinals, and all results below use it unless another hypothesis is named.

## Wrong, weak or empty, first

* **The documents name two different lists of four.** The charter, PROGRAMME.md and I1-PROGRAMME.md: patterns of resemblance; dilators and ptykes; Laver tables and free left-distributive algebras; idempotent ultrafilters. The entry TRACK A of ROADMAP.md and the note of the lane stages: the initial model; ordered-list idempotents and tables; product tails; predilator fragments. The second list has no patterns, and two of its entries are parts of a family and not families (`tail_no_name`, `fragment_not_closed`). Here the first list is used.
* **Patterns of resemblance are not covered.** The library has no action of words on the relation structures of R₂. "Patterns" here are the pins and tapes of the compiler (patterns of embeddings). Ptykes are not covered either, and of the dilators only the critical predilator, at the order ℕ.
* **`Common` is weaker than it sounds.** It holds for the four families from total F alone, and for any collection of families with the laws (`common_iff`): the content is in the laws and not in the word "common". The common object is one of the four, the critical names.
  **Remark (audit 19):** More exactly: `Common` holds for a collection iff it holds for each family alone (`common_single`). The laws contain the action of the initial model on the marks (`point`, `slot`), and every family with the laws lies between the marks and the critical names (`marks_in`, `laws_iff`). The maps lead from the families into the object; the object does not produce the families. A map from the critical names back to one of the other three exists iff `Limit.Exact` (`back_iff`). In pins, tables and idempotents the omission is by definition the arrow of uᵢ and the support is by definition the set in the law; for the critical names the fresh product is by definition the minimum. Supports and fresh products are determined by the rest (`supp_forced`). So these laws are theorems with content only for the critical names (supports) and for the other three (fresh products). [Lean, `audit-19/scratch/VacTrack.lean`]
* **The laws see marks and words only.** The critical points of any algebra with Laver's laws on a well-order, for example of any mover of a rank, form the same family as those of the initial model (`movers_same`). So the statement says nothing about the other values of a mover, and it does not touch the blocked entry RECOVER.
* **Idempotents enter through their profiles.** Two idempotents with the same profile are one name. With equality of ultrafilters the statement is false (`literal_fails`).
* The computation about the open question (below) is nearly no evidence.

## 1. The four families

A *word* is built from the generator by application and composition (`Code`). uᵢ is the word of the i-th critical point of the orbit. A *mark* is the name of the n-th critical point.

| | patterns `pins` | tables `tables` | idempotents `idempotents` | dilators `critical` |
|---|---|---|---|---|
| objects (names) | words, as critical points | idempotents other than the identity in the inverse limit of the tables | idempotent ultrafilters on nonempty lists of words, with finite level | names of the critical predilator over ℕ |
| equal | same critical point | equal | same profile | equal |
| order | of critical points | p∘q = p, p ≠ q | same condition on profiles | of the predilator |
| arrow of a word c | w ↦ c·w | application of the point of c | image under the map that applies c to each entry | the action extended from the marks (A-R2355) |
| omission of position i | arrow of uᵢ | arrow of uᵢ | arrow of uᵢ | relabeling along the map ℕ → ℕ that leaves out i |
| support | i such that uᵢ and uᵢ₊₁ act differently | the same | the same | the finite support of the predilator |
| two independent copies | composition of words | composition | product P*Q | minimum |

**Repeated witness.** Two things have this name in the notes, and they behave in opposite ways.

* *One witness used again.* The same arrow serves several places: a row of a tape has one actor for all its entries; in uᵢ·(c·x) = (uᵢ·c)·(uᵢ·x) the arrow uᵢ is used on the actor and on the argument; in an experiment (`Experiments`) one sampled list is given to both words.
* *Fresh witnesses.* A product P*P takes two independent samples in a fixed order.

For an idempotent the fresh copy gives the same name back, P*P = P. The reused one, P under t ↦ t*t, is never the same ultrafilter (`reused_not_fresh`), although it has the same profile (`reused_same_profile`).

## 2. Maps between the families that are theorems

"Words" means: commutes with the arrows of all words.

| From | To | Preserved | Hypotheses | Theorem |
|---|---|---|---|---|
| initial model | any pointed algebra with Laver's laws on a well-order | application, composition, generator; unique, injective | total F | A-R1629: `initial_model`, `initial_injective` (`RoadCrossRootMainStageAlgebra`) |
| words | critical points of such an algebra | equality and order | total F | `RealizeQiUniversality.pin_equal`, `pin_order` |
| lists of words | tables | products to compositions | none | `RealizeLaverLimit.lim_mul`, `profile_mul` |
| idempotents | tables | arrows of words | none | A-R1672: `lift_profile`, `lift_idempotent` |
| tables | marks | arrows of words | total F | `edge_image`; without F the generator can leave the marks: `generator_iff_total` |
| idempotents | charts (tapes) | rows with one actor each; with one more actor for all positions | none | A-R1672: `names_realized`, `orbit_realized` |
| idempotents | cuts over one normal measure | the relation between two words | one normal measure, Laver's laws | A-R1671: `cuts_are_idempotents` |
| tails of a word sequence | tables, and tests over the measure | arrows of words; every index that recurs has a name; growing indices give the identity | total F; for the tests also one normal measure | A-R1673: `tail_spectrum`, `tail_transfer`, `branch_transfer` |
| fragment (d,k) | critical predilator | relabelings in X, order, support | I3 | A-R2349: `forget`; bijective on X with at most m+k points at d = κₘ: `fragment_agrees` |
| critical predilator over ℕ | ordinals below the rank | arrows of words, omissions | I3 | A-R2354, 2355: `decode_act`, `decode_word` |
| each of the four, and marks over a normal measure or under I3 | critical names over ℕ | everything in `IsMap`; unique | total F | new: `laws_iff`, `four_unique`, `seeds_laws`, `ordinals_laws` |

Before this lane there was no map from idempotents or tables to the predilator, and no word acted on fragments.

## 3. The statement

`Family`: names with equality and order, arrows of words, omissions, marks, supports, the relation "z names the product of independent copies x, then y". No law is part of the data.

`Laws H F`: names are linearly ordered up to equality, and arrows and omissions respect equality; marks are ordered, and are moved by words and omissions, as in the initial model; omissions preserve and reflect order and satisfy the law of faces; and

* **reuse:** omitᵢ(c·x) = (uᵢ·c)·omitᵢ(x), the same omission on actor and name;
* **reached:** each name becomes a mark after finitely many omissions;
* **supports:** i is in the support of x iff omitᵢ(x) ≠ omitᵢ₊₁(x);
* **fresh:** the product of independent copies is the lower of the two names.

`IsMap F G f`: f preserves and reflects equality, order, supports and fresh products and commutes with words, omissions and marks.

**`Common H F`: there is one object T with the laws, and each family Fᵢ has such a map into T.** This is the proposed text for the entry TRACK A.

**`Same H F`: the maps are also onto.** Every name of the common object occurs in each family.

## 4. Proved [Lean]

* `laws_iff`: a family has the laws iff there is exactly one map from it into the critical names over ℕ. So the critical names are the largest family. `common_iff`: `Common` holds iff each family has the laws.
* `four_common`: `Common` for the four families, from total F.
* `three_same`: the strong form for patterns, tables and idempotents.
* `four_same_iff`: **the strong form for all four holds iff `Limit.Exact (root H)`.**
* A theorem that the statement carries: `Laws.realized`, `Laws.traversed`, `Laws.transfer`, `four_tapes`. In all families with the laws the same tapes are realized, by arbitrary names and not only by marks, with one actor per row, and also with one more actor for all positions. Those are the tapes with a finite chart.
* `Laws.fixed_iff`, `Laws.first_iff`: in each such family an arrow fixes exactly the names below its critical mark.

## 5. Tests

Not satisfied for trivial reasons: a family with one name does not have the laws (`one_name_fails`).

Too strong: each of these readings is refuted.

| Reading | Refuted by |
|---|---|
| equality of ultrafilters, with any choice of marks | `literal_fails`: the word with index 1 fixes the mark 0, and no word fixes an ultrafilter |
| over a normal measure, the positions of the iteration as supports, under any renumbering | `slots_fail`: a mark depends on one position (`positions_mark`), and the third critical point depends on 0 and 1 (`third_support`, by the tables with 64 and 128 elements) |
| two independent copies as a name on two disjoint supports, for any assignment of names | `fresh_not_disjoint`: P*P = P, and no support is empty (`critical_support`). **Remark (audit 19):** this refutes the rule for *all* pairs, by the pair P, P alone; about two different names it says nothing, and any positive number in place of the size of the support would do (`no_sum`) |
| all points of a model as names | `whole_fails`: a point below the first critical point never becomes a mark |
| one fragment (d,1), d below the first critical point, closed under words | `fragment_not_closed` (I3): a word sends the mark 0 to the mark 3. All fragments together contain every name: `fragments_cover` |
| one actor for all positions whenever each row has an actor | `Laws.shared_actor`, with the tape of `RealizeOrbitSeparation.separated`: which entries share an actor has to be part of the statement |

The marks over a normal measure do have the laws when supports are read from the words (`seeds_laws`). So there the failure lies in the supports only.

Product tails: an index that recurs has a name on the tails (`tail_name`); if the indices grow, the tails contain idempotents and none is a name (`tail_no_name`).

## 6. Open, as one exact statement

`Same H (four H)`, equivalently `Limit.Exact (root H)` (`four_same_iff`): for all i and n, if uᵢ and uᵢ₊₁ send the n-th critical point to the same place, then the n-th critical point is a value of uᵢ on the critical points. Equivalently (`exact_iff`): in every family with the laws each name is a mark. The question itself is that of A-R1750 and A-R2354; new is that it is all that separates the four families.

[computation] `scratch/exact.py`, tables up to 2²⁰: no counterexample, but only ten pairs (i,n) can be read off, because u₀, …, u₃ send the critical points from number 4 on beyond the table, and the later uᵢ fix everything below it. This is nearly no evidence.

[hand] If `Exact` holds, the law *reuse* follows from the other laws, since all names are then marks. Whether it is independent otherwise is not known.

## 7. Not covered

Patterns of resemblance and ptykes; the predilator over orders other than ℕ, and naturality in the order; values of movers off the marks; ultrafilters beyond their profiles; more than one measure; independence of the single laws.

## 8. Suggested text for ROADMAP.md (not edited)

* Entry TRACK A, "waits for": "`Limit.Exact` for the initial model. The statement is `Common` (`RoadCrossRootMainTrack`); it holds for pins, table idempotents, ordered-list idempotents and critical names over ℕ under total F (`four_common`); its strong form is equivalent to `Exact` (`four_same_iff`). Patterns of resemblance have no action of words."
* Row Track A, "Has": say that product tails and predilator fragments are parts of the families idempotents and dilators.

## Build

`scratch/build-summary.log`: official build of the five modules, 10939 jobs, EXIT 0. Audit `scratch/AxT.lean`: 217 declarations, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`; the five table entries in `third_support` are checked by the kernel (`decide +kernel`).

Hypotheses can be met: total F is the standing hypothesis of these families; over a normal measure `RealizePair.iterate` is a representation; the fragment tests take a moving map of a limit rank (I3).
