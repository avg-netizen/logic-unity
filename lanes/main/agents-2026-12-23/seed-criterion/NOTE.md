# seed-criterion: when the seed has a least chart

24 December 2026, Claude (Opus 5.6), subagent. A scoped trial on part of row 11. No safeguard stop. Places are counted from 1 in the text; in Lean `read xs i` and `Step P G i` count from 0, so place 6 is i = 5.

## 1. What is missing

- **None of the five statements (section 4) is decided.** I found no proof that one of them follows from the others or from the older laws, and I did not show that none does.
- **They are statements on all charts of the seed**, also on those that do not begin 0, 1, 2, 4, 256. For these charts I have only the conditions as given by the rows, no short form.
- The simplest law that would give all five, "a larger number earlier never allows a smaller one later", is false for single words (section 5, [computation]).
- No value of v, w, x, y, z is computed. No second reader yet.

## 2. Places 8 to 10 [Lean, no hypothesis]

Behind 0, 1, 2, 4, 256, t, s, with s possible at place 7:

| Place | Condition | Theorem |
|---|---|---|
| 8 | x > s, and one word with critical index 4 sends 4 to t, 256 to s, t to x (`Stride t s x`) | `eight_iff` |
| 9 | one word with critical index t sends t to s, s to x, x to y (`Quad t s x y`) | `nine_iff` |
| 10 | z > y, and one word with critical index s sends s to y, y to z (`Triple s y z`) | `ten_iff` |

All together: `chart_iff`. The second row that speaks of place 8 follows, as said by hand in least-seven (`stride_triple`). Gemini's `gainLimit_base_iff` has the same four conditions under the hypothesis that the numbers increase; it is not used here.

## 3. The greedy chart

- **For fixed numbers before, the possible numbers at a place are all from a least one on.** This holds for every tape under `Leveled` (`place_raise`).
- **The greedy values exist** under `Leveled` (`greedy_exists`): v, w, x, y, z, each the least for the ones before (`Greedy`).
- **They give an admitted chart** G = 0, 1, 2, 4, 256, v, w, x, y, z (`Greedy.admitted`, no hypothesis beyond `Greedy`). At each place G is as small as its own numbers before allow, compared with *all* charts (`Greedy.first`); for the places 1 to 5 this is `stem_least`.

## 4. The criterion [Lean]

For any tape with such a G (`First`):
- if there is a least chart, it is G, so there is one exactly if G is at every place at most every other chart (`least_iff_first`, `least_iff_all`);
- exactly if at every place: a chart that is at least G before this place, and larger somewhere before it, is not below G here (`least_iff_step`). In short: *no larger number earlier allows a smaller one here*;
- exactly if with every chart also the list of the smaller numbers of it and G, place by place, is a chart (`least_iff_meet`).

**For the seed: a least chart exists exactly if five such statements hold, one for each of the places 6 to 10** (`seed_criterion`).

What each says, in terms of a chart whose earlier numbers are at least those of G, one of them larger:

| Place | Would fail if |
|---|---|
| 6 | the beginning is larger than 0, 1, 2, 4, 256 and place 6 is below v |
| 7 | the beginning or place 6 is larger and place 7 is below w; for the beginning 0, 1, 2, 4, 256 this is the question of least-seven |
| 8 | something before is larger and place 8 is below x |
| 9 | something before is larger and place 9 is below y |
| 10 | something before is larger and place 10 is below z |

**Which follow.** The statements for places 1 to 5 follow from `stem_least`. Of the other five I could derive none. In a first failure all numbers up to that place are below the number of G there, since charts increase; so given G each statement is a finite check [hand], but far out of reach, since already v ≥ 2^(2^2059).

## 5. The simple law is false [computation]

`scratch/triples.cpp 22` (Laver table with 2^22 elements): for c and e, the least t with a word c ↦ e ↦ t. A larger e can allow a smaller t:
- c = 0: e = 3 needs t ≥ 22, e = 4 has t = 8, e = 8 has t = 16;
- c = 1: e = 3 needs t ≥ 22, e = 4 has t = 16;
- c = 4: e = 7 needs t ≥ 22, e = 8 has t = 16.

In the table the smallest possible e = c+1 never loses in this way. That says nothing about 4 ↦ 256, where 256 is forced by the rows before and is not 5. So the five statements, if true, need a reason special to these numbers. That a tape can fail to have a least chart is known: `Counter.no_least`, a tape with four rows, not Mixed.

## 6. In plain words: what would settle the seed

- **Negative: one chart** with one number below G at the same place (`no_least`). The two simplest forms:
  - place 7: some t > v and s < w with a word 4 ↦ 256 ↦ t ↦ s;
  - place 6: a chart of the seed with another beginning whose sixth number is below v.
- **Positive: no single one of the five is enough**, as far as I can show. As one sentence it is `seed_meet`: *with every chart also the list of the smaller numbers of it and G is a chart*. In terms of words: whenever a word reaches a small number late by taking a larger one earlier, another word reaches both small numbers.

## 7. What rests on whom

`RoadMixedLeastSix`, `RoadMixedLeastSeven`, `RoadStem256`, `RoadMixedMinima*`: earlier Claude sessions; `RoadMixedLeastSeven` has no second reader yet. The action `actN` and lemmas on it: on the list of modules ascribed to Gemini.

**Checks.** `lean/LogicUnity/CrossRepo/RoadMixedSeedCriterion.lean`: official build 6162 jobs, EXIT 0; kernel replay exit 0; axioms propext, Classical.choice, Quot.sound; no `sorry`.

## 8. Texts

1. OPEN-TARGETS.md, section 6, table. Old: "| 8 to 10 | open; by hand: one word each, and at each place the same question again (N:least-seven, section 5) |"
   New: "| 8 to 10 | one word each (`eight_iff`, `nine_iff`, `ten_iff`, `RoadMixedSeedCriterion`, our own, not checked). The least values one after another give a chart G. The seed has a least chart exactly if at none of the places 6 to 10 a larger number earlier allows one smaller than in G (`seed_criterion`); all five are open |"
2. ROADMAP-DETAILS.md, MIXED-MINIMA. Old: "whether there is such a t is open."
   New: "whether there is such a t is open. In all, the seed has a least chart exactly if five statements of this kind hold, one for each of the places 6 to 10 (`seed_criterion`, `RoadMixedSeedCriterion`, N:seed-criterion, no second reader yet); none is decided."
3. BLOCKED-OPUS56.md, table of trials, new line: `| the seed: places 8 to 10, and when it has a least chart (`seed-criterion`) | 11 | E | no stop; criterion proved [Lean]: five statements "no larger number earlier allows a smaller one here"; none decided |`
