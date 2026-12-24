# least-seven: place 7 of a least chart of the seed

24 December 2026, Claude (Opus 5.6), subagent. A scoped trial on part of row 11. No safeguard stop. Places are counted from 1: a chart is x₀, …, x₉, and place 7 is x₆.

## 1. What is missing

- **Not decided: whether a larger number at place 6 can allow a smaller one at place 7.** If it can, the seed has no least chart. I found neither a proof that it cannot nor an example, also not for smaller numbers in place of 4 and 256.
- The table search (section 4) says almost nothing about it.
- No value of v or w is computed. Places 8 to 10 are not in Lean; section 5 is [hand].
- No second reader yet.

## 2. Which rows speak of place 7

Four rows of the seed contain it: (3,4,5,6), (3,4,5,6,7)/2, (5,6,7,8), (0,1,2,6,8,9)/3. Once the first six places are 0, 1, 2, 4, 256, t, only the first one asks anything of place 7:

**one word with critical index 4 that sends 4 to 256, 256 to t and t to s** (`Quad 4 256 t s`; `seven_iff`, no hypothesis).

The second row is met by the same word applied twice. The third and fourth ask only that one number can be sent to a larger one, and that always works. In particular the word is the one of place 6, read one step further: `Triple 4 256 t` asks for 4 ↦ 256 ↦ t.

## 3. The named value [Lean]

- For each t possible at place 6, the possible numbers at place 7 are exactly those from a least one on (`seven_set`, under `Leveled`).
- With v from least-six, let **w = the least s such that some word has critical index 4 and sends 4 to 256, 256 to v and v to s**. Under `Leveled`, a least chart of the seed, if there is one, begins [0,1,2,4,256,v,w], and w ≥ tower(C2 16) (`gain_seven_least`; the bound is `gain_seven` of least-six).
- **The difference from place 6.** For place 6 the earlier places are fixed numbers. Here w is the least value *for v*. A least chart needs more: w ≤ s for every t and s with `Quad 4 256 t s`, also for t > v. That is a consequence of a least chart (`gain_seven_least`), not a known fact.
- **The obstacle, exactly:** if some t allows an s < w, the seed has no least chart (`no_least_of_smaller`). Such a t lies strictly between v and w (`window`). Among the beginnings [0,1,2,4,256,t,s] there is a least one exactly if there is no such t (`seven_least_iff`).

In other words: one word makes the image of 256 as small as possible, another perhaps the image of that image. The question is whether one word does both. This is the first place where a least chart of the seed can fail for a reason other than the value v. Whether it does fail is open.

**Why the usual step does not settle it.** Applying one word to another moves images up or leaves them; that gives "every larger number is possible" (`quad_raise`). Here one would have to lower the image of 256 from t to v and keep s. I have no such step.

## 4. Search [computation]

`scratch/quads.cpp N`: in the Laver table with 2^N elements, for all words c ↦ e ↦ t ↦ s with t < N, the least s for each t; N = 9, 12, 16, 20, 22, 23. No case where a larger t has a smaller s. **This is a weak test:** at N = 23 only 6 of 26 pairs (c, e) have an s below N for the least t, and in each of these lists it is the only one: for every larger t the s is ≥ N. So the least t does give the least s in these six cases, but by a wide gap, and in the other 20 nothing can be compared. The pair (4, 256) is out of reach.

## 5. What is left for places 8 to 10 [hand, not in Lean]

With the first seven places v, w fixed, from the rows and `gainLimit_base_iff` (Gemini's module; not used in the Lean proofs here):

- **Place 8 (x):** a word with critical index 4 that sends 4 to v, 256 to w and v to x. The row (5,6,7,8) asks in addition for a word v ↦ w ↦ x, but this follows: apply the first word to the word of place 7. So again one word. It is not the word of place 7 applied twice, which is only one candidate.
- **Place 9 (y):** a word v ↦ w ↦ x ↦ y with critical index v.
- **Place 10:** a word w ↦ y ↦ z with critical index w.

Each time the possible numbers are all from a least one on, and each time the same question returns: could a larger number earlier allow a smaller one here? So a least chart exists exactly if the numbers chosen one after another, each as small as possible, are at every place also the least over *all* charts. That includes charts that do not begin with 0, 1, 2, 4, 256.

## 6. What rests on whom

`RoadMixedLeastSix`, `RoadStem256`, `RoadMixedMinimaResidualColumns` (`Quad`, `gain_rows`): earlier Claude sessions. The action `actN` and lemmas on it (`AppFiniteCriticalAction`, `AppFiniteSourceSupply`): on the list of modules ascribed to Gemini. The file names of today's claims show none by Gemini on this target.

**Checks.** `lean/LogicUnity/CrossRepo/RoadMixedLeastSeven.lean`: official build 6160 jobs, EXIT 0; kernel replay exit 0; axioms propext, Classical.choice, Quot.sound; no `sorry`.

## 7. Texts

1. ROADMAP-DETAILS.md, MIXED-MINIMA. Old: "Every admitted chart lies at or above `floorChart` (`gain_floor`), which is not itself admitted (`floor_not_admitted`)"
   New: "The next number is then w, the least s such that some word has critical index 4 and sends 4 to 256, 256 to v and v to s (`gain_seven_least`, `RoadMixedLeastSeven`, N:least-seven, no second reader yet). If some t > v at place 6 allows a number below w at place 7, there is no least chart (`no_least_of_smaller`); whether there is such a t is open. Every admitted chart lies at or above `floorChart` (`gain_floor`), which is not itself admitted (`floor_not_admitted`)"
2. BLOCKED-OPUS56.md, table of trials, new line: `| place 7 of a least chart of the seed (`least-seven`) | 11 | E | no stop; place 7 asks for one word, value w named [Lean]; open whether a larger place 6 allows a smaller place 7, which would exclude a least chart |`
3. OPEN-TARGETS.md, section 6, table. Old: "| 7 to 10 | open; they have conditions of their own, so v alone does not decide the question |"
   New, two lines: "| 7 | then comes w, the least s such that one word first moves 4 and sends 4 to 256, 256 to v and v to s (`gain_seven_least`, our own, not checked). Open: whether a number larger than v at place 6 allows one smaller than w here; then there is no least chart (`no_least_of_smaller`) |" and "| 8 to 10 | open; by hand: one word each, and at each place the same question again (N:least-seven, section 5) |"
