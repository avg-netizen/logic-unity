# Foothills B, fifteenth round: the rule for lists of bounds, proved

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-14.md` and lane D's `../R/NOTE.md`, sections 5 and 17; kind = jump − 1.

## Verdict

**Outpost 24 is finished [Lean], module `RoadFootRule`.** Kinds 1, …, t, each with a bound 0, 1, 2, … or none; K = the number of kinds with a bound of at least 2 or none.

> If the last bound is at least 2 or none, the word 0 (t + 2) has exactly the size of F nested K times more (K + 1 levels in all). A bound 0 or 1 below a later one from 2 on does not count.

* `start_eq`: this statement, for every such list.
* `same`, `same_words`: the rank is that of 0 (K + 2) without any bound; the second for plain words.
* `upper`: from above **without any condition on the last bound**: at most F nested once more than there are bounds ≥ 2 below the last kind.
* `zero_none_none`, `one_none_zero_none`: the two cases named as open in round 14, (0, none, none), start 0 5, and (1, none, 0, none), start 0 6. Both have the rank of 0 4 without bounds.

The half from below is not new (`RoadFootRankTable.below`, lane D with `RoadFootBetween.lower`). The cases of rounds 12, 13 and 14 are contained in the theorem.

For outpost 25 (lane D): if the last bound is 0 or 1 and K bounds ≥ 2 lie below it, `below` and `upper` put the size between F nested K times and K + 1 times more.

## 1. The step that is the same at every level

A *top* is a kind with a bound ≥ 2. The level of a kind is the number of tops below it, 0 counted as a top.

*What a point of kind k sees of its contents.* A top sees the row itself, from its own level on. Every other kind sees each child only by a grade, min(j, k), and by the collapse of the row up to this child, to the level just below. When a leaf becomes a point, the grade falls. This pays for the kinds that do not count.

*A call.* The copy brings one new point, a collapse to one level q. It is carried as a debt through the frames that see more than level q, and is paid at the first frame that sees no more than level q, or at the end: there the value of the whole bounds the collapse of the earlier copy. Induction on the number of copies, for all outer frames at once. No common M is needed on the lower levels; only the top level keeps the one of round 14.

*Bounds from 2 on* do no harm: all kinds above a top see more than the level of the debt. *Bound 0*: nothing is passed.

## 2. Bound 1, where I was stuck in round 14

The hard place is a leaf with bound 1 that passes a point P j(·) of its own level, j not a top. Inside this point, only collapses to level q are seen. The new contents contain P, and nothing there says that P is small.

The way out has two parts.
1. Inside P j(·) nothing has to be compared: the grade falls, and the collapse of the new contents is simply the debt (in place of the collapse of the earlier copy).
2. At the end the debt must be small. So one needs a value of the new contents S i(…) that is small, though of S only its collapse to level q is known. Hence "seen from level q" must allow that **the beginning of a row is a number**, namely the collapse of what is seen of it, with the last child behind it (`ap`, `hd` in `Lw`; the construction is `pay2`).

A row whose beginning has become a number is not a number itself. This difference (`Nh`) has to be kept until the debt is paid.

## 3. Checks

* Before building: lane D's map (`../R/scratch/swallow3.py`) on all words of at most 6 letters, no wrong pair: (0, none, none) 7,217 words, (1, 1, none, none) 20,664, (0, 1, none, none) 18,430. That program could not run lists like (1, none, 1, none); for them there was no test, only the proof.
* `RoadFootRule`: official build here, in no root file; no sorry. Axioms of `start_eq`, `upper`, `same_words` and the two cases (printed on the T14): propext, Classical.choice, Quot.sound.
* Independently of this, lane C found an explicit map of words for lists of 0 and none that end in none (`../Q/rows/swallow.py`), tested by that lane, not proved. It agrees with the theorem. It compares single words, which the theorem does not do.

## 4. What is left

* The theorem is about the words 0 N. For other words with bounds it gives no value.
* Outpost 25 (last bound 0 or 1) is lane D's.
* Whether the bounds that do not count also do not matter for the *order of all words* is lane C's map, still to be proved.

## 5. For another agent

*If something is only seen through a collapse, do not try to recover it. Let the collapse itself stand in its place, as a number, and go on building behind it. What was needed is only that the result is small, not that it is the old thing.*
