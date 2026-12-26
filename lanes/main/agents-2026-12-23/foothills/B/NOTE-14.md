# Foothills B, fourteenth round: several bounds from 2 on, with bounds 0 and 1 directly below the last kind

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-12.md`, `NOTE-13.md` and lane D's `../R/NOTE.md`, sections 5 and 17; kind = jump − 1.

## Verdict

**Proved [Lean], module `RoadFootMix`.** Lists of bounds of the form

> (≥ 2 or none) l times, then 0 and 1 in any order and number, then (≥ 2 or none) for the last kind t.

* `start_eq`: the word 0 (t + 2) has exactly the size of F nested l + 1 times more.
* `same`: this is the rank of 0 (l + 3) without any bound. So the bounds 0 and 1 do not count.
* `none_zero_none`, `two_one_none`: the two smallest cases named in the order, (none, 0, none) and (2, 1, none), start 0 5; F nested three times in all.
* `start_le`: from above the kinds 1, …, l and t may have *any* bounds.

The test case (1, none), start 0 4, is l = 0. The way through the nested collapse is right; the relation of round 12 goes over.

The half from below is not new here: `RoadFootBetween.lower` with lane D's equality (`RoadFootRankTable.below`).

**Outpost 24 is still not finished.** Open: a bound 0 or 1 with *two or more* kinds of bound ≥ 2 above it, except the case of round 13 (exactly one kind with bound 1, no bounds below it). Smallest open cases: (0, none, none), start 0 5, and (1, none, 0, none), start 0 6.

## 1. Why terms help

In round 13 the relation stopped at the sentence "the changed M′ is below M, and M h(E) is above M′ h(E′)". For terms this is one lemma (`A_lt`): if s < s′ and x < x′ ⊕ ω^s′, then x ⊕ ω^s < x′ ⊕ ω^s′. No multiples and no repair of M by finitely many points are needed.

The price is the condition on points: d_k(q) < d_k(q′) asks for q < q′ **and** that the points of level ≥ k in q lie below d_k(q′). So each statement "this falls" carries what is new in it:
* `Le q`: no greater, old points covered, points of level ≥ q at least below the collapse;
* `Fa q z`: smaller, and what is new is among the points of one entry z.

A call makes one new entry z, the collapse of an earlier copy. It is carried as a debt through the frames, and paid where the common M is known to be above the earlier copy.

## 2. The two parts

*A leaf of kind l + 1, …, t.* It passes at most one point, or, for kind t, only points of kind t. A row P j(X) is M ⊕ ω^E with M above P and X. In contents of a kind k a child counts by its exponent if both kinds are t. Otherwise it counts by a grade min(j, k) with the collapse, to level l, of the row up to and with this child. The grade falls by one when the leaf becomes a point; this pays for the swallowed kinds.

*A leaf of kind ≤ l.* Its point goes into the term as in lane D's map, contents collapsed to the level of the kind. New is that it may stop early. Then the copy holds V as contents of a new point, but the frames outside hold V only inside a collapse d_j(V), and V may be greater than all of them. So `Ex` for a kind k ≤ l accepts, in place of a term that dominates the contents, also one that only holds d_j of such a term, k < j ≤ l. `out` reads such a term off from the value of the whole word. This makes all bounds of the kinds ≤ l harmless, and nothing has to be known about them.

## 3. What is missing for all lists [hand; a plan, thought through once, nothing of it proved]

Let u_1 < … < u_K be the kinds with bound ≥ 2, and level e belong to the kinds from u_{e−1} + 1 to u_e. Now only the top level has swallowed kinds. The top level cannot simply be repeated on a lower level e, because its exponents are never collapsed there, while on level e they stand under d_e. What a lower level seems to need:
1. *Contents of u_e, a child of kind ≥ u_e:* its value goes in uncollapsed, also when the child has a greater level. A leaf of kind u_e passes through several points of kind u_e and of greater kinds, and the new parts of level e are known to be small only at the end.
2. *Contents of u_e, a smaller child j:* grade j with d_{e−1} of the row, as on the top level.
3. *A swallowed child i of level e in contents of a greater level:* d_e of its own exponent only, without the row. With the row, the common M would come in too early.
4. *The common M, one for each level:* children of greater levels are closed by d_e in it.
Smallest case to try by hand: (0, none, none), start 0 5; then (1, none, none), where round 13 gives the answer. I stopped here because the rest is more cases of the same rule, not a new question.

## 4. Correction to round 13: outpost 26 is false as written

Lane C (region Q) sent counterexamples to outpost 26, if "dominated by W" is read as "contents smaller than W". The first one: W′ = 0(1 0), W = 1 0(0), the words 0 1 3 2 and 0 2 1 2. [computed there, first one also by hand; not checked again here] The variant that held in all tests of lane C: both rows have no child smaller than the next one, and the contents that W′ holds in points of smaller kind are smaller than **W′ itself**. Nothing in Lean used outpost 26. The proof of this round does not use it either: its condition is on the collapse of the contents, that is on the whole point.

## 5. Checks

`RoadFootMix`: official build here, in no root file; no sorry. Axioms of `start_eq`, `same`, `two_one_none` (printed on the T14): propext, Classical.choice, Quot.sound. No program was run on words: the case (1, none) and the proof itself were the test.

## 6. For another agent

*To show that a word falls, compare terms, not ranks. Keep the sum with all its parts, and let every "smaller" say which points are new. If a step stops too early to see that its new point is small, let the value remember a collapse of the thing in place of the thing.*
