# Audit 25: patterns of resemblance against the common laws

23 December 2026, Claude (Opus 5.6). Read: commit 8f1dea3 (`RoadCrossRootMainTrackRes{,Frame,Core,Common}`), `track-a-3/NOTE.md`, ROADMAP.md (stage table, row TRACK A). No module and not ROADMAP.md was changed. No theorem is wrong. Axioms: the usual three (`scratch/Half.log`).

## Wrong or misleading

1. **It is not shown that R₁ is the reason in `core_no_laws`.** The conclusion is right. But `core_marks_stay` says without any condition on R₁: a family over the core with the laws has a name that is no mark. Such a family maps into the critical names over ℕ. So if every critical name over ℕ is a critical point (`Limit.Exact`), there is no family over the core with the laws at all, and `Keeps` is superfluous [hand]. Then the obstacle is only that the marks have order type ω and the core is longer. Whether `Limit.Exact` holds is entry 20 of the blocked list. **I stopped at this step.** The note and ROADMAP should say: with arrows that preserve R₁ this is proved without an answer to that question; without the condition it is open.
2. **`core_marks_stay` reads like a statement about families that exist.** No family over the core with the laws is known. The docstring should say "would have".
3. **ROADMAP.md, stage table: "Patterns of resemblance do not fit these laws (`core_no_laws`)" is too strong.** The theorem needs arrows that preserve R₁, and it is about pure patterns of order 2. Text below.
4. **`patterns_ord_fail` refutes one reading, in which the arrows do nothing by definition.** See section 3.
5. Docstring of `moved_related`: "the arrows preserve and reflect R₁ and R₂" is not in the statement. It follows from `Free β`, which is in it, by `moved_keeps`. ROADMAP should name `moved_keeps` as well.

## 1. The definitions, and the two halves of `Keeps`

- `OverCore`: as in the note. The values are all ordinals below C, and equality and order of names are those of the values. `onto` is needed, see section 2.
- `Keeps`: one direction only (preserve, not reflect), and nothing on R₂. So it is a weak condition, and `core_no_laws` is the stronger for it.
- `Frame`: `Laws` without `reached`, with `below_trans` and `act_below`, which follow from `Laws`. `skip_below` is in `Laws` already. As the note says.
- `Split`: "becomes a mark" means by omissions alone, not by words. "Fixed" means by all words and all omissions. As the note says.
- **`core_no_laws` uses both halves**: the omissions once, to carry a related pair to two marks; the words (in fact only the words `numeral n`) in `related_marks`.
- **One half alone** gives this [Lean, `scratch/Half.lean`]:
  - `words_walls`: if only the words preserve R₁, no relation a ≤₁ b passes over a mark (a < mark ≤ b).
  - `omissions_walls`: if only the omissions preserve R₁, no relation passes over a mark κ_i, the critical point of the i-th omission.
  - So one half suffices as soon as one related pair has such a mark between its points. The remaining case is that all relations stay between two neighbouring marks. Then there are infinitely many names between some two marks, so again not every critical name is a mark. **Whether this case can occur leads to `Limit.Exact`; I stopped there.** So it is open whether one half suffices in general.

## 2. What each hypothesis contributes

| Left out | Then |
|---|---|
| `reached` | the rest can be met: `moved_frame`, `moved_over`, `moved_keeps` |
| `onto` | the rest can be met: the marks alone with the values 0, 1, 2, … (`without_onto` [Lean]) |
| `Laws` entirely | trivially met |
| `Keeps` | open; impossible if `Limit.Exact` holds, see above |
| one half of `Keeps` | open; the marks (words) or the marks κ_i (omissions) are then walls for R₁ |

So `Laws` and `OverCore` do not contradict each other for a reason that is known. From R₁ the proof uses only three facts: there is a related pair (`core_pair`), above each point there is a wall (`core_wall`), and relations pass to points in between (`R1_between`).

## 3. `patterns_ord_fail` and `value_map`

A name over X is here a pattern on points of X. Its value does not depend on X at all, so every relabelling is the identity up to `same`, and the law that marks move fails at once. The theorem is right, with free marks, words, supports and fresh products. It is not the only reading that one would expect:

- **Coverings.** This is the arrow of Carlson's theory. One covering P → Q acts only on the names on P, and it raises values (`value_covering`). A compatible system of coverings between all patterns would give a map of the core that preserves the order, R₁ and R₂. That is a case of `Keeps`, so for total arrows this reading is covered by `core_no_laws`, not by `patterns_ord_fail` [hand]. The note should say this; it has one sentence only.
- **Patterns over X as parameters.** The points of X are added as new generators, and the values are taken in a hierarchy over X. A map X → Y then moves values. This is the reading that is closest to the critical names over X and to dilators. It is not treated. `core_no_laws` does not cover it either, since the values are not ordinals below C. [conj] It is the most natural next target for this question.

`patterns_fail` is a statement about every family with a name that no omission moves. Its name says more than its statement; the docstring is right.

## 4. The other theorems

- `moved_related`: right. The family is the marks alone, placed at β, β+1, β+2, … between two orders that stay fixed. All names that move are marks. For β = 0 the moving points are the finite ordinals.
- `any_ends`: right, and a direct case of `sand_frame` and `sand_split`. It supports "the weaker laws say nothing about the fixed names".
- `split_iff`: right. Both directions have content: the fixed names lie below or above all names that move (`fixed_above`, `fixed_below`). It asks for a map into "order, family, order", not for one onto it.
- `cores_one_map`: right. Existence is the categoricity theorem of the library. Uniqueness needs the order and "initial segment" only, not R₁ and R₂ (`unique_of_order` [Lean]). So "exactly one map" adds to the library a general fact about well-orders. The note says nearly this.
- `related_marks`: right; uses the words half only. `no_critical_point`: right.
- `five_laws`: right.

## 5. ROADMAP.md

Stage table, in place of "Patterns of resemblance do not fit these laws (`core_no_laws`, row TRACK A); ptykes are not covered.":

> Pure patterns of resemblance of order 2 do not have these laws with arrows that preserve R₁ (`core_no_laws`, row TRACK A) [Lean]; with other arrows this is open. Ptykes are not covered.

Row TRACK A, in place of "Pure patterns of order 2 cannot have these laws ... [Lean, not audited]":

> Pure patterns of order 2 cannot have these laws with arrows that preserve R₁ (`core_no_laws`): if the other laws hold, some name never becomes a mark (`core_some_unreached`). Whether the condition on R₁ is needed is open; it is not if `Limit.Exact` holds. The other laws can be had with arrows that preserve R₁ and R₂, by an action that moves only the points β+n (`moved_related`, `moved_keeps`), but they say nothing about the names that stay fixed (`split_iff`, `any_ends`) [Lean, audit 25].

The open point in the same row, "an action of words on patterns of resemblance that moves points in the relation R₁ to one another", is right. One could add: "or patterns over an order X of parameters".
