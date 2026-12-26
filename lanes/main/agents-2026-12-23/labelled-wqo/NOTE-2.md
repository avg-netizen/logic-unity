# labelled-wqo-2: one ≤₁-chain with leaves

Lane B, 25 December 2026. Follows `NOTE.md`. No safeguard stop; no blocked row touched.

**The case.** The points a form one ≤₁-chain, with any forest for ≤₂. The points b (leaves) are ≤₁-maximal and hang on this chain. A leaf is ≤₂-above a beginning of the ≤₂-branch at its place; I say that it *reaches* these points.

## Verdict

**Yes, with no bound, if all leaves lie on one side** [Lean]:

- each leaf comes before the next point of the chain (`left_spine_wqo`), or
- all leaves come after the whole chain (`right_spine_wqo`).

*Later the same day:* all that is called open here, except labels on the chain, is settled with "yes" in `NOTE-3.md`.

**Open: leaves on both sides in the same pattern.** My smallest case in `NOTE.md` contained this mixture. It would follow from the case of two kinds of leaves on one side, with the order change used for `right_spine_wqo` [hand]; I have not shown the converse.

Module: `lean/LogicUnity/CrossRepo/RoadLabelledSpine.lean` (built; axioms propext, Classical.choice, Quot.sound; no kernel replay).

| Theorem | Statement |
|---|---|
| `left_spine_wqo`, `right_spine_wqo` | the two cases above for coded patterns (`pattern 2 c`), labels in `Fin 2` kept exactly, conclusion `LabeledCodeCoversN 2 2` |
| `spine_wqo` | the same for words with a forest, when the labels do not matter |
| **`alt_wqo N`** | alternation at most N: WQO **with labels from any WQO on all points**, chain and leaves |
| `cov_of_ch` | a chain with n alternations covers each unlabelled pattern with at most n points |

**Alternation** is the largest n for which there are x₀ <₂ x₁ <₂ … <₂ xₙ in the chain and, between each xᵢ and xᵢ₊₁, a leaf that reaches xᵢ. Bounded alternation does not bound the rank: without leaves, the forest is free.

## How it is proved

1. **Large alternation covers everything.** Put the points of the small pattern one by one on the xᵢ and on the leaves between them. These leaves reach as far down as possible, so each relation that is needed is there.
2. So in a bad sequence all later members have alternation below the size of the first one. It remains to prove `alt_wqo`, by induction on N, with a minimal bad sequence for each N.
3. **The step.** Take a tree with root o, and the first leaf y that reaches o. Let C be the points with the same number as o that are still open at y; they form a ≤₂-chain.
   - Before y, no leaf reaches any point of C. So what is complete between two points of C has only one possible relation to C, and can be a label. These labels are smaller patterns.
   - After y, no point has the number of o. So this part has a smaller bound, and the induction hypothesis holds for it with any labels. Each point gets as label the part of C below it.
   - The parts fit because each x in C goes to the least place that the beginning of C up to x allows.

**On the idea with the deficits.** They are not needed. What counts is the first leaf that reaches the root: before it the relations are uniform, after it the alternation is smaller. How the reaches grow does not matter.

## Does it go through for any finite set of labels?

- **Bounded alternation: yes**, for any WQO of labels (`alt_wqo`).
- **Unbounded: not as it stands.** Step 1 fails. With leaf labels b and c, a pattern can have large alternation in b and none in c. Then it does not cover everything, and `alt_wqo` does not apply to it either.

**Where I would go on** [hand, sketch only, not checked in all cases]. With one kind of leaf, consider a pattern Z that stands on a base: a ≤₂-chain w with letters from any WQO Σ, where points and leaves of Z may be ≤₂-above beginnings of w. Pairs (w, Z) are again a WQO:

- Take a minimal bad sequence of pairs and pass to a subsequence in which the first word w₀ goes into all later words w.
- If Z has large alternation on a level of w whose beginning already contains w₀, then the first pair is covered. The leaves there reach the whole base below that level.
- So above the first level that contains w₀ the alternation is bounded, and `alt_wqo` applies. What stands on lower levels, with that shorter base, is a smaller pair, and so in a WQO.
- One map of w serves both parts, since each part only asks that the points of w go low enough.

For two kinds of leaves, bounded alternation in both together splits a pattern into finitely many layers. In each layer one kind can reach a point only after all points of the layer above it, and the other kind is free. One needs the statement on pairs for such layers, with a new covering pattern for each. I have not carried this out.

## Search for a counterexample

`scratch/deficits.py` builds P₁, …, P₈ from rounds in which the level, the number of new points and the reach of the leaves are functions of the round i and of n (constant, i, n−i, i/2, n/2, n, min(i, n−i), i² mod n+1 and others), measured from below or from above. So the deficits can grow along the sequence.

| Kinds of leaves | Families | No covering among P₁, …, P₈ | Latest first covering |
|---|---|---|---|
| 1 (now a theorem) | 4000 | 0 | at P₄ |
| 2 (open) | 4000 | 0 | at P₆ |
| 3 (open) | 4000 | 0 | at P₇ |

All leaves are before the next point of the chain here. This is only weak evidence for "yes".

## What it means for the programme

- Large rank alone is not the obstacle: here it is unbounded. What is open is the mixture of several labels that are each unbounded.
- Row 2c does not change, for the reason given in `NOTE.md`.
