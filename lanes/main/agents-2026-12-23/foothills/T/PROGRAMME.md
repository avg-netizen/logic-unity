# Foothills T, "how many collapses": state and outposts

26 December 2026, lane E, after the third climb. Notation as in `NOTE.md`; second climb: `NOTE-2.md`; third: `NOTE-3.md`.

| Statement | Grade |
|---|---|
| Rules y + lab(x) with codes for larger and larger labels: at least one collapse | [Lean] + order type by hand |
| y + t(x), t read off normal forms: the least α > ε₀ with α ≤₁ ∞ is ≤ ε₁ or ≥ BH | "≥" [Lean] + hand; "≤" [hand, sketch] |
| M has exactly one (BH) | "≥" [Lean] + order type by hand; "≤" [hand], `../L/NOTE-7.md` |
| The place of M, of all rules y + lab(x) with codes, and of the base with marks is at least the rank of the word 0 3 = type of F nested twice | [Lean] `rank_M`, `rank_label`, `marked_place` |
| The place of the base with marks is the first limit of chains of all finite lengths | [Lean] `full_iff` |
| All places of a first loss: labels, the mark w, the first gap, the start of a next block | [Lean] `loss_at`, `loss_w`, `loss_n` |
| A well-order is at most as long as the collapse of D iff its points have names in D; the bridge is an equality iff the blocks below the place have names, iff the rank of 0 3 is a limit of long chains | [Lean] `type_le_iff`, `place_eq_iff`, `place_eq_iff_chain` |
| Lowering of labels for M on named points, with marks at the free points | [Lean] `lowering`, `lower_labels` |
| … and the same base has at least one collapse | [Lean] `marked_collapse` + order type by hand |
| … for M on the ordinals | [hand], by names; not covered by the Lean proof (`NOTE-2.md`, section 3) |
| A label read off normal forms is shown before the next ε-number, or at least once between any μ and the second ε-number after it | [Lean] `soon` |
| M_D with D read off normal forms: place ≤ ϑ(ε_{Ω+2}) | [hand], on `short` [Lean] |
| M_D with long blocks has at least two | [Lean] + order type by hand |
| … and exactly two, with an ε-number on top | [hand] |
| M_D for the ε-numbers: ϑ(ε_{Ω+2}) | [hand] |
| n classes: n + 1 collapses | [hand, sketch] |

**Outposts, ranked**
1. *Near, but long:* the upper bound for the base with marks, so that the bridge to the word 0 3 becomes an equality. It is reduced to a naming of the blocks (`NOTE-3.md`, section 4), with a sketch of a way; the general exchange (`least_cov`) and the chains are there. After it: the exchange without marks, for M itself.
2. *Middle:* M_D by names (`NOTE-2.md`, section 4). The exchange of pieces does not see ties that appear at the end of a block. Wanted: a least covering in which the powers of a block are chosen one after the other, each as the least one with its reach.
3. *Near:* n classes in Lean. `RoadFoothillBaseTwo` treats the block as a base of its own (`blk_rule`, `blk_loc`); an induction over n would use the same two lemmas on each level.
4. *Middle:* the same gap for all uniform rules p(x, y), not only y + t(x).
5. *Middle:* which ordinals are places? Classes D with short blocks give ϑ(ε⁺(σ)) with σ the next point of D above Ω. Is every place of this form, for a suitable σ?
6. *Farther:* the same count for term systems (region R): does a collapse symbol per class correspond to the depth of the tie?

**False expectations, corrected**
- "Each loss is a term Ω·e + s with a label s." False: marks, the first gap and the end of a block give further losses (`NOTE-3.md`, section 3).
- "One tie gives all by copying." False if the tie becomes visible only at a point that the points inside cannot pass.
- "To lower labels it is enough to move labels." False: a power that loses at a lowered label has to go down, too.
- "≤₁ itself could define a class with long blocks inside the rule." The rule is fixed before ≤₁, and a label read off normal forms is seen soon or never.
- "A tie alone raises the place above BH." False for short blocks: with D = {ω^{ω^ξ}} the place is BH again.
