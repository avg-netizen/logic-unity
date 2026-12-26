# Foothills T, "how many collapses": state and outposts

26 December 2026, lane E, after the first climb. Notation as in `NOTE.md`.

| Statement | Grade |
|---|---|
| Rules y + lab(x) with codes for larger and larger labels: at least one collapse | [Lean] + order type by hand |
| y + t(x), t read off normal forms: the least α > ε₀ with α ≤₁ ∞ is ≤ ε₁ or ≥ BH | "≥" [Lean] + hand; "≤" [hand, sketch] |
| M has exactly one (BH) | "≥" [Lean] + order type by hand; "≤" [hand], `../L/NOTE-7.md` |
| M_D with long blocks has at least two | [Lean] + order type by hand |
| … and exactly two, with an ε-number on top | [hand] |
| M_D for the ε-numbers: ϑ(ε_{Ω+2}) | [hand] |
| n classes: n + 1 collapses | [hand, sketch] |

**Outposts, ranked**
1. *Near:* the upper bound for M in Lean, that is, the lowering of labels (`../L/NOTE-7.md`, 3.2). It carries the exactness of every line above. The statement to prove first: if z ≤₁ γ, γ = g + s with s ≥ z, then z ≤₁ γ + 1.
2. *Near:* rules read off normal forms, without a class. Can ≤₁ itself define a class with long blocks, for instance by a label that is shown only to powers that reach their next power? Then two full collapses would need no extra data.
3. *Near:* n classes in Lean. `RoadFoothillBaseTwo` treats the block as a base of its own (`blk_rule`, `blk_loc`); an induction over n would use the same two lemmas on each level.
4. *Middle:* the same gap for all uniform rules p(x, y), not only y + t(x).
5. *Middle:* which ordinals are places? Classes D with short blocks give ϑ(ε⁺(σ)) with σ the next point of D above Ω. Is every place of this form, for a suitable σ?
6. *Farther:* the same count for term systems (region R): does a collapse symbol per class correspond to the depth of the tie?

**False expectations, corrected**
- "One tie gives all by copying." False if the tie becomes visible only at a point that the points inside cannot pass.
- "A tie alone raises the place above BH." False for short blocks: with D = {ω^{ω^ξ}} the place is BH again.
