# labelled-wqo: labelled patterns of order 2 with unbounded ≤₂-depth

Lane B, 25 December 2026. The question is on no blocked row and was in no claim. No safeguard stop.

## Verdict

**Settled in part. The depth of ≤₂ is not the obstacle; branching is.** For labels from any well-quasi-order:

1. **Patterns that are one ≤₁-chain: yes, with no bound** [Lean]. Kruskal's theorem without gap condition is enough.
2. **All patterns of bounded rank: yes** [Lean]. The rank is the height of the complete binary trees in the forest of ≤₂ (definition below). The ≤₂-chains may be as long as they like. The case of bounded depth is contained in this, now with labels from any WQO instead of a finite set.
3. **All patterns: open**, already for two labels. I found no counterexample and have no proof.
4. **What a counterexample must look like** [Lean]: its rank is unbounded, and no later member contains a ≤₂-chain that carries the list of all labels of an earlier member.

Module: `lean/LogicUnity/CrossRepo/RoadLabelledPatterns.lean` (built; axioms propext, Classical.choice, Quot.sound; no kernel replay).

| Theorem | Statement |
|---|---|
| **`rank_wqo ρ`** | patterns of rank ≤ ρ with labels in a WQO are WQO under coverings |
| `code_rank_wqo`, `code_rank_wqo_exact` | the same for the library's coded patterns (`pattern 2 c`); the second for `Fin l` with labels kept exactly, conclusion `LabeledCodeCoversN 2 l` |
| **`code_chain_wqo`**, `code_chain_wqo_exact` | patterns with x ≤₁ y for all x ≤ y, any depth |
| `code_depth_wqo` | depth of ≤₂ below k, labels from any WQO |
| `bad_unbounded` | point 4 |
| `Fr.fr_pwo` | the main step, for any class of blocks that is WQO for all label sets |

## The notion of covering

A covering of P by Q is a map f of the points with: x < y gives f x < f y; x ≤₁ y gives f x ≤₁ f y; x ≤₂ y gives f x ≤₂ f y; and label(x) ≤ label(f x). With a finite set of labels, "≤" can be read as "=".

- The image may have **more** relations than P. All results here are for this notion.
- **Exact maps** (relations also reflected) are not a WQO at order 2, already without labels [Lean, library, `RnPatternWQODichotomy`]. So there is no hope for them with labels.
- **Exact on ≤₁ only:** the library's theorem for bounded depth has this. For bounded rank I do not claim it.

## The rank

P has rank ≤ ρ if each point x gets a number s(x) ≤ ρ such that

- along ≤₂ upwards s does not grow, and the points strictly ≤₂-above x with the same number as x form a ≤₂-chain;
- a point with number 0 is ≤₁-maximal and has nothing ≤₂-below it.

A ≤₂-chain of any length has rank 1. Depth below k gives rank ≤ k. A complete binary ≤₂-tree of height h needs about h + 1 [hand].

## How it is proved

Induction on ρ, and a minimal bad sequence for each ρ.

- Take the first point r of a pattern. The points ≤₂-above r form the core. A point that is ≤₁-above r, not ≤₂-above r, and is the first such point on its branch, is an exit. All that lies ≤₁-above an exit becomes its label. These labels are smaller patterns, so they are WQO by minimality.
- In the core, the points with number ρ + 1 above r form a ≤₂-chain. Between them lie blocks of rank ≤ ρ.
- A point of a block can be ≤₂-above a beginning of the chain only. This beginning, with all its blocks, is part of the label of the point. That these labels are WQO is a second minimal bad sequence.
- The parts fit together because two maps of a chain have a common minimum, so there is a least map (`Good.min`, `Good.least`).

For one ≤₁-chain: replace ≤₁ by ≤₂ and ≤₂ by nothing. This has rank 1, and in the target ≤₁ holds anyway.

## Search for a counterexample

- **Long chains with side branches of the other label** have bounded rank as long as the side branches have. So by point 2 they give none.
- **Families from one repeated context.** `scratch/families.py` takes a random beginning, a random context with two places to continue, and a random end (up to 4, 3 and 3 points, two labels, points that leave up to two ≤₂-steps or go down to a fixed level), and forms P₁, …, P₄. In 3000 families, 766 of them with growing rank, always some P_i was covered by a later P_j; in 2974 of them P₁ by P₂ [program]. This says little about sequences that are not made from one context.

## What does not work for the open case [hand]

- **The gap theorem with growing levels.** Take x <₁ z <₂ w, x and z on the same level. A map that satisfies the gap condition can send z to a point on a higher level and w to a point that is no longer ≤₂-above it. So it need not be a covering.
- **Absorption by one long chain.** It needs all labels on ≤₂-chains, in every order. If the labels b occur only at ends of ≤₂-chains, it fails.
- **A minimal bad sequence for everything at once.** Taking off the root turns exits into labels, so the set of labels grows with each step. Each step keeps it a WQO; the limit need not.
- **Induction on the pattern T that is avoided.** For T a single point with label b, "avoids T" means "any pattern over the other labels". With all label sets allowed this is the full statement again.

**The smallest open case I can name:** the points labelled a form one ≤₁-chain, with any forest for ≤₂; the points labelled b are ≤₁-maximal and hang on this chain, each ≤₂-above some beginning of the ≤₂-chain below its place. Without the points b this is `code_chain_wqo`. With them, each b is a pointer from a point of a forest back to one of its ancestors.

*Later the same day:* settled with "yes" when all points b lie on one side of the chain; then settled with "yes" in full, also for leaves with labels from any WQO (`NOTE-2.md`, `NOTE-3.md`).

I expect the answer "yes", because each special family I tried is WQO. This is an expectation and not a result.

## Literature

One short general search. Kříž (Annals 1989) proves the gap theorem for trees with ordinal labels, and there is work by Dershowitz and Tzameret on gap embeddings with labels from a WQO [reading of search results only]. By the first point above, a gap theorem does not directly give coverings. Carlson 2016 has labels only for bounded height, and unbounded height only without labels [source]. I found no statement of the open case.

## What it means for the programme

- **An order read from the rows:** where objects are coded by labelled patterns of order 2 such that coverings are monotone for the value, bounded rank is now enough for a WQO; bounded depth is no longer needed. No such coding is proved for Qi's tapes. So row 2c ("a WQO monotone for the rank beyond `OrdE`") does not change.
- **Orders with values:** labels may now come from any WQO, for example ordinals. Finitely many labels are no longer needed.
- **A full "yes"** would remove the condition on the rank. **A "no"** would need patterns of unbounded rank, and would not touch the results here.
