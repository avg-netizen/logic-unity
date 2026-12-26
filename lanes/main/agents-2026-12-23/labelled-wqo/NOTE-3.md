# labelled-wqo-3: one ≤₁-chain with leaves of any kinds

Lane B, 25 December 2026. Follows `NOTE-2.md`. No safeguard stop; no blocked row touched.

## Verdict

**Yes, with no bound, for two kinds of leaves, for any finite number, and for labels of the leaves from any WQO** [Lean]. The leaves may lie on both sides of the chain. So the smallest open case of `NOTE.md` is settled in full.

**The case.** The points a form one ≤₁-chain, with any forest for ≤₂, and have no labels. All other points are ≤₁-maximal (leaves) and have labels.

Module: `lean/LogicUnity/CrossRepo/RoadLabelledLeaves.lean` (1741 lines, built; axioms propext, Classical.choice, Quot.sound; no sorry; no kernel replay).

| Theorem | Statement |
|---|---|
| **`spine_finite_wqo l`** | coded patterns (`pattern 2 c`), label 0 on the chain, labels 1, …, l on the leaves, all kept exactly: conclusion `LabeledCodeCoversN 2 (l + 1)` |
| **`spine_code_wqo`** | the same with labels of the leaves from any WQO, kept up to ≤ |
| `leaf_label_wqo` | the same for words with a forest |
| `u_all` | the statement of the induction, for words on a base |
| `mark`, `master` | coverings that keep the open points; the gluing lemma |

These contain `left_spine_wqo` and `right_spine_wqo`. They do not contain `alt_wqo`, which allows labels on the chain too.

## How it is proved

The sketch in `NOTE-2.md` works, with one change: the layers with "one free kind" are not needed.

**The statement for the induction, U(W₁, W₂).** A word stands on a *base*: a ≤₂-chain with letters from any WQO Σ, which comes first. It has two sorts of leaves. Those of the first sort have labels in W₁ and may be ≤₂-above anything. Those of the second sort have labels in W₂ and are ≤₂-above nothing. U(W₁, W₂) says that these words are a WQO, **for every Σ**.

**The order of the induction.** First on W₁, then on W₂; one step removes all labels ≥ ν. When a label is removed from W₁, W₂ may become any other WQO. This is what makes the induction work: the labels that grow are those of the leaves without relations.

**The step:**

1. *A label never reaches the root.* Take a tree with root o, and the part where no leaf with a label ≥ ν is ≤₂-above o. Such leaves are above points of the base only. Make them leaves of the second sort, and put into the label the part of the base that they are above. So W₁ is smaller.
2. *All labels of a finite set F are met.* Cut the tree at the first moment at which each label in F has been met from o. In the part before, one label is missing for the whole time, so step 1 applies. In the part after, each point of the chain is one repetition further. So bounded repetition follows by induction on the bound (`v_all`).
3. *Large repetition covers.* A chain on which all labels of the first pattern come again and again covers it (`cov_of_cb`).
4. *No bound.* In a minimal bad sequence, let the base of the first word go into all later bases. Above this place of the base the repetition is bounded, by step 3. What stands lower has a shorter base, so it is smaller.
5. *Gluing.* The end of the first part serves as base for the second. For this, coverings must send open points to open points. That this can be had is a separate minimal bad sequence (`mark`).

## The hand test asked for

One label b alternates without bound, the other label c never comes above the chain: then c is missing for the whole time. The leaves c become leaves without relations (step 1), and one kind remains. If c comes back a bounded number of times, step 2 cuts at each return. The case with c between the points of a long b-chain, but above the base only, is the one that needs W₂ and the induction on it.

## What is still open

- **Labels on the chain, with no bound**, already two labels on the chain and one kind of leaf. Where the proof stops: "no point with label ν above o" does not hold up to a moment and then fail. Points with and without ν above them alternate in time, so there is no single cut in step 2. A leaf next to a chain point cannot replace its label, since a covering need not keep them next to each other.
- **Patterns that are not on one ≤₁-chain**, with labels and unbounded rank. The general question of `NOTE.md` is open. Known there: bounded rank (`rank_wqo`), and all patterns without labels (`pattern2_wqo`).

## What it means for the programme

- Several labels that are each unbounded are no obstacle as long as they sit on ≤₁-maximal points.
- Where objects are coded by one ≤₁-chain with values on ≤₁-maximal points, the order by coverings is a WQO with no condition on depth or rank. The values may come from any WQO.
- Row 2c does not change: no such coding is proved for Qi's tapes.
