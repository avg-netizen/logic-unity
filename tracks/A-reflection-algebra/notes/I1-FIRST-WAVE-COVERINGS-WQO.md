# A decidable covering and WQO for the first-wave fragments

This is an actual finite-diagram WQO on the smallest classified
fragments, not a WQO conjecture for all moving patterns. The
occurrence classification is from [pure order](I1-CANONICAL-FINITE-WAVES.md)
and [ordinal addition](I1-ARITHMETIC-FIRST-WAVES.md).

Take a **complete** finite induced diagram on a strictly
ordered finite tuple of pins. Each pair of endpoints that
supports a positive row gives one active interval, with every
interior selected pin passive. Distinct such intervals are
disjoint (multiple rows with the same endpoints belong to
one interval). The diagram has a unique word code:
- 0 is one free pin outside all active intervals;
- n>0 is one interval with its two endpoints and exactly n
  selected pins between them.

Every word occurs: put its active tokens on consecutive
waves and assign the passive points the least allowed
successors. Conversely a diagram is recovered from its
word: the increasing rows of length l+1 at step l≥2 with
endpoints of one active interval are exactly its true rows.
This also handles a chart that contains both endpoints of a
wave but no selected interior points: there is no positive
atom for that pair and both are free insofar as this finite
induced diagram is concerned.

Define a **block covering** to be a subsequence match of the
words using 0→0 and n→m for 0<n≤m. It sends the head and
roof of a selected block to the head and roof of its target,
and its interior pins to the earliest n interior pins there.
Free points go to the selected free points. This is one
strictly increasing injection preserving and reflecting all
genuine row atoms. It cannot accidentally make a previously
false row true: a selected pair of target endpoints of an
active interval came from precisely the same matched active
interval. Wrong length, order or step is also preserved by
the injection.

The alphabet is well-quasi-ordered: either infinitely many
zeros occur or a tail consists of positive naturals.
Higman's lemma gives the WQO for block coverings, and thus
also for the weaker relation of induced diagram embedding.
For example, every upward-closed class under either
relation has a finite basis in this fragment. Block
covering itself is decidable by the greedy leftmost
subsequence test. `ReflectionFirstWaveCoverings.lean`
checks the alphabet WQO, the word WQO, and exact correctness
of this test. The bridge from the word relation to these
actual canonical diagrams is the construction above.

This is deliberately a conservative relation: a free
singleton can embed into a block interior as an induced
diagram, even though no block covering sends a free token
to a positive token. It does not decide arbitrary induced
embeddings by the greedy test, identify Carlson's intended
coverings, give a Kruskal-style independence result, or
extend to intersecting suitable rows.
