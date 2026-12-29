# Row 37 · Exactness through five points in pure R₄

27 December 2026 CST. Continued from the 0525 release. CodexCrossRelay.lean imports LogicUnity.CrossRepo.CodexCross37. The namespace is LogicUnity.CrossRepo.CodexCrossRelay.

## Outcome

Theorem four_on_five proves unconditional exactness of minimal coverings on all diagrams of at most five points in pure R₄. A counterexample in R₄ therefore has at least six points. Theorem chain_at_source strengthens the earlier necessary chain condition. Given the new fourth-row edge at the crossing and its continuation in row two, there has to be an old proper fourth-row edge from that same source to a point with a proper second-row successor.

Two exclusion lemmas work on arbitrary finite diagrams. They concern pure Rₙ for any n ≥ 4 with the indicated edge and boundary assumptions. The unrestricted question of row 37 remains open.

## Argument

Use the minimal crossing of GeminiWallsAllRowArch. In the row-four case we have a < b < y < j with an arch i to j for b ≤ i < y. The image adds a row-four edge from a to b. There was already an edge a R₄ y, and b R₂ y but not b R₃ y. In an arch with i = b we also have b R₃ j and no y R₂ j.

Use chain_at_source to choose x with a R₄ x and a proper successor in row two. If x is before b then the extra point is that x. If it occurs strictly between b and y, respect forces b R₂ x, which contradicts the minimal choice of y. If x occurs strictly between y and j, its only possible successor is j. Then respect forces b R₃ x and a R₄ b. If x = j a successor after j requires i = b, again impossible. The remaining case x = y needs an extra point z as its successor. The three cases that require constructing a new covering all have i = b.

* prefix5 handles a < x < b < y < j. Lower a and x together by reflecting a pair of witnesses. Their outgoing requirements at y are carried jointly in Duo. The highest old row from x to b is at most three, so the existential statement still fits Σ₄.
* inside handles a < b < y < z < j. Lower a together with the entire pair y,z. In general move_block uses a single finite tuple of witnesses for an arbitrary number of internal points. This keeps all internal comparisons through n, plus both lists of incoming edges from a and b and selected first-row links to the cut. The resulting formula Fan is Π₃. The precise boundary hypotheses for a contradiction to minimality are in exclude_interval.
* past handles a < b < y < j < z. Here a and y stay put. Lower b and j instead. The y R₂ z edge supplies a new reflection argument, given next.

## The two transfers in anchor_above

Write A,B,C,D,E for the images of a,b,y,j,z. Let M be the greatest old row from b to j. From C R₂ E, reflect D into C to obtain cofinally many M-targets of B below C. This is Supply, a Π₂ formula. The strict inequalities C < D < E are important here.

For every bound below A, the point B inside C is above that bound, has a second-row link to the cut, and satisfies Supply. The existence of such a point is Σ₃. Reflect it to A by A R₄ C. Quantifying universally over the bound gives Every, which fits Π₄. Transfer Every from A to B using the new A R₄ B. Choose the replacement for B arbitrarily late below B. Its Supply property transfers from B to D via B R₂ D. Choose the replacement for D arbitrarily late below D. In particular both replacements can be above all their original predecessors.

This argument does not bound M by the height of the new edge. In exclude_crossed there is no cardinality restriction. All incoming edges to b have height at most three, all outgoing ones except the edge to j have height at most two, j is terminal, and any intervening point reaching j does so at height at most one. Arbitrary other edges can remain. There is no bound beyond n on the other heights.

## Verification

The pinned Lean wrapper checked the file with -j2 and produced an olean. Exit 0, no warnings. All twelve axiom reports contain only propext, choice and Quot.sound. No independent second reader recorded.

## Remaining cases

The unrestricted problem remains open at six or more points in R₄ and at five or more in higher pure orders. The new lemmas address some larger diagrams only. In particular the presence of more than one outgoing high edge from b or of a nonterminal arch endpoint can defeat the hypotheses of exclude_crossed. No unrestricted hard-wall converse is claimed.

Source checksum

471ee223c5476b292674e1135bfb118a00a4885a0476dc274926dfbce6cc7563  CodexCrossRelay.lean
