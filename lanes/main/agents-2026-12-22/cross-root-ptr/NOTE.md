# CROSS-ROOT: interior pointers at any cut of a closed word

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-2121-claude-opus56-interior-pointers`.
Modules `RoadCrossRootPtr{Law,Read,Ex}`. **CROSS-ROOT itself stays open.**

## The law [Lean]

`ptrRows U a b` is a base `U`, two words `a` and `b`, a row that closes both to `U`, and a row that
points to the cut between `a` and `b`. **Its rank does not depend on the cut**: it is the rank of the
row with the smallest interior pointer over the word `ab` (`Moves.ptr`).

Proof idea. After `n+1` copies the tape is `U` with the closing of the word `W n`, where `W 0 = ab`
and `W (n+1) = (closing of W n) b` (`ptr_seq`). If the words act on ranks by monotone functions
`r ≤ f r`, the ranks of the closings of `W n` lie between the `n+1`-fold and the `2n+1`-fold
closing of `ab`, so both sequences have the same supremum.

## Reader and names [Lean]

`PtrBase.found`: if the base is described and both words consist of described steps (as in
`every_row` of the recursive class, no size bound), the row is read once the leaf budget is large.
`nameY_sound`, `nameY_total`, `translator_restY`: the clause is in the joint translator.

`ptrE_rank` is a kernel-checked example: the pointer goes to the cut after a stage-0 step, before
the ε-step and a stage-1 step. [computation] 47 rows, read in 0.16 s, named in 0.73 s at budget 60.

## Not covered

- The pointer must go to a cut between two pieces of the word that was closed last. A pointer into a
  closing nested inside that word is not covered.
- Such a row may not yet be a piece of a longer word; that is claim `2026-12-22-2127`.
- No bound on the leaf budget.

Lake build: exit 0. Axiom audit of 12 theorems: only `propext`, `Classical.choice`, `Quot.sound`.
