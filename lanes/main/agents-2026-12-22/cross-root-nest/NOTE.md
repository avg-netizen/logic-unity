# CROSS-ROOT: pointers into a closed row nested in the last closed word

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-*-claude-opus56-nested-pointer`.
Modules `RoadCrossRootNest{Law,Rank,Ex}`; `RoadCrossRootTree{Syn,Read,Fast,All}` extended in place.
**CROSS-ROOT itself stays open.**

**The row.** Words `A`, `B`, `B'`; a row closing `B B'`; a row closing everything; a row pointing to the cut
between `B` and `B'`. Its copies hold rows that point to the start of `A`, outside the copied piece.

**Calculus.** `OpS V Φ`: a piece `V` that may point to the start of the content before it, with its action
`Φ` on the action of that content. Words, the outer closing, composition and the closing of the piece
itself stay in the class (`OpS.word`, `clo`, `comp`, `star`). `nest_seq` writes every copy as such a piece.

**Value** (`Moves.nest`, `nest_exact`). If `A B B'` has amount `β`, the row has amount `β·ω^(ω^ω)`, the same as a
tower of three pointers after the word. A pointer to a cut of the last closed word itself gives `β·ω^ω`.
The proof bounds the number of closings after `n` copies from below and above; both bounds go to `ω^ω`.

**Class.** Constructor `nst` of `Wd`. The exact reader, `every_row`, names, comparison and canonical tapes hold
for the larger class with unchanged statements. `every_nest`: all such rows over any described base are in it.

[computation] `treeF`: `nstT` (68 rows) 1.2 s, `nstL` (85 rows) 5.1 s; earlier examples unchanged.

**Not covered:** deeper nesting; a word between the inner closing row and the outer one; pointers to the
start of the inner closed word.

Lake build exit 0 (6252 jobs). Axiom audit 15/15: only `propext`, `Classical.choice`, `Quot.sound`.
