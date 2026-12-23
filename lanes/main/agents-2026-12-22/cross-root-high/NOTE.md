# CROSS-ROOT: pointers into a closed row nested at any depth

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-2206-claude-opus56-any-depth`.
Modules `RoadCrossRootHigh{Law,Rank,Row,Flat,Ex}`; `RoadCrossRootTree{Syn,Read,Fast,All}` extended in place.
**CROSS-ROOT itself stays open.**

**The row** (`highS w b N`, written out in `high_flat`). Words `w 0, ..., w (N+1), b`; a row closing at the start
of `w (N+1)`, then one at the start of `w N`, ..., down to `w 0`; a last row pointing to the start of `b`.
Its copies contain rows that point to each of the `N+1` outer starts.

**Value** (`Moves.high`, `high_exact`) [Lean]. If the whole word has amount `β`, the row has amount
`β·ω^(ω^...^ω)`: at nesting depth `d = N+2` the exponent is a tower of `d` letters `ω`. Depth 1 is the
pointer to a cut of the last closed word (exponent `ω`), depth 2 is `nestS` (exponent `ω^ω`, `high_zero`).

**Proof.** A piece with `k` outer starts acts at type `k`: `Sem 0 = O`, `Sem (k+1) = Sem k → Sem k`. `Mv k V F`
says that the piece `V` acts as `F` when any content with `k-1` starts is put before it (`HighLaw`). Composition,
words, the closing of the piece and the closings of all outer starts stay in the class (`Mv.comp`, `word`, `clo`,
`addZ`); a row over uniform copies is the supremum of its copies at every type (`close_all`). `RL` and `RU`
(`HighRank`) bound such an action below and above: at the first type the bound adds closings, at each higher
type it multiplies by `ω^x`. Closing multiplies the bound by `ω` at every type (`RL.star`, `RU.star`). After
`n` copies the bounds are at least `ω^(n-1)` and below `ω^(2n+1)`, so the supremum is `ω^ω`; applying the
action to the outer words adds one power for each of the `N` types.

**Class.** Constructor `hi s w N` of `Wd`; `w` is one word of at least `N+3` pieces. The exact reader, its
completeness, `every_row`, names, comparison and canonical tapes hold for the larger class with unchanged
statements. `every_high`: all such rows over any described base are in it. The older constructors `ptr` and
`nst` stay as they are.

[computation] `treeF`: `highT` (depth three, 91 rows) 6.7 s, `highL` (114 rows, as a piece of a closed word) 28 s.
Earlier examples unchanged. The time grows quickly with the length; no bound is proved.

**Not covered:** a word between an inner closing row and the next one; pointers to the start of an inner
closed word instead of a cut inside it; a pointer that stops at an intermediate depth after deeper closings.


Lake build exit 0 (6257 jobs, peak 542 MB). Axiom audit 16/16: only `propext`, `Classical.choice`, `Quot.sound`.
