# CROSS-ROOT: several rows to one cut

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-2242-claude-opus56-repeated-cut`.
Modules `RoadCrossRootRep{Law,Ex}`; `RoadCrossRootTree{Syn,Read,Fast,All}` and `RoadCrossRootAnyEx` extended in place.
**CROSS-ROOT itself stays open.**

**The rows.** A word with a cut inside nested closed words, as in `cross-root-cut`; then a row to the cut; then
any sequence of rows, each to the cut or to one of the enclosing starts, the last one to the cut.

**Value** (`Moves.rep`, `rep_value`) [Lean]. Let `d` be the number of different enclosing starts and `m` the number
of rows to the cut. The amount of the word is multiplied by `ω^E`, where `E` is `ω^m` for `d = 1` and
`ω^...^ω^m` with `d` powers in general. Rows to the enclosing starts between them do not change `E`.

**Proof.** The cut is treated as a start of its own, so the part after it acts at one type higher. The first pass
completes the word and each further one adds one (`RP`); hence the first row to the cut gives the parameter `ω`
(`RP.star`). A further row to the cut multiplies the parameter by `ω`; a row to an enclosing start adds at most one
(`RU.rowTo`), and `(ω^k·c)·ω = ω^(k+1)` removes the difference (`seq_low`, `seq_upp`). This also gives a shorter proof of
the value in `cross-root-cut`.

**Class.** Constructor `mk s w p v`: `v+1` rows to the cut. Reader, `every_row`, names, comparison and canonical tapes
hold with unchanged statements; `every_cut` now allows any number of rows. `rep_order` checks that `ω^m` rows at depth
one stay below one row at depth two. Rows to enclosing starts between the rows to the cut have the law
but are **not** in the class.

[computation] `treeF`: `repT 1` (46 rows) 0.2 s, `repC` (69 rows) 2.4 s, `repD` (91 rows) 7.7 s. The recogniser now tries the
marked form first.

Lake build exit 0 (6263 jobs, peak 629 MB). Axiom audit 18/18: only `propext`, `Classical.choice`, `Quot.sound`.
