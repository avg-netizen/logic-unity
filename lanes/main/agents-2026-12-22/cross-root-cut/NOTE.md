# CROSS-ROOT: a pointer to any cut inside nested closed words

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-2228-claude-opus56-any-cut`.
Modules `RoadCrossRootAny{Law,Rank,Flat,Ex}`; `RoadCrossRootTree{Syn,Read,Fast,All}` extended in place.
**CROSS-ROOT itself stays open.**

**The row.** A word built from described words by joining (`cat`) and closing (`cap`), and a cut in it, given by
a path (`List Dir`); then one row that points to the cut. At least one closed word encloses the cut.
Further words and further closing rows may stand anywhere: between two enclosing closing rows, after the
last one, or as repeated closings of one start.

**Value** (`Moves.cut`, `pow_exact`, `mk_amount`) [Lean]. If the word has amount `β` and `d` different starts are
closed around the cut, the row has amount `β·ω^(ω^...^ω)`, the exponent having `d` letters `ω`. Repeated closings
of one start count once (`cut_depth`), and the words between do not matter except through `β`.

**Proof.** After the cut each enclosing start has a list of items, a word or a closing row (`itP`, `qr`). The
pieces of `cross-root-high` stay in the calculus with items (`Mv.items`, `Mv.outer`). The bounds are now taken
against the action `h` of the whole word, closings included: one pass completes `h` (`RW.of`), each later copy
multiplies the lower bound by `ω`, and the finitely many items multiply the upper bound by a finite power of `ω`;
both suprema are `ω^ω` (`any_value`). `Wd.mark`/`Wd.markT` turn a path into levels.

**Class.** Constructor `mk s w p` of `Wd`. The exact reader finds the path (`rdA`, sound by `rdA_tree`, complete by
`rdA_complete`); `every_row`, names, comparison and canonical tapes hold for the larger class with unchanged
statements. `every_cut`: all such rows over any described base are in it. This contains the rows of `ptr`, `nst` and
`hi` whose enclosing closings are written with `cap`.

[computation] `treeF`: `betT` (90 rows, a word between the closings) 5.9 s, `twcT` (68 rows) 4.2 s, `outT` (90 rows)
8.1 s; earlier examples unchanged. No bound on the running time is proved.

**Not covered:** a cut inside a word that itself ends with a pointer or with a letter over a word (`ptr`, `mk`, `ovr`,
`inn`): the path only passes `cat` and `cap`. In particular a second row to the same cut.

Lake build exit 0 (6261 jobs, peak 640 MB). Axiom audit 17/17: only `propext`, `Classical.choice`, `Quot.sound`.
