# CROSS-ROOT: a letter after a whole word

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-*-claude-opus56-word-with-letter`.
Modules `RoadCrossRootOver{Law,Step,Ex}`; `RoadCrossRootTree{Syn,Read,Fast,All}` extended in place.
**CROSS-ROOT itself stays open.**

**Law.** Let `S` be a word of mixed steps with amount `β` and `W` a nonempty tape body of rank `b`. Then
`S` followed by `W` as a letter has amount `β·b` (`Pass.over`; induction over the calls of `W`,
`over_rank`). On ranks it acts as the closing iterated `log_ω b` times (`powF`, `Moves.over`). The closing
row is the case `W = [3 4]`, `b = ω` (`cap_letter`). No size condition on `W` or on the steps.

**What it covers.** All rows after a word that point to its start or to rows added after it: towers and
repetitions of such pointers. Example `overT`: three rows, each pointing to the one before, amount
`β·ω^(ω^ω)`.

**Class.** New constructor `ovr` of `Wd`: a word with a small letter (rank `ω^f`, `f < ε₀`, `f ≠ 0`, read
by `smallG`). The exact reader (`treeD_iff`), `every_row`, names, comparison, the pointer rows and
canonical tapes hold for the larger class with unchanged statements. `every_over`: any word of described
steps with any such letter over a described base is in the class.

[computation] `treeF`: `overT` (46 rows) 0.43 s, `overL` (69 rows) 2.4 s; earlier examples unchanged
(`deepT` 23.6 s, `letT` 4.6 s).

**Not covered:** letters of rank C or more over a word of larger or equal leading part (the law holds; the
product has no digit in the description language); pointers to a cut inside a closed row that is itself
inside the last closed word.

Lake build exit 0 (6249 jobs). Axiom audit 15/15: only `propext`, `Classical.choice`, `Quot.sound`.
