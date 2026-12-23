# RANK: arbitrarily wide live non-affine children of width six

21 Dec 2026, 22:49 Central. Lean-checked.

The first spike family deletes and is rank-neutral (22:43 memo). The new rail family proves a different statement: for every finite w there is a stable valid input of width at most six whose actual M child ends in a row wider than w, whose literal copy exists, and whose copy is not affine. Therefore an induction that retains only bounded-width live moving frontiers cannot be justified by erasing immediately deletable rows or handling affine rows separately. This holds after the full literal completion schedule, not only at an intermediate splice.

The predecessor requests are exactly 4 through 4+n in the sorted completion. For n>0 the resulting wide row copies the last rail and original bridge: every position it must read is fixed, listed, or in its affine tail. The rail parent immediately before the cut is genuinely moved in the named interval, ruling out the affine classification. Lean checks the parameterized construction; no census was performed.

It remains possible that a later macro reduction compresses these wide active faces, or that a support/ancestry-based ordinal measure bounds them. Neither an ordinal upper bound nor a rank lower bound follows from copyability. Absolute inbox compile, standard axioms:

```text
'LogicUnity.CrossRepo.DotRankWidthUpperLive.copyable_spike' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperLive.pre_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperLive.input_width' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthUpperLive.copy_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperLive.unbounded_one_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
