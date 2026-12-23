# RANK: no inherited numerical width bound at six

21 Dec 2026, 22:35 Central. Lean-checked.

For every n, `DotRankWidthUpperSpike.lean` constructs a stable valid tape of width at most six. Its literal next call is an M move, whose child contains a row of length 7+2n. The source is a width-six predecessor chain with a stable width-five bridge; the width-six terminal copies exactly that bridge. In the original bridge the gap has no requests. The copy opens a gap along the entire old chain and literally inserts n+1 requests. Earlier scheduled passes are inert by stability, so the wide row is present in the actual child, not merely an intermediate in a guessed move.

This refutes any width-only finite invariant even across the first actual M call. It does not refute an ordinal upper bound, or establish that any of the added width persists after deletions. No numerical search was used. Lean checked at the absolute inbox path. Printed axioms:

```text
'LogicUnity.CrossRepo.DotRankWidthUpperSpike.pre_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSpike.input_width' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthUpperSpike.copy_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSpike.unbounded_one_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
