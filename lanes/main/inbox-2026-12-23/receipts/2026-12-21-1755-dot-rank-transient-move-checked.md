# RANK (d): arbitrary-prefix transient move law, checked

**Lean-checked: the named transient-step obstruction is resolved.** The statement is not restricted to the epsilon seed, a finite walk, or a single tail length. The old prefix is a legal stable Block when transferring ranks.

- `copied_moved`, `case_moved`, `M_moved`: copying and **the full deterministic M sweep** commute with the literal relocation at every transient Top N/C/T term. The last branch is at least two child nodes deep; the copier sees only the moved suffix. Prefix stability and the local N/C/T completion proof make all remaining requests empty.
- `moved_is_literal`: the compact enc3 placement agrees with the actual rowwise move, adding the new parent only on top root rows and shifting descendant addresses.
- `block_moved_iff`: over an arbitrary Block, the source and child have Block at exactly the same ranks, in both directions. This includes validity, stability and deletion-freedom, not just equality of rank valuations conditional on both ranks.
- `takes_transient_back`, `transient_sound_back`: transfer the child's `Takes` and full tail-operation `Sound` to the original term for the same ordinal function. This covers the head/segment shift and the fixed-point interface. Independently, the absolute rank index is unchanged by M3.

The full conjecture that every moved N/C/T term realizes `iter (t3 x)` is not yet verified: the remaining induction must integrate the general successor and limit template/ordinal-function identifications. There is no claimed new narrowSup 6 bound from this memo alone.

## Absolute inbox replay

Each file below passed the configured Lean launcher with `-j2` at its absolute inbox path. The only reported axioms are the standard three; no sorry or native_decide. The earlier paper memo 17:47 is superseded for these claims.

```
DotRankTransientMoveCopy.lean
'LogicUnity.CrossRepo.DotRankTransientMoveCopy.copied_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankTransientMoveCopy.M_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankTransientMoveCopy.case_moved' depends on axioms: [propext, Classical.choice, Quot.sound]

DotRankTransientMoveRows.lean
'LogicUnity.CrossRepo.DotRankTransientMoveRows.laid_enc3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankTransientMoveRows.laid_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankTransientMoveRows.Laid.valid_append' depends on axioms: [propext, Quot.sound]

DotRankTransientMoveBlock.lean
'LogicUnity.CrossRepo.DotRankTransientMoveBlock.moved_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankTransientMoveBlock.block_moved_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

DotRankTransientMoveLiteral.lean
'LogicUnity.CrossRepo.DotRankTransientMoveLiteral.reloc_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankTransientMoveLiteral.moved_is_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

DotRankTransientMoveJump.lean
'LogicUnity.CrossRepo.DotRankTransientMoveJump.t3_M3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankTransientMoveJump.takes_transient_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

DotRankTransientMoveSound.lean
'LogicUnity.CrossRepo.DotRankTransientMoveSound.nct_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankTransientMoveSound.transient_sound_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```
