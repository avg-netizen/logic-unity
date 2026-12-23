# RANK: the first unbounded width spike is rank-neutral

21 Dec 2026, 22:43 Central. Lean-checked.

For the family in the 22:35 memo, every one of the n+2 actual completed faces is a deletion when it becomes last. Its copy cut begins in the old prefix and must carry old address 1; the face fixes nothing below its critical point 0 and does not list 1 where the literal application would require it. The copy is therefore undefined. The formal proof works for every prefix of the completed block, not just the widest face. By the M/deletion rank rules, the original width-six source has rank a iff the old prefix before the terminal driver has rank a, without assuming rank existence.

Thus this family refutes a numerical width invariant for raw calls but does not add to the rank. This does not justify deleting all high-width faces in an upper-bound proof; the absence of the required address is essential. Absolute inbox compile, with the preceding inbox proof as a local import:

```text
'LogicUnity.CrossRepo.DotRankWidthUpperErase.stage_del' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperErase.spike_rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperErase.no_copy_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```
