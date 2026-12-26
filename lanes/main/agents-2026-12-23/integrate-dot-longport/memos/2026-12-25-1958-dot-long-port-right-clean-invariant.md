# A uniform, arbitrary-width port uniqueness theorem for right-gap-clean starts
Rank/BM one-tape obstruction, components 4/6/8. The original question is still open for general valid starts. This result is **unconditional on rank**, but conditional on a syntactic condition on the starting tape, not imposed by raw validity.

## Checked theorem
Define RightSeen(P,x,v) iff an actual row contains x before its final next-address and contains v on its right half, before that final next-address. RightGapClean(P,v) excludes RightSeen(P,x,v) for Pa(v)<x<v. RightClean means every owned positive point is RightGapClean.

- DotLongPortRightCopy: old receiver cannot raise its highest exposed right-gap name; a fresh copied right receiver inherits the source cleanliness along the actual parent map.
- DotLongPortRightClip: the exceptional old point introduced by a completion-chain clip belongs to the LEFT half. Its insertion cannot create a right-dirty site. All original right coordinates in intermediate/final completion rows were already right coordinates of the input row; any newly exposed interior name is below a previous right exposure (or is at most the native predecessor).
- DotLongPortBlockParent: exact parent of each newly inserted owned point is its immediate numeric predecessor; includes the useful explicit body-index formula.
- DotLongPortSplice: existing points retain right cleanliness under the actual address shift, inserted owned points are automatically clean; full completion preserves RightClean.
- DotLongPortInvariant: **rightClean_reaches**, RightClean is invariant along every literal raw call from a valid RightClean start, with no accessibility premise.
- DotLongPortPayoff: **grown_ports_unique**, if P is valid and RightClean, all long rows of any reached Q whose lengths exceed the starting width bound have a unique last-U point for each V0. The exact top equals actual Pa(V0) whenever Q is stable. Before first M, widths cannot increase; M stabilizes and stability persists. Hence this theorem covers arbitrary widths, arbitrary E parameters, arbitrary path length.

The seven-row counterexample to the original unconditional uniqueness assertion has exactly one dirty initial right receiver (v=3, Pa=1, interior x=2, exposed in row5). By hand (from the local inheritance theorems), every loose port in any reached tape must trace through copy provenance to a dirty initial receiver; completion itself does not originate a right-dirty receiver. This identifies the remaining problem as multiplicity *within* dirty-site descent. It is **not** a bound on that multiplicity; the complete arbitrary-start one-tape port obstruction is still open.

The additional observed right-exposure cardinal grows from 1 at the start to 4 at v=292 after 60 unit calls, so simply counting all visible interior right-gap names is already too coarse (computation, not a general impossibility result).
 
## Recorded axiom checks

### rightcopy (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.map_right_preimage' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.old_rightGapClean_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.fresh_rightGapClean_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### rightclip (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.right_block_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.block_right_exposure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### blockparent (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.core_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.block_parent' depends on axioms: [propext, Classical.choice, Quot.sound]

### splice (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.splice_old_right_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.splice_inserted_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.rightClean_fullcomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### invariant (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.rightClean_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.rightClean_reaches' depends on axioms: [propext, Classical.choice, Quot.sound]

### payoff (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.stable_clean_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.grown_ports_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
