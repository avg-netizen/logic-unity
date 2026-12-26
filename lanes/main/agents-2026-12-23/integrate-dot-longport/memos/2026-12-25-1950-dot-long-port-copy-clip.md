# Long-row port multiplicity: exact copy and clipping mechanisms
Target: the weaker open per-start uniform bound in zfc-total-f §4, relevant to direct one-tape BM/matrix port-height. No rank premise, arbitrary valid widths. This is a structural reduction, **not a proof of the uniform bound**.

Lean-checked (standard axioms only) modules, in dependency order: DotLongPortExposure, DotLongPortCopy, DotLongPortFresh, DotLongPortClip (last two share the Copy dependency).

* For an active cooccurrence (x,v) meaning both names occur before the obligatory next-address in some row, any ordinary copy of a row exposing an old v with x<v implies an already visible y with x≤y<v at v. If both entries are fixed, use source; if v is mapped through a named anchor and x fixed, use the caller's head; if both are anchors, use caller itself. Thus ordinary copies cannot raise the largest exposed interior name at old v. Fresh affine target v inherits its parent exactly and cannot become gap-dirty when source b was gap-clean.
* Completion can indeed create a previously absent exposure of an old v, but the exact exceptional case is v itself among the inserted chain points, as the **least** such point with predecessor(v)<old gapLo and x≤gapLo. This is a terminal clipping phenomenon, not a general arbitrary-size gap expansion. Any other old-coordinate interior exposure in a completion row lies below an exposure already visible in the original tape.
* The published counterexample at 45 constant-index-1 calls from seven rows was independently replayed in a local C++ transcription (computation, not Lean). At call 44 the caller (135,163,188,203,215,216)/3 maps 135 onto 203. Completion supplies a new tight top 163=parent(203) while old loose top 188 remains. The statement that both tops trace to the same initial source-row colour was also computational, not a uniqueness invariant.

Next structural observation (hand): the exceptional inserted v is in the LEFT half of the completed row, never a right anchor. Strengthening exposure to require v on the right half should therefore restore cleanliness invariance under all calls, which would establish tightness/port uniqueness for an arbitrary-width right-gap-clean starting class and localize the general bound to dirty site ancestry. This is the next check, not an asserted theorem yet. It does not imply clean arbitrary starts, and the number of distinct dirty tops remains open.

## Lean axiom output

### exposure (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.map_active_preimage' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.entry_old_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.old_exposure' depends on axioms: [propext, Classical.choice, Quot.sound]

### copy (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.old_seen_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.old_gapClean_copy' depends on axioms: [propext, Classical.choice, Quot.sound]

### fresh (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.fresh_parent_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.fresh_gapClean_copy' depends on axioms: [propext,
 Classical.choice,

### clip (exit 0)
'LogicUnity.CrossRepo.DotLongPortExposure.chain_pair_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotLongPortExposure.block_exposure_clip' depends on axioms: [propext,
 Classical.choice,
