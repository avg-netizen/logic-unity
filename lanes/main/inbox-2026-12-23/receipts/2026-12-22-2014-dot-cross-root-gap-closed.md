# CROSS-ROOT: gap closed for every iterated description
**Lean-checked, absolute inbox path, exit 0, standard axioms only.** Deliverable: `DotCrossRootGapAll.lean` (one self-contained module, five internal namespaces). Supersedes the 20:00 in-progress hand-proof memo. No repository edits.

## Result
The missing low description names are now constructed for **every** NONote f (hence every f<ε₀), with rank ε_f. The old restriction f≤ω^ω / Far is removed. Also the endpoint ε_ε₀ itself has an actual accepted name from the root. The previous `nameD` tail clause is unchanged. `symC'` is an API-compatible replacement for symC: answers are sound on arbitrary inputs and it settles on every SymBase, with no Far promise. This does not settle all CROSS-ROOT: it closes the entire missing low-description naming branch, not unrecognized prime-limit tapes or the other active Claude targets.

### Main general theorem
`DotCrossRootGapLift.lift_rank` and `lift_act`: let S(V,j)=placed (fun j=>[stub j]) V j absorb the first ε instruction. If U has rank ε_a and nonempty, and linked Block V has rank b, the literal tape U++S(V,slot U) has rank Φ_a(b) (unit exception ε_a^ε_a, otherwise ε_(a+b/ω)). Thus rank V=ω*q (q>0) yields Acts S(V) epsilon q. The proof is uniform on all linked blocks including completion-bearing upper steps. No finite-width or depth restriction. `phi_sup` proves only the continuity on the actual linked spectrum {1} ∪ ω·Ord_{>0}; no false unrestricted continuity assertion.

The literal absorbed library G is in place under factorRows by the verified clips [7,7,7,7,7,8]. `library_rank` gives ε_ε₀. `QFits.place` and stronger `QFits.advance` transport every descending Cantor digit list and retain a full ε successor instruction as spare. The input NONote compiler constructs rank blocks directly by the previous pure pTape compiler, then the new absorbed emitter, then endpointE. No enumeration of alternative tape codes or search over derivations. `tape_spare` returns an actual spare successor step, allowing a follow-on arbitrary Cantor term compiler with every low ε atom.

### Kernel executions
`sample_run` checks the actual returned walk for f=ω^ω+1 (a strict interior gap point by `sample_in_gap`): root 0, 16 steps (calls and cuts). `edge_run` checks ε_ε₀: root 0, 8 steps. Both `by decide`, not native_decide. No finite case extrapolation: the termination and correctness theorem applies to all NONote.

### Integration
Use `LogicUnity.CrossRepo.DotCrossRootGapJoint.symC'`, `symC'_sound`, `symC'_settles`; same type as symC. Replace Far-restricted settling hypothesis with SymBase. Other agents working on joint/extended closing clauses can import this module; no other lane was edited.

### Check record
Command: /srv/vault/projects/gemini-mcp/bin/lean -j2 -o [scratch overlay] /srv/vault/_Inbox/gemini/logic-unity/DotCrossRootGapAll.lean
Exit 0. Only a stylistic linter warning. All axiom audit output follows.
'LogicUnity.CrossRepo.DotCrossRootGapScalar.phi_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapScalar.block_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapScalar.shift_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootGapAll.lean:181:47: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'LogicUnity.CrossRepo.DotCrossRootGapLift.lift_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapLift.lift_act' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapEmit.QFits.place' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapEmit.QFits.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapEmit.library_walk' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapEmit.library_place' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapCompile.library_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapCompile.edgeName_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapCompile.tape_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapCompile.name_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapCompile.name_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapCompile.nameD'_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapJoint.sample_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapJoint.edge_run' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapJoint.symC'_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapJoint.symC'_settles' depends on axioms: [propext, Classical.choice, Quot.sound]
