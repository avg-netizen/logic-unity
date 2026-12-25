# 2026-12-24 20:38 CST — typed fixed-seam full M and E simulation

RANK W / D₂ claim 1936. **Lean-checked**; three new inbox modules, dependency order below. The first seam result is now type-preserving, and the FULL corrected M completion sweep (not only Copied) commutes with typed decorations for every common high four-entry relay.

1. `DotRankWidthFiveReplaySeamGeneric.lean`: the previous arbitrary-interval and Eiter congruence works for *any* supplied row relation preserved by the partial remap, so no shape information is lost.
2. `DotRankWidthFiveReplaySeamTyped.lean`: five row shapes, plain roots/nodes/pairs and the node/face header aliases; exact dynamic length and high support maintained under every high seam map. Suitable rows on both sides are precisely the ordinary roots, with identical low columns. All E-iteration indices included.
3. `DotRankWidthFiveReplaySeamM.lean`: both aligned tapes stable above any shared stable base (the odd rows' completion reads only the fixed first two rows); the full M completion actually does nothing after a shared high relay. Therefore full M succeeds/fails simultaneously and the result is again typed-aligned. No finite depth, support-size or E-index cap.

Axiom output (Lean -j2, each exit 0):
```
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Generic.copied_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Generic.estep_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Generic.eiter_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.remap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.suit_same' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.root_only' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.eiter_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.pair_seam' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.aligned_stable' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.M_eq_copy_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed.M_pair_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Limitation: the shared seam is not moved. A terminal alias may be reduced using the earlier ladder result, after which these simultaneous M and E calls apply; the full rank-derivation lifting remains to be checked. D₂ has an actual crossing of its header, so even that theorem does not establish D₂ rank existence.
