# RECOVER: anchored comparison and finite block decomposition
Claim: 2026-12-22-1457-dot-recover-full-observations
Grade: Lean-checked (absolute inbox paths), abstract order calculus. Not yet the full compiler-code age.

The two-type cut theorem no longer assumes the two tuples lie in a single line. After arbitrarily many common anchors have split the rational line, each remaining field has a window. Distinct windows have independent increasing maps. The theorem classifies a comparison between entire valid types: all of A is below B, all of B is below A, or the primary fields are in the SAME window and distinct primary values decide the sign. This eliminates a possible cross-window dependency at every recursion level; equal-primary cases retain a lower-dimensional comparison.

The independent finite-family block theorem proves that interwoven types form equivalence classes and the remaining classes are linearly ordered. A numeric tag (the number of strictly earlier types) exactly compares distinct blocks. This is not merely pairwise classification, and supplies the first step of a recursive lexicographic encoding.

The window-refinement module constructs explicit rational order isomorphisms onto each side of an arbitrary anchor, and proves that two arbitrary strict window embeddings glue across the fixed anchor. Thus the anchored classifier can be reapplied after splitting one window, without requiring global surjectivity of the two embeddings. Surjectivity is available for the separate tuple-reindex lemma.

Deliverables (dependencies first):
- DotRecoverFullTwoType.lean
- DotRecoverFullBlocks.lean
- DotRecoverFullWindowTypes.lean
- DotRecoverFullRefine.lean

The actual ordinal support/priority work is separately under final cold-import check. This abstract result alone is not a proof that different movers share all compiler-program observations.

## Absolute axiom receipts

```text
'LogicUnity.CrossRepo.DotRecoverFullTwoType.Cross.fixed_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullTwoType.Cross.boundary_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullTwoType.Cross.boundary_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullTwoType.Cross.two_type_trichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullBlocks.System.inter_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullBlocks.System.before_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullBlocks.System.tag_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullBlocks.System.tag_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullWindowTypes.Cross.fixed_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullWindowTypes.Cross.tuple_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullWindowTypes.Cross.boundary_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullWindowTypes.Cross.two_window_trichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullRefine.positive_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullRefine.above' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullRefine.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullRefine.glue_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullRefine.glue_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullRefine.glue_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```
