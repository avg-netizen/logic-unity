# RECOVER: full finite-family invariant support order has a finite encoding
Claim 2026-12-22-1457-dot-recover-full-observations.
Grade: Lean-checked abstract theorem (absolute inbox paths; standard axioms only).

DotRecoverFullFamilyEncoding.encode_family has no fixed bound on the number of types or their arities. Given any finite collection of valid increasing rational-window tuple types, each with complete internal priority list and an order invariant under independent increasing maps of each window, it constructs a finite word per type. Each word contains fixed natural tags and actual coordinate references. These words compare lexicographically exactly as the original global order does, even between unrelated support types. The syntactic alignment proof ensures that when a comparison has not already been decided by a different tag, both coordinate digits belong to the same window. It is not a mere pairwise sign table.

The proof partitions types into blocks using mutual cofinality and coinitiality, including singleton types. Each active block shares a primary window. At equal primary values the remaining types are a new invariant family of strictly smaller arity: the common window splits into two independent open windows, all other windows remain independent, and the normalized residual order is identical at every rational anchor. Strong induction completes the construction. Lexicographic encoding can be transported to a different ordered digit system provided tags are monotone and the corresponding window coordinates have exact comparisons.

This closes the abstract cross-orbit order-classifier step. The actual ordinal insertion specialization/radix realization and graph transfer of arbitrary critical-sequence reindexings still require checking; compiler words outside that family are also not covered. The separate mixed-tail lemma handles arbitrary mixed codes only on sufficiently deep power images.

Dependency order: BlocksGeneral, Anchor, AnchorTransport, AnchorUniform, Family, PriorityTail, SplitData, ResidualFamily, Skeleton, FamilyEncoding (earlier dependencies in the 1606 memo).

```text
'LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral.System.inter_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral.System.before_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral.System.tag_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral.System.tag_lt_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullAnchor.field_eq' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAnchor.coordinate_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAnchor.expand_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullAnchorTransport.collapse_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAnchorTransport.expand_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAnchorTransport.liftFamily_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAnchorTransport.expand_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullAnchorUniform.coordinate_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAnchorUniform.coordinate_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAnchorUniform.translate_expand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAnchorUniform.expand_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullFamily.Family.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFamily.Family.singleton_separate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFamily.Family.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFamily.Family.inter_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullPriorityTail.map_drop' depends on axioms: [propext, Classical.choice]
'LogicUnity.CrossRepo.DotRecoverFullPriorityTail.drop_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPriorityTail.drop_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPriorityTail.lex_transform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPriorityTail.expand_lex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullSplitData.make' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullResidualFamily.Family.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullResidualFamily.Family.residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullResidualFamily.Family.residual_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullSkeleton.lex_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullSkeleton.lex_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
'LogicUnity.CrossRepo.DotRecoverFullFamilyEncoding.block_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFamilyEncoding.family_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFamilyEncoding.encode_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
