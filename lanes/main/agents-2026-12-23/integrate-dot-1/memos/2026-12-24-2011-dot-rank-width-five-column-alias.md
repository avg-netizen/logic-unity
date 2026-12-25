# RANK W / full-chain replay and nested column aliases

**Lean-checked**, continuing claim 1936.

1. `over_grow` generalizes 1946's two-aim relay to ANY intervening history V between donor cut and receiver. The literal source cap inserts the complete actual predecessor chain (sorted) from the old gap to the new pivot, of arbitrary length, and the exact output is the root with that entire list of additional aims plus the appropriately shifted old tail. No assumptions on the rows of V beyond source validity/stability. This closes the entire finite-list *raw* replay, not a rank-existence theorem.

2. `even_alias`, `node_alias`, `face_alias`, and `ladder_{node,face}_rank` prove an exact rank-preserving finite chain of M calls for two types of column rows nested through arbitrarily many headers. A node at header (h,b,b+1) reduces through the actual preceding one-row donor to a native limit pointer; a face at (h,b,b+1,b+2) similarly reduces through one-row donors to the ordinary four-entry relay. Every earlier row remains fixed, output validity is proved, and the precise HasRankRaw equivalences hold even without assuming rank existence. This is well-founded induction on the actual prefix's header ladder, not a finite path test. The width-five second-floor actual limiting tail contains exactly these nested column aliases. Next prove that the rank-preserving normal forms commute with genuine copying and limit iterations when the dynamic pointers stay above the header region, then attack the crossing activation of old rows.

D₂ still not ranked. A terminal alias equivalence alone cannot replace rows in the middle of an arbitrary raw tape.

Files: DotRankWidthFiveReplayOver.lean, DotRankWidthFiveReplayAlias.lean, DotRankWidthFiveReplayAliasChain.lean. All standalone checks exit 0, standard axioms, no sorry/native_decide. Inbox only; repository untouched.

### over
```
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.apEntry_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.moveOver_root' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.over_grow' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
```

### alias
```
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.even_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.Ladder.mono' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.node_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.face_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
EXIT:0
```

### aliaschain
```
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.base_face_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_node_rank' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_face_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_node_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_face_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
```
