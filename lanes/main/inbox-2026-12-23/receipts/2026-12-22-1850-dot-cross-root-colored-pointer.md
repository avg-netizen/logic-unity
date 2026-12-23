# CROSS-ROOT — a rank-exact colored pointer calculus

**Lean-checked** `DotCrossRootJunkWord` and `DotCrossRootJunkRank`: arbitrary backward-pointer words (crossing pointers allowed) with root marker 0 (cost 1), deletion marker 1 (literal [0,j,j+1]/1, cost 0), and pointers ≥3 (literal E case). `valid_iff`, `move`, `move_valid` establish exact literal syntax and call conjugacy; `purify_move` replaces junk markers by live root markers only for the purpose of obtaining well-founded accessibility. `rank_iff` gives the exact ordinal rank relation with weighted leaves, and `all_ranked` proves every legal colored word has a rank, including pointers into junk, no assumption of general I-1. Merely purifying all junk leaves is **not** claimed to preserve rank.

**Lean-checked** `DotCrossRootJunkCompactCore`, `DotCrossRootJunkCompactSafe`, `DotCrossRootJunkCompactBlocks`: when every pointer target is live, deleting markers and compacting addresses commutes with arbitrary shifted block concatenation (`compact_copy`) and all copy counts (`compact_blocks`); the live-target hypothesis is preserved by copies (`safe_copy`, `safe_blocks`). External pointer transport uses the strict inequality provided by a live target. Rank-preserving full compaction is being checked separately, not yet claimed here. In particular a pointer into junk may revive after a later copy. This is why naïve row removal is not an adequate general translator.

Absolute inbox checker receipts (exit 0 for all five):
'LogicUnity.CrossRepo.DotCrossRootJunkWord.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.move_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.purify_move' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.all_ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkCompactCore.compact_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkCompactCore.ren_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkCompactCore.safe_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkCompactCore.compact_snoc' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkCompactCore.safe_last_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkCompactCore.safe_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkCompactCore.compact_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

All listed results only propext, Classical.choice, Quot.sound. No repository changes. Next: exact compaction of the live-target class, zero-rank and independent-block laws even for pointers into junk, and lifting colored semantics from all valid M-free raw cones.
