# RANK W: unconditional rank replay for all pure-prefix high callers
Lean-checked. For ANY valid pure node prefix P and ANY valid last row r with head >= 3 for which ordinary Copied succeeds, the resulting Q is itself pure and valid. This holds for nonaffine moves and arbitrary excess and width: 0,1,2 are fixed, every nonzero parent stays >= 3 by inflation, and remap preserves the pure row's exact node form. This is not restricted to a contiguous donor or an ordered-forest subcase.

Consequences: Q is stable, so the actual M result is Q; Q has every row width <=6, and its raw rank exists by RawPointerAccessible.pure_ranked. The source P++[r] has exactly that rank, unconditionally. This proves a uniform positive rank-compression theorem on this entire class, unlike the exact-name impossibility results. It does not cover a high caller whose previous tape contains general transient rows, nor arbitrary paid histories, and does not establish W.

LogicUnity.CrossRepo.DotRankWidthCompressionPureReplay, absolute inbox check:
'LogicUnity.CrossRepo.DotRankWidthCompressionPureReplay.remap_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionPureReplay.copy_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionPureReplay.pure_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
