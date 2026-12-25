# D2 exact rank-equivalent remaining stripe family
2026-12-24 22:44 CST. RANK W, claim 2139.

**Lean-checked** DotRankMovingHeaderD2Reduction.lean. D2_opening checks the exact 18 deterministic native M calls of the literal D2 tape with by decide (not native_decide), then iterateM_rank proves these actual calls preserve rankability. The reached frontier is the actual 21-row tape, ending in the limit pointer at 20. D2_rank_iff_stripes states precisely:
    Ranked D2 ↔ ∀ m, Ranked (prefix19 ++ copies 20 stripe (2^(m+1))).
The width-eight stripe is the actual face at site (14,15,16), with the dependent pair-mark history at rows17/18. No finite rank is claimed; this is a verified reduction of the original target to one unbounded family, to ensure forthcoming alias/relative-frame results genuinely address D2 rather than a surrogate.

**Axioms:**
'LogicUnity.CrossRepo.DotRankMovingHeaderD2.D2_opening' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankMovingHeaderD2.D2_rank_iff_stripes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
