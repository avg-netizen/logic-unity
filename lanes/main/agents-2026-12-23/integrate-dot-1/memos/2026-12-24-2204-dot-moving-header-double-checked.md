# RANK W — arbitrary double relays over portable blocks
2026-12-24 22:04 CST; claim 2139-dot-rank-moving-header-marked-frame.

**Lean-checked**, DotRankMovingHeaderDouble.lean, following Pair and Relative. The revised proof of dot_block_double now passes.

For every persistent world w, every actual Block w x b c D, and a=c+D.length:
    Block w x b c (D ++ [pair b c a, close2 b c a]).
No width bound, fixed-length history or independently ranked copied interval. Exact close2_plain keeps pair b c a, then copies D with b moved to a and c moved to a+1. The copied D is an actual moved Block at those new endpoints. The novel relative-child theorem attaches it after the retained pair, which is a relative action rather than an independently portable Block. This gives a Red derivation for the complete new outer Block.

dot_block_relayHistory closes all finite lists choosing single or double relays, using the actual computed address for each unit and preserving the original Block interface. This is arbitrary-depth, arbitrary-width closure of the movable-block language.

**Boundary:** native root packets in D2 have a suitable gap below the copied source, so they are not covered by plain movable Block closure. The next attack addresses the actual completion when a receiving named predecessor edge is no longer exact, rather than incorrectly applying the old unchanged-column transport to a shifted mark. 

**Axiom output:** 
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_block_double' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_block_relayHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
