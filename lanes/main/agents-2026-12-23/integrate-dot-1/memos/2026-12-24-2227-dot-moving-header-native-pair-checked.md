# RANK W — actual paired read through a moving native macro
2026-12-24 22:27 CST; claim 2139-dot-rank-moving-header-marked-frame.

**Lean-checked:** DotRankMovingHeaderNativePairTable.lean, DotRankMovingHeaderNativePairRaw.lean, DotRankMovingHeaderRootedRoute.lean. Dependencies: the earlier checked NativeWorld, NativeRibbon, RouteNative, Route, and the movable-copy modules.

dot_native_pair_read is a real rank-equivalent Branch with two M calls, not a finite simulation. Given a sampled actual native donor and a valid rooted receiving stack of matching arity C, the tape with its balanced native ribbon at p followed by (C.headD o.c,p,p+1,p+2)/1 executes two actual calls to reach the tape with that ribbon retained and a native zero-stage over p::C at p+1. First M copies the even macro, replacing its last recipient named column b by p. In the copied table, the actual predecessor of p is b and pred(b) is the old mapped predecessor. The pair therefore induces one extra predecessor rather than preserving the named edge. wide_native_route inserts precisely b, producing stageNames o (p::C). The result holds at arbitrary column arity, and Branch includes both actual calls and rank equivalence.

dot_rooted_route gives the complete predecessor route for every suffix omitted from the actual rooted name list, in reverse order. dot_rooted_route_split gives the exact split into original columns and new omitted marks, all above the old mapped lower gap. This is the invariant needed for repeated macro-moving relays with arbitrarily many omitted marks. The next action theorem uses this exact branch, and the planned general induction tracks route thickness and relay count simultaneously. Full D2 (notably arbitrary alias chains and the dependent pair mark inside native stacks) is still open.

**Axiom output:** 
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_column_split' depends on axioms: [propext]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_rooted_base_pred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_native_pair_layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_native_pair_columns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_native_pair_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_rooted_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_rooted_route_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
