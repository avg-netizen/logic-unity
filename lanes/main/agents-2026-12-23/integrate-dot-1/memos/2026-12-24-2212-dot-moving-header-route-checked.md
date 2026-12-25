# RANK W — non-silent named-edge transport, arbitrary route
2026-12-24 22:12 CST; claim 2139-dot-rank-moving-header-marked-frame.

**Lean-checked**, DotRankMovingHeaderRoute.lean and DotRankMovingHeaderNativeWorld.lean. The former generalizes unchanged named-stop replay to actual completion; the latter records actual donor shape in a sampled world.

PredRoute Z h C z is a literal finite predecessor path from h through C to z. inserted_of_route proves that when the stop z is at or below the actual lower gap and h is above it and in the valid prefix, the inserted names are exactly C.takeWhile (>lower gap). No assumption of a one-point defect or of a bounded number of repairs. RouteNamedStops permits each named receiving edge to carry a different path ending below its old mapped predecessor. For every externally moved suitable row, route_external_plan gives its actual completion; route_named_plan supplies the exact plan for each position of the whole donor. All bounds and monotonicity are read from actual valid stable tapes and admitted columns. This is not a theorem that the rank of the resulting tape exists.

NativeWorld: DotNativeDonor retains an actual native zero-stage interval in the rooted stack, with its source/stop and older-name list; the literal native packet is present in every realization. Its world morphisms transport the marked data, and dot_native_prior extracts the actual donor from any projected receiver. This supplies the previously missing *provenance* of the native macro rather than assuming it from its width.

Payoff under development: the moving pair copies a balanced macro while redirecting the recipient's last named column b to p. Its new receiving predecessor edge is p→b→old predecessor, so the new table performs a genuine non-silent copy. Native wide-return lemma will insert the sorted clipped route into the native root packet and shift the entire tail, and the pair over an actual native-balanced macro should then be rankable through the existing arbitrary-depth stage interpreter. This does not yet show D2's full marked-stack closure.

**Axiom output:**
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.inserted_of_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.route_external_plan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.route_named_plan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_native_per' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_native_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_native_prior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
