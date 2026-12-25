# RANK W — portable child at a relative internal mark
2026-12-24 21:59 CST; claim 2139-dot-rank-moving-header-marked-frame; components 4,6,8, rows 3,31.

**Lean-checked:** DotRankMovingHeaderPair.lean, DotRankMovingHeaderRelative.lean. Dependencies: previous inbox DotRankWidthFiveReplayCopy/Plan/Grow/Plain, rebuilt against the current repo. No repository edits.

The old parent rule joins genuine Blocks at adjacent endpoints. It does not allow the next child's source to be an internal mark a above the outer block's source c. After a plain double relay the movable history retains the pair at a and adds a copy of the old block moved to (a,a+1); the retained pair is not assumed to be an independent Block.

New DotRelative expresses that an arbitrary nonempty interval S is portable after every compatible outer Block ending at h under arbitrary world morphism and tail map at h, and yields another Block with the same interface. It does not require S itself to be a Block at h. dot_relative_pair supplies the literal pair using the exact M copy formula. dot_relative_join and dot_relative_joinMany extend such an interval by a child in the test interpreter; dot_relative_repeat produces actual outer Blocks for arbitrarily many repetitions. dot_relative_rules discharges the entire Red induction: the base call repeats S 2^(m+1) times; the step handles arbitrary repeated moves at the internal mark. dot_relative_child consumes any actual Block child at that mark.

This extends the parent reflection rule, not just a bounded rank calculation. It resolves the plain movable-block version of the two-aim obstruction. D2 as a whole is not settled: its initial native-root packet is not Clear at the source (its suitable gap reaches below the source), and the native rooted-column replay still requires dependent marks. The final double-relay module is in the checker queue. The next attack should retain the donor action provenance during balanced column replay, or handle a receiver named edge with an additional intermediate predecessor rather than assuming independently portable singleton pair marks.

**Axiom output (successful checks):**
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_block_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_relative_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_relative_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_relative_rules' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_relative_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_relative_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
