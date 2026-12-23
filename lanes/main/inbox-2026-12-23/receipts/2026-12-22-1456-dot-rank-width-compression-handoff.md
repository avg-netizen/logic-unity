# RANK W width-compression round handoff
Claim: 2026-12-22-1332-dot-rank-width-compression. Started 13:32 CST, released 14:56 CST.
**Verdict:** W remains open; substantial exact rank-compression results and structural obstructions to literal simulation are Lean-checked. No claim that rank domination or the width-six supremum is decided.

## General results, all Lean-checked
- Arbitrarily wide rows and live external registers occur in actual M cones of initially width-six tapes, including a linked construction (rank conditional on LinkedRankedAt6). A caller beyond a frozen prefix cannot maintain-and-move arbitrarily many exterior names through any finite string of width-bounded copy stages.
- For an arbitrary high-headed terminal caller, paired-column pruning keeps its physical output and exact M rank, using at most 2m+8 entries where m is the number of actually read external names. Necessary lower bound 2m+2. Even replay of only predecessor coordinates can require unbounded width, on an unconditionally ranked family whose output is pure width six.
- General small-width bank generator, then actual M and ordinary copy, can replay an arbitrary supported stable donor (initial donor width condition controls input width). Arbitrary prefix placement is exact and admits additive rank shift. A continuation row makes E repeatedly copy entire generated wide bank. Fresh two-chart replay for any narrow nonsuitable donor interval succeeds; it need not preserve the original predecessor graph.
- Exact elimination of excess-even terminal callers (at least four paired columns): same cuts and identical copied output can be achieved by a balanced-even caller iff both cut-hitting source registers are dead; high transient ranks agree. Existing repository trace_under excludes new excess shapes in a raw cone.
- Entire class of successful high-headed terminal callers over pure node prefixes, no width or excess bound, has unconditional rank equality to a width-six pure M output. This is a positive rank result (not just a name replay).
- Paid-path compression criterion: sufficient for exact rank domination on every ranked source and controller, regardless of administrative M, E, deletions or epsilon assumptions. No controller satisfying this for all linked sources has been built.

## Blocking distinction
Literal donor replay is now known not to fit fixed external capacity in general, even when rank is harmless. The promising direction is a rank-domination controller using paid steps, replacing ancestry with semantic rank-producing blocks. A narrow starting tape can generate wide working storage, but an arbitrary raw program with wide/excess initial rows has not been encoded into such a controller. Thus neither W nor a strict ordinal upper bound is established. Do not extend the lower-bound hierarchy merely to obtain more examples.

## Checked artifacts
- DotRankWidthCompressionAncestryMatrix.lean
- DotRankWidthCompressionBalance.lean
- DotRankWidthCompressionBank.lean
- DotRankWidthCompressionBracket.lean
- DotRankWidthCompressionCharts.lean
- DotRankWidthCompressionColumns.lean
- DotRankWidthCompressionContiguous.lean
- DotRankWidthCompressionContinuationCore.lean
- DotRankWidthCompressionContinuation.lean
- DotRankWidthCompressionCriterion.lean
- DotRankWidthCompressionExternalGeneral.lean
- DotRankWidthCompressionExternal.lean
- DotRankWidthCompressionFamily.lean
- DotRankWidthCompressionFrozen.lean
- DotRankWidthCompressionGenerated.lean
- DotRankWidthCompressionGeneratedLinked.lean
- DotRankWidthCompressionInternal.lean
- DotRankWidthCompressionLiteral.lean
- DotRankWidthCompressionLiveBound.lean
- DotRankWidthCompressionLiveSeam.lean
- DotRankWidthCompressionLiveTransport.lean
- DotRankWidthCompressionNaturality.lean
- DotRankWidthCompressionNecessary.lean
- DotRankWidthCompressionPaidSim.lean
- DotRankWidthCompressionPlacedBank.lean
- DotRankWidthCompressionPruneBound.lean
- DotRankWidthCompressionPrune.lean
- DotRankWidthCompressionPureReplay.lean
- DotRankWidthCompressionRegisters.lean

Dated task memos (include absolute inbox Lean and axiom logs):
- 2026-12-22-0004-dot-rank-completion-operator.md
- 2026-12-22-0010-dot-rank-uniform-operator-bound.md
- 2026-12-22-0013-dot-rank-scalar-closure-obstruction.md
- 2026-12-22-0019-dot-rank-joint-kernel.md
- 2026-12-22-0021-dot-rank-capped-library.md
- 2026-12-22-0027-dot-rank-self-indexed-diagonal.md
- 2026-12-22-0029-dot-rank-dynamic-library.md
- 2026-12-22-0032-dot-rank-meta-limit.md
- 2026-12-22-0034-dot-rank-meta-algebra.md
- 2026-12-22-0035-dot-rank-index-derivative.md
- 2026-12-22-0044-dot-rank-superlimit-and-canonical-order.md
- 2026-12-22-0045-dot-rank-whole-grammar-obstruction.md
- 2026-12-22-0047-dot-rank-arbitrary-catalog-obstruction.md
- 2026-12-22-0050-dot-rank-all-higher-levels.md
- 2026-12-22-0052-dot-rank-higher-semantics.md
- 2026-12-22-0053-dot-rank-omega-tower.md
- 2026-12-22-0055-dot-rank-unbounded-levels-obstruction.md
- 2026-12-22-0058-dot-rank-round-closeout.md
- 2026-12-22-1339-dot-rank-reset-compression.md
- 2026-12-22-1347-dot-rank-frozen-registers.md
- 2026-12-22-1358-dot-rank-exact-terminal-pruning.md
- 2026-12-22-1414-dot-rank-width-bracket-and-ancestry.md
- 2026-12-22-1424-dot-rank-generated-live-registers.md
- 2026-12-22-1429-dot-rank-general-register-bank.md
- 2026-12-22-1442-dot-rank-repeated-bank-and-paid-simulation.md
- 2026-12-22-1445-dot-rank-two-chart-replay.md
- 2026-12-22-1450-dot-rank-excess-cut-elimination.md
- 2026-12-22-1455-dot-rank-pure-prefix-replay.md
- 2026-12-22-1456-dot-rank-width-compression-handoff.md
